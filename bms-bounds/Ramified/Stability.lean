import Ramified.Samples

/-! Stability of a program value when the input bits and the numerical
observations stabilize pointwise. The index domain need not be standard. -/

namespace BMSBounds.Ramified
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open RelativeChains (Op Program)
open RelativeChains.Program (run)

structure Neighborhood (M : Structure.{0,0,0,0} sig) where
  near : (Bits M → Prop) → Prop
  pure : ∀ {P}, (∀ w, P w) → near P
  mono : ∀ {P Q}, near P → (∀ w, P w → Q w) → near Q
  both : ∀ {P Q}, near P → near Q → near (fun w => P w ∧ Q w)
  hit : ∀ {P}, near P → ∃ w, P w

variable {L : Neighborhood M} {X p v : Bits M} {P Q : Bits M → Prop}

def Stable (L : Neighborhood M) (v : Bits M) (P : Bits M → Prop) :=
  L.near (fun w => P w ↔ P v)

theorem Stable.const (r : Prop) : Stable L v (fun _ => r) :=
  L.pure (fun _ => Iff.rfl)

theorem Stable.both (a : Stable L v P) (b : Stable L v Q) :
    Stable L v (fun w => P w ∧ Q w) :=
  L.mono (L.both a b) fun _ t => and_congr t.1 t.2

theorem Stable.neg (a : Stable L v P) : Stable L v (fun w => ¬P w) :=
  L.mono a fun _ => not_congr

theorem Stable.actual (a : Stable L v P) (q : L.near P) : P v := by
  obtain ⟨_,e,r⟩ := L.hit (L.both a q)
  exact e.mp r

theorem Stable.holds (a : Stable L v P) (r : P v) : L.near P :=
  L.mono a fun _ e => e.mpr r

/-- If a positive existential must display a fixed witness code nearby,
the truth value and that choice are both preserved at the limit. -/
theorem monitored (hm : Theory.Models M (theory n))
    (R : Bits M → Num M → Num M → Prop) (s : ∀ i j, Stable L v (fun w => R w i j))
    (t : Num M) (seen : L.near (fun w => (∃ i j, R w i j) → ∃ i j, t=pair i j ∧ R w i j)) :
    Stable L v (fun w => ∃ i j, R w i j) ∧
      ((∃ i j, R v i j) → ∃ i j, t=pair i j ∧ R v i j) := by
  by_cases full : ∃ i j, t=pair i j
  · obtain ⟨i,j,rfl⟩ := full
    have nearby : L.near (fun w => (∃ a b, R w a b) → R w i j) := by
      apply L.mono seen
      intro w r h
      obtain ⟨a,b,e,p⟩ := r h
      obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm e
      exact p
    have pick (yes : ∃ a b, R v a b) : R v i j := by
      obtain ⟨a,b,u⟩ := yes
      exact (s i j).actual (L.mono (L.both nearby ((s a b).holds u)) fun _ r =>
        r.1 ⟨a,b,r.2⟩)
    refine ⟨L.mono (L.both nearby (s i j)) ?_,fun yes => ⟨i,j,rfl,pick yes⟩⟩
    exact fun w r => ⟨fun yes => ⟨i,j,r.2.mp (r.1 yes)⟩,fun yes => ⟨i,j,r.2.mpr (pick yes)⟩⟩
  · have no : ¬∃ i j, R v i j := by
      rintro ⟨i,j,a⟩
      obtain ⟨_,u,h⟩ := L.hit (L.both seen ((s i j).holds a))
      obtain ⟨a,b,c,_⟩ := u ⟨i,j,h⟩
      exact full ⟨a,b,c⟩
    refine ⟨L.mono seen ?_,fun h => (no h).elim⟩
    intro w u
    refine ⟨fun h => ?_,fun h => (no h).elim⟩
    obtain ⟨a,b,c,_⟩ := u h
    exact (full ⟨a,b,c⟩).elim

theorem stableCheck (X p : Bits M) (g : Op) (a b : Program) (q y i j : Num M)
    (input : ∀ i, Stable L v (fun w => w i))
    (sa : ∀ q y, Stable L v (fun w => run X p w a q y))
    (sb : ∀ q y, Stable L v (fun w => run X p w b q y)) :
    Stable L v (fun w => check g X p w (run X p w a) (run X p w b) q y i j) := by
  cases g <;> simp only [check] <;>
    repeat' first | apply sa | apply sb | apply input | apply Stable.const
                  | apply Stable.both | apply Stable.neg

theorem converge (hm : Theory.Models M (theory n)) (X p : Bits M)
    (input : ∀ i, Stable L v (fun w => w i)) (a : Program) (d : Num M → Num M)
    (data : ∀ j, L.near (fun w => sample X p w a j (d j))) :
    (∀ q y, Stable L v (fun w => run X p w a q y)) ∧
      ∀ j, sample X p v a j (d j) := by
  induction a generalizing d with
  | input => exact ⟨fun q y => Stable.const (q=y),fun _ => trivial⟩
  | op g a b ha hb =>
    obtain ⟨sa,ca⟩ := ha (fun j => d (slot 0 j)) (fun j =>
      L.mono (data (slot 0 j)) fun _ u => u.1 j rfl)
    obtain ⟨sb,cb⟩ := hb (fun j => d (slot 1 j)) (fun j =>
      L.mono (data (slot 1 j)) fun _ u => u.2.1 j rfl)
    have gate (q y : Num M) :
        Stable L v (fun w => run X p w (.op g a b) q y) ∧
        advice g X p v (run X p v a) (run X p v b) q y (d (slot 2 (pair q y))) := by
      have seen : L.near (fun w => advice g X p w (run X p w a)
          (run X p w b) q y (d (slot 2 (pair q y)))) :=
        L.mono (data (slot 2 (pair q y))) fun _ u => u.2.2 q y rfl
      simp only [run,advice,evaluation] at seen ⊢
      exact monitored hm (fun w i j => check g X p w (run X p w a) (run X p w b) q y i j)
        (fun i j => stableCheck X p g a b q y i j input sa sb) _ seen
    refine ⟨fun q y => (gate q y).1,fun i => ⟨?_,?_,?_⟩⟩
    · rintro j rfl; exact ca j
    · rintro j rfl; exact cb j
    · rintro q y rfl; exact (gate q y).2

#print axioms converge

end BMSBounds.Ramified

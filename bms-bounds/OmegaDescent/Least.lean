import OmegaDescent.Point

/-! An arithmetic diagonal construction. Only satisfaction for one fixed
    arithmetic formula has to be computed inside any coded ACA model.
    No ordering of all codes, external or internal, is assumed. -/
namespace BMSBounds.OmegaDescent
open YesMetaZFC.BMS StabilityFrame

namespace Table
variable (t : Table)
abbrev Eval := Nat → Nat → Real → Real → Prop

/-- S is a negative truth table for the formula e at the inputs e,N. -/
def U (P : Real → Prop) (neg : Eval) (e : Nat) (M : Real) : Prop :=
  ∃ i j, P (t.col M i) ∧ neg e e (t.col M i) (t.col M j)

/-- Fixed-formula coding: for the indicated arithmetic formula f, there
    is a number d for which a negative table exists in any model that
    contains the set input iff the formula is false there. -/
def NamesFormula (neg : Eval) (f : Nat → Real → Prop) : Prop :=
  ∃ d, ∀ M, t.good M → ∀ N, t.owns M N → ∀ i,
    ((∃ j, neg d i N (t.col M j)) ↔ ¬ f i N)

theorem atSelf {P : Real → Prop} {neg : Eval}
    (name : t.NamesFormula neg (t.U P neg)) :
    ∃ d, ∀ M, t.good M →
      (t.U P neg d M ↔ ∃ N, t.owns M N ∧ P N ∧ ¬t.U P neg d N) := by
  obtain ⟨d,meaning⟩ := name
  refine ⟨d, fun M gm => ⟨?_,?_⟩⟩
  · rintro ⟨i,j,p,h⟩
    have col : t.owns M (t.col M i) := ⟨i,rfl⟩
    exact ⟨_,col,p,(meaning M gm _ col d).mp ⟨j,h⟩⟩
  · rintro ⟨N,⟨i,rfl⟩,p,h⟩
    obtain ⟨j,hj⟩ := (meaning M gm _ ⟨i,rfl⟩ d).mpr h
    exact ⟨i,j,p,hj⟩

theorem minimal (p : t.Projects) {P : Real → Prop} {neg : Eval}
    (name : t.NamesFormula neg (t.U P neg)) (good : ∀ M, P M → t.good M)
    {M} (present : P M) :
    ∃ N, P N ∧ ∀ K, t.owns N K → ¬P K := by
  obtain ⟨d,dia⟩ := t.atSelf name
  have existsFalse : ∃ N, P N ∧ ¬t.U P neg d N := by
    by_cases b : t.U P neg d M
    · obtain ⟨N,_,h⟩ := (dia M (good M present)).mp b
      exact ⟨N,h⟩
    · exact ⟨M,present,b⟩
  obtain ⟨N,yes,no⟩ := existsFalse
  have gn := good N yes
  refine ⟨N,yes, ?_⟩
  intro K link pk
  have uk : t.U P neg d K := by
    apply Classical.byContradiction
    exact fun h => no ((dia N gn).mpr ⟨K,link,pk,h⟩)
  obtain ⟨L,kl,pl,ul⟩ := (dia K (good K pk)).mp uk
  exact no ((dia N gn).mpr ⟨L,t.passed p gn kl link,pl,ul⟩)

theorem noBad {H : Nat} (p : t.Projects) (names : t.Names H)
    {u : Tape} {neg : Eval}
    (name : t.NamesFormula neg (t.U (t.bad H u) neg)) (M : Real) :
    ¬t.bad H u M := by
  intro h
  obtain ⟨N,pn,stop⟩ := t.minimal p name (fun _ h => h.1) h
  obtain ⟨K,link,pk⟩ := t.oneMore p names u pn
  exact stop K link pk

theorem noPath {H : Nat} (p : t.Projects) (names : t.Names H)
    {u : Tape} {neg : Eval}
    (name : t.NamesFormula neg (t.U (t.bad H u) neg))
    {X : Real} (h : HeightDescent.height_l (u.state X 0) ≤ H)
    (init : t.Full H X (u.state X 0).raw.length) :
    ¬u.Follows X := by
  intro path
  obtain ⟨w⟩ := t.start h init
  have pos := (path 0).1
  let k : Fin (u.state X 0).raw.length :=
    ⟨_,Nat.sub_lt pos (by decide : 0 < 1)⟩
  exact t.noBad p names name _
    (t.encode u path 0 w k (Nat.sub_add_cancel pos))

theorem noDiagonal {H k : Nat} (p : t.Projects) (names : t.Names H)
    {u : Tape} {neg : Eval}
    (name : t.NamesFormula neg (t.U (t.bad H u) neg))
    {X : Real} (a : u.state X 0 = SeedExpansion.diagonal_l H k)
    (init : t.Full H X (k+1)) : ¬u.Follows X := by
  refine t.noPath p names name ?_ ?_
  · rw [a]
    exact HeightDescent.diagonal_le_l H k
  · rw [a,SeedExpansion.length_l]
    exact init

#print axioms minimal
#print axioms noBad
#print axioms noDiagonal
end Table
end BMSBounds.OmegaDescent

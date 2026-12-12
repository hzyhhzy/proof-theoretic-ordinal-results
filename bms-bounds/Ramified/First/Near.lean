import Ramified.First.Lookup

/-! A neighborhood consists of all valid tables realizing some
prefix of the chosen digits. Prefixes may have nonstandard lengths. -/

namespace BMSBounds.Ramified.First
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open RelativeChains (Program graphAr)
open ColumnDescent.Context (line tab₂)
variable {P : Problem M} {a : Program} {X Y s R : Bits M}

def image (L : Neighborhood M) (g : Bits M → Bits M) : Neighborhood M where
  near Q := L.near fun t => Q (g t)
  pure h := L.pure fun _ => h _
  mono h f := L.mono h fun _ => f _
  both p q := L.both p q
  hit h := by
    obtain ⟨w,p⟩ := L.hit h
    exact ⟨g w,p⟩

def around (hm : Theory.Models M (theory n)) (h : P.Stream s) : Neighborhood M where
  near Q := ∃ r, ∀ w, Present w → P.valid w → P.matchesTo s w r → Q w
  pure all := ⟨zero M,fun _ _ _ _ => all _⟩
  mono := by
    rintro _ _ ⟨r,t⟩ f
    exact ⟨r,fun w p u q => f w (t w p u q)⟩
  both := by
    rintro _ _ ⟨r,f⟩ ⟨t,g⟩
    refine ⟨pair r t,fun w p u q => ⟨f w p u ?_,g w p u ?_⟩⟩
    · exact fun i l => q i (under hm l (le_pair_left hm r t))
    · exact fun i l => q i (under hm l (le_pair_right hm r t))
  hit := by
    rintro _ ⟨r,f⟩
    obtain ⟨w,p,u,q⟩ := h.approx r
    exact ⟨w,f w p u q⟩

theorem valid_near (hm : Theory.Models M (theory n)) (h : P.Stream s) :
    (around hm h).near P.valid := ⟨zero M,fun _ _ u _ => u⟩

theorem fit_near (hm : Theory.Models M (theory n)) (h : P.Stream s) {i d : Num M}
    (m : graph s i d) : (around hm h).near (fun w => P.fit w i d) :=
  ⟨succ i,fun _ _ _ f => f _ (at_succ hm _) _ m⟩

structure Decode (s R : Bits M) : Prop where
  real : Present R
  active : ∀ j, flag R j ↔ graph s (flagTime j) (zero M)
  bit : ∀ j k, entry R j k ↔ ∃ t, graph s (dataTime j k) (pair (zero M) t)

theorem decode (hm : Theory.Models M (theory n)) (p : Present s) : ∃ R, Decode s R := by
  obtain ⟨C,⟨z⟩,u,_⟩ := room (zero M) (zero M) (zero M) p p p p
  obtain ⟨F,f⟩ := line (C:=C) hm z (fun j => graph s (flagTime j) (zero M))
    (by unfold flagTime graph; col_arith)
  obtain ⟨D,d⟩ := tab₂ (C:=C) hm z
    (fun j k => ∃ t, graph s (dataTime j k) (pair (zero M) t))
    (by unfold dataTime graph; col_arith)
  have pf : Present (bits F) := ⟨F,rfl⟩
  have pd : Present (bits D) := ⟨D,rfl⟩
  refine ⟨_,present_mix hm pf pd,?_,?_⟩
  · unfold flag
    rw [fst_mix hm]
    exact f
  · unfold entry
    rw [snd_mix hm]
    exact d

variable (hm : Theory.Models M (theory n)) (h : (agenda X Y a).Stream s) (r : Decode s R)
include hm h r

theorem flags (j : Num M) : Stable (around hm h) R (fun w => flag w j) := by
  obtain ⟨d,m,f⟩ := h.full (flagTime j)
  apply (around hm h).mono (fit_near hm h m)
  intro w g
  exact (g.1 j rfl).symm.trans ((Iff.intro (fun e => e ▸ m)
    (fun q => (f _ q).symm)).trans (r.active j).symm)

theorem bits_near (j k : Num M) : Stable (around hm h) R (fun w => entry w j k) := by
  obtain ⟨d,m,f⟩ := h.full (dataTime j k)
  apply (around hm h).mono (fit_near hm h m)
  intro w g
  obtain ⟨e,t,eq,b,_⟩ := g.2 j k rfl
  apply b.symm.trans
  apply Iff.trans _ (r.bit _ _).symm
  constructor
  · rintro rfl
    exact ⟨t,eq ▸ m⟩
  · rintro ⟨u,q⟩
    exact (FragmentPairing.injective hm (eq.symm.trans (f _ q).symm)).1

end BMSBounds.Ramified.First

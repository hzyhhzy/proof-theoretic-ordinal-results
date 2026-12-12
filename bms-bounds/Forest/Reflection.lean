import Forest.Closure

/-! Only the links from the old leaf below the active colour must point
to the unnamed ambient model. A counterexample to membership is a single
additional column. The formula does not mention the old anchor as a fixed
parameter. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (eligible Closed)
variable {M : Structure.{0,0,0,0} sig} {n h : Nat}

open ColumnDescent (Matrix FilterTest ArithmeticMatrix ArithmeticFilter)
variable {X : Real M} {D : Ops M} [Readable D] {P : Calls M} {L : Language (bits X) h}
  {u a : Bits M} {d p f m q t g z : Num M} {K : Family M} (E : System D L P)
variable {i r w : Num M}

namespace Request

/-- Target i, context length d, old leaf f and forest z being tested. -/
def token (i d f z : Num M) := pair i (arg d f z)

/-- V contains the new parameters at positions 0 through d. The last
column at d+1 is a closed family rejecting z. The index q for the initial
segment below the anchor may change when reflecting. -/
def refuses (D : Ops M) (L : Language (bits X) h) (P : Calls M) : Matrix M :=
  fun b A V => ∃ i d f z, b = token i d f z ∧
    (∀ k, below k (succ i) → part V k = part A k) ∧
    ∃ q, Stack L (part V d) d q ∧
      (∀ k, below k d → part V k = label (part V d) d q k) ∧
      InductiveOn D L P (part V d) (read (part V (succ d))) ∧
      ¬read (part V (succ d)) d q z

def exclude (D : Ops M) (L : Language (bits X) h) : FilterTest M :=
  fun b _ V k j l e => ∃ i d f z x, b = token i d f z ∧
    j = succ x ∧ D.edge f k x ∧ ¬L.test k e (part (part V j) l) (part V j)

theorem tokenAr {C : Context M} {i d f z}
    (b : C.Tm i) (c : C.Tm d) (e : C.Tm f) (v : C.Tm z) :
    C.Tm (fun x => token (i x) (d x) (f x) (z x)) := b.pair (argAr c e v)

set_option maxHeartbeats 950000 in
theorem excludeAr : ArithmeticFilter (bits X) (exclude D L) := by
  intro C d a v k j l e x fd fa fv fk fj fl fe
  unfold exclude
  repeat' with_reducible (first | apply Language.testAr | apply tokenAr | frame_atom)

include E
set_option maxHeartbeats 1300000 in
theorem refusesAr : ArithmeticMatrix (bits X) (refuses D L P) := by
  intro C b A V x fb fa fv
  unfold refuses
  repeat' with_reducible (first | apply indAr (P:=P) E.ar | apply tokenAr | frame_atom)

omit [Readable D] in
theorem token_inj {i' d' f' z'} (eq : token i d f z = token i' d' f' z') :
    i=i' ∧ d=d' ∧ f=f' ∧ z=z' := by
  obtain ⟨s,t⟩ := FragmentPairing.injective E.model eq
  exact ⟨s,arg_inj E.model t⟩

theorem reflect (pu : Present u) (gu : L.good u) (ua : owns u a)
    (s : Stack L a d p) (fit : Fits D L a d p f u)
    (point : D.edge f r i) (sl : Slice a d p (succ i) w)
    (nu : Named u K) (c : InductiveOn D L P a K) (bad : ¬ K d p z) :
    let y := label a d p (succ i)
    ∃ b q K', owns y b ∧ Stack L b d q ∧
      (∀ k, below k (succ i) → label b d q k = label a d p k) ∧
      (∀ k, below k r → ∀ j, D.edge f k j → L.link k (label b d q (succ j)) y) ∧
      Named y K' ∧ InductiveOn D L P b K' ∧ ¬ K' d q z := by
  let y := label a d p (succ i)
  let A := part y w
  have m := E.model
  have pa := pu.project m ua
  obtain ⟨id,small,uy,down⟩ := fit _ _ point
  have gy := s.goodAt m ((succLt m).mpr id)
  have py := pu.project m uy
  have au : owns u A := L.project gu uy w
  obtain ⟨code,ok⟩ := L.universal r small (refuses D L P) (exclude D L)
    (refusesAr E) (excludeAr (D:=D) (L:=L))
  have src := ok (token i d f z) A u pu gu au
  have tgt := ok (token i d f z) A y py gy ⟨w,rfl⟩
  have query : L.test r (pair code (token i d f z)) A u := by
    obtain ⟨k,rfl⟩ := nu
    obtain ⟨j,v⟩ := packPart (i:=succ d) (p:=p) m pa pu gu (fun j hj => s.under m gu ua hj)
    obtain ⟨B,ub,prev,last⟩ := L.append gu (show owns u (part u j) from ⟨j,rfl⟩)
      (show owns u (part u k) from ⟨k,rfl⟩) (succ d)
    have eq l (lh : below l (succ d)) := (prev l lh).trans (v l lh)
    have anchor : part B d = a := (eq d (ltNext m d)).trans (label_top ..)
    apply src.mpr
    refine ⟨B,ub,⟨i,d,f,z,rfl,?_,p,?_⟩,?_⟩
    · exact fun l lh => (eq l (FragmentPairing.below_trans m lh
        ((succLt m).mpr id))).trans (sl l lh).symm
    · rw [anchor,last]
      exact ⟨s,fun l lh => eq l (ltLift m lh),c,bad⟩
    · rintro l lr j' b e ⟨_,_,_,_,x,te,rfl,ed,no⟩ yes
      obtain ⟨rfl,rfl,rfl,rfl⟩ := token_inj E te
      have place := eq (succ x) ((succLt m).mpr (fit _ _ ed).1)
      rw [place] at no yes
      exact no ((fit _ _ ed).2.2.2 e b yes)
  obtain ⟨V,yv,⟨_,_,_,_,eq,fixed,q,st,prior,closed,rej⟩,filters⟩ :=
    tgt.mp (down _ w query)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := token_inj E eq
  have match' (l) (small : below l (succ d)) : part V l = label (part V d) d q l := by
    rcases (FiniteLabels.below_succ m ..).mp small with l'|rfl
    · exact prior _ l'
    · rw [label_top]
  refine ⟨part V d,q,read (part V (succ d)),L.project gy yv _,st,?_,?_,?_,closed,rej⟩
  · intro l hl
    exact (match' l (FragmentPairing.below_trans m hl ((succLt m).mpr id))).symm.trans
      ((fixed l hl).trans (sl l hl))
  · intro k kr j ed
    rw [← match' (succ j) ((succLt m).mpr (fit _ _ ed).1)]
    refine ⟨(fit _ _ ed).2.1,L.project gy yv _,?_⟩
    intro e l yes
    exact Classical.byContradiction fun no =>
      filters k kr (succ j) l e ⟨i,d,f,z,j,rfl,rfl,ed,no⟩ yes
  · obtain ⟨j,eq⟩ := L.project gy yv (succ d)
    exact ⟨j,congrArg read eq⟩

end Request

end BMSBounds.Forest

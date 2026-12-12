import Ramified.Chart.Order

/-! Comparison by the union of all internal back-and-forth relations. -/

namespace BMSBounds.Ramified.Chart
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V parameters)
open RelativeChains (graph Graph Domain someIn graphAr extend newest termExt valueExt)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}
variable {C : ColumnDescent.Context M}

def Small (R : Graph M) := ∃ P, Present P ∧ graph P=R

def Pairing (L K : Frame M) (R : Graph M) :=
  ∀ i j, R i j → L.field i ∧ K.field j ∧
    (∀ x, L.lt x i → ∃ y, K.lt y j ∧ R x y) ∧
    (∀ y, K.lt y j → ∃ x, L.lt x i ∧ R x y)

def eqAt (L K : Frame M) : Graph M := fun i j =>
  ∃ P, Present P ∧ Pairing L K (graph P) ∧ graph P i j

theorem pairingAr {L K F} (u : Symbols C L) (v : Symbols C K) (w : C.V F) :
    C.Ar (fun z => Pairing (L z) (K z) (graph (F z))) := by
  unfold Pairing; frame_arith

theorem eqAtSigma {L K i j} (u : Symbols C L) (v : Symbols C K) (a : C.Tm i) (b : C.Tm j) :
    Exist C 1 (fun z => eqAt (L z) (K z) (i z) (j z)) := by
  unfold eqAt
  apply Proj.set
  exact Proj.ar ((pairingAr u.ext v.ext (newest _)).and
    (graphAr (newest _) (termExt a) (termExt b)))

variable {L K J : Frame M} {R S' : Graph M} {i j k l : Num M}

theorem eqAtSmall (hm : Theory.Models M (theory n)) (hn : 1 ≤ n)
    (p : L.Internal) (q : K.Internal) : Small (eqAt L K) := by
  obtain ⟨C,⟨x⟩,u,v,_⟩ := twoFrames hm p q p.1 q.1 (zero M) (zero M) (zero M)
  obtain ⟨P,s,r⟩ := Proj.tab (C:=C) hm x (eqAt L K)
    (eqAtSigma u.wk.wk.wk v.wk.wk.wk (ColumnDescent.Context.Tm.last C.more).wk
      (ColumnDescent.Context.Tm.last _)) hn
  exact ⟨P,s,funext fun i => funext fun j => propext (r i j)⟩

theorem eqAtPairing (L K : Frame M) : Pairing L K (eqAt L K) := by
  rintro i j ⟨P,p,q,e⟩
  obtain ⟨a,b,f,g⟩ := q _ _ e
  refine ⟨a,b,?_,?_⟩
  · intro x lt
    obtain ⟨y,r,s⟩ := f x lt
    exact ⟨y,r,P,p,q,s⟩
  · intro y lt
    obtain ⟨x,r,s⟩ := g y lt
    exact ⟨x,r,P,p,q,s⟩

namespace Small
theorem ofTab (hm : Theory.Models M (theory n)) (p : Present (tab R)) : Small R :=
  ⟨_,p,funext fun _ => funext fun _ => propext (graph_tab hm _ _ _)⟩

theorem flip (hm : Theory.Models M (theory n)) (s : Small R) :
    Small (fun i j => R j i) := by
  obtain ⟨_,⟨P,rfl⟩,rfl⟩ := s
  obtain ⟨C,⟨x⟩,t,_⟩ := parameters P P (zero M) (zero M) (zero M) (zero M)
  exact ofTab hm (tabPresent (C:=C) hm x _ (by tab_arith))

theorem comp (hm : Theory.Models M (theory n)) (s : Small R) (t : Small S') :
    Small (fun i j => ∃ k, R i k ∧ S' k j) := by
  obtain ⟨_,⟨P,rfl⟩,rfl⟩ := s
  obtain ⟨_,⟨Q,rfl⟩,rfl⟩ := t
  obtain ⟨C,⟨x⟩,r,v,_⟩ := parameters P Q (zero M) (zero M) (zero M) (zero M)
  exact ofTab hm (tabPresent (C:=C) hm x _ (by tab_arith))

theorem add (hm : Theory.Models M (theory n)) (s : Small R) (i j : Num M) :
    Small (fun a b => R a b ∨ a=i ∧ b=j) := by
  obtain ⟨_,⟨P,rfl⟩,rfl⟩ := s
  obtain ⟨C,⟨x⟩,r,_,t,u,_⟩ := parameters P P i j i j
  exact ofTab hm (tabPresent (C:=C) hm x _ (by tab_arith))
end Small

namespace Pairing

theorem match_of (p : Pairing L K R) (s : Small R) (e : R i j) : eqAt L K i j := by
  obtain ⟨P,q,rfl⟩ := s
  exact ⟨P,q,p,e⟩

theorem flip (p : Pairing L K R) : Pairing K L (fun i j => R j i) :=
  fun _ _ e => ⟨(p _ _ e).2.1,(p _ _ e).1,(p _ _ e).2.2.2,(p _ _ e).2.2.1⟩

theorem comp (p : Pairing L K R) (q : Pairing K J S') :
    Pairing L J (fun i j => ∃ k, R i k ∧ S' k j) := by
  rintro i j ⟨k,u,v⟩
  refine ⟨(p _ _ u).1,(q _ _ v).2.1,?_,?_⟩
  · intro a lt
    obtain ⟨b,bk,r⟩ := (p _ _ u).2.2.1 _ lt
    obtain ⟨c,cj,t⟩ := (q _ _ v).2.2.1 _ bk
    exact ⟨c,cj,b,r,t⟩
  · intro a lt
    obtain ⟨b,bk,r⟩ := (q _ _ v).2.2.2 _ lt
    obtain ⟨c,ci,t⟩ := (p _ _ u).2.2.2 _ bk
    exact ⟨c,ci,b,t,r⟩

theorem unique (hm : Theory.Models M (theory n)) (o : Order L) (p : Order K)
    (r : Pairing L K R) (s : Small R) (a : R i j) (b : R i k) : j=k := by
  obtain ⟨P,q,rfl⟩ := s
  obtain ⟨C,⟨x⟩,_,u,_⟩ := parameters q.choose q.choose i j k k
  rw [q.choose_spec] at u
  suffices ∀ m, L.field m → ∀ y z, graph P m y → graph P m z → y=z from
    this i (r _ _ a).1 _ _ a b
  apply o.strong (C:=C) hm x (fun m => ∀ y z, graph P m y → graph P m z → y=z)
  · tab_arith
  intro m _ ih
  have no (y z) (my : graph P m y) (mz : graph P m z) (lt : K.lt y z) : False := by
    obtain ⟨c,l,t⟩ := (r _ _ mz).2.2.2 _ lt
    obtain ⟨w,f,e⟩ := (r _ _ my).2.2.1 _ l
    exact p.irr _ ((ih c l w y e t) ▸ f)
  intro y z my mz
  rcases p.cmp (r _ _ my).2.1 (r _ _ mz).2.1 with lt | e | gt
  · exact (no _ _ my mz lt).elim
  · exact e
  · exact (no _ _ mz my gt).elim
end Pairing

#print axioms Pairing.unique

end BMSBounds.Ramified.Chart

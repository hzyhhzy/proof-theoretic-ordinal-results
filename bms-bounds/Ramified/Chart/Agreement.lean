import Ramified.Chart.Valid

/-! Internal induction on the first possible disagreement of two valid frames. -/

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

open RelativeChains (Program)
variable {L K : Frame M} {X : Bits M} {h : Nat} {p : Program} {a b : Num M}

theorem eqAtEmbeds (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (l : Order L)
    (k : Order K) : Embeds L K (eqAt L K) := by
  refine ⟨fun e => e.left,fun e => e.right,eqAt.unique hm hn l k,?_,
    eqAt.order hm hn l k,?_⟩
  · intro _ _ _ u v
    exact eqAt.unique hm hn k l (u.symm hm) (v.symm hm)
  · intro _ _ _ u v
    obtain ⟨j,_,w⟩ := u.forth v
    exact ⟨j,w⟩

def through (L K : Frame M) (a : Num M) : Graph M :=
  fun i j => eqAt L K i j ∧ (L.lt i a ∨ i=a)

theorem throughSmall (hm : Theory.Models M (theory n)) (hn : 1 ≤ n)
    (l : L.Internal) (k : K.Internal) (a : Num M) : Small (through L K a) := by
  obtain ⟨P,u,r⟩ := eqAtSmall hm hn l k
  obtain ⟨C,⟨z⟩,s,x,_,_,v,_⟩ := oneFrame hm l u u u a a a
  unfold through
  rw [←r]
  exact Small.ofTab hm (tabPresent (C:=C) hm z _ (by frame_arith))

theorem throughSlice (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (l : Order L)
    (k : Order K) (X : Bits M) (h : Nat)
    (before : ∀ i, L.lt i a → ∀ j, eqAt L K i j → ∀ r, L.entry i r=K.entry j r) :
    Slice X h L K (through L K a) := by
  have f := eqAtEmbeds hm hn l k
  have down {i j t} (w : through L K a i j) (e : L.lt t i) : L.lt t a := by
    rcases w.2 with lt|rfl
    · exact l.tr e lt
    · exact e
  constructor
  · refine ⟨fun u => f.left u.1,fun u => f.right u.1,fun u v => f.fn u.1 v.1,
      fun u v => f.inj u.1 v.1,fun u v => f.cmp u.1 v.1,?_⟩
    intro _ _ _ u e
    obtain ⟨_,_,v⟩ := u.1.forth e
    exact ⟨_,v,.inl (down u e)⟩
  · intro _ _ _ _ u v w
    exact before _ (down u w) _ v.1
  · intro _ _ _ _ _ _ _ _ u _ _ t
    obtain ⟨_,e,v⟩ := u.1.back t.lt
    exact ⟨_,v,.inl (down u e)⟩

theorem agreement (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (cx : Present X)
    (l : Valid X h p L) (k : Valid X h p K) (e : eqAt L K a b) :
    L.entry a = K.entry b := by
  obtain ⟨P,u,r⟩ := eqAtSmall hm hn l.internal k.internal
  obtain ⟨C,⟨z⟩,s,t,v,_⟩ := twoFrames hm l.internal k.internal u u a a a
  let W (i) := ∀ j, eqAt L K i j → ∀ d, L.entry i d=K.entry j d
  have ar : C.more.Ar (fun z => W z.2) := by
    unfold W
    rw [←r]
    frame_arith
  suffices ∀ i, L.field i → W i from funext (this a e.left b e)
  apply l.toOrder.strong (C:=C) hm z W ar
  intro i fi ih j ij
  have sl := throughSlice hm hn l.toOrder k.toOrder X h ih
  obtain ⟨T,m⟩ := evalAt hm hn cx l.internal h i
  obtain ⟨U,w⟩ := evalAt hm hn cx k.internal h j
  have eq := sl.deck_eq hm l.toOrder k.toOrder cx
    (throughSmall hm hn l.internal k.internal i) ⟨ij,.inr rfl⟩ m w
  have law := (l.follows i fi).law m
  rw [eq] at law
  exact congrFun (law.unique hm ((k.follows j ij.right).law w)
    (l.internal.entry hm _ _) (k.internal.entry hm _ _))

theorem matching (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (cx : Present X)
    (l : Valid X h p L) (k : Valid X h p K) : Slice X h L K (eqAt L K) := by
  refine ⟨eqAtEmbeds hm hn l.toOrder k.toOrder,?_,?_⟩
  · intro _ _ _ _ _ e _ i
    exact congrFun (agreement hm hn cx l k e) i
  · intro _ _ _ _ _ _ _ _ u _ _ t
    obtain ⟨_,_,v⟩ := u.back t.lt
    exact ⟨_,v⟩

theorem all_subset (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (cx : Present X)
    (l : Valid X h p L) (k : Valid X h p K) (i : Included L K) :
    ∀ x, L.all x → K.all x := by
  rintro _ ⟨a,d,f,rfl⟩
  obtain ⟨b,e⟩ := i a f
  exact ⟨b,d,e.right,congrFun (agreement hm hn cx l k e).symm d⟩

#print axioms agreement

end BMSBounds.Ramified.Chart

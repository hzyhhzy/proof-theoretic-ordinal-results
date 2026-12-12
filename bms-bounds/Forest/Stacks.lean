import Forest.Frames

/-! Stack operations in arbitrary Henkin models. All finite lists in this
file may have nonstandard length. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (eligible Closed)
variable {M : Structure.{0,0,0,0} sig} {n h : Nat}

variable {X : Bits M} {D : Ops M} {L : Language X h}
  {a b : Bits M} {d p i q m t : Num M}

section
variable (hm : Theory.Models M (theory n))
include hm

theorem ltNext (i : Num M) : below i (succ i) :=
  (FiniteLabels.below_succ hm ..).mpr (Or.inr rfl)

theorem ltLift {i j : Num M} (s : below i j) : below i (succ j) :=
  (FiniteLabels.below_succ hm ..).mpr (Or.inl s)

theorem succLt {i j : Num M} : below (succ i) (succ j) ↔ below i j := by
  constructor
  · intro v
    rcases (FiniteLabels.below_succ hm ..).mp v with s | s
    · exact FragmentPairing.below_trans hm (ltNext hm _) s
    · exact s ▸ ltNext hm _
  · intro v
    rcases FragmentPairing.below_trichotomy hm (succ i) j with s | s | s
    · exact ltLift hm s
    · exact (FiniteLabels.below_succ hm ..).mpr (Or.inr s)
    · rcases (FiniteLabels.below_succ hm ..).mp s with w | w
      · exact (FragmentPairing.below_irrefl hm _ (FragmentPairing.below_trans hm v w)).elim
      · exact (FragmentPairing.below_irrefl hm _ (w ▸ v)).elim

theorem Stack.goodAt (w : Stack L a d p) (id : below i (succ d)) :
    L.good (label a d p i) := by
  rcases (FiniteLabels.below_succ hm ..).mp id with v|rfl
  · exact w.2.1 i v
  · simpa using w.1

theorem Stack.ownsAt (w : Stack L a d p) (id : below i d) :
    owns a (label a d p i) := by
  simpa only [label_top] using w.2.2 d (ltNext hm d) i id

theorem Stack.under (w : Stack L a d p) (g : L.good b) (ba : owns b a)
    (id : below i (succ d)) : owns b (label a d p i) := by
  rcases (FiniteLabels.below_succ hm ..).mp id with v|rfl
  · exact L.down g (w.ownsAt hm v) ba
  · simpa using ba

theorem Slice.agree (v : Slice a d p i q) {j} (ji : below j (succ i)) :
    label (label a d p i) i q j = label a d p j := by
  rcases (FiniteLabels.below_succ hm ..).mp ji with w|rfl
  · exact (label_before hm w _ _).trans (v j w)
  · exact label_top ..

theorem Stack.slice (w : Stack L a d p) (id : below i (succ d)) (v : Slice a d p i q) :
    Stack L (label a d p i) i q := by
  refine ⟨w.goodAt hm id,fun j ji => ?_,?_⟩
  · rw [v.agree hm (ltLift hm ji)]
    exact w.goodAt hm (FragmentPairing.below_trans hm ji id)
  · intro j ji k kj
    have jle : below j (succ d) := by
      rcases (FiniteLabels.below_succ hm ..).mp ji with l|rfl
      · exact FragmentPairing.below_trans hm l id
      · exact id
    rw [v.agree hm ji,v.agree hm (FragmentPairing.below_trans hm kj ji)]
    exact w.2.2 j jle k kj

/-- Code a prescribed initial part of any stack in a model which contains
each requested entry. The source stack need not itself be a column there. -/
theorem packPart (pa : Present a) (pb : Present b) (gb : L.good b)
    (inside : ∀ j, below j i → owns b (label a d p j)) :
    ∃ v, ∀ j, below j i → part (part b v) j = label a d p j := by
  obtain ⟨A,rfl⟩ := pa
  obtain ⟨B,rfl⟩ := pb
  obtain ⟨C,⟨c⟩,ca,cb,cd,cp,ci,_⟩ := Context.parameters A B d p i i
  apply Context.ind (C := C) hm c
    (fun k => below k (succ i) → ∃ v, ∀ j, below j k →
      part (part (bits B) v) j = label (bits A) d p j) _ _ _ i (ltNext hm _)
  · repeat' with_reducible (first | apply labelAr | col_atom)
  · exact fun _ => ⟨zero M,fun j hj => (FiniteLabels.below_zero hm j hj).elim⟩
  · intro k ih sk
    have ki := (succLt hm).mp sk
    obtain ⟨v,old⟩ := ih (ltLift hm ki)
    obtain ⟨_,⟨w,rfl⟩,prev,last⟩ :=
      L.append gb (show owns (bits B) (part (bits B) v) from ⟨v,rfl⟩) (inside k ki) k
    refine ⟨w,?_⟩
    intro j sj
    rcases (FiniteLabels.below_succ hm ..).mp sj with l|rfl
    · exact (prev j l).trans (old j l)
    · exact last

theorem labelPresent (pa : Present a) (d p i) : Present (label a d p i) := by
  classical
  unfold label
  split
  · exact pa
  · exact (pa.part hm _).part hm _

theorem Stack.hasSlice (w : Stack L a d p) (pa : Present a) (id : below i (succ d)) :
    ∃ q, Slice a d p i q :=
  packPart hm pa (labelPresent hm pa d p i) (w.goodAt hm id) (w.2.2 i id)

theorem Stack.append (w : Stack L a d p) (pa : Present a) (pb : Present b)
    (gb : L.good b) (ba : owns b a) :
    ∃ u, Stack L b (succ d) u ∧
      (∀ j, below j (succ d) → label b (succ d) u j = label a d p j) := by
  obtain ⟨u,e⟩ := packPart (d:=d) (p:=p) (i:=succ d) hm pa pb gb (fun j hj =>
    w.under hm gb ba hj)
  have ok (j) (hj : below j (succ d)) := (label_before hm hj b u).trans (e j hj)
  refine ⟨u,⟨gb,fun j hj => (ok j hj).symm ▸ w.goodAt hm hj,?_⟩,ok⟩
  intro j hj k hk
  rcases (FiniteLabels.below_succ hm ..).mp hj with s|rfl
  · rw [ok j s,ok k (FragmentPairing.below_trans hm hk s)]
    exact w.2.2 j s k hk
  · rw [label_top,ok k hk]
    exact w.under hm gb ba hk

end

theorem Along.refl (r : Maps D h) (a : Bits M) (d p : Num M) :
    ∃ t, Along D a d p d p t ∧ ∀ f, D.move t f = f := by
  obtain ⟨t,emb,fixed,no⟩ := r.ident d
  refine ⟨t,⟨emb,?_⟩,no⟩
  intro i _ j ij
  rw [← ij, fixed]

theorem Along.comp (r : Maps D h) {l w u}
    (v : Along D a d p m q t) (s : Along D a m q l w u) :
    ∃ z, Along D a d p l w z ∧ ∀ f, D.move z f = D.move u (D.move t f) := by
  obtain ⟨z,emb,ix,no⟩ := r.comp v.1 s.1
  refine ⟨z,⟨emb,?_⟩,no⟩
  intro i small j ij
  exact (v.2 i small _ rfl).trans (s.2 _ (r.before v.1 i small) _ ((ix i).symm.trans ij))

theorem Along.agree (hm : Theory.Models M (theory n)) (r : Maps D h)
    (v : Along D a d p m q t) {i j} (id : below i (succ d)) (ij : D.idx t i = j) :
    label a d p i = label a m q j := by
  rcases (FiniteLabels.below_succ hm ..).mp id with s|rfl
  · exact v.2 _ s _ ij
  · rw [← ij,r.endAt v.1,label_top,label_top]

end BMSBounds.Forest

import RelativeChains.Definable

/-! The tests are actual Σ¹ₕ formulas, with no loss of a block. -/

namespace BMSBounds.RelativeChains
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

variable {C : ColumnDescent.Context M} {h : Nat}

def reply (X : Bits M) (h : Nat) (A : Domain M) (k b : Num M) (E v : Bits M) :=
  ∃ l j i e, (below l k ∧ bitAt E (assignment b l j i e)) ∧
    tests X h A l e (part (part v j) i)

theorem normal (hm : Theory.Models M (theory n)) (X : Bits M) (h : Nat)
    (A : Domain M) (k u : Num M) (p : Bits M) :
    tests X (h+1) A k u p ↔
      ∃ f g b, (below k (number M (h+1)) ∧ u = pair (pair f g) b) ∧
        someIn A fun v => someIn A fun F => someIn A fun D => someIn A fun G => someIn A fun E =>
          (Cert X p v F D f ∧ Cert X p v G E g ∧ bitAt D b) ∧
          ¬ reply X h A k b E v := by
  have go (hk : below k (number M (h+1))) :
      tests X (h+1) A k u p ↔ block X (tests X h) A k u p := by
    apply (unroll hm hk).trans
    refine block_congr ?_
    intro l lk c q
    apply restrict hm
    rcases (FiniteLabels.below_succ hm _ _).mp hk with lt | eq
    · exact FragmentPairing.below_trans hm lk lt
    · exact eq ▸ lk
  constructor
  · intro a
    have r := in_range hm a
    obtain ⟨f,g,b,eq,v,av,F,aF,D,aD,G,aG,E,aE,cp,cg,ok,safe⟩ := (go r).mp a
    refine ⟨f,g,b,⟨r,eq⟩,v,av,F,aF,D,aD,G,aG,E,aE,⟨cp,cg,ok⟩,?_⟩
    exact fun ⟨l,j,i,e,⟨lk,mark⟩,yes⟩ => safe l lk j i e mark yes
  · rintro ⟨f,g,b,⟨r,eq⟩,v,av,F,aF,D,aD,G,aG,E,aE,⟨cp,cg,ok⟩,no⟩
    exact (go r).mpr ⟨f,g,b,eq,v,av,F,aF,D,aD,G,aG,E,aE,cp,cg,ok,
      fun l lk j i e mark yes => no ⟨l,j,i,e,⟨lk,mark⟩,yes⟩⟩

def AtMost (M : Structure.{0,0,0,0} sig) (h : Nat) :=
  ∀ {C : ColumnDescent.Context M} {x k u p}, C.V x → C.Tm k → C.Tm u → C.V p →
    Definable C false h (fun z A => tests (x z) h A (k z) (u z) (p z))

set_option maxHeartbeats 1400000 in
theorem reply_level (prev : AtMost M h)
    {x k b E v} (hx : C.V x) (hk : C.Tm k) (hb : C.Tm b) (hE : C.V E) (hv : C.V v) :
    Definable C false h (fun z A => reply (x z) h A (k z) (b z) (E z) (v z)) := by
  cases h with
  | zero =>
    refine (Definable.matrix (ColumnDescent.Context.Ar.false C)).congr ?_
    exact fun _ _ => ⟨False.elim,fun ⟨_,_,_,_,_,r⟩ => r⟩
  | succ h =>
    unfold reply
    unfold AtMost at prev
    repeat' with_reducible (first
      | apply Definable.num
      | apply Definable.guard
      | apply prev
      | apply bitAr
      | apply assignmentAr
      | col_atom)

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4000 in
theorem sigma (hm : Theory.Models M (theory n)) (h : Nat) : AtMost M h := by
  induction h with
  | zero => exact fun _ _ _ _ => Definable.matrix (ColumnDescent.Context.Ar.false _)
  | succ h ih =>
    intro C x k u p hx hk hu hp
    apply Definable.congr _ (fun z A => (normal hm (x z) h A (k z) (u z) (p z)).symm)
    repeat' with_reducible (first
      | apply Definable.num
      | apply Definable.guard
      | apply Definable.witness
      | apply Definable.flip
      | apply reply_level ih
      | apply certAr
      | apply bitAr
      | rc_atom)

#print axioms sigma

end BMSBounds.RelativeChains

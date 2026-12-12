import Forest.Plain

/-! Ordinary arithmetic comprehension suffices to add a root when
there are no pointer rows. It can be iterated along a fixed spine. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (eligible Closed)
variable {M : Structure.{0,0,0,0} sig} {n h : Nat}

namespace Plain

def Lifted (D : Ops M) (d e : Num M) (X : Bits M) : Bits M :=
  fun g => Preserves D d X (D.node d e g)

variable {X : Bits M} {D : Ops M} {d e f g z : Num M}

theorem quiet_node (hm : Theory.Models M (theory n)) (laws : Rules D 0)
    (sc : Scoped D 0 d e) (v : D.valid (succ d) g) (q : Quiet D (succ d) g) :
    Quiet D d (D.node d e g) := by
  intro i a b z id ia plug
  by_cases h : g = D.nil
  · subst g
    obtain ⟨r,_,_,edge,_⟩ := laws.ver.plug id sc ia plug
    exact FiniteLabels.below_zero hm _ (sc r _ edge).1
  · obtain ⟨_,p,_⟩ := laws.ver.hole v h plug
    exact q i a _ _ (ltLift hm id) ia p

theorem thread_zero (hm : Theory.Models M (theory n)) (sc : Scoped D 0 d e)
    (q : Quiet D (succ d) g) (r : Thread D d e g z) :
    ∃ y, D.step (succ d) g y ∧ D.node d e y=z := by
  obtain ⟨t,m,first,last,next⟩ := r
  rcases FragmentPairing.below_trichotomy hm (zero M) m with lt | eq | lt
  · exact (q d e _ _ (ltNext hm _) sc (next _ lt)).elim
  · subst m
    exact ⟨_,first,last⟩
  · exact (FiniteLabels.below_zero hm _ lt).elim

variable [Readable D]
theorem lifted_present (hm : Theory.Models M (theory n)) (p : Present X) (d e : Num M) :
    Present (Lifted D d e X) := by
  obtain ⟨U,rfl⟩ := p
  obtain ⟨C,⟨c⟩,u,_,i,j,_⟩ := Context.parameters U U d e d e
  have h : C.more.Ar (fun v => ∀ f, D.node d e v.2=f → Preserves D d (bits U) f) := by
    repeat' with_reducible (first | apply preservesAr | frame_atom)
  have t : C.V (fun _ => Lifted D d e (bits U)) :=
    h.congr fun _ => ⟨fun k => k _ rfl,fun k _ eq => eq ▸ (show Preserves D d _ _ from k)⟩
  exact t.realize hm c

theorem lift (hm : Theory.Models M (theory n)) (laws : Rules D 0) (ml : MonoidLaws D)
    (p : Present X) (h : Progressive D d X) (sc : Scoped D 0 d e) :
    Progressive D (succ d) (Lifted D d e X) := by
  intro g v q ih
  apply h.preserves laws _ (laws.hor.node v) (quiet_node hm laws sc v q)
  intro z s
  by_cases no : g=D.nil
  · subst g
    rw [laws.ver.singleton s]
    exact (h.preserves laws).empty laws
  rcases laws.ver.step v no s with ⟨y,m,_,rfl⟩ | ⟨y,m,vy,c⟩ | r
  · exact ih y m
  · exact Preserves.copies hm laws ml p (laws.hor.node vy) (ih y m) c
  · obtain ⟨y,m,rfl⟩ := thread_zero hm sc q r
    exact ih y m

theorem walk (hm : Theory.Models M (theory n)) (laws : Rules D 0) (ml : MonoidLaws D)
    (tag : Nat → Num M) (j k : Nat)
    (sc : ∀ i, j ≤ i → i < j+k → Scoped D 0 (number M i) (tag i))
    (p : Present X) (h : Progressive D (number M j) X) : X (spine D tag j k) := by
  induction k generalizing j X with
  | zero => exact h.empty laws
  | succ k ih =>
    have next := lift hm laws ml p h (sc j le_rfl (by omega))
    have q := ih (j+1) (fun i ij il => sc i (by omega) (by omega))
      (lifted_present hm p _ _) next
    exact Preserves.use laws ml h q

theorem run (hm : Theory.Models M (theory 0)) (laws : Rules D 0) (ml : MonoidLaws D)
    (tag : Nat → Num M) (l : Nat) (sc : ∀ j, j < l → Scoped D 0 (number M j) (tag j))
    (X : Real M)
    (closed : ∀ f, D.valid (zero M) f → (∀ z, D.step (zero M) f z → bits X z) → bits X f) :
    bits X (spine D tag 0 l) :=
  walk hm laws ml tag 0 l (fun i _ lt => sc i (by omega))
    ⟨X,rfl⟩ (fun f v _ => closed f v)

#print axioms run
end Plain

end BMSBounds.Forest

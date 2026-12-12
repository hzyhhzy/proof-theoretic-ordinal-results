import Ramified.Stages

/-! Requests for witnesses and a Tarski–Vaught argument for the packed
tests. No correctness is needed outside the displayed parameters. -/

namespace BMSBounds.Ramified
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open ColumnDescent (ArithmeticMatrix Matrix)
open RelativeChains (matrixCode bitAt)
variable {X p w x y : Bits M} {A B : Domain M} {d h : Nat} {k u : Num M}

theorem accept_congr {f g : Test M}
    (eq : ∀ l, below l k → ∀ j i e, f l e (input w j i) ↔ g l e (input w j i)) :
    accept X f k u p w ↔ accept X g k u p w :=
  and_congr_right fun _ => not_congr
    ⟨fun ⟨l,j,i,e,m,r⟩ => ⟨l,j,i,e,m,(eq l m.1 j i e).mp r⟩,
     fun ⟨l,j,i,e,m,r⟩ => ⟨l,j,i,e,m,(eq l m.1 j i e).mpr r⟩⟩

theorem sub_level (hm : Theory.Models M (theory n)) (lt : below k (number M (d+1)))
    {l} (lk : below l k) : below l (number M d) := by
  rcases (FiniteLabels.below_succ hm _ _).mp lt with a | e
  · exact FragmentPairing.below_trans hm lk a
  · exact e ▸ lk

theorem restrict (hm : Theory.Models M (theory n)) (le : d ≤ h)
    (lt : below k (number M d)) : probe X A h k u p ↔ probe X A d k u p := by
  induction d generalizing h k u p with
  | zero => exact (FiniteLabels.below_zero hm k lt).elim
  | succ d ih =>
    cases h with
    | zero => omega
    | succ h =>
      have large : below k (number M (h+1)) := by
        rcases Nat.lt_or_eq_of_le le with a | e
        · exact FragmentPairing.below_trans hm lt ((FiniteLabels.number_lt hm _ _).mpr a)
        · exact e ▸ lt
      simp only [probe,lt,large,true_and]
      exact exists_congr fun v => and_congr_right fun _ =>
        accept_congr fun _ lk _ _ _ => ih (by omega) (sub_level hm lt lk)

/-- A parameter may be a value, a column of a value or the input of
a challenge to that value. Other numeric keys denote the empty set. -/
def arg (p : Bits M) (q : Num M) : Bits M := fun z =>
  (q=slot 0 (zero M) ∧ p z) ∨ (∃ i, q=slot 1 i ∧ part p i z) ∨
  (∃ j i, q=slot 2 (pair j i) ∧ input p j i z)

theorem arg_id (hm : Theory.Models M (theory n)) (p : Bits M) :
    arg p (slot 0 (zero M)) = p := by
  funext z
  apply propext
  refine ⟨?_,fun h => .inl ⟨rfl,h⟩⟩
  rintro (⟨_,h⟩|⟨_,e,_⟩|⟨_,_,e,_⟩)
  · exact h
  · cases (disjoint hm e).1
  · cases (disjoint hm e).1

theorem arg_part (hm : Theory.Models M (theory n)) (p : Bits M) (i : Num M) :
    arg p (slot 1 i) = part p i := by
  funext z
  apply propext
  refine ⟨?_,fun h => .inr (.inl ⟨i,rfl,h⟩)⟩
  rintro (⟨e,_⟩|⟨_,e,h⟩|⟨_,_,e,_⟩)
  · cases (disjoint hm e).1
  · exact (disjoint hm e).2.symm ▸ h
  · cases (disjoint hm e).1

theorem arg_input (hm : Theory.Models M (theory n)) (p : Bits M) (j i : Num M) :
    arg p (slot 2 (pair j i)) = input p j i := by
  funext z
  apply propext
  refine ⟨?_,fun h => .inr (.inr ⟨j,i,rfl,h⟩)⟩
  rintro (⟨e,_⟩|⟨_,e,_⟩|⟨_,_,e,h⟩)
  · cases (disjoint hm e).1
  · cases (disjoint hm e).1
  · obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm (disjoint hm e).2
    exact h

theorem argAr {C : ColumnDescent.Context M} {p q} (u : C.V p) (r : C.Tm q) :
    C.V (fun z => arg (p z) (q z)) := by
  unfold ColumnDescent.Context.V arg input fst slot part
  col_arith

/-- An ill-shaped token imposes no restrictions, which keeps the
outer numerical quantifiers universal on the negative side. -/
def Task (X : Bits M) (h : Nat) (A : Domain M) (x y : Bits M) (b : Num M) (w : Bits M) :=
  (b=slot 0 (zero M) → w=mix x y) ∧
  (∀ i, b=slot 1 i → w=part x i) ∧
  (∀ u, b=slot 2 u → request X u x w) ∧
  (∀ k u j, b=slot 3 (pair k (pair u j)) → below k (number M h) →
    accept X (probe X A (h-1)) k u (arg x j) w)

def Saturates (X : Bits M) (h : Nat) (B A : Domain M) :=
  (∀ {w}, B w → A w) ∧
    ∀ x, B x → ∀ y, B y → ∀ b, (∃ w, A w ∧ Task X h A x y b w) →
      ∃ w, B w ∧ Task X h A x y b w

namespace Saturates
variable (r : Saturates X h B A)
include r

theorem answer (hm : Theory.Models M (theory n))
    (bx : B x) (q : Num M) (lt : below k (number M h))
    (a : ∃ w, A w ∧ accept X (probe X A (h-1)) k u (arg x q) w) :
    ∃ w, B w ∧ accept X (probe X A (h-1)) k u (arg x q) w := by
  obtain ⟨w,aw,c⟩ := a
  have ok : Task X h A x x (slot 3 (pair k (pair u q))) w := by
    refine ⟨fun e => ?_,fun _ e => ?_,fun _ e => ?_,?_⟩
    all_goals try cases (disjoint hm e).1
    intro j a t e _
    obtain ⟨rfl,e'⟩ := FragmentPairing.injective hm (disjoint hm e).2
    obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm e'
    exact c
  obtain ⟨v,bv,s⟩ := r.2 x bx x bx _ ⟨w,aw,ok⟩
  exact ⟨v,bv,s.2.2.2 _ _ _ rfl lt⟩

theorem agree (hm : Theory.Models M (theory n)) (le : d ≤ h)
    (bx : B x) (q k u : Num M) : probe X B d k u (arg x q) ↔ probe X A d k u (arg x q) := by
  induction d generalizing x q k u with
  | zero => rfl
  | succ d ih =>
    simp only [probe]
    refine and_congr_right fun lt => ?_
    have same (v : Bits M) (bv : B v) :
        accept X (probe X B d) k u (arg x q) v ↔ accept X (probe X A d) k u (arg x q) v := by
      apply accept_congr
      intro l _ j i e
      rw [←arg_input hm]
      exact ih (by omega) bv _ _ _
    constructor
    · rintro ⟨v,bv,a⟩
      exact ⟨v,r.1 bv,(same v bv).mp a⟩
    · intro a
      have lt' : below k (number M h) := by
        rcases Nat.lt_or_eq_of_le le with l | e
        · exact FragmentPairing.below_trans hm lt ((FiniteLabels.number_lt hm _ _).mpr l)
        · exact e ▸ lt
      have step (v : Bits M) : accept X (probe X A (h-1)) k u (arg x q) v ↔
          accept X (probe X A d) k u (arg x q) v :=
        accept_congr fun _ lk _ _ _ => restrict hm (by omega) (sub_level hm lt lk)
      obtain ⟨v,av,c⟩ := a
      obtain ⟨w,bw,t⟩ := r.answer hm bx q lt' ⟨v,av,(step v).mpr c⟩
      exact ⟨w,bw,(same w bw).mpr ((step w).mp t)⟩

theorem agree_col (hm : Theory.Models M (theory n)) (bx : B x) (i k u : Num M) :
    probe X B h k u (part x i) ↔ probe X A h k u (part x i) := by
  rw [←arg_part hm]
  exact r.agree hm le_rfl bx _ _ _

theorem task_iff (hm : Theory.Models M (theory n)) (bw : B w) (x y : Bits M) (b : Num M) :
    Task X h B x y b w ↔ Task X h A x y b w := by
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply forall_congr'; intro k
  apply forall_congr'; intro u
  apply forall_congr'; intro j
  apply imp_congr_right; intro _
  apply imp_congr_right; intro _
  apply accept_congr
  intro l _ j i e
  rw [←arg_input hm]
  exact r.agree hm (Nat.sub_le h 1) bw _ _ _

theorem ready_iff (hm : Theory.Models M (theory n)) (bw : B w) (i : Num M) :
    Ready X h i B w ↔ Ready X h i A w :=
  and_congr_right fun _ => ⟨fun q => q.transfer (r.agree_col hm bw),
    fun q => q.transfer fun y k e => (r.agree_col hm bw y k e).symm⟩

end Saturates

#print axioms Saturates.agree

end BMSBounds.Ramified

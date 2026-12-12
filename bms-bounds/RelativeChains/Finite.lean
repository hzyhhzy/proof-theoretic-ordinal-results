import RelativeChains.Universal

/-! The residual condition is now a single concrete pair of real
quantifiers for each external length. All tests and closure requirements
are fixed definitions. There is no choice of a test language. -/

namespace BMSBounds.RelativeChains
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open ColumnDescent (Language RelativeReflection)
variable {h t : Nat} {X U : Real M}

/-- The inner chain is packed into a single column of the final model.
The agreement of two tests is arithmetic since both endpoints are named. -/
def Finite (h t : Nat) (X U : Bits M) :=
  eligible X U ∧ ∃ w, ∀ i, below i (number M (t+1)) →
    let A := part (part U w) i
    eligible X A ∧ owns U A ∧
    (∀ j, below j i → owns A (part (part U w) j)) ∧
    ∀ k, below k (number M h) → ∀ e y,
      (tests X h (owns A) k e (part A y) ↔ tests X h (owns U) k e (part A y))

theorem eligibleAr {C : Context M} {a x} (u : C.V x) (v : C.V a) :
    C.Ar (fun z => eligible (x z) (a z)) := (closedAr v).and (v.owns u)

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4000 in
theorem relativeAr (h : Nat) {C : Context M} {x k e p a} (hx : C.V x) (hk : C.Tm k)
    (he : C.Tm e) (hp : C.V p) (ha : C.V a) :
    C.Ar (fun z => tests (x z) h (owns (a z)) (k z) (e z) (p z)) := by
  induction h generalizing C with
  | zero => exact ColumnDescent.Context.Ar.false _
  | succ h ih =>
    simp only [tests]
    apply ColumnDescent.Context.Ar.or (ih hx hk he hp ha)
    apply ColumnDescent.Context.Ar.and (ColumnDescent.Context.Ar.eq hk
      (ColumnDescent.Context.Tm.number C h))
    unfold block
    repeat' with_reducible (first
      | apply ih
      | apply someInAr
      | apply certAr
      | apply bitAr
      | apply assignmentAr
      | col_atom)

set_option maxHeartbeats 800000 in
theorem finiteAr (h t : Nat) {C : Context M} {x u} (hx : C.V x) (hu : C.V u) :
    C.Ar (fun z => Finite h t (x z) (u z)) := by
  unfold Finite
  repeat' with_reducible (first
    | apply relativeAr
    | apply eligibleAr
    | col_atom)

/-- This is a fixed-length scheme. Each individual model is asked for
one real U per X and external t. -/
def Reflection (M : Structure.{0,0,0,0} sig) (h : Nat) :=
  ∀ (X : Real M) (t : Nat), ∃ U : Real M, Finite h t (bits X) (bits U)

theorem decode (hm : Theory.Models M (theory n)) (a : Finite h t (bits X) (bits U)) :
    Nonempty ((language hm X h).Chain U t) := by
  obtain ⟨top,w,ok⟩ := a
  have get (i : Fin (t+1)) := ok (number M i.val) ((FiniteLabels.number_lt hm _ _).mpr i.isLt)
  refine ⟨⟨fun i => part (part (bits U) w) (number M i.val),top,
    fun i => (get i).1,fun i => (get i).2.1,?_,?_⟩⟩
  · exact fun i j lt => (get j).2.2.1 _ ((FiniteLabels.number_lt hm _ _).mpr lt)
  · intro i k kh e p pin
    obtain ⟨y,rfl⟩ := pin
    exact (get i).2.2.2 k kh e y

theorem ofReflection (hm : Theory.Models M (theory n)) (r : Reflection M h) :
    RelativeReflection M h := by
  intro X t
  obtain ⟨U,a⟩ := r X t
  exact ⟨language hm X h,U,decode hm a⟩

/-- Code any standard finite tuple of columns by iterating the single
column extension operation in the outer model. -/
theorem joins (hm : Theory.Models M (theory n)) {A : Bits M} (closed : Closed A)
    (s : Nat) (f : Fin s → Bits M) (inside : ∀ i, owns A (f i)) :
    ∃ w, ∀ i, part (part A w) (number M i.val) = f i := by
  induction s with
  | zero => exact ⟨zero M,fun i => Fin.elim0 i⟩
  | succ s ih =>
    obtain ⟨w,done⟩ := ih (fun i => f i.castSucc) (fun i => inside i.castSucc)
    obtain ⟨j,keep,last⟩ := closed.2.1 w (inside (Fin.last s)).choose (number M s)
    refine ⟨j,?_⟩
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact last.trans (inside (Fin.last s)).choose_spec
    · exact (keep _ ((FiniteLabels.number_lt hm _ _).mpr i.isLt)).trans (done i)

theorem encode (hm : Theory.Models M (theory n)) (a : (language hm X h).Chain U t) :
    Finite h t (bits X) (bits U) := by
  obtain ⟨w,eq⟩ := joins hm a.top.1 _ a.level a.inside
  refine ⟨a.top,w,?_⟩
  intro i hi
  obtain ⟨r,rfl⟩ := (FiniteLabels.below_number hm _ _).mp hi
  dsimp only
  rw [eq r]
  refine ⟨a.valid r,a.inside r,?_,?_⟩
  · intro j jr
    obtain ⟨s,rfl⟩ := (FiniteLabels.below_number hm _ r.val).mp jr
    let i : Fin (t+1) := ⟨s.val,Nat.lt_trans s.isLt r.isLt⟩
    rw [show part (part (bits U) w) (number M s.val) = a.level i from eq i]
    exact a.nested i r s.isLt
  · exact fun k kh e y => a.correct r k kh e _ ⟨y,rfl⟩

#print axioms finiteAr
#print axioms ofReflection
#print axioms encode

end BMSBounds.RelativeChains

import Ramified.Projective

/-! Discrete observations for an arithmetic program. Every successful
gate has a numerical certificate covering all its existential choices. -/

namespace BMSBounds.Ramified
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open RelativeChains (Program Op mul mulAr)
open RelativeChains.Program (run)

def check (g : Op) (X p v : Bits M) (a b : Graph M) (q y i j : Num M) :=
  match g with
  | .last => q = pair i y
  | .shift => q = pair i j ∧ a i y
  | .z => y = zero M
  | .next => a q i ∧ y = succ i
  | .add => a q i ∧ b q j ∧ y = DiagramPairing.add i j
  | .times => a q i ∧ b q j ∧ y = mul i j
  | .oracle => a q i ∧ X i
  | .param => a q i ∧ p i
  | .witness => a q i ∧ v i
  | .eq => a q i ∧ b q i
  | .con => a q y ∧ b q y
  | .neg => ¬a q y
  | .ex => a (pair q i) y

theorem evaluation (g : Op) (X p v : Bits M) (a b : Graph M) (q y : Num M) :
    g.eval X p v a b q y ↔ ∃ i j, check g X p v a b q y i j := by
  have : Nonempty (Num M) := M.nonempty N
  cases g <;> simp only [Op.eval,check,exists_const]

/-- A gate that returns false imposes no restriction on the recorded
numbers. If true, both choices are obtained from a single digit. -/
def advice (g : Op) (X p v : Bits M) (a b : Graph M) (q y t : Num M) :=
  g.eval X p v a b q y → ∃ i j, t=pair i j ∧ check g X p v a b q y i j

def slot (i : Nat) (j : Num M) := pair (number M i) j

theorem disjoint (hm : Theory.Models M (theory n)) {i j : Nat} {a b : Num M}
    (e : slot i a = slot j b) : i=j ∧ a=b := by
  obtain ⟨r,s⟩ := FragmentPairing.injective hm e
  exact ⟨FiniteLabels.number_injective hm r,s⟩

def sample (X p v : Bits M) : Program → Num M → Num M → Prop
  | .input => fun _ _ => True
  | .op g a b => fun i t =>
      (∀ j, i=slot 0 j → sample X p v a j t) ∧
      (∀ j, i=slot 1 j → sample X p v b j t) ∧
      (∀ q y, i=slot 2 (pair q y) → advice g X p v (run X p v a) (run X p v b) q y t)

theorem sample_total (hm : Theory.Models M (theory n)) (X p v : Bits M) (a : Program) (i : Num M) :
    ∃ t, sample X p v a i t := by
  induction a generalizing i with
  | input => exact ⟨zero M,trivial⟩
  | op g a b ha hb =>
    by_cases left : ∃ j, i=slot 0 j
    · obtain ⟨j,rfl⟩ := left
      obtain ⟨t,w⟩ := ha j
      exact ⟨t,fun _ e => (disjoint hm e).2 ▸ w,fun _ e => (by cases (disjoint hm e).1),
        fun _ _ e => (by cases (disjoint hm e).1)⟩
    by_cases right : ∃ j, i=slot 1 j
    · obtain ⟨j,rfl⟩ := right
      obtain ⟨t,w⟩ := hb j
      exact ⟨t,fun _ e => (by cases (disjoint hm e).1),fun _ e => (disjoint hm e).2 ▸ w,
        fun _ _ e => (by cases (disjoint hm e).1)⟩
    by_cases own : ∃ q y, i=slot 2 (pair q y) ∧ g.eval X p v (run X p v a) (run X p v b) q y
    · obtain ⟨q,y,rfl,r⟩ := own
      obtain ⟨j,k,c⟩ := (evaluation ..).mp r
      refine ⟨pair j k,fun x e => (left ⟨x,e⟩).elim,fun x e => (right ⟨x,e⟩).elim,?_⟩
      intro u w e _
      obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm (disjoint hm e).2
      exact ⟨j,k,rfl,c⟩
    exact ⟨zero M,fun x e => (left ⟨x,e⟩).elim,fun x e => (right ⟨x,e⟩).elim,
      fun q y e u => (own ⟨q,y,e,u⟩).elim⟩

variable {C : ColumnDescent.Context M}

theorem slotTerm (i : Nat) {j} (a : C.Tm j) : C.Tm (fun z => slot i (j z)) :=
  (ColumnDescent.Context.Tm.number _ i).pair a

set_option maxHeartbeats 2600000 in
theorem runAr (a : Program) {X p v q y} (u : C.V X) (t : C.V p) (w : C.V v)
    (r : C.Tm q) (s : C.Tm y) :
    C.Ar (fun z => run (X z) (p z) (v z) a (q z) (y z)) := by
  induction a generalizing C with
  | input => exact ColumnDescent.Context.Ar.eq r s
  | op g a b ha hb =>
    cases g <;> simp only [run,Op.eval] <;>
      repeat' with_reducible (first | apply ha | apply hb | apply mulAr | col_atom)

set_option maxHeartbeats 2500000 in
theorem checkAr (g : Op) (a b : Program) {X p v q y i j} (u : C.V X) (t : C.V p) (w : C.V v)
    (r : C.Tm q) (s : C.Tm y) (hi : C.Tm i) (hj : C.Tm j) :
    C.Ar (fun z => check g (X z) (p z) (v z) (run (X z) (p z) (v z) a)
      (run (X z) (p z) (v z) b) (q z) (y z) (i z) (j z)) := by
  cases g <;> simp only [check] <;>
    repeat' with_reducible (first | apply runAr | apply mulAr | col_atom)

set_option maxHeartbeats 1200000 in
theorem sampleAr (a : Program) {X p v i j} (u : C.V X) (t : C.V p) (w : C.V v)
    (hi : C.Tm i) (hj : C.Tm j) :
    C.Ar (fun z => sample (X z) (p z) (v z) a (i z) (j z)) := by
  induction a generalizing C with
  | input => exact ⟨.truth,trivial,fun _ => Iff.rfl⟩
  | op g a b ha hb =>
    simp only [sample,advice,evaluation]
    repeat' with_reducible (first
      | apply ha
      | apply hb
      | apply checkAr
      | apply slotTerm
      | col_atom)

#print axioms sampleAr

end BMSBounds.Ramified

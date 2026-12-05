import GateSaturation
import QuotientGates
import ArithmeticRealization

/-! Identify the exact obstruction left by the width-bounded search. A
countermodel at the actual challenger must miss a comprehension instance
among the finitely many axioms used in the given Hilbert proof. -/
namespace BMSBounds.FiniteExtraction

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open ProofSearch ProofSearch.Arithmetic
open Z2BM4.DiagramFormula (N S)
open Item1IntrinsicSevenChallenger (sentence)

def used {T : Theory sig} {F a} (d : HilbertDerivation T F a) : List (Sentence sig) :=
  match d with
  | .logical_axiom _ => []
  | .theory_axiom (sentence := s) _ => [s]
  | .modus_ponens l r => used l ++ used r
  | .forall_generalization d | .free_strengthening d | .free_substitution _ d => used d

noncomputable def restrict {T : Theory sig} {F a} (d : HilbertDerivation T F a) :
    HilbertDerivation (fun s => s ∈ used d) F a := by
  induction d with
  | logical_axiom h => exact .logical_axiom h
  | theory_axiom => exact .theory_axiom (.head _)
  | modus_ponens _ _ hl hr =>
    exact .modus_ponens (mapDerivation (fun {_} h => List.mem_append_left _ h) hl)
      (mapDerivation (fun {_} h => List.mem_append_right _ h) hr)
  | forall_generalization _ h => exact .forall_generalization h
  | free_strengthening _ h => exact .free_strengthening h
  | free_substitution s _ h => exact .free_substitution s h

theorem used_in {T : Theory sig} {F a} (d : HilbertDerivation T F a) (s) (h : s ∈ used d) : T s := by
  induction d with
  | logical_axiom => cases h
  | theory_axiom ax => exact (List.mem_singleton.mp h) ▸ ax
  | modus_ponens _ _ hl hr =>
    rcases List.mem_append.mp h with l | r
    · exact hl l
    · exact hr r
  | forall_generalization _ ih | free_strengthening _ ih | free_substitution _ _ ih => exact ih h

def IsInductive [BM4Numeric.Palette] (b : AtomicBranch) : Prop :=
  ∀ i, b.extension i (Quotient.mk _ (.numeral 0)) →
    (∀ q, b.extension i q → b.extension i (InductionSearch.success q)) → ∀ q, b.extension i q

theorem aca_of_equations (o : Z2BM4.Presentation) :
    letI := palette o (Comparison.primitives o)
    ∀ b : AtomicBranch, IsInductive b → ArithmeticSearch.Equations b →
      Theory.Models (Comparison.model b) (theory 0) := by
  letI := palette o (Comparison.primitives o)
  intro b ind eqs
  let arith := gate_operations o (Comparison.primitives o)
  apply Comparison.models_of_comprehension o 0 b ind
  intro F a ha
  cases ha with | matrix ok =>
    apply Comparison.comprehension_of_names b a
    intro η
    obtain ⟨⟨_,i,rfl⟩,reads⟩ := ArithmeticRealization.openComprehension
      (HenkinQuotient.expansion b) (HenkinQuotient.operations b arith)
        (QuotientGates.closure_of_equations b arith eqs) a ok η
    exact ⟨i,reads⟩

theorem challenger_falsifies (o : Z2BM4.Presentation) :
    letI := palette o (Comparison.primitives o)
    ∀ b : AtomicBranch, (∃ q, b.extension 0 q) →
      (∀ x, b.extension 0 x → ∃ y, RootSearch.order b y x ∧ b.extension 0 y) →
      ¬(sentence o.formula).TrueIn (Comparison.model b) := by
  letI := palette o (Comparison.primitives o)
  intro b inh down good
  let M := Comparison.model b
  have minimum := (Item1CounterexampleSource.satisfies_iff_minimal language.toMembership _ M).mp
    ((Item1CounterexampleSource.satisfies_iff_minimumSentence language.toMembership _ M).mpr good)
  let P : M.Carrier S := ⟨b.extension 0,⟨0,rfl⟩⟩
  obtain ⟨x,hx,minimal⟩ := minimum P inh
  obtain ⟨y,below,hy⟩ := down x hx
  exact minimal y ((Comparison.source_comparison o b y x).mpr below) hy

/-- The finite list is taken from the very proof which certified this
presentation in the input fragment. -/
theorem missing_instance {n V : Nat} (wide : 2 ≤ V) (p : FragmentPresentation n)
    (uncertified : ¬Upper.CertifiedAt p.toPresentation V) :
    letI := palette p.toPresentation (Comparison.primitives p.toPresentation)
    ∃ (b : AtomicBranch) (F : SortContext sig) (a : OpenFormula sig (N::F)),
      Prefix true n a ∧ Comparison.axiomSentence (Z2.comprehension a) ∈ used p.proof ∧
      Theory.Models (Comparison.model b) (theory 0) ∧ ¬ArithMatrix a ∧
      ¬ (Comparison.axiomSentence (Z2.comprehension a)).TrueIn (Comparison.model b) := by
  letI := palette p.toPresentation (Comparison.primitives p.toPresentation)
  let o := p.toPresentation
  have op : ¬ClosedAt V RootSearch.base [] := fun h =>
    uncertified (RootSearch.certify o (fun y x rel => (comparison_zero o _ y x).mpr rel) h)
  have arith := gate_operations o (Comparison.primitives o)
  obtain ⟨b,inh,down,ind,eqs⟩ := GateSaturation.root_equations wide arith op
  let M := Comparison.model b
  have model0 := aca_of_equations o b ind eqs
  have fails := challenger_falsifies o b inh down
  have bad : ∃ s ∈ used p.proof, ¬s.TrueIn M := by
    by_contra! none
    exact fails ((restrict p.proof).sound (fun s hs => none s hs) Env.empty)
  obtain ⟨s,mem,bad⟩ := bad
  have law := used_in p.proof s mem
  cases law with
  | comprehension a ok => exact ⟨b,_,a,ok,mem,model0,fun ha => bad (model0 _ (.comprehension a (.matrix ha))),bad⟩
  | _ => exact False.elim (bad (model0 _ (by constructor)))

/-- This condition examines just the finitely many comprehension axioms
appearing in the given derivation. The ambient fragment can have any level. -/
theorem certify_arithmetic_derivation {n} (p : FragmentPresentation n)
    (h : ∀ {F} (a : OpenFormula sig (N::F)), Prefix true n a →
      Comparison.axiomSentence (Z2.comprehension a) ∈ used p.proof → ArithMatrix a) :
    Upper.CertifiedAt p.toPresentation 2 := by
  classical
  by_contra bad
  obtain ⟨_,_,a,ok,appears,_,notAr,_⟩ := missing_instance (Nat.le_refl 2) p bad
  exact notAr (h a ok appears)

theorem certify_aca (p : FragmentPresentation 0) : Upper.CertifiedAt p.toPresentation 2 := by
  apply certify_arithmetic_derivation p
  intro F a ok _
  cases ok with | matrix h => exact h

/-- Width two suffices for every fragment proof containing no comprehension
instance, even with arbitrary uses of logical axioms and set induction. -/
theorem certify_without_comprehension {n} (p : FragmentPresentation n)
    (h : ∀ {F} (a : OpenFormula sig (N::F)), Prefix true n a →
      Comparison.axiomSentence (Z2.comprehension a) ∉ used p.proof) :
    Upper.CertifiedAt p.toPresentation 2 := by
  exact certify_arithmetic_derivation p (fun a ok mem => False.elim (h a ok mem))

#print axioms missing_instance
#print axioms certify_aca
#print axioms certify_without_comprehension

end BMSBounds.FiniteExtraction

import Z2BM4.Equality

/-! The parameterized comprehension fragments in the same two-sorted Hilbert
language and with the same presentation of recursive orders as the upstream
ordinal of full second-order arithmetic. -/

namespace BMSBounds

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1StructuralExample (SortName)
open Item1IntrinsicSevenChallenger (sentence FormulaR)

/-- An arithmetical matrix may use membership and arbitrary free set
parameters. Equality of sets can be written extensionally using membership. -/
abbrev ArithMatrix {B F : SortContext sig} (a : Formula sig B F) :=
  Item1ComparisonEvidence.Supported (· = SortName.num) (fun _ => True) a

/-- At most `k` alternating blocks of set quantifiers, followed by an
arithmetical matrix. The first available block is universal when `u = true`.
Empty blocks and unused levels are permitted. -/
inductive Prefix : Bool → Nat → {B F : SortContext sig} → Formula sig B F → Prop where
  | matrix {u k B F} {a : Formula sig B F} (ok : ArithMatrix a) : Prefix u k a
  | all {k B F} {a : Formula sig (SortName.set :: B) F} :
      Prefix true (k+1) a → Prefix true (k+1) (.forallE .set a)
  | ex {k B F} {a : Formula sig (SortName.set :: B) F} :
      Prefix false (k+1) a → Prefix false (k+1) (.existsE .set a)
  | next {u k B F} {a : Formula sig B F} : Prefix (!u) k a → Prefix u (k+1) a
  | weaken {u k B F} {a : Formula sig B F} : Prefix u k a → Prefix u (k+1) a

private abbrev statement {a : Sentence sig} (_ : Z2 a) := a

/-- Basic arithmetic, set extensionality, the single set-induction axiom, and
the universal closures of all parameterized prenex Π¹ₙ comprehension axioms. -/
inductive theory (n : Nat) : Theory sig where
  | nonzero : theory n (statement Z2.nonzero)
  | injective : theory n (statement Z2.injective)
  | predecessor : theory n (statement Z2.predecessor)
  | addZero : theory n (statement Z2.addZero)
  | addSucc : theory n (statement Z2.addSucc)
  | mulZero : theory n (statement Z2.mulZero)
  | mulSucc : theory n (statement Z2.mulSucc)
  | extensionality : theory n (statement Z2.extensionality)
  | induction : theory n (statement Z2.induction)
  | comprehension {F} (a : OpenFormula sig (SortName.num :: F)) (ok : Prefix true n a) :
      theory n (statement (Z2.comprehension a))

theorem theory_sub_z2 (n : Nat) {a : Sentence sig} (h : theory n a) : Z2 a := by
  cases h <;> constructor

theorem theory_step (n : Nat) {a : Sentence sig} (h : theory n a) : theory (n+1) a := by
  cases h <;> constructor
  exact .weaken ‹_›

/-- Relabel the theory axioms without changing the logical steps of a proof. -/
noncomputable def mapDerivation {A B : Theory sig} (incl : ∀ {φ}, A φ → B φ)
    {F φ} (d : HilbertDerivation A F φ) : HilbertDerivation B F φ := by
  induction d with
  | logical_axiom h => exact .logical_axiom h
  | theory_axiom h => exact .theory_axiom (incl h)
  | modus_ponens _ _ h k => exact .modus_ponens h k
  | forall_generalization _ h => exact .forall_generalization h
  | free_strengthening _ h => exact .free_strengthening h
  | free_substitution s _ h => exact .free_substitution s h

/-- The first projection reuses the upstream standard-model order and its
soundness theorem. The last field requires an actual finite fragment proof. -/
structure FragmentPresentation (n : Nat) extends Z2BM4.Presentation where
  proof : HilbertDerivation (theory n) [] (sentence formula)

def FragmentPresentation.ofProof {n} (p : Z2BM4.Presentation)
    (d : HilbertDerivation (theory n) [] (sentence p.formula)) : FragmentPresentation n :=
  ⟨p,d⟩

noncomputable def pto (n : Nat) : Ordinal.{0} :=
  ⨆ p : FragmentPresentation n, Ordinal.type p.toPresentation.lt

theorem presentation_le_pto {n} (p : FragmentPresentation n) :
    Ordinal.type p.toPresentation.lt ≤ pto n :=
  Ordinal.le_iSup _ p

theorem pto_mono : Monotone pto := by
  apply monotone_nat_of_le_succ
  intro n
  apply Ordinal.iSup_le
  intro p
  exact presentation_le_pto
    (FragmentPresentation.ofProof p.toPresentation (mapDerivation (theory_step n) p.proof))

theorem pto_le_z2 (n : Nat) : pto n ≤ Z2BM4.z2Ordinal := by
  apply Ordinal.iSup_le
  intro p
  exact Ordinal.le_iSup _ p.toPresentation

theorem pto_le_full_bms (n : Nat) : pto n ≤ Z2BM4.bm4Ordinal :=
  (pto_le_z2 n).trans_eq Z2BM4.z2_eq_bm4

end BMSBounds

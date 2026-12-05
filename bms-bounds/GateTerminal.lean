import GateBinderSearch
import GateWireData
import GeneralStepSearch
import PackedPrefix
import UniformExtraction
import NodeAssembly
import GateWireSemantics
import GateLeafEncoding

/-! Specialization of the actual terminal machine rules to a packed
source-language block. The named-set and typed-parameter conventions
coincide with those for the outer set clashes. -/
namespace BMSBounds.GateTerminal

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open BM4UpperIntrinsicQuantified (N S)
open ProjectiveBlocks (Blocks leafSize leafSpec)
open DeclarationSearch (Params Entry)
open ProofSearch (NumericTerm AtomicBranch)
open ProofSearch.Arithmetic.Comparison (model)
open BM4GateProof.Arithmetic (compile)

variable [ops : BM4Numeric.Palette]

abbrev Build (k : Nat) (a : Formula sig [S] (NodeFamily.source k F)) :=
  ∀ (p : Params (NodeFamily.extras k F)) (t : NumericTerm),
    GateBinderSearch.Encoding (leafSize a) (leafSpec a (NodeFamily.reorder k F)) p t

def binder (k : Nat) (a : Formula sig [S] (NodeFamily.source k F)) (build : Build k a)
    (p : Params (NodeFamily.extras k F)) (t : NumericTerm) : GateBinderSearch.Binder where
  free := _
  count := leafSize a
  spec := leafSpec a (NodeFamily.reorder k F)
  params := p
  arg := t
  encoding := build p t
  causal _ _ := ProjectiveBlocks.leaf_causal a _ _

theorem binder_family (k : Nat) (a : Formula sig [S] (NodeFamily.source k F)) (ar : ArithMatrix a)
    (build : Build k a) (p : Params (NodeFamily.extras k F)) (t : NumericTerm) :
    (binder k a build p t).family = NodeFamily.family (k := k) (.last a ar) p := rfl

abbrev Request (k : Nat) (F : SortContext sig) :=
  (Params (NodeFamily.extras k F) × NumericTerm) × Nat × Nat

instance (k : Nat) (F : SortContext sig) : Countable (Request k F) := by
  letI : Countable NumericTerm := NumericTerm.code_injective.countable
  unfold Request
  infer_instance

def task (k : Nat) (a : Formula sig [S] (NodeFamily.source k F)) (build : Build k a) :
    GrowingSearch.Task (Request k F) :=
  GateBinderSearch.task (fun pt => binder k a build pt.1 pt.2)

theorem rules (wide : 2 ≤ V) (k : Nat) (a : Formula sig [S] (NodeFamily.source k F)) (build : Build k a) :
    GrowingSearch.Rules V RootSearch.base (task k a build) :=
  GateBinderSearch.rules _ wide 1 GrowingSearch.rootSetSupport

theorem ground_lookup (b : AtomicBranch) (k : Nat) (p : Params (NodeFamily.extras k F))
    (t : NumericTerm) {s : Item1StructuralExample.SortName} (i : Variable (NodeFamily.source k F) s) :
    QuotientGates.values b (GateWireData.ground k p t) i =
      QuotientGates.values b (.num t p) (NodeFamily.position F k i) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    cases p with | set x p =>
      cases i with
      | here => rfl
      | there j =>
        have earlier := ih p j
        apply earlier.trans
        simp only [NodeFamily.position]
        cases h : NodeFamily.position F k j <;> rfl

def assignment (b : AtomicBranch) (k : Nat) (p : Params (NodeFamily.extras k F)) (t : NumericTerm) :
    Assignment (model b) (NodeFamily.source k F) :=
  fun i => QuotientGates.values b (.num t p) (NodeFamily.position F k i)

theorem ground_assignment (b : AtomicBranch) (k : Nat) (p : Params (NodeFamily.extras k F)) (t : NumericTerm) :
    @QuotientGates.values _ b _ (GateWireData.ground k p t) = @assignment _ F b k p t := by
  funext s i; exact ground_lookup b k p t i

def named (b : AtomicBranch) (x : Nat) : (model b).Carrier S := ⟨b.extension x,⟨x,rfl⟩⟩

def matrix (b : AtomicBranch) (k : Nat) (a : Formula sig [S] (NodeFamily.source k F))
    (p : Params (NodeFamily.extras k F)) (t : NumericTerm) (x : Nat) : Prop :=
  a.satisfies (HenkinSource.sourceEnv (HenkinQuotient.expansion b)
    (QuotientGates.values b (GateWireData.ground k p t)) (named b x))

/-- Names exhaust the actual set sort (the range of their extensions), so
the last quantifier ranges over exactly the sets of the quotient. -/
theorem all_names (b : AtomicBranch) (k : Nat) (a : Formula sig [S] (NodeFamily.source k F))
    (ar : ArithMatrix a) (p : Params (NodeFamily.extras k F)) (t : NumericTerm) :
    (∀ x : Nat, ¬matrix b k a p t x) ↔
      PackedPrefix.meaning (Blocks.last a ar) (assignment b k p t) := by
  constructor
  · intro all X
    obtain ⟨x,hx⟩ := X.property
    have eq : X = named b x := Subtype.ext hx.symm
    subst X
    change ¬ a.satisfies _
    have h := all x
    unfold matrix at h
    rw [ground_assignment] at h
    exact h
  · intro h x
    unfold matrix
    rw [ground_assignment]
    exact h (named b x)

theorem correct (b : AtomicBranch) (marks : Entry → Prop) (k : Nat)
    (a : Formula sig [S] (NodeFamily.source k F)) (ar : ArithMatrix a) (build : Build k a)
    (completed : ∀ r, GrowingSearch.Triggered (task k a build) r marks b.facts →
      (task k a build).done r marks b.facts)
    (groundRead : ∀ (p : Params (NodeFamily.extras k F)) (t : NumericTerm) ns,
      GateBinderSearch.Registered (binder k a build p t) marks ns →
        (b.facts ((build p t).root ns) ↔ matrix b k a p t (ns 0)))
    (p : Params (NodeFamily.extras k F)) (out : Nat)
    (present : marks ⟨out,NodeFamily.family (k := k) (.last a ar) p⟩) (t : NumericTerm) :
    b.facts (.member out t) ↔ PackedPrefix.meaning (Blocks.last a ar) (assignment b k p t) := by
  have visited := GateBinderSearch.task_visits (templates := fun pt : Params _ × NumericTerm =>
    binder k a build pt.1 pt.2) b marks completed (p,t) out present
  exact (GateBinderSearch.terminal_iff b marks (binder k a build p t) out visited
    (matrix b k a p t) (groundRead p t)).trans (all_names b k a ar p t)

def registerSpec (k : Nat) (a : Formula sig [S] (NodeFamily.source k F))
    (p : Params (NodeFamily.extras k F)) (t : NumericTerm)
    (ns : Fin (leafSize a+1) → Nat) (i : Fin (leafSize a)) : GateSaturation.Spec :=
  let program := (compile (GateCompiler.expression a (GateCompiler.initial _)) 0).program
  GateWireData.gateSpec (GateWireData.ground k p t) ns (LiteralGates.layout program Fin.elim0 i)

def output (k : Nat) (a : Formula sig [S] (NodeFamily.source k F))
    (p : Params (NodeFamily.extras k F)) (t : NumericTerm) (ns : Fin (leafSize a+1) → Nat) :
    ProofSearch.Literal :=
  GateWireData.root (GateWireData.ground k p t) ns (compile (GateCompiler.expression a (GateCompiler.initial _)) 0).output

/-- When the compiler's symbolic body and output are given, the gate
equations used here belong to the very names on the chosen path, including
the particular witnesses returned by a negative root inspection. -/
theorem correct_from_registers (b : AtomicBranch) (marks : Entry → Prop) (k : Nat)
    (a : Formula sig [S] (NodeFamily.source k F)) (ar : ArithMatrix a) (build : Build k a)
    (registers : ∀ p t ns i, (build p t).register ns i = (registerSpec k a p t ns i).family)
    (result : ∀ p t ns, (build p t).root ns = output k a p t ns)
    (equations : ∀ spec name, marks ⟨name,spec.family⟩ → GateSaturation.Equation b spec name)
    (read : ∀ p t ns, (∀ i, GateSaturation.Equation b (registerSpec k a p t ns i) (ns i.succ)) →
      (b.facts (output k a p t ns) ↔ matrix b k a p t (ns 0)))
    (completed : ∀ r, GrowingSearch.Triggered (task k a build) r marks b.facts →
      (task k a build).done r marks b.facts)
    (p : Params (NodeFamily.extras k F)) (out : Nat)
    (present : marks ⟨out,NodeFamily.family (k := k) (.last a ar) p⟩) (t : NumericTerm) :
    b.facts (.member out t) ↔ PackedPrefix.meaning (Blocks.last a ar) (assignment b k p t) := by
  apply correct b marks k a ar build completed _ p out present t
  intro par arg ns registered
  change Fin (leafSize a+1) → Nat at ns
  apply (congrArg b.facts (result par arg ns)).to_iff.trans
  apply read par arg ns
  intro i
  apply equations
  rw [←registers par arg ns i]
  exact registered i

/-- The countable family of terminal inspections supplies a packed node
scheme on the same branch as the arithmetic register equations. -/
def scheme_of_tags (arith : GateCompiler.ArithmeticOperations ops) (wide : 2 ≤ V) (k : Nat)
    (a : Formula sig [S] (NodeFamily.source k F)) (ar : ArithMatrix a) (build : Build k a)
    (registers : ∀ p t ns i, (build p t).register ns i = (registerSpec k a p t ns i).family)
    (result : ∀ p t ns, (build p t).root ns = output k a p t ns) :
    NodeAssembly.Scheme V k (.last a ar) where
  Request := Request k F
  countable := inferInstance
  task := task k a build
  rules := rules wide k a build
  correct b marks bg completed p out present t := by
    apply correct_from_registers b marks k a ar build registers result bg.equation_at _ completed p out present t
    intro par arg ns valid
    exact GateWireSemantics.read_matrix b arith (GateWireData.ground k par arg) a ar ns valid

/-- Every arithmetical matrix, with any number of earlier set binders,
has a terminal width-two inspection scheme for the actual compiler. -/
theorem leaves (arith : GateCompiler.ArithmeticOperations ops) (wide : 2 ≤ V) (F : SortContext sig) :
    NodeAssembly.Leaves V F := by
  intro k a ar
  exact ⟨scheme_of_tags arith wide k a ar (GateLeafEncoding.build k a)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)⟩

#print axioms leaves

end BMSBounds.GateTerminal

import UniformExtraction
import GeneralStepSearch
import PackedPrefix

/-! Saturating the actual recursive nodes of one packed prefix. At each
nonterminal every chosen set has a child, and every registered child is
correct, including those introduced by another rule. -/
namespace BMSBounds.NodeAssembly

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open BM4UpperIntrinsicQuantified (N S)
open ProofSearch ProofSearch.Arithmetic DeclarationSearch GrowingSearch
open NodeFamily (extras source)
open ProjectiveBlocks (Blocks)
open UniformExtraction (Package Background NamedWitness)

section
variable [BM4Numeric.Palette]

def assignment (k : Nat) (b : AtomicBranch) (p : Params (extras k F)) (t : NumericTerm) :
    Assignment (Comparison.model b) (source k F) :=
  fun i => QuotientGates.values b (.num t p) (NodeFamily.position F k i)

def setName (b : AtomicBranch) (i : Nat) : (Comparison.model b).Carrier S := ⟨b.extension i,⟨i,rfl⟩⟩

theorem assignment_child (k : Nat) (b : AtomicBranch) (p : Params (extras k F)) (x : Nat) (t : NumericTerm) :
    @assignment _ F (k+1) b (.set x p) t =
      @Assignment.push sig (Comparison.model b) (source k F) S (setName b x) (assignment k b p t) := by
  funext s i
  cases i with
  | here => rfl
  | there w =>
    simp only [assignment,NodeFamily.position,Assignment.push]
    generalize NodeFamily.position F k w = j
    cases j <;> rfl

/-- A node supplies rules for checking all its registered names. Existence
of a name for each parameter tuple is added by the caller's declarations. -/
structure Scheme (V k : Nat) {F n} (d : Blocks (source k F) n) where
  Request : Type
  countable : Countable Request
  task : GrowingSearch.Task Request
  rules : Rules V RootSearch.base task
  correct : ∀ b M, Background b M → (∀ r, Triggered task r M b.facts → task.done r M b.facts) →
    ∀ (p : Params (extras k F)) (out : Nat), M ⟨out,NodeFamily.family d p⟩ → ∀ t : NumericTerm,
      b.facts (.member out t) ↔ PackedPrefix.meaning d (assignment k b p t)

private def registrations (k : Nat) (d : Blocks (source k F) n) := declarations (NodeFamily.family d)

private theorem registration_rules (k : Nat) (d : Blocks (source k F) n) (width : n+1 ≤ V) :
    Rules V RootSearch.base (registrations k d) := by
  apply declaration_rules 1 rootSetSupport
  intro p
  show (d.compile (NodeFamily.reorder k F)).weight ≤ V
  rw [d.weight]; exact width

private theorem registered (k : Nat) (d : Blocks (source k F) n) (b : AtomicBranch) (M : Entry → Prop)
    (all : ∀ r, Triggered (registrations k d) r M b.facts → (registrations k d).done r M b.facts)
    (p : Params (extras k F)) : ∃ i, M ⟨i,NodeFamily.family d p⟩ :=
  all p (by constructor <;> simp [registrations,declarations])

def Scheme.parent {k V F n} {d : Blocks (source (k+1) F) n} (child : Scheme V (k+1) d)
    (width : n+2 ≤ V) : Scheme V k (.more d) where
  Request := (child.Request ⊕ Params (extras (k+1) F)) ⊕ GeneralStepSearch.Request (extras k F)
  countable := by letI := child.countable; infer_instance
  task := (child.task.sum (registrations (k+1) d)).sum (GeneralStepSearch.task (GeneralStepSearch.node k d))
  rules := (child.rules.sum (registration_rules (k+1) d (by omega))).sum
    (GeneralStepSearch.node_rules 1 rootSetSupport k d width)
  correct b M bg met p out outMark t := by
    have declared (x : Nat) := registered (k+1) d b M (fun r ready => met (.inl (.inr r)) ready) (.set x p)
    have sound (x i : Nat) (reg : M ⟨i,NodeFamily.family d (.set x p)⟩) :=
      child.correct b M bg (fun r ready => met (.inl (.inl r)) ready) (.set x p) i reg t
    have one : ∃ x i, M ⟨i,GeneralStepSearch.innerFamily (GeneralStepSearch.node k d) p x⟩ :=
      ⟨0,declared 0⟩
    apply (GeneralStepSearch.equation (GeneralStepSearch.node k d) b M (fun r ready => met (.inr r) ready)
      p out outMark one t).trans
    change _ ↔ ∀ x : (Comparison.model b).Carrier S, ¬ PackedPrefix.meaning (J := Comparison.model b) d
      (@Assignment.push sig (Comparison.model b) (source k F) S x (assignment k b p t))
    constructor
    · intro all X truth
      obtain ⟨x,repr⟩ := X.property
      have same : setName b x = X := Subtype.ext repr
      obtain ⟨i,reg⟩ := declared x
      apply all x i reg ((sound x i reg).mpr ?_)
      rw [assignment_child,same]; exact truth
    · intro all x i reg on
      have truth := (sound x i reg).mp on
      rw [assignment_child] at truth
      exact all (setName b x) truth

def Leaves (V : Nat) (F : SortContext sig) : Prop :=
  ∀ (k : Nat) (a : Formula sig [S] (source k F)) (ar : ArithMatrix a),
    Nonempty (Scheme V k (.last a ar))

theorem scheme_of_leaves {V F} (leaf : Leaves V F) (n k : Nat)
    (d : Blocks (source k F) n) (width : n+1 ≤ V) : Nonempty (Scheme V k d) := by
  induction n generalizing k with
  | zero => cases d
  | succ n ih =>
    cases d with
    | last a ar => exact leaf k a ar
    | more rest =>
      obtain ⟨child⟩ := ih (k+1) rest (by omega)
      exact ⟨child.parent width⟩

/-- At depth zero, the parameter names cover every real and numerical
argument in the source comprehension instance. -/
def Scheme.root {V F n} {d : Blocks (source 0 F) n} (node : Scheme V 0 d) (width : n+1 ≤ V)
    (a : OpenFormula sig (N::F))
    (read : ∀ {J : Structure.{0,0,0,0} sig}, HenkinColumns.Columns J → ∀ v : Assignment J (N::F),
      PackedPrefix.meaning d v ↔ a.satisfies (⟨Assignment.empty,@v⟩ : Env J [] (N::F)))
    (apart : ∀ b : AtomicBranch, HenkinColumns.Disjoint (Comparison.model b)) : Package V (NamedWitness a) where
  Request := node.Request ⊕ Params F
  countable := by letI := node.countable; infer_instance
  task := node.task.sum (registrations 0 d)
  rules := node.rules.sum (registration_rules 0 d width)
  ensures b M bg met η := by
    let cols := HenkinColumns.columns (HenkinGateGraphs.comprehension_of_model bg.aca) (apart b)
      (fun X Y same => Subtype.ext (funext (fun t => propext (same t))))
    obtain ⟨p,hp⟩ := QuotientGates.represent b η.freeVal
    obtain ⟨out,reg⟩ := registered 0 d b M (fun r ready => met (.inr r) ready) p
    refine ⟨out,fun q => ?_⟩
    induction q using Quotient.inductionOn with
    | _ t =>
      apply (node.correct b M bg (fun r ready => met (.inl r) ready) p out reg t).trans
      apply (read cols (assignment 0 b p t)).trans
      apply Iff.of_eq; apply congrArg a.satisfies; apply Env.ext
      · intro s v; exact nomatch v
      · intro s v
        cases v with
        | here => rfl
        | there w => exact congrFun (congrFun hp _) w

end

/-- Constructing just the terminal gate-binder schemes gives the upper
certificate theorem for the full prenex fragment. All nonterminal
inspection, parameter representation and finite proof assembly is supplied. -/
theorem extraction_of_leaves (n : Nat) (hn : 1 ≤ n)
    (leaf : ∀ o : Z2BM4.Presentation, letI := palette o (Comparison.primitives o)
      ∀ F : SortContext sig, Leaves (n+1) F) :
    ∀ p : FragmentPresentation n, Upper.CertifiedAt p.toPresentation (n+1) := by
  cases n with
  | zero => omega
  | succ k =>
    apply UniformExtraction.extraction_of_prefix_tasks (k+1) hn
    intro o
    letI := palette o (Comparison.primitives o)
    intro F a pref _
    obtain ⟨d,read⟩ := PackedPrefix.normalize_prefix pref
    obtain ⟨node⟩ := scheme_of_leaves (leaf o F) (k+1) 0 d (by omega)
    exact ⟨node.root (by omega) a read (HenkinColumns.quotient_disjoint o)⟩

#print axioms extraction_of_leaves

end BMSBounds.NodeAssembly

import GateCompiler

/-! Compile a negative-universal prefix to literal machine syntax. Each outer
    set choice is still available as a parameter at the terminal arithmetic
    gate. Substitution crosses all private gate registers before reading it. -/
namespace BMSBounds.ProjectiveBlocks

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open BM4UpperIntrinsicQuantified (N S RowFormula GateAtom GateSpec gateEnvironment)
open LiteralGates (holds)

private def unter {B F C G : SortContext sig} (σ : Substitution sig B F C G) :
    (k : Nat) → Substitution sig (List.replicate k S ++ B) F (List.replicate k S ++ C) G
  | 0 => σ
  | k+1 => by exact Substitution.liftBound S (unter σ k)

private def atomSub (a : GateAtom F B) (σ : Substitution sig B F C G) : GateAtom G C :=
  ⟨a.formula.substitute σ, by
    obtain ⟨a,ha⟩ := a
    cases a <;> cases σ <;> first | rfl | simp [BM4UpperIntrinsicQuantified.rank,
      BM4UpperIntrinsicQuantified.arrowRow] at ha⟩

def specSub (g : GateSpec F B k) (σ : Substitution sig B F C G) : GateSpec G C k where
  left i := atomSub (g.left i) (((unter σ (k+1)).liftBound N).liftBound N)
  right i := atomSub (g.right i) (((unter σ (k+1)).liftBound N).liftBound N)
  output := atomSub g.output (unter σ (k+1))

private theorem pull_gate {I : Structure sig} (η : Env I C G) (σ : Substitution sig B F C G)
    (k : Nat) (p : Fin k → I.Carrier S) :
    (gateEnvironment η k p).pullback (unter σ k) = gateEnvironment (η.pullback σ) k p := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [gateEnvironment, unter, Env.pullback_liftBound, ih]

section
variable [ops : BM4Numeric.Palette]
local notation "M" => BM4Numeric.model

private theorem sub_iff (g : GateSpec F B k) (σ : Substitution sig B F C G) (η : Env M C G) :
    holds ((RowFormula.gates (specSub g σ)).value η) ↔
      holds ((RowFormula.gates g).value (η.pullback σ)) := by
  change (∀ p, (∀ i t, p i.succ t ↔ holds ((specSub g σ).body η p i t)) →
    ¬ holds ((specSub g σ).root η p)) ↔
    (∀ p, (∀ i t, p i.succ t ↔ holds (g.body (η.pullback σ) p i t)) →
    ¬ holds (g.root (η.pullback σ) p))
  simp only [LiteralGates.holds_body, BM4UpperIntrinsicQuantified.GateSpec.root,
    LiteralGates.holds_atom, specSub, atomSub, Formula.satisfies_substitute,
    Env.pullback_liftBound, pull_gate]

/-- One joined set variable per alternating block. Earlier choices become
free set parameters for the rest of the prefix. -/
inductive Blocks : SortContext sig → Nat → Type where
  | last (a : Formula sig [S] F) (arithmetic : ArithMatrix a) : Blocks F 1
  | more (d : Blocks (S::F) n) : Blocks F (n+1)

def Blocks.read : {F : SortContext sig} → {n : Nat} → Blocks F n → Assignment M F → Prop
  | _, _, .last a _, v => ∀ x, ¬ a.satisfies (GateCompiler.sourceEnv v x)
  | _, _, .more d, v => ∀ x : Nat → Prop, ¬d.read (Assignment.push (sort := S) x v)

def bindSet (v : VariableSubstitution sig F B G) : VariableSubstitution sig (S::F) (S::B) G :=
  VariableSubstitution.cons (.bvar .here) (VariableSubstitution.weakenBound S v)

def Blocks.compile : {F : SortContext sig} → {n : Nat} → Blocks F n →
    VariableSubstitution sig F B G → RowFormula G B
  | _, _, .last a _, v =>
      let g := LiteralGates.spec (B := []) 0 (GateCompiler.expression a (GateCompiler.initial _))
      .gates (specSub g (.map VariableSubstitution.empty v))
  | _, _, .more d, v =>
      let body := d.compile (bindSet v)
      .clash S body body

omit ops in
theorem Blocks.weight (d : Blocks F n) (v : VariableSubstitution sig F B G) :
    (d.compile v).weight = n+1 := by
  induction d generalizing B with
  | last => rfl
  | more d ih => simp only [Blocks.compile, RowFormula.weight, Nat.max_self, ih]

private def readNames (η : Env M B G) (v : VariableSubstitution sig F B G) : Assignment M F :=
  fun i => (v i).eval η

private theorem read_bind (η : Env M B G) (v : VariableSubstitution sig F B G) (x : Nat → Prop) :
    @readNames _ _ _ _ (η.pushBound (sort := S) x) (bindSet v) =
      @Assignment.push sig M F S x (readNames η v) := by
  funext s i
  cases i with
  | here => rfl
  | there i => exact Term.eval_weakenBound (introduced := S) η x (v i)

/-- In the standard numerical model the literal prefix has exactly the
truth value of its successive alternating set choices. -/
theorem Blocks.correct (arith : GateCompiler.ArithmeticOperations ops) (d : Blocks F n)
    (v : VariableSubstitution sig F B G) (η : Env M B G) :
    holds ((d.compile v).value η) ↔ d.read (readNames η v) := by
  induction d generalizing B with
  | last a ha =>
    exact (sub_iff _ _ _).trans (GateCompiler.source_binder_iff arith a ha _ 0)
  | more d ih =>
    change (∀ x : Nat → Prop, ¬ (holds ((d.compile (bindSet v)).value (η.pushBound x)) ∧
      holds ((d.compile (bindSet v)).value (η.pushBound x)))) ↔ _
    simp only [and_self, ih, read_bind, Blocks.read]

end

open BM4UpperIntrinsicQuantified (Ty GateNames read_substitute)
open BM4UpperIntrinsicDescriptor (Tag)
open Item1IntrinsicCode (Var Vars)
open BM4FixedCap (K Seq)

private theorem castHE {I : Structure sig} {r s : Nat} (h : r=s) (x : Ty I r) :
    HEq (h ▸ x : Ty I s) x := by cases h; rfl

private theorem atomSub_value {I : Structure sig} (a : GateAtom F B)
    (σ : Substitution sig B F C G) (η : Env I C G) :
    (atomSub a σ).value η = a.value (η.pullback σ) := by
  apply eq_of_heq
  exact (castHE (atomSub a σ).atomic _).trans
    ((Sigma.mk.inj (read_substitute a.formula η σ)).2.trans (castHE a.atomic _).symm)

/-- Substituting through a gated binder preserves each actual marker payload
    as an equality of dependent machine types, for every model and name tuple. -/
theorem body_substitute {I : Structure sig} (g : GateSpec F B k) (σ : Substitution sig B F C G)
    (η : Env I C G) (p : GateNames I k) (i : Fin k) :
    (specSub g σ).body η p i = g.body (η.pullback σ) p i := by
  funext t
  simp only [GateSpec.body, specSub, atomSub_value, Env.pullback_liftBound, pull_gate]

theorem root_substitute {I : Structure sig} (g : GateSpec F B k) (σ : Substitution sig B F C G)
    (η : Env I C G) (p : GateNames I k) :
    (specSub g σ).root η p = g.root (η.pullback σ) p := by
  simp only [GateSpec.root, specSub, atomSub_value, pull_gate]

def leafSize (a : Formula sig [S] F) : Nat :=
  (BM4GateProof.Arithmetic.compile (GateCompiler.expression a (GateCompiler.initial F)) 0).size

def leafSpec (a : Formula sig [S] F) (v : VariableSubstitution sig F B G) : GateSpec G B (leafSize a) :=
  specSub (LiteralGates.spec (B := []) 0 (GateCompiler.expression a (GateCompiler.initial F)))
    (.map VariableSubstitution.empty v)

section Machine
variable [ops : BM4Numeric.Palette]
local notation "M" => BM4Numeric.model

theorem leaf_causal (a : Formula sig [S] F) (v : VariableSubstitution sig F B G) (η : Env M B G) :
    LiteralGates.Causal (leafSpec a v) η := by
  intro i p q chosen older
  let e := GateCompiler.expression a (GateCompiler.initial F)
  let g := LiteralGates.spec (B := []) 0 e
  let σ : Substitution sig [] F B G := .map VariableSubstitution.empty v
  exact (body_substitute g σ η p i).trans
    ((LiteralGates.spec_causal 0 e (η.pullback σ) i p q chosen older).trans (body_substitute g σ η q i).symm)

/-- The continuation retains all the physical declaration markers, in the
    environment where the root atom is about to be inspected. -/
abbrev LeafContinuation (g : GateSpec G B k) (η : Env M B G) (Γ : List (Tag M))
    (chosen : Nat → Prop) (V d : Nat) :=
  ∀ {Δ} (p : GateNames M k), p 0 = chosen → Vars Δ Γ →
    Vars Δ (List.ofFn fun i => Tag.marker (p i.succ) 1 (g.body η p i)) →
    Seq M V (K ⟨0,g.root η p⟩ :: Δ) d

/-- Operational left rule for the literal leaf emitted by Blocks.compile,
    after the substitution contributed by every enclosing block. -/
def specializeLast (a : Formula sig [S] F) (h : ArithMatrix a)
    (v : VariableSubstitution sig F B G) (η : Env M B G) (chosen : Nat → Prop) (wide : 2 ≤ V)
    (binder : Var Γ (BM4FixedCap.B ⟨2,((Blocks.last a h).compile v).value η⟩))
    (next : LeafContinuation (leafSpec a v) η Γ chosen V d) : Seq M V Γ (d+1+leafSize a) :=
  LiteralGates.introduceAll (leafSpec a v) η (leaf_causal a v η) chosen (by omega)
    (fun p picked keep marks =>
      BM4GateProof.gateLeft wide (keep.get binder) p marks (next p picked keep marks))

/-- The matching right rule introduces the actual substituted gate binder.
    Its eigenparameter branch receives all declared markers and the root. -/
def introduceLast (a : Formula sig [S] F) (h : ArithMatrix a)
    (v : VariableSubstitution sig F B G) (η : Env M B G) (wide : 3 ≤ V)
    (entries : ∀ p, Seq M V
      (BM4UpperIntrinsicDescriptor.args (BM4FixedCap.B ⟨2,((Blocks.last a h).compile v).value η⟩) p ++ Γ) d) :
    Seq M V (K ⟨2,((Blocks.last a h).compile v).value η⟩ :: Γ) (d+1) :=
  BM4GateProof.gateRight wide entries

#print axioms specializeLast
#print axioms introduceLast

end Machine
end BMSBounds.ProjectiveBlocks

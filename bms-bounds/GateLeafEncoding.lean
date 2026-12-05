import GateWireData
import GateBinderSearch

/-! Exact symbolic marker and signed root syntax of the compiled arithmetic
    terminal. The numerical input may occur below any number of set choices. -/
namespace BMSBounds.GateLeafEncoding

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DeclarationSearch ProofSearch
open BM4UpperIntrinsicQuantified (N S Ty GateNames GateSpec gateEnvironment)
open BM4UpperIntrinsicDescriptor (Tag)
open BM4FixedCap (B K)
open BM4GateProof.Arithmetic (Wire Gate Expr compile)
open LiteralGates (Atom Address Number SetTerm)
open GateWireData (symbol params data gateSpec ground)
variable [ops : BM4Numeric.Palette]
local notation "M" => BM4Numeric.model
abbrev SetValue := BM4Numeric.model.Carrier S

private theorem addr_read (a : Address F) (η : Env M C F) (t : Number C F) :
    (a.term t).eval η = a.read η.freeVal (t.eval η) := by
  induction a with
  | arg | var => rfl
  | lit n => exact LiteralGates.eval_numeral _ _
  | pair l r hl hr => exact congrArg₂ ops.pairCode hl hr
  | index j a ih =>
    change ops.applyIndex ((LiteralGates.numeral j).eval η) _ = ops.applyIndex j _
    rw [LiteralGates.eval_numeral,ih]

private def raw (v : Assignment M F) (X : SetValue) (regs : Fin k → SetValue) (t : Nat) :
    Wire (Atom F) k → Ty M 0
  | .reg i => .mem t (regs i)
  | .input .falsum => .bot
  | .input (.equal a b) => .eqv (s := N) (a.read v t) (b.read v t)
  | .input (.member a s) => .mem (a.read v t) (s.elim X (fun i => v i))

private theorem wire_raw (w : Wire (Atom F) k) (η : Env M C F) (x : SetTerm C F)
    (regs : Fin k → SetTerm C F) (t : Number C F) :
    (LiteralGates.wireLiteral x regs t w).value η = raw η.freeVal (x.eval η) (fun i => (regs i).eval η) (t.eval η) w := by
  cases w with
  | reg i => rfl
  | input a =>
    cases a with
    | falsum => rfl
    | equal u v => exact congrArg₂ (Ty.eqv (s := N)) (addr_read u η t) (addr_read v η t)
    | member a opt =>
      cases opt with
      | none => exact congrArg (fun z => Ty.mem z _) (addr_read a η t)
      | some i => exact congrArg (fun z => Ty.mem z _) (addr_read a η t)

private theorem operand_raw (w : Wire (Atom F) k) (ext : Bool) (η : Env M C F) (p : GateNames M k) (t u : Nat) :
    (LiteralGates.operand (B := C) w ext).value (((gateEnvironment η (k+1) p).pushBound t).pushBound u) =
      raw η.freeVal (p 0) (fun i => p i.succ) (if ext then ops.pairCode t u else t) w := by
  unfold LiteralGates.operand
  rw [wire_raw]
  change raw (gateEnvironment η (k+1) p).freeVal ((gateEnvironment η (k+1) p).boundVal (LiteralGates.setVar C _ 0))
    (fun i => (gateEnvironment η (k+1) p).boundVal (LiteralGates.setVar C _ i.succ)) _ w = _
  rw [HenkinGates.free_lookup,HenkinGates.set_lookup]
  simp only [HenkinGates.set_lookup]
  cases ext <;> rfl

private theorem root_raw (e : Expr (Atom F)) (η : Env M C F) (p : GateNames M (compile e 0).size) :
    (LiteralGates.spec 0 e).root η p = raw η.freeVal (p 0) (fun i => p i.succ) 0 (compile e 0).output := by
  unfold GateSpec.root LiteralGates.spec
  rw [wire_raw]
  change raw (gateEnvironment η _ p).freeVal ((gateEnvironment η _ p).boundVal (LiteralGates.setVar C _ 0))
    (fun i => (gateEnvironment η _ p).boundVal (LiteralGates.setVar C _ i.succ)) _ _ = _
  rw [HenkinGates.free_lookup,HenkinGates.set_lookup]
  simp only [HenkinGates.set_lookup]
  rfl

private theorem addr_actual (p : Params E) (l r : Nat) (v s) (i : ArithmeticSearch.Address (S::S::E))
    (a : Address E) (t u : Nat) :
    ((QuotientGates.addr i a).term).eval (ArithmeticSearch.point ((Params.set l (.set r p)).env v s) t u) =
    a.read (p.env v s).freeVal (i.term.eval (ArithmeticSearch.point ((Params.set l (.set r p)).env v s) t u)) := by
  induction a with
  | arg | var => rfl
  | lit j => exact LiteralGates.eval_numeral _ _
  | pair a b ih jh => exact congrArg₂ ops.pairCode ih jh
  | index j a ih =>
    change ops.applyIndex ((LiteralGates.numeral j).eval (ArithmeticSearch.point ((Params.set l (.set r p)).env v s) t u)) _ = ops.applyIndex j _
    rw [LiteralGates.eval_numeral,ih]

private def target (v : Assignment M E) (X : SetValue) (regs : Fin k → SetValue) : Wire (Atom E) k → SetValue
  | .reg i => regs i
  | .input (.member _ s) => s.elim X (fun i => v i)
  | .input _ => X

private theorem symbol_target (p : Params E) (ns : Fin (k+1) → Nat) (w : Wire (Atom E) k) (v s) :
    s (symbol p ns w) = target (p.env v s).freeVal (s (ns 0)) (fun i => s (ns i.succ)) w := by
  cases w with
  | reg => rfl
  | input a => cases a with
    | falsum | equal => rfl
    | member a z => cases z with | none => rfl | some i => exact ArithmeticSearch.set_read v s p i

private theorem actual (p : Params E) (ns : Fin (k+1) → Nat) (w : Wire (Atom E) k) (safe : SupportedGates.SafeWire w)
    (l r : Nat) (slot : Variable (S::S::E) S) (v s) (t u : Nat) (arg : ArithmeticSearch.Address (S::S::E))
    (slotEq : ((Params.set l (.set r p)).env v s).freeVal slot = s (symbol p ns w)) :
    (QuotientGates.atom slot arg w).ty ((Params.set l (.set r p)).env v s) t u =
    raw (p.env v s).freeVal (s (ns 0)) (fun i => s (ns i.succ))
      (arg.term.eval (ArithmeticSearch.point ((Params.set l (.set r p)).env v s) t u)) w := by
  have name := slotEq.trans (symbol_target p ns w v s)
  cases w with
  | reg i => exact congrArg (Ty.mem _) name
  | input a =>
    cases a with
    | falsum => exact safe.elim
    | equal a b => exact congrArg₂ (Ty.eqv (s := N)) (addr_actual p l r v s arg a t u) (addr_actual p l r v s arg b t u)
    | member a opt => exact congrArg₂ Ty.mem (addr_actual p l r v s arg a t u) name

private theorem one_side (p : Params E) (ns : Fin (k+1) → Nat) (l r w : Wire (Atom E) k)
    (ok : SupportedGates.SafeWire w) (slot : Variable (S::S::E) S) (v s) (t u : Nat) (ext : Bool)
    (eqn : ((params p ns l r).env v s).freeVal slot = s (symbol p ns w)) :
    (QuotientGates.atom slot (QuotientGates.inputAddress ext) w).ty ((params p ns l r).env v s) t u =
    raw (p.env v s).freeVal (s (ns 0)) (fun i => s (ns i.succ)) (if ext then ops.pairCode t u else t) w := by
  have read := actual p ns w ok (symbol p ns l) (symbol p ns r) slot v s t u (QuotientGates.inputAddress ext) eqn
  cases ext <;> exact read

private theorem binary_marker (p : Params E) (ns : Fin (k+1) → Nat) (l r : Wire (Atom E) k)
    (hl : SupportedGates.SafeWire l) (hr : SupportedGates.SafeWire r) (h : Nat) (v s) (ext : Bool) :
    (Entry.mk h (data p ns ext l r).family).tag v s = Tag.marker (s h) 1 (fun t =>
      Ty.clash (r := 0) (s := 0) N
        (fun u => raw (p.env v s).freeVal (s (ns 0)) (fun i => s (ns i.succ)) (if ext then ops.pairCode t u else t) l)
        (fun u => raw (p.env v s).freeVal (s (ns 0)) (fun i => s (ns i.succ)) (if ext then ops.pairCode t u else t) r)) := by
  rw [show (Entry.mk h (data p ns ext l r).family).tag v s = _ from
    ArithmeticSearch.marker_eq (params p ns l r) (QuotientGates.atom .here (QuotientGates.inputAddress ext) l)
      (QuotientGates.atom (.there .here) (QuotientGates.inputAddress ext) r) h v s]
  apply congrArg (Tag.marker (s h) 1)
  funext t
  apply congrArg₂ (Ty.clash (r := 0) (s := 0) N)
  · exact funext (fun u => one_side p ns l r l hl .here v s t u ext rfl)
  · exact funext (fun u => one_side p ns l r r hr (.there .here) v s t u ext rfl)

private theorem register_tag (e : Expr (Atom E)) (p : Params E) (ns : Fin ((compile e 0).size+1) → Nat)
    (i : Fin (compile e 0).size) (v s) (safe : SupportedGates.SafeGate (LiteralGates.layout (compile e 0).program Fin.elim0 i)) :
    (Entry.mk (ns i.succ) (gateSpec p ns (LiteralGates.layout (compile e 0).program Fin.elim0 i)).family).tag v s =
    Tag.marker (s (ns i.succ)) 1 ((LiteralGates.spec 0 e).body (p.env v s) (fun j => s (ns j)) i) := by
  change _ = Tag.marker _ 1 (fun t => Ty.clash (r := 0) (s := 0) N (fun u =>
    (LiteralGates.leftOperand (LiteralGates.layout (compile e 0).program Fin.elim0 i)).value
      (((gateEnvironment (p.env v s) _ (fun j => s (ns j))).pushBound t).pushBound u)) (fun u =>
    (LiteralGates.rightOperand (LiteralGates.layout (compile e 0).program Fin.elim0 i)).value
      (((gateEnvironment (p.env v s) _ (fun j => s (ns j))).pushBound t).pushBound u)))
  generalize dg : LiteralGates.layout (compile e 0).program Fin.elim0 i = op at safe ⊢
  cases op with
  | nand l r =>
    simp only [LiteralGates.leftOperand,LiteralGates.rightOperand,operand_raw]
    exact binary_marker p ns l r safe.1 safe.2 (ns i.succ) v s false
  | allNeg w =>
    simp only [LiteralGates.leftOperand,LiteralGates.rightOperand,operand_raw]
    exact binary_marker p ns w w safe safe (ns i.succ) v s true

private theorem root_tag (e : Expr (Atom E)) (p : Params E) (ns : Fin ((compile e 0).size+1) → Nat) (v s)
    (safe : SupportedGates.SafeWire (compile e 0).output) :
    let w := (compile e 0).output
    let term := (LiteralGates.spec 0 e).root (p.env v s) (fun j => s (ns j))
    ((GateWireData.root p ns w).tag v s = B ⟨0,term⟩) ∧ ((GateWireData.root p ns w).opposite.tag v s = K ⟨0,term⟩) := by
  let w := (compile e 0).output
  let q := params p ns w w
  let a := QuotientGates.atom .here (.literal 0) w
  have pair := ArithmeticSearch.atom_tag q a v s (.numeral 0) (.numeral 0)
  have correct := actual p ns w safe (symbol p ns w) (symbol p ns w) .here v s 0 0 (.literal 0) rfl
  have joint : a.ty (q.env v s) 0 0 = (LiteralGates.spec 0 e).root (p.env v s) (fun j => s (ns j)) :=
    correct.trans (root_raw e (p.env v s) (fun j => s (ns j))).symm
  change (a.fact q (.numeral 0) (.numeral 0)).tag v s = B ⟨0,_⟩ ∧
    (a.fact q (.numeral 0) (.numeral 0)).opposite.tag v s = K ⟨0,_⟩
  change _ = B ⟨0,a.ty (q.env v s) 0 0⟩ ∧ _ = K ⟨0,a.ty (q.env v s) 0 0⟩ at pair
  rw [joint] at pair
  exact pair

theorem ground_read (k : Nat) (p : Params (NodeFamily.extras k F)) (t : NumericTerm) (v s)
    {sort} (i : Variable (NodeFamily.source k F) sort) :
    ((ground k p t).env v s).freeVal i = ((p.env v s).pushFree (sort := N) (t.eval v)).freeVal (NodeFamily.position F k i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Params (S::NodeFamily.extras k F) at p
    change Variable (S::NodeFamily.source k F) sort at i
    cases p with | set x p =>
      cases i with
      | here => rfl
      | there i => exact (ih p i).trans (NodeFamily.skip_read (p.env v s) (s x) (t.eval v) (NodeFamily.position F k i)).symm

theorem ground_env (k : Nat) (p : Params (NodeFamily.extras k F)) (t : NumericTerm) (v s) :
    ((p.env v s).pushFree (sort := N) (t.eval v)).pullback (Substitution.map
      (VariableSubstitution.empty (σ := sig) (bound := []) (free := N::NodeFamily.extras k F)) (NodeFamily.reorder k F)) =
      (ground k p t).env v s := by
  apply Env.ext
  · intro sort i; cases i
  · intro sort i; exact (ground_read k p t v s i).symm

/-- Actual encoding used by the terminal search. Its marker is the precise
    rank-one gate declaration for each register, and its signed root is the
    literal instantiated at the selected tuple and the captured parameters. -/
def build (k : Nat) (a : Formula sig [S] (NodeFamily.source k F))
    (p : Params (NodeFamily.extras k F)) (t : NumericTerm) :
    GateBinderSearch.Encoding (ProjectiveBlocks.leafSize a) (ProjectiveBlocks.leafSpec a (NodeFamily.reorder k F)) p t where
  register ns i := (gateSpec (ground k p t) ns (LiteralGates.layout (compile (GateCompiler.expression a
    (GateCompiler.initial _)) 0).program Fin.elim0 i)).family
  root ns := GateWireData.root (ground k p t) ns (compile (GateCompiler.expression a (GateCompiler.initial _)) 0).output
  tag_register ns i v s := by
    let e := GateCompiler.expression a (GateCompiler.initial _)
    let g := LiteralGates.spec (B := []) 0 e
    let σ : Substitution sig [] (NodeFamily.source k F) [] (N::NodeFamily.extras k F) := .map VariableSubstitution.empty (NodeFamily.reorder k F)
    let env := (p.env v s).pushFree (sort := N) (t.eval v)
    let tup := fun j => s (ns j)
    have pulled := ProjectiveBlocks.body_substitute g σ env tup i
    have eqn := ground_env k p t v s
    change env.pullback σ = _ at eqn
    rw [eqn] at pulled
    exact (register_tag e (ground k p t) ns i v s (SupportedGates.gates a (GateCompiler.initial _) i)).trans
      (congrArg (Tag.marker (s (ns i.succ)) 1) pulled.symm)
  tag_pos ns v s := by
    let e := GateCompiler.expression a (GateCompiler.initial _)
    let g := LiteralGates.spec (B := []) 0 e
    let σ : Substitution sig [] (NodeFamily.source k F) [] (N::NodeFamily.extras k F) := .map VariableSubstitution.empty (NodeFamily.reorder k F)
    let env := (p.env v s).pushFree (sort := N) (t.eval v)
    let tup := fun j => s (ns j)
    have pulled := ProjectiveBlocks.root_substitute g σ env tup
    have eqn := ground_env k p t v s
    change env.pullback σ = _ at eqn
    rw [eqn] at pulled
    exact (root_tag e (ground k p t) ns v s (SupportedGates.output a (GateCompiler.initial _))).1.trans
      (congrArg (fun u => B ⟨0,u⟩) pulled.symm)
  tag_neg ns v s := by
    let e := GateCompiler.expression a (GateCompiler.initial _)
    let g := LiteralGates.spec (B := []) 0 e
    let σ : Substitution sig [] (NodeFamily.source k F) [] (N::NodeFamily.extras k F) := .map VariableSubstitution.empty (NodeFamily.reorder k F)
    let env := (p.env v s).pushFree (sort := N) (t.eval v)
    let tup := fun j => s (ns j)
    have pulled := ProjectiveBlocks.root_substitute g σ env tup
    have eqn := ground_env k p t v s
    change env.pullback σ = _ at eqn
    rw [eqn] at pulled
    exact (root_tag e (ground k p t) ns v s (SupportedGates.output a (GateCompiler.initial _))).2.trans
      (congrArg (fun u => K ⟨0,u⟩) pulled.symm)

#print axioms build
end BMSBounds.GateLeafEncoding

import Fragment
import UpperBound
import LiteralGates

/-! Translate the arithmetical matrix of a source comprehension instance into
    the literal machine binder. The source model uses ordinary addition and
    multiplication. The target model uses those symbols for pairing and
    numerical application, with four explicit arithmetic indices. -/
namespace BMSBounds.GateCompiler

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Item1StructuralExample (SortName)
open BM4UpperIntrinsicQuantified (N S GateNames gateEnvironment)
open BM4GateProof.Arithmetic
open LiteralGates

structure ArithmeticOperations (ops : BM4Numeric.Palette) : Prop where
  pair_eq : ops.pairCode = Nat.pair
  previous : ∀ a b, ops.applyIndex 1 (Nat.pair a b) = a
  last : ∀ a b, ops.applyIndex 2 (Nat.pair a b) = b
  add : ∀ a b, ops.applyIndex 3 (Nat.pair a b) = a+b
  mul : ∀ a b, ops.applyIndex 4 (Nat.pair a b) = a*b

def operations (more : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, t => t.unpair.1
  | 1, t => t.unpair.2
  | 2, t => t.unpair.1 + t.unpair.2
  | 3, t => t.unpair.1 * t.unpair.2
  | k+4, t => more k t

/-- The presentation comparison stays at index zero. -/
theorem operations_correct (p : Z2BM4.Presentation) (more : Nat → Nat → Nat) :
    ArithmeticOperations (Upper.palette p (operations more)) where
  pair_eq := rfl
  previous a b := by change (Nat.pair a b).unpair.1 = a; simp
  last a b := by change (Nat.pair a b).unpair.2 = b; simp
  add a b := by change (Nat.pair a b).unpair.1 + (Nat.pair a b).unpair.2 = a+b; simp
  mul a b := by change (Nat.pair a b).unpair.1 * (Nat.pair a b).unpair.2 = a*b; simp

def Value (E : SortContext sig) : SortName → Type
  | .num => Address E
  | .set => Option (Variable E S)

structure Names (B F E : SortContext sig) where
  bound : {s : SortName} → Variable B s → Value E s
  free : {s : SortName} → Variable F s → Value E s

def shiftAddress : Address E → Address E
  | .arg => .index 1 .arg
  | .var v => .var v
  | .lit n => .lit n
  | .pair l r => .pair (shiftAddress l) (shiftAddress r)
  | .index i a => .index i (shiftAddress a)

def shiftValue : {s : SortName} → Value E s → Value E s
  | .num, a => shiftAddress a
  | .set, a => a

def extend (names : Names B F E) : Names (N :: B) F E where
  bound := fun {_} v => match v with
    | .here => Address.index 2 .arg
    | .there w => shiftValue (names.bound w)
  free v := shiftValue (names.free v)

/-- The sole initially bound set is the last set choice. All other parameter
    slots are actual free variables of the compiled target formula. -/
def initial (F : SortContext sig) : Names [S] F F where
  bound := fun {_} v => match v with
    | .here => none
    | .there w => nomatch w
  free := fun {s} v => match s, v with
    | .num, w => Address.var w
    | .set, w => some w

def term (names : Names B F E) : {s : SortName} → Term sig B F s → Value E s
  | _, .bvar v => names.bound v
  | _, .fvar v => names.free v
  | _, .app Func.zero .nil => Address.lit 0
  | _, .app Func.succ (.cons a .nil) => Address.index 3 (.pair (term names a) (.lit 1))
  | _, .app Func.add (.cons a (.cons b .nil)) => Address.index 3 (.pair (term names a) (term names b))
  | _, .app Func.mul (.cons a (.cons b .nil)) => Address.index 4 (.pair (term names a) (term names b))

def neg (a : Expr A) := Expr.nand a a
def conj (a b : Expr A) := neg (.nand a b)
def imp (a b : Expr A) := Expr.nand a (neg b)

def expression : {B F : SortContext sig} → Formula sig B F → Names B F E → Expr (Atom E)
  | _, _, .falsum, _ => neg (.atom (.equal (.lit 0) (.lit 0)))
  | _, _, .truth, _ => .atom (.equal (.lit 0) (.lit 0))
  | _, _, .rel () (.cons a (.cons x .nil)), env => .atom (.member (term env a) (term env x))
  | _, _, .equal (sort := .num) a b, env => .atom (.equal (term env a) (term env b))
  | _, _, .equal (sort := .set) _ _, _ => neg (.atom (.equal (.lit 0) (.lit 0)))
  | _, _, .neg a, env => neg (expression a env)
  | _, _, .conj a b, env => conj (expression a env) (expression b env)
  | _, _, .disj a b, env => .nand (neg (expression a env)) (neg (expression b env))
  | _, _, .imp a b, env => imp (expression a env) (expression b env)
  | _, _, .iff a b, env =>
    let l := expression a env
    let r := expression b env
    conj (imp l r) (imp r l)
  | _, _, .forallE .num a, env => .all (expression a (extend env))
  | _, _, .existsE .num a, env => neg (.all (neg (expression a (extend env))))
  | _, _, .forallE .set _, _ | _, _, .existsE .set _, _ => neg (.atom (.equal (.lit 0) (.lit 0)))

section Correctness
variable [ops : BM4Numeric.Palette]
local notation "M" => BM4Numeric.model

def readValue (params : Assignment M E) (chosen : Nat → Prop) (t : Nat) :
    {s : SortName} → Value E s → fullModel.Carrier s
  | .num, a => a.read params t
  | .set, a => a.elim chosen (fun p => params p)

def readEnv (env : Names B F E) (params : Assignment M E) (chosen : Nat → Prop) (t : Nat) :
    Env fullModel B F where
  boundVal v := readValue params chosen t (env.bound v)
  freeVal v := readValue params chosen t (env.free v)

private theorem shift_correct (arith : ArithmeticOperations ops) (a : Address E)
    (params : Assignment M E) (t x : Nat) :
    (shiftAddress a).read params (ops.pairCode t x) = a.read params t := by
  induction a with
  | arg => exact arith.pair_eq ▸ arith.previous t x
  | var | lit => rfl
  | pair _ _ hl hr => exact congrArg₂ ops.pairCode hl hr
  | index i a ih => exact congrArg (ops.applyIndex i) ih

private theorem shift_value (arith : ArithmeticOperations ops) (params : Assignment M E)
    (chosen : Nat → Prop) (t x : Nat) {s : SortName} (v : Value E s) :
    readValue params chosen (ops.pairCode t x) (shiftValue v) = readValue params chosen t v := by
  cases s with
  | num => exact shift_correct arith v params t x
  | set => rfl

private theorem extend_correct (arith : ArithmeticOperations ops) (n : Names B F E)
    (params : Assignment M E) (chosen : Nat → Prop) (t x : Nat) :
    readEnv (extend n) params chosen (ops.pairCode t x) = (readEnv n params chosen t).pushBound x := by
  apply Env.ext
  · intro s v
    cases v with
    | here =>
      change ops.applyIndex 2 (ops.pairCode t x) = x
      rw [arith.pair_eq, arith.last]
    | there v => exact shift_value arith params chosen _ _ _
  · intro s v
    exact shift_value arith params chosen _ _ _

private theorem term_correct (arith : ArithmeticOperations ops) (env : Names B F E)
    (params : Assignment M E) (chosen : Nat → Prop) (t : Nat) :
    {s : SortName} → (a : Term sig B F s) →
    readValue params chosen t (term env a) = a.eval (readEnv env params chosen t)
  | _, .bvar _ => rfl
  | _, .fvar _ => rfl
  | _, .app Func.zero .nil => rfl
  | _, .app Func.succ (.cons a .nil) => by
    change ops.applyIndex 3 (ops.pairCode _ 1) = _ + 1
    rw [arith.pair_eq, arith.add, ← term_correct arith env params chosen t a]; rfl
  | _, .app Func.add (.cons a (.cons b .nil)) => by
    change ops.applyIndex 3 (ops.pairCode _ _) = _ + _
    rw [arith.pair_eq, arith.add, ← term_correct arith env params chosen t a,
      ← term_correct arith env params chosen t b]; rfl
  | _, .app Func.mul (.cons a (.cons b .nil)) => by
    change ops.applyIndex 4 (ops.pairCode _ _) = _ * _
    rw [arith.pair_eq, arith.mul, ← term_correct arith env params chosen t a,
      ← term_correct arith env params chosen t b]; rfl

private theorem membership_correct (arith : ArithmeticOperations ops) (env : Names B F E)
    (params : Assignment M E) (chosen : Nat → Prop) (t : Nat) :
    (ts : Arguments sig B F [N,S]) →
      (expression (.rel () ts) env).holds (Atom.read params chosen) ops.pairCode t ↔
        (Formula.rel (σ := sig) () ts).satisfies (readEnv env params chosen t)
  | .cons a (.cons s .nil) => by
    change (readValue params chosen t (term env s)) (readValue params chosen t (term env a)) ↔ _
    rw [term_correct arith,term_correct arith]; rfl

omit ops in
private theorem nand_and (p q : Prop) : (¬(¬(p ∧ q) ∧ ¬(p ∧ q))) ↔ p ∧ q := by tauto
omit ops in
private theorem nand_or (p q : Prop) : (¬(¬(p ∧ p) ∧ ¬(q ∧ q))) ↔ p ∨ q := by tauto
omit ops in
private theorem nand_imp (p q : Prop) : (¬(p ∧ ¬(q ∧ q))) ↔ (p → q) := by tauto

theorem expression_correct (arith : ArithmeticOperations ops) (a : Formula sig B F)
    (ok : ArithMatrix a) (env : Names B F E) (params : Assignment M E)
    (chosen : Nat → Prop) (t : Nat) :
    (expression a env).holds (Atom.read params chosen) ops.pairCode t ↔
      a.satisfies (readEnv env params chosen t) := by
  classical
  induction a generalizing t with
  | falsum | truth => simp [expression, neg, Expr.holds, Atom.read, Address.read, Formula.satisfies]
  | rel r ts =>
    cases r
    exact membership_correct arith env params chosen t ts
  | @equal _ _ s l r =>
    cases s with
    | set => cases ok
    | num =>
      change readValue params chosen t (term env l) = readValue params chosen t (term env r) ↔ _
      rw [term_correct arith,term_correct arith]; rfl
  | neg a ih =>
    simp [expression, neg, Expr.holds, Formula.satisfies, ih ok]
  | conj a b ih jh => exact (nand_and _ _).trans (and_congr (ih ok.1 env t) (jh ok.2 env t))
  | disj a b ih jh => exact (nand_or _ _).trans (or_congr (ih ok.1 env t) (jh ok.2 env t))
  | imp a b ih jh => exact (nand_imp _ _).trans (imp_congr (ih ok.1 env t) (jh ok.2 env t))
  | iff a b ih jh =>
    exact (nand_and _ _).trans ((and_congr (nand_imp _ _) (nand_imp _ _)).trans
      (iff_def.symm.trans (iff_congr (ih ok.1 env t) (jh ok.2 env t))))
  | forallE s a ih | existsE s a ih =>
    cases s with
    | set => cases ok.1
    | num =>
      simp [expression, neg, Expr.holds, Formula.satisfies, ih ok.2, extend_correct arith]

def sourceEnv (params : Assignment M F) (chosen : Nat → Prop) : Env fullModel [S] F :=
  (⟨Assignment.empty,@params⟩ : Env fullModel [] F).pushBound chosen

theorem initial_correct (params : Assignment M F) (chosen : Nat → Prop) (t : Nat) :
    readEnv (initial F) params chosen t = sourceEnv params chosen := by
  apply Env.ext
  · intro s v
    cases v with
    | here => rfl
    | there w => exact nomatch w
  · intro s v
    cases s <;> rfl

/-- A source arithmetic matrix with one bound set and arbitrary free number
    and set parameters has a concrete GateSpec. Every solution of its literal
    declarations reads the source truth value, and every set choice admits a
    solution. The first component records the actual machine formula rank. -/
theorem source_matrix (arith : ArithmeticOperations ops) (a : Formula sig [S] F)
    (ok : ArithMatrix a) (η : Env M [] F) (start : Nat) :
    let e := expression a (initial F)
    let g := LiteralGates.spec (B := []) start e
    (BM4UpperIntrinsicQuantified.RowFormula.gates g).weight = 2 ∧
      (∀ x : Nat → Prop, ∃ p, p 0 = x ∧ LiteralGates.Valid g η p) ∧
      (∀ p, LiteralGates.Valid g η p →
        (g.output.formula.satisfies (gateEnvironment η _ p) ↔
          a.satisfies (sourceEnv η.freeVal (p 0)))) := by
  refine ⟨rfl, LiteralGates.total _ _ _, fun p h => ?_⟩
  exact (LiteralGates.root_correct _ _ _ _ h).trans
    (by simpa only [initial_correct] using expression_correct arith a ok (initial F) η.freeVal (p 0) start)

#print axioms source_matrix

theorem source_binder_iff (arith : ArithmeticOperations ops) (a : Formula sig [S] F)
    (ok : ArithMatrix a) (η : Env M [] F) (start : Nat) :
    let e := expression a (initial F)
    let g := LiteralGates.spec (B := []) start e
    LiteralGates.holds ((BM4UpperIntrinsicQuantified.RowFormula.gates g).value η) ↔
      ∀ x : Nat → Prop, ¬ a.satisfies (sourceEnv η.freeVal x) := by
  change LiteralGates.holds ((BM4UpperIntrinsicQuantified.RowFormula.gates
    (LiteralGates.spec start (expression a (initial F)))).value η) ↔ _
  rw [LiteralGates.binder_iff]
  apply forall_congr'
  intro x
  apply not_congr
  simpa only [initial_correct] using expression_correct arith a ok (initial F) η.freeVal x start

#print axioms source_binder_iff

end Correctness
end BMSBounds.GateCompiler

import HenkinGates

/-! Read the source arithmetical matrix of a literal binder in the original
    Henkin structure. The machine changes only its two binary numerical
    functions, leaving both quantifier domains and membership unchanged. -/
namespace BMSBounds.HenkinSource

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open BM4UpperIntrinsicQuantified (N S RowFormula)
open BM4GateProof.Arithmetic
open LiteralGates (Atom Address)
open HenkinGates (D Sets mem number pair index address input)

variable {J : Structure.{0,0,0,0} sig}

structure Expansion (J : Structure.{0,0,0,0} sig) where
  push : D J → D J → D J
  applyIndex : D J → D J → D J

abbrev Expansion.machine (ex : Expansion J) : Structure.{0,0,0,0} sig where
  Carrier := J.Carrier
  nonempty := J.nonempty
  relInterp := J.relInterp
  funcInterp
    | .zero, xs => J.funcInterp .zero xs
    | .succ, xs => J.funcInterp .succ xs
    | .add, .cons a (.cons b .nil) => ex.push a b
    | .mul, .cons i (.cons a .nil) => ex.applyIndex i a

def plus (J : Structure.{0,0,0,0} sig) (a b : D J) : D J := J.funcInterp .add (.cons a (.cons b .nil))
def times (J : Structure.{0,0,0,0} sig) (a b : D J) : D J := J.funcInterp .mul (.cons a (.cons b .nil))
def succ (J : Structure.{0,0,0,0} sig) (a : D J) : D J := J.funcInterp .succ (.cons a .nil)

@[simp] theorem numbers_agree (ex : Expansion J) (n : Nat) : number ex.machine n = number J n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (succ J) ih

/-- Equations only for the four fixed indices used by the source translator.
    They impose no uniform truth predicate over variable operation indices. -/
structure Operations (ex : Expansion J) : Prop where
  previous : ∀ a b, index ex.machine 1 (ex.push a b) = a
  last : ∀ a b, index ex.machine 2 (ex.push a b) = b
  add : ∀ a b, index ex.machine 3 (ex.push a b) = plus J a b
  mul : ∀ a b, index ex.machine 4 (ex.push a b) = times J a b
  succ : ∀ a, plus J a (number J 1) = HenkinSource.succ J a

variable (ex : Expansion J)
local notation "I" => ex.machine

def value (params : Assignment I E) (chosen : Sets J) (t : D J) :
    {s : Item1StructuralExample.SortName} → GateCompiler.Value E s → J.Carrier s
  | .num, a => address («I» := ex.machine) params t a
  | .set, a => a.elim chosen (fun p => params p)

def readEnv (n : GateCompiler.Names B F E) (params : Assignment I E) (chosen : Sets J) (t : D J) :
    Env J B F where
  boundVal v := value ex params chosen t (n.bound v)
  freeVal v := value ex params chosen t (n.free v)

private theorem shifted (h : Operations ex) (a : Address E) (params : Assignment I E) (t x : D J) :
    address («I» := ex.machine) params (ex.push t x) (GateCompiler.shiftAddress a) = address («I» := ex.machine) params t a := by
  induction a with
  | arg => exact h.previous t x
  | var | lit => rfl
  | pair a b ha hb => exact congrArg₂ ex.push ha hb
  | index i a ha => exact congrArg (index I i) ha

private theorem shiftedValue (h : Operations ex) (params : Assignment I E) (chosen : Sets J) (t x : D J)
    {s} (v : GateCompiler.Value E s) :
    value ex params chosen (ex.push t x) (GateCompiler.shiftValue v) = value ex params chosen t v := by
  cases s with
  | num => exact shifted _ h v params t x
  | set => rfl

private theorem extendEnv (h : Operations ex) (n : GateCompiler.Names B F E) (params : Assignment I E)
    (chosen : Sets J) (t x : D J) :
    readEnv ex (GateCompiler.extend n) params chosen (pair I t x) = (readEnv ex n params chosen t).pushBound x := by
  apply Env.ext
  · intro s v
    cases v with
    | here => exact h.last t x
    | there w => exact shiftedValue _ h params chosen _ _ _
  · intro s v
    exact shiftedValue _ h params chosen _ _ _

private theorem term_correct (h : Operations ex) (env : GateCompiler.Names B F E)
    (params : Assignment I E) (chosen : Sets J) (t : D J) :
    {s : Item1StructuralExample.SortName} → (a : Term sig B F s) →
      value ex params chosen t (GateCompiler.term env a) = a.eval (readEnv ex env params chosen t)
  | _, .bvar _ => rfl
  | _, .fvar _ => rfl
  | _, .app Func.zero .nil => rfl
  | _, .app Func.succ (.cons a .nil) => by
    change index I 3 (ex.push _ (number I 1)) = succ J _
    rw [h.add,numbers_agree,h.succ, ← term_correct h env params chosen t a]; rfl
  | _, .app Func.add (.cons a (.cons b .nil)) => by
    change index I 3 (ex.push _ _) = plus J _ _
    rw [h.add,← term_correct h env params chosen t a, ← term_correct h env params chosen t b]; rfl
  | _, .app Func.mul (.cons a (.cons b .nil)) => by
    change index I 4 (ex.push _ _) = times J _ _
    rw [h.mul,← term_correct h env params chosen t a, ← term_correct h env params chosen t b]; rfl

private theorem member_correct (h : Operations ex) (env : GateCompiler.Names B F E)
    (params : Assignment I E) (chosen : Sets J) (t : D J) :
    (args : Arguments sig B F [N,S]) →
      (GateCompiler.expression (.rel () args) env).holds (input («I» := ex.machine) params chosen) (pair I) t ↔
        (Formula.rel (σ := sig) () args).satisfies (readEnv ex env params chosen t)
  | .cons a (.cons s .nil) => by
    change mem J (value ex params chosen t (GateCompiler.term env s)) (value ex params chosen t (GateCompiler.term env a)) ↔ _
    rw [term_correct ex h,term_correct ex h]; rfl

private theorem nand_and (p q : Prop) : (¬(¬(p ∧ q) ∧ ¬(p ∧ q))) ↔ p ∧ q := by tauto
private theorem nand_or (p q : Prop) : (¬(¬(p ∧ p) ∧ ¬(q ∧ q))) ↔ p ∨ q := by tauto
private theorem nand_imp (p q : Prop) : (¬(p ∧ ¬(q ∧ q))) ↔ (p → q) := by tauto

theorem expression_correct (h : Operations ex) (a : Formula sig B F) (ok : ArithMatrix a)
    (env : GateCompiler.Names B F E) (params : Assignment I E) (chosen : Sets J) (t : D J) :
    (GateCompiler.expression a env).holds (input («I» := ex.machine) params chosen) (pair I) t ↔
      a.satisfies (readEnv ex env params chosen t) := by
  classical
  induction a generalizing t with
  | falsum | truth => simp [GateCompiler.expression, GateCompiler.neg, Expr.holds, input, address, Formula.satisfies]
  | rel r ts => cases r; exact member_correct ex h env params chosen t ts
  | @equal _ _ s l r =>
    cases s with
    | set => cases ok
    | num =>
      change value ex params chosen t (GateCompiler.term env l) = value ex params chosen t (GateCompiler.term env r) ↔ _
      rw [term_correct ex h,term_correct ex h]; rfl
  | neg a ih =>
    simp [GateCompiler.expression, GateCompiler.neg, Expr.holds, Formula.satisfies, ih ok]
  | conj a b ih jh => exact (nand_and _ _).trans (and_congr (ih ok.1 env t) (jh ok.2 env t))
  | disj a b ih jh => exact (nand_or _ _).trans (or_congr (ih ok.1 env t) (jh ok.2 env t))
  | imp a b ih jh => exact (nand_imp _ _).trans (imp_congr (ih ok.1 env t) (jh ok.2 env t))
  | iff a b ih jh =>
    exact (nand_and _ _).trans ((and_congr (nand_imp _ _) (nand_imp _ _)).trans
      (iff_def.symm.trans (iff_congr (ih ok.1 env t) (jh ok.2 env t))))
  | forallE s a ih | existsE s a ih =>
    cases s with
    | set => cases ok.1
    | num => simp [GateCompiler.expression, GateCompiler.neg, Expr.holds, Formula.satisfies, ih ok.2, extendEnv ex h]

def sourceEnv (params : Assignment I F) (chosen : Sets J) : Env J [S] F :=
  (⟨Assignment.empty,@params⟩ : Env J [] F).pushBound chosen

theorem initialEnv (params : Assignment I F) (chosen : Sets J) (t : D J) :
    readEnv ex (GateCompiler.initial F) params chosen t = sourceEnv ex params chosen := by
  apply Env.ext
  · intro s v
    cases v with
    | here => rfl
    | there w => exact nomatch w
  · intro s v
    cases s <;> rfl

theorem source_binder_iff (h : Operations ex) (closed : HenkinGates.GateClosure I)
    (a : Formula sig [S] F) (ok : ArithMatrix a) (η : Env I [] F) (start : Nat) :
    let e := GateCompiler.expression a (GateCompiler.initial F)
    let g := LiteralGates.spec (B := []) start e
    HenkinGates.holds ((RowFormula.gates g).value η) ↔
      ∀ x : Sets J, ¬ a.satisfies (sourceEnv ex η.freeVal x) := by
  change HenkinGates.holds ((RowFormula.gates
    (LiteralGates.spec start (GateCompiler.expression a (GateCompiler.initial F)))).value η) ↔ _
  rw [HenkinGates.binder_iff closed]
  apply forall_congr'
  intro x
  apply not_congr
  exact (expression_correct ex h a ok (GateCompiler.initial F) η.freeVal x (number I start)).trans
    (by rw [initialEnv ex])

#print axioms source_binder_iff
end BMSBounds.HenkinSource

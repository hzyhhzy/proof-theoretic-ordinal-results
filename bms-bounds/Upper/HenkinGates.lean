import GateCompiler

/-! Literal gate semantics over an arbitrary two-sorted structure. The set
    domain can be Henkin and the number domain can be nonstandard. Existence
    uses one arithmetical comprehension instance for each emitted gate. -/
namespace BMSBounds.HenkinGates

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open BM4UpperIntrinsicQuantified (N S Ty GateAtom GateSpec GateNames gateEnvironment RowFormula)
open BM4GateProof.Arithmetic
open LiteralGates (Number SetTerm Address Atom numeral pairTerm wireLiteral setVar operand leftOperand rightOperand spec layout)

abbrev D (I : Structure.{0,0,0,0} sig) := I.Carrier N
abbrev Sets (I : Structure.{0,0,0,0} sig) := I.Carrier S
variable {I : Structure.{0,0,0,0} sig}

def mem (I : Structure.{0,0,0,0} sig) (x : Sets I) (t : D I) : Prop :=
  I.relInterp () (.cons t (.cons x .nil))
def number (I : Structure.{0,0,0,0} sig) : Nat → D I
  | 0 => I.funcInterp .zero .nil
  | n+1 => I.funcInterp .succ (.cons (number I n) .nil)
def pair (I : Structure.{0,0,0,0} sig) (a b : D I) : D I := I.funcInterp .add (.cons a (.cons b .nil))
def index (I : Structure.{0,0,0,0} sig) (i : Nat) (a : D I) : D I :=
  I.funcInterp .mul (.cons (number I i) (.cons a .nil))

def address (params : Assignment I F) (t : D I) : Address F → D I
  | .arg => t
  | .var v => params v
  | .lit n => number I n
  | .pair a b => pair I (address params t a) (address params t b)
  | .index i a => index I i (address params t a)

def input (params : Assignment I F) (x : Sets I) (a : Atom F) (t : D I) : Prop :=
  match a with
  | .falsum => False
  | .equal l r => address params t l = address params t r
  | .member a s => mem I (s.elim x (fun p => params p)) (address params t a)

theorem eval_number (η : Env I B F) (n : Nat) : (numeral n).eval η = number I n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change I.funcInterp .succ (.cons ((numeral n).eval η) .nil) = _
    rw [ih]; rfl

private theorem eval_address (a : Address F) (η : Env I B F) (t : Number B F) :
    (a.term t).eval η = address η.freeVal (t.eval η) a := by
  induction a with
  | arg | var => rfl
  | lit n => exact eval_number η n
  | pair l r hl hr => exact congrArg₂ (pair I) hl hr
  | index i a ha =>
    change I.funcInterp .mul (.cons ((numeral i).eval η) (.cons ((a.term t).eval η) .nil)) = _
    rw [eval_number,ha]; rfl

private theorem atom_correct (a : Atom F) (η : Env I B F) (x : SetTerm B F) (t : Number B F) :
    (a.literal x t).formula.satisfies η ↔ input η.freeVal (x.eval η) a (t.eval η) := by
  cases a with
  | falsum => rfl
  | equal l r =>
    change (l.term t).eval η = (r.term t).eval η ↔ _
    rw [eval_address,eval_address]; rfl
  | member a s =>
    cases s with
    | none =>
      change mem I (x.eval η) ((a.term t).eval η) ↔ _
      rw [eval_address]; rfl
    | some v =>
      change mem I (η.freeVal v) ((a.term t).eval η) ↔ _
      rw [eval_address]; rfl

private theorem wire_correct (a : Wire (Atom F) k) (η : Env I C F) (x : SetTerm C F)
    (regs : Fin k → SetTerm C F) (t : Number C F) :
    (wireLiteral x regs t a).formula.satisfies η ↔
      a.readAt (input η.freeVal (x.eval η)) (fun i => mem I ((regs i).eval η)) (t.eval η) := by
  cases a with
  | input a => exact atom_correct a η x t
  | reg i => rfl

theorem set_lookup (η : Env I B F) (k : Nat) (p : Fin k → Sets I) (i : Fin k) :
    (gateEnvironment η k p).boundVal (setVar B k i) = p i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih _ _

theorem free_lookup (η : Env I B F) (k : Nat) (p : Fin k → Sets I) :
    @(gateEnvironment η k p).freeVal = @η.freeVal := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih _

private theorem operand_correct (w : Wire (Atom F) k) (ext : Bool) (η : Env I B F)
    (p : GateNames I k) (t v : D I) :
    (operand (B := B) w ext).formula.satisfies
      (((gateEnvironment η (k+1) p).pushBound t).pushBound v) ↔
    w.readAt (input η.freeVal (p 0)) (fun i => mem I (p i.succ))
      (if ext then pair I t v else t) := by
  rw [operand,wire_correct]
  change w.readAt (input (gateEnvironment η (k+1) p).freeVal
    ((gateEnvironment η (k+1) p).boundVal (setVar B (k+1) 0)))
    (fun i => mem I ((gateEnvironment η (k+1) p).boundVal (setVar B (k+1) i.succ))) _ ↔ _
  rw [free_lookup,set_lookup]
  simp only [set_lookup]
  cases ext <;> rfl

private theorem equation_correct (g : Gate (Atom F) k) (η : Env I B F) (p : GateNames I k) (t : D I) :
    (∀ v : D I,
      let env := ((gateEnvironment η (k+1) p).pushBound t).pushBound v
      ¬ ((leftOperand g).formula.satisfies env ∧ (rightOperand g).formula.satisfies env)) ↔
      g.readAt (input η.freeVal (p 0)) (pair I) (fun i => mem I (p i.succ)) t := by
  cases g <;> simp only [leftOperand, rightOperand, operand_correct, Gate.readAt, Bool.false_eq_true,
    if_false, if_true]

def Valid (g : GateSpec F B k) (η : Env I B F) (p : GateNames I k) : Prop :=
  ∀ i t, mem I (p i.succ) t ↔ ∀ v : D I,
    let env := ((gateEnvironment η (k+1) p).pushBound t).pushBound v
    ¬ ((g.left i).formula.satisfies env ∧ (g.right i).formula.satisfies env)

theorem valid_iff_run (start : Nat) (e : Expr (Atom F)) (η : Env I B F)
    (p : GateNames I (compile e 0).size) :
    Valid (spec start e) η p ↔
      (compile e 0).program.run (input η.freeVal (p 0)) (pair I) Fin.elim0 =
        (fun i => mem I (p i.succ)) := by
  let program := (compile e 0).program
  have eqs : Valid (spec start e) η p ↔
    LiteralGates.Equations (input η.freeVal (p 0)) (pair I) (layout program Fin.elim0) (fun i => mem I (p i.succ)) := by
    constructor
    · intro h i
      funext t
      exact propext ((h i t).trans (equation_correct _ η p t))
    · intro h i t
      exact (iff_of_eq (congrFun (h i) t)).trans (equation_correct _ η p t).symm
  rw [eqs, LiteralGates.layout_iff]
  constructor
  · rintro ⟨q,_,out⟩
    have same : q = Fin.elim0 := funext fun i => Fin.elim0 i
    exact same ▸ out
  · intro h
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,h⟩

theorem roots_agree (start : Nat) (e : Expr (Atom F)) (η : Env I B F)
    (p : GateNames I (compile e 0).size) (valid : Valid (spec start e) η p) :
    (spec start e).output.formula.satisfies (gateEnvironment η _ p) ↔
      e.holds (input η.freeVal (p 0)) (pair I) (number I start) := by
  letI := I.nonempty N
  have run := (valid_iff_run start e η p).mp valid
  change (wireLiteral _ _ _ _).formula.satisfies _ ↔ _
  rw [wire_correct,eval_number,free_lookup]
  change (compile e 0).output.readAt (input η.freeVal
    ((gateEnvironment η _ p).boundVal (setVar B _ 0)))
    (fun i => mem I ((gateEnvironment η _ p).boundVal (setVar B _ i.succ))) (number I start) ↔ _
  simp only [set_lookup]
  rw [← run]
  exact compile_correct _ 0 _ _ _ _

/-- Comprehension with arbitrary values of all displayed parameters, in the
    target number language. This quantifies only over its arithmetic formulas. -/
def ArithmeticComprehension (I : Structure.{0,0,0,0} sig) : Prop :=
  ∀ {B F} (a : Formula sig (N::B) F), ArithMatrix a → ∀ η : Env I B F,
    ∃ y : Sets I, ∀ t : D I, mem I y t ↔ a.satisfies (η.pushBound t)

private theorem wire_arithmetic (w : Wire (Atom F) k) (x : SetTerm C F)
    (regs : Fin k → SetTerm C F) (t : Number C F) : ArithMatrix (wireLiteral x regs t w).formula := by
  cases w with
  | reg => trivial
  | input a =>
    cases a with
    | equal => rfl
    | falsum | member => trivial

private theorem operand_arithmetic (w : Wire (Atom F) k) (ext : Bool) :
    ArithMatrix (operand (B := B) w ext).formula := wire_arithmetic _ _ _ _

private def clause (g : Gate (Atom F) k) :
    Formula sig (N :: (List.replicate (k+1) S ++ B)) F :=
  .forallE N (.neg (.conj (leftOperand g).formula (rightOperand g).formula))

private theorem clause_arithmetic (g : Gate (Atom F) k) : ArithMatrix (clause (B := B) g) := by
  cases g <;> exact ⟨rfl, operand_arithmetic _ _, operand_arithmetic _ _⟩

theorem realizeGate (comp : ArithmeticComprehension I) (g : Gate (Atom F) k)
    (η : Env I B F) (x : Sets I) (regs : Fin k → Sets I) :
    ∃ y : Sets I, mem I y = g.readAt (input η.freeVal x) (pair I) (fun i => mem I (regs i)) := by
  let p : GateNames I k := Fin.cases x regs
  obtain ⟨y, read⟩ := comp (clause g) (clause_arithmetic g) (gateEnvironment η _ p)
  exact ⟨y,funext fun t => propext ((read t).trans (equation_correct g η p t))⟩

/-- Every step is realized by a member of the specified Henkin set domain.
    The recursion follows the finite source program, even when the number
    domain is nonstandard. -/
def GateClosure (I : Structure.{0,0,0,0} sig) : Prop :=
  ∀ {B F k} (g : Gate (Atom F) k) (η : Env I B F) (x : Sets I) (regs : Fin k → Sets I),
    ∃ y : Sets I, mem I y = g.readAt (input η.freeVal x) (pair I) (fun i => mem I (regs i))

theorem realizeProgram (closed : GateClosure I) (p : Program (Atom F) i j)
    (η : Env I B F) (x : Sets I) (regs : Fin i → Sets I) :
    ∃ out : Fin j → Sets I, p.run (input η.freeVal x) (pair I) (fun l => mem I (regs l)) =
      fun l => mem I (out l) := by
  induction p with
  | skip => exact ⟨regs,rfl⟩
  | step g =>
    obtain ⟨y,yes⟩ := closed g η x regs
    exact ⟨Fin.cases y regs,funext (Fin.cases yes.symm (fun _ => rfl))⟩
  | seq p q hp hq =>
    obtain ⟨m,hm⟩ := hp regs
    obtain ⟨o,ho⟩ := hq m
    exact ⟨o,by simp only [Program.run,hm,ho]⟩

theorem totalOfGateClosure (closed : GateClosure I) (start : Nat) (e : Expr (Atom F)) (η : Env I B F)
    (x : Sets I) : ∃ p : GateNames I (compile e 0).size, p 0 = x ∧ Valid (spec start e) η p := by
  obtain ⟨out,good⟩ := realizeProgram closed (compile e 0).program η x Fin.elim0
  refine ⟨Fin.cases x out,rfl,(valid_iff_run _ _ _ _).mpr ?_⟩
  have no : (fun i : Fin 0 => mem I (Fin.elim0 i)) = Fin.elim0 := funext fun i => Fin.elim0 i
  rw [no] at good
  exact good

theorem total (comp : ArithmeticComprehension I) (start : Nat) (e : Expr (Atom F)) (η : Env I B F)
    (x : Sets I) : ∃ p : GateNames I (compile e 0).size, p 0 = x ∧ Valid (spec start e) η p :=
  totalOfGateClosure (fun g η x r => realizeGate comp g η x r) start e η x

theorem unique_extensions (start : Nat) (e : Expr (Atom F)) (η : Env I B F)
    {p q : GateNames I (compile e 0).size} (chosen : p 0 = q 0)
    (hp : Valid (spec start e) η p) (hq : Valid (spec start e) η q) :
    ∀ i : Fin (compile e 0).size, mem I (p i.succ) = mem I (q i.succ) := by
  have l := (valid_iff_run start e η p).mp hp
  have r := (valid_iff_run start e η q).mp hq
  rw [chosen] at l
  exact congrFun (l.symm.trans r)

def holds : {r : Nat} → Ty I r → Prop
  | _, .bot => False
  | _, .mem n x => mem I x n
  | _, .eqv a b => a = b
  | _, .kont a => ¬ holds a
  | _, .proc a b => holds a → holds b
  | _, .all _ a => ∀ x, holds (a x)
  | _, .clash _ a b => ∀ x, ¬ (holds (a x) ∧ holds (b x))
  | _, .five _ a b c d e => ∀ x, ¬ (holds (a x) ∧ holds (b x) ∧ holds (c x) ∧ holds (d x) ∧ holds (e x))
  | _, .gates _ g a => ∀ p, (∀ i t, mem I (p i.succ) t ↔ holds (g p i t)) → ¬ holds (a p)

private theorem holds_mem (η : Env I B F) :
    (ts : Arguments sig B F [N,S]) →
    holds ((⟨Formula.rel (σ := sig) () ts,rfl⟩ : GateAtom F B).value η) ↔
      (Formula.rel (σ := sig) () ts).satisfies η
  | .cons _ (.cons _ .nil) => Iff.rfl

theorem holds_atom (a : GateAtom F B) (η : Env I B F) :
    holds (a.value η) ↔ a.formula.satisfies η := by
  obtain ⟨a, h⟩ := a
  cases a with
  | falsum | equal => rfl
  | rel r ts => cases r; exact holds_mem η ts
  | _ => simp [BM4UpperIntrinsicQuantified.rank, BM4UpperIntrinsicQuantified.arrowRow] at h

theorem holds_body (g : GateSpec F B k) (η : Env I B F) (p : GateNames I k) (i : Fin k) (t : D I) :
    holds (g.body η p i t) ↔ ∀ v : D I,
      let env := ((gateEnvironment η (k+1) p).pushBound t).pushBound v
      ¬ ((g.left i).formula.satisfies env ∧ (g.right i).formula.satisfies env) := by
  change (∀ v : D I, ¬ (holds ((g.left i).value _) ∧ holds ((g.right i).value _))) ↔ _
  simp only [holds_atom]

theorem binder_iff (closed : GateClosure I) (start : Nat) (e : Expr (Atom F)) (η : Env I B F) :
    holds ((RowFormula.gates (spec start e)).value η) ↔
      ∀ x : Sets I, ¬ e.holds (input η.freeVal x) (pair I) (number I start) := by
  let g := spec (B := B) start e
  have correct (p) : (∀ i t, mem I (p i.succ) t ↔ holds (g.body η p i t)) ↔ Valid g η p := by
    simp only [holds_body, Valid]
  change (∀ p, (∀ i t, mem I (p i.succ) t ↔ holds (g.body η p i t)) → ¬ holds (g.root η p)) ↔ _
  constructor
  · intro h x truth
    obtain ⟨p,same,valid⟩ := totalOfGateClosure closed start e η x
    exact h p ((correct p).mpr valid) ((holds_atom _ _).mpr ((roots_agree _ _ _ _ valid).mpr (same ▸ truth)))
  · intro h p marks root
    exact h (p 0) ((roots_agree _ _ _ _ ((correct p).mp marks)).mp ((holds_atom g.output _).mp root))

#print axioms total
#print axioms roots_agree
#print axioms binder_iff

end BMSBounds.HenkinGates

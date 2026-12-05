import HenkinSource

/-! Source-language comprehension suffices for the finite-index gate
    templates. Each externally fixed numerical operation has its own source
    graph. The object language need not define a uniform evaluator. -/
namespace BMSBounds.HenkinGateGraphs

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open BM4UpperIntrinsicQuantified (N S GateNames gateEnvironment)
open BM4GateProof.Arithmetic
open LiteralGates (Number SetTerm Address Atom)
open HenkinGates (D Sets mem address input)
open HenkinSource (Expansion Operations)

variable {J : Structure.{0,0,0,0} sig} {ex : Expansion J}

structure Graphs (ex : Expansion J) where
  pairTerm {B F : SortContext sig} : Number B F → Number B F → Number B F
  pair_read {B F} (η : Env J B F) (u v : Number B F) :
    (pairTerm u v).eval η = ex.push (u.eval η) (v.eval η)
  unary {B F : SortContext sig} (i : Nat) : Number B F → Number B F → Formula sig B F
  unary_arith {B F} (i : Nat) (u v : Number B F) : ArithMatrix (unary i u v)
  unary_read {B F} (i : Nat) (η : Env J B F) (u v : Number B F) :
    (unary i u v).satisfies η ↔ HenkinGates.index ex.machine i (u.eval η) = v.eval η

private abbrev newest : Number (N::B) F := .bvar .here
private abbrev prior : Number (N::N::B) F := .bvar (.there .here)
private abbrev lift (x : Term sig B F s) := x.weakenBound N

/-- The graph of one actual numerical address in the source language. -/
def addressGraph (g : Graphs ex) (a : Address F) {B} (t out : Number B F) : Formula sig B F :=
  match a with
  | .arg => .equal t out
  | .var v => .equal (.fvar v) out
  | .lit n => .equal (LiteralGates.numeral n) out
  | .index i b =>
    .existsE N (.conj (addressGraph g b (lift t) newest) (g.unary i newest (lift out)))
  | .pair a b =>
    .existsE N (.existsE N (.conj (addressGraph g a (lift (lift t)) prior)
      (.conj (addressGraph g b (lift (lift t)) newest) (.equal (g.pairTerm prior newest) (lift (lift out))))))

theorem graph_arithmetic (g : Graphs ex) (a : Address F) (t y : Number B F) : ArithMatrix (addressGraph g a t y) := by
  induction a generalizing B with
  | arg | var | lit => rfl
  | index i b ih => exact ⟨rfl,ih _ _,g.unary_arith _ _ _⟩
  | pair a b ha hb => exact ⟨rfl,rfl,ha _ _,hb _ _,rfl⟩

theorem graph_correct (g : Graphs ex) (a : Address F) (t y : Number B F) (η : Env J B F) :
    (addressGraph g a t y).satisfies η ↔ address (I := ex.machine) η.freeVal (t.eval η) a = y.eval η := by
  induction a generalizing B with
  | arg | var => rfl
  | lit n =>
    change (LiteralGates.numeral n).eval η = y.eval η ↔ HenkinGates.number ex.machine n = y.eval η
    rw [HenkinGates.eval_number, HenkinSource.numbers_agree]
  | index i b ih =>
    change (∃ u : D J, (addressGraph g b (lift t) newest).satisfies (η.pushBound u) ∧
      (g.unary i newest (lift y)).satisfies (η.pushBound u)) ↔ _
    simp only [ih, g.unary_read, Term.eval_weakenBound]
    change (∃ u : D J, address (I := ex.machine) η.freeVal (t.eval η) b = u ∧
      HenkinGates.index ex.machine i u = y.eval η) ↔ _
    simp [address]
  | pair a b ha hb =>
    change (∃ u v : D J, (addressGraph g a (lift (lift t)) prior).satisfies ((η.pushBound u).pushBound v) ∧
      (addressGraph g b (lift (lift t)) newest).satisfies ((η.pushBound u).pushBound v) ∧
      (g.pairTerm prior newest).eval ((η.pushBound u).pushBound v) = (lift (lift y)).eval ((η.pushBound u).pushBound v)) ↔ _
    simp only [ha,hb,g.pair_read,Term.eval_weakenBound]
    change (∃ u v : D J, address (I := ex.machine) η.freeVal (t.eval η) a = u ∧
      address (I := ex.machine) η.freeVal (t.eval η) b = v ∧ ex.push u v = y.eval η) ↔ _
    constructor
    · rintro ⟨_,_,rfl,rfl,eq⟩; exact eq
    · intro eq; exact ⟨_,_,rfl,rfl,eq⟩

private def membership (t : Number B F) (x : SetTerm B F) : Formula sig B F :=
  Formula.rel () (.cons t (.cons x .nil))

private def atomFormula (g : Graphs ex) (x : SetTerm B F) (t : Number B F) : Atom F → Formula sig B F
  | .falsum => .falsum
  | .equal a b => .existsE N (.conj (addressGraph g a (lift t) newest) (addressGraph g b (lift t) newest))
  | .member a s => .existsE N (.conj (addressGraph g a (lift t) newest)
      (membership newest (lift (s.elim x Term.fvar))))

private theorem atom_arithmetic (g : Graphs ex) (x : SetTerm B F) (t : Number B F) (a : Atom F) :
    ArithMatrix (atomFormula g x t a) := by
  cases a with
  | falsum => trivial
  | equal => exact ⟨rfl,graph_arithmetic ..,graph_arithmetic ..⟩
  | member => exact ⟨rfl,graph_arithmetic ..,trivial⟩

private theorem atom_correct (g : Graphs ex) (x : SetTerm B F) (t : Number B F) (a : Atom F) (η : Env J B F) :
    (atomFormula g x t a).satisfies η ↔ input (I := ex.machine) η.freeVal (x.eval η) a (t.eval η) := by
  cases a with
  | falsum => rfl
  | equal a b =>
    simp only [atomFormula, Formula.satisfies, graph_correct, Term.eval_weakenBound]
    change (∃ u : D J, address (I := ex.machine) η.freeVal (t.eval η) a = u ∧
      address (I := ex.machine) η.freeVal (t.eval η) b = u) ↔ _
    simp [input,eq_comm]
  | member a s =>
    simp only [atomFormula, Formula.satisfies, graph_correct, Term.eval_weakenBound]
    change (∃ u : D J, address (I := ex.machine) η.freeVal (t.eval η) a = u ∧
      mem J ((lift (s.elim x Term.fvar)).eval (η.pushBound u)) u) ↔ _
    simp only [lift,Term.eval_weakenBound,exists_eq_left']
    cases s <;> rfl

private def wireFormula (g : Graphs ex) (x : SetTerm B F) (r : Fin k → SetTerm B F) (t : Number B F) :
    Wire (Atom F) k → Formula sig B F
  | .input a => atomFormula g x t a
  | .reg i => membership t (r i)

private theorem wire_arithmetic (g : Graphs ex) (x : SetTerm B F) (r : Fin k → SetTerm B F)
    (t : Number B F) (w : Wire (Atom F) k) : ArithMatrix (wireFormula g x r t w) := by
  cases w with
  | input => exact atom_arithmetic ..
  | reg => trivial

private theorem wire_correct (g : Graphs ex) (x : SetTerm B F) (r : Fin k → SetTerm B F)
    (t : Number B F) (w : Wire (Atom F) k) (η : Env J B F) :
    (wireFormula g x r t w).satisfies η ↔
      w.readAt (input (I := ex.machine) η.freeVal (x.eval η)) (fun l => mem J ((r l).eval η)) (t.eval η) := by
  cases w with
  | input => exact atom_correct ..
  | reg => rfl

private abbrev Args (B : SortContext sig) (k : Nat) := N :: N :: (List.replicate (k+1) S ++ B)
private def slot (B : SortContext sig) (k : Nat) (i : Fin (k+1)) : SetTerm (Args B k) F :=
  .bvar (.there (.there (LiteralGates.setVar B (k+1) i)))

private def operand (g : Graphs ex) (w : Wire (Atom F) k) (ext : Bool) : Formula sig (Args B k) F :=
  wireFormula g (slot B k 0) (fun i => slot B k i.succ) (if ext then g.pairTerm prior newest else prior) w

private def conjunction (g : Graphs ex) : Gate (Atom F) k → Formula sig (Args B k) F
  | .nand a b => .conj (operand g a false) (operand g b false)
  | .allNeg a => .conj (operand g a true) (operand g a true)

private theorem conj_arithmetic (g : Graphs ex) (op : Gate (Atom F) k) : ArithMatrix (conjunction (B := B) g op) := by
  cases op <;> exact ⟨wire_arithmetic ..,wire_arithmetic ..⟩

private theorem operand_correct (g : Graphs ex) (w : Wire (Atom F) k) (ext : Bool)
    (η : Env J B F) (p : GateNames J k) (t v : D J) :
    (operand (B := B) g w ext).satisfies (((gateEnvironment η (k+1) p).pushBound t).pushBound v) ↔
      w.readAt (input (I := ex.machine) η.freeVal (p 0)) (fun i => mem J (p i.succ))
        (if ext then ex.push t v else t) := by
  rw [operand,wire_correct]
  change w.readAt (input (I := ex.machine) (gateEnvironment η (k+1) p).freeVal
    ((gateEnvironment η (k+1) p).boundVal (LiteralGates.setVar B (k+1) 0)))
    (fun i => mem J ((gateEnvironment η (k+1) p).boundVal (LiteralGates.setVar B (k+1) i.succ))) _ ↔ _
  rw [HenkinGates.free_lookup,HenkinGates.set_lookup]
  simp only [HenkinGates.set_lookup]
  cases ext with
  | false => rfl
  | true => simp only [if_true,g.pair_read]; rfl

/-- Only source-language arithmetic comprehension is used. Every register's
    defining formula contains finitely many externally fixed unary graphs. -/
theorem closure (g : Graphs ex) (comp : HenkinGates.ArithmeticComprehension J) :
    HenkinGates.GateClosure ex.machine := by
  intro B F k op η x regs
  let original : Env J B F := ⟨η.boundVal,η.freeVal⟩
  let p : GateNames J k := Fin.cases x regs
  let gate : Formula sig (N :: (List.replicate (k+1) S ++ B)) F := .forallE N (.neg (conjunction g op))
  obtain ⟨out,ok⟩ := comp gate ⟨rfl,conj_arithmetic g op⟩ (gateEnvironment original _ p)
  refine ⟨out,funext fun t => propext ((ok t).trans ?_)⟩
  change (∀ v : D J, ¬(conjunction g op).satisfies (((gateEnvironment original (k+1) p).pushBound t).pushBound v)) ↔ _
  cases op <;> simp only [conjunction, Formula.satisfies, operand_correct, Bool.false_eq_true, if_false, if_true,
    Gate.readAt] <;> rfl

#print axioms closure

def leftVar (F : SortContext sig) : {B : SortContext sig} → Variable B s → Variable (B++F) s
  | _, .here => .here
  | _, .there v => .there (leftVar F v)

def rightVar (B : SortContext sig) (v : Variable F s) : Variable (B++F) s :=
  match B with
  | [] => v
  | _ :: tail => .there (rightVar tail v)

def appendAssignment : (B : SortContext sig) → Assignment J B → Assignment J F → Assignment J (B++F)
  | [], _, free => fun v => free v
  | _ :: tail, bound, free =>
    Assignment.push (bound .here) (appendAssignment tail (fun v => bound (.there v)) free)

theorem left_read (b : Assignment J B) (f : Assignment J F) (v : Variable B s) :
    appendAssignment B b f (leftVar F v) = b v := by
  induction v with
  | here => rfl
  | there v ih => exact ih _

theorem right_read (b : Assignment J B) (f : Assignment J F) (v : Variable F s) :
    appendAssignment B b f (rightVar B v) = f v := by
  induction B with
  | nil => rfl
  | cons _ _ ih => exact ih _

private def flatten (η : Env J B F) : Env J [] (B++F) := ⟨Assignment.empty, appendAssignment B η.boundVal η.freeVal⟩
private def openArgs (B F : SortContext sig) : Substitution sig (N::B) F [] (N::(B++F)) :=
  .map (fun v => match v with
    | .here => .fvar .here
    | .there t => .fvar (.there (leftVar F t)))
    (fun v => .fvar (.there (rightVar B v)))

private theorem open_read (η : Env J B F) (n : D J) :
    ((flatten η).pushFree n).pullback (openArgs B F) = η.pushBound n := by
  apply Env.ext
  · intro s v
    cases v with
    | here => rfl
    | there w => exact left_read η.boundVal η.freeVal w
  · intro s v
    exact right_read η.boundVal η.freeVal v

theorem substitute_arith (a : Formula sig B F) (h : ArithMatrix a) (σ : Substitution sig B F C G) :
    ArithMatrix (a.substitute σ) := by
  induction a generalizing C G with
  | truth | falsum => cases σ <;> trivial
  | rel => cases σ <;> trivial
  | equal => cases σ <;> exact h
  | neg a ih => cases σ with | id => exact h | map u v => exact ih h (.map u v)
  | conj a b ih jh | disj a b ih jh | imp a b ih jh | iff a b ih jh =>
    cases σ with | id => exact h | map u v => exact ⟨ih h.1 (.map u v), jh h.2 (.map u v)⟩
  | forallE s a ih | existsE s a ih =>
    cases σ with | id => exact h | map u v => exact ⟨h.1, ih h.2 (Substitution.liftBound s (.map u v))⟩

/-- The model of the actual fragment supplies the required source
    comprehension, including all bound and free parameters of a gate. -/
theorem comprehension_of_model {n : Nat} (model : Theory.Models J (theory n)) :
    HenkinGates.ArithmeticComprehension J := by
  intro B F a arith η
  let b := a.substitute (openArgs B F)
  have ok : ArithMatrix b := substitute_arith a arith _
  have ax := model _ (theory.comprehension b (Prefix.matrix ok))
  obtain ⟨Y,read⟩ := Z2BM4.DiagramColumns.comprehension_read b ax (flatten η)
  refine ⟨Y,fun t => (read t).trans ?_⟩
  change (a.substitute (openArgs B F)).satisfies ((flatten η).pushFree t) ↔ _
  rw [Formula.satisfies_substitute,open_read]

theorem closure_of_model {n : Nat} (model : Theory.Models J (theory n)) (g : Graphs ex) :
    HenkinGates.GateClosure ex.machine := closure g (comprehension_of_model model)

#print axioms closure_of_model
end BMSBounds.HenkinGateGraphs

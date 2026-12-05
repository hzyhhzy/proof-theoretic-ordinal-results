import Fragment
import GateAudit

/-! Interpretation of the arithmetical part of the *source* comprehension
schema by the numerical gates used in the bounded machine. Pairing and its two
projections belong to the number domain of the model. The proof therefore also
works for nonstandard assignments. -/
namespace BMSBounds.ArithmeticMatrix

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Item1StructuralExample (SortName)
open BM4GateProof.Arithmetic

structure Coding (D : Type) where
  push : D → D → D
  previous : D → D
  last : D → D
  previous_push : ∀ a b, previous (push a b) = a
  last_push : ∀ a b, last (push a b) = b

def natCoding : Coding Nat where
  push := Nat.pair
  previous := fun a => a.unpair.1
  last := fun a => a.unpair.2
  previous_push := fun a b => by simp
  last_push := fun a b => by simp

variable {M : Structure.{0,0,0,0} sig}
private abbrev D (M : Structure.{0,0,0,0} sig) := M.Carrier SortName.num
private abbrev Assignment (M : Structure.{0,0,0,0} sig) (B F : SortContext sig) :=
  D M → Env M B F

/-- Each input reads a single syntactic atom in its current assignment. -/
inductive Input (M : Structure.{0,0,0,0} sig) where
  | truthValue (bit : Bool)
  | equality {B F} (x y : FirstOrder.Term sig B F SortName.num) (η : Assignment M B F)
  | membership {B F} (terms : Arguments sig B F [SortName.num, SortName.set]) (η : Assignment M B F)

def Input.read : Input M → D M → Prop
  | .truthValue bit, _ => bit = true
  | .equality x y η, t => x.eval (η t) = y.eval (η t)
  | .membership terms η, t => M.relInterp () (terms.eval (η t))

private def extend (c : Coding (D M)) (η : Assignment M B F) :
    Assignment M (SortName.num :: B) F := fun t =>
  (η (c.previous t)).pushBound (c.last t)

private def inv (p : Expr A) := Expr.nand p p
private def andGate (p q : Expr A) := inv (.nand p q)
private def orGate (p q : Expr A) := Expr.nand (inv p) (inv q)
private def impliesGate (p q : Expr A) := Expr.nand p (inv q)

private theorem nandAnd (p q : Prop) :
    (¬(¬(p ∧ q) ∧ ¬(p ∧ q))) ↔ p ∧ q := by tauto
private theorem nandOr (p q : Prop) :
    (¬(¬(p ∧ p) ∧ ¬(q ∧ q))) ↔ p ∨ q := by tauto
private theorem nandImp (p q : Prop) :
    (¬(p ∧ ¬(q ∧ q))) ↔ (p → q) := by tauto

/-- The translation is only used on arithmetical matrices. Unsupported
constructors get a dummy output so that the recursion stays purely syntactic. -/
def translate (c : Coding (D M)) : {B F : SortContext sig} →
    Formula sig B F → Assignment M B F → Expr (Input M)
  | _, _, .falsum, _ => .atom (.truthValue false)
  | _, _, .truth, _ => .atom (.truthValue true)
  | _, _, .rel () ts, η => .atom (.membership ts η)
  | _, _, .equal (sort := .num) x y, η => .atom (.equality x y η)
  | _, _, .equal (sort := .set) _ _, _ => .atom (.truthValue false)
  | _, _, .neg p, η => inv (translate c p η)
  | _, _, .conj p q, η => andGate (translate c p η) (translate c q η)
  | _, _, .disj p q, η => orGate (translate c p η) (translate c q η)
  | _, _, .imp p q, η => impliesGate (translate c p η) (translate c q η)
  | _, _, .iff p q, η =>
      let a := translate c p η
      let b := translate c q η
      andGate (impliesGate a b) (impliesGate b a)
  | _, _, .forallE .num p, η => .all (translate c p (extend c η))
  | _, _, .existsE .num p, η => inv (.all (inv (translate c p (extend c η))))
  | _, _, .forallE .set _, _ | _, _, .existsE .set _, _ => .atom (.truthValue false)

theorem translate_correct (c : Coding (D M)) (a : Formula sig B F)
    (arith : ArithMatrix a) (η : Assignment M B F) (t : D M) :
    (translate c a η).holds Input.read c.push t ↔ a.satisfies (η t) := by
  classical
  induction a generalizing t with
  | truth | falsum => simp [translate, Expr.holds, Input.read, Formula.satisfies]
  | rel r ts => cases r; rfl
  | @equal _ _ s x y => cases s with
    | num => rfl
    | set => cases arith
  | neg p ih => simp [translate, inv, Expr.holds, ih arith, Formula.satisfies]
  | conj p q ih jh => exact (nandAnd _ _).trans (and_congr (ih arith.1 η t) (jh arith.2 η t))
  | disj p q ih jh => exact (nandOr _ _).trans (or_congr (ih arith.1 η t) (jh arith.2 η t))
  | imp p q ih jh => exact (nandImp _ _).trans (imp_congr (ih arith.1 η t) (jh arith.2 η t))
  | iff p q ih jh =>
    exact (nandAnd _ _).trans ((and_congr (nandImp _ _) (nandImp _ _)).trans
      (iff_def.symm.trans (iff_congr (ih arith.1 η t) (jh arith.2 η t))))
  | forallE s p ih | existsE s p ih =>
    cases s with
    | set => cases arith.1
    | num =>
      simp only [translate, inv, Expr.holds, Formula.satisfies, and_self, ih arith.2,
        extend, c.previous_push, c.last_push] <;> simp

theorem compile_correct (c : Coding (D M)) (a : Formula sig B F) (arith : ArithMatrix a)
    (η : Assignment M B F) (t : D M) :
    let compiled := compile (translate c a η) 0
    compiled.output.readAt Input.read
      (compiled.program.run Input.read c.push Fin.elim0) t ↔ a.satisfies (η t) := by
  letI : Nonempty (D M) := M.nonempty _
  exact (BM4GateProof.Arithmetic.compile_correct _ 0 _ _ _ _).trans
    (translate_correct c a arith η t)

end BMSBounds.ArithmeticMatrix

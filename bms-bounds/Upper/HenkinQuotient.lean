import HenkinSource
import ProofSearch

/-! A machine expansion on the genuine numerical and set domains of a
    decided branch. Every standard operation index retains its branch value. -/
namespace BMSBounds.HenkinQuotient

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge ProofSearch
open ProofSearch.Arithmetic.Comparison (model)
open HenkinGates (D number index)

variable [ops : BM4Numeric.Palette] (b : AtomicBranch)

def numeral (i : Nat) : Quotient b.numberEquality := Quotient.mk _ (.numeral i)

theorem numeral_injective : Function.Injective (numeral b) := by
  intro i j h
  have eq : b.facts (.equal (.numeral i) (.numeral j)) := Quotient.exact h
  obtain ⟨v,s,ok⟩ := b.locallyRealizable [.equal (.numeral i) (.numeral j)] (by simpa using eq)
  exact ok _ (.head [])

/-- Only values outside the standard numeral image use the default. -/
noncomputable def expansion : HenkinSource.Expansion (model b) where
  push := b.pairValue
  applyIndex := fun u x => by
    classical
    exact if h : ∃ i, numeral b i = u then b.applyValue h.choose x else numeral b 0

theorem number_eq (h : GateCompiler.ArithmeticOperations ops) (i : Nat) :
    number (model b) i = numeral b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change b.applyValue 3 (b.pairValue (number (model b) i) (numeral b 1)) = numeral b (i+1)
    rw [ih]
    apply Quotient.sound
    apply b.consequence [] (.equal (.apply 3 (.pair (.numeral i) (.numeral 1))) (.numeral (i+1))) (by simp)
    intro v _ _
    change ops.applyIndex 3 (ops.pairCode i 1) = i+1
    rw [h.pair_eq,h.add]

theorem index_eq (h : GateCompiler.ArithmeticOperations ops) (i : Nat) (x : D (model b)) :
    index (expansion b).machine i x = b.applyValue i x := by
  classical
  change (expansion b).applyIndex (number (expansion b).machine i) x = _
  rw [HenkinSource.numbers_agree,number_eq b h]
  have existsIndex : ∃ j, numeral b j = numeral b i := ⟨i,rfl⟩
  change (dite (∃ j, numeral b j = numeral b i) (fun he => b.applyValue he.choose x)
    (fun _ => numeral b 0)) = b.applyValue i x
  exact (dif_pos existsIndex).trans (congrArg (fun j => b.applyValue j x)
    (numeral_injective b existsIndex.choose_spec))

theorem pair_eq (x y : D (model b)) : (expansion b).push x y = b.pairValue x y := rfl

theorem machine_number (h : GateCompiler.ArithmeticOperations ops) (i : Nat) :
    number (expansion b).machine i = Quotient.mk _ (.numeral i) :=
  (HenkinSource.numbers_agree _ _).trans (number_eq b h i)

theorem operations (h : GateCompiler.ArithmeticOperations ops) : HenkinSource.Operations (expansion b) where
  previous a c := by
    rw [index_eq b h]
    induction a using Quotient.inductionOn with | _ t =>
      induction c using Quotient.inductionOn with | _ u =>
        apply Quotient.sound
        apply b.consequence [] (.equal (.apply 1 (.pair t u)) t) (by simp)
        intro v _ _
        change ops.applyIndex 1 (ops.pairCode (t.eval v) (u.eval v)) = t.eval v
        rw [h.pair_eq,h.previous]
  last a c := by
    rw [index_eq b h]
    induction a using Quotient.inductionOn with | _ t =>
      induction c using Quotient.inductionOn with | _ u =>
        apply Quotient.sound
        apply b.consequence [] (.equal (.apply 2 (.pair t u)) u) (by simp)
        intro v _ _
        change ops.applyIndex 2 (ops.pairCode (t.eval v) (u.eval v)) = u.eval v
        rw [h.pair_eq,h.last]
  add a c := index_eq b h 3 _
  mul a c := index_eq b h 4 _
  succ a := by rw [number_eq b h]; rfl

#print axioms operations
end BMSBounds.HenkinQuotient

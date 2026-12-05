import Copying
import UpperBound
import ArithmeticMatrix
import GateTerminal
import FragmentLower
import FragmentSeeds
import FragmentRows
import PositiveTransfer
import CodedLabelSequences
import OneRowRank
import OrdinalPowerType
import BetaComprehension
import IteratedAccessible
import RealSubmodel
import TransitiveCodedUniverse
import HCOrdinalHeight
import ProjectiveGraphs
import BoundedTreeTruth
import DiagonalLastRow

/-! The finite-fragment upper bound and the remaining finite-chart
    criterion for the lower bound. -/
namespace BMSBounds

open YesMetaZFC.Logic.FirstOrder Item1IntrinsicSevenChallenger

/-- One object-level proof of the padded diagonal cut per external width. -/
def DiagonalDerivations (n h : Nat) : Prop :=
  ∀ t, Nonempty (HilbertDerivation (theory n) [] (sentence (diagonalFormula h t)))

/-- Every object-level proof of a minimum principle in the fragment admits
a fixed-cap program, with its own numerical operations and finite grade. -/
def ProgramExtraction (n v : Nat) : Prop :=
  ∀ p : FragmentPresentation n, Upper.CertifiedAt p.toPresentation v

theorem rowOrdinal_eq_rowLimit (h : Nat) : BM4PassiveRules.rowOrdinal h = rowLimit h :=
  (rowLimit_eq_seedRank h).symm

theorem lower_of_derivations {n h : Nat} (covers : DiagonalDerivations n h) :
    rowLimit h ≤ pto n :=
  rowLimit_le_pto_of_diagonal_proofs (fun t => Classical.choice (covers t))

theorem upper_of_extraction {n v : Nat} (wide : 2 ≤ v) (extract : ProgramExtraction n v) :
    pto n ≤ rowLimit v := by
  rw [← rowOrdinal_eq_rowLimit]
  exact Upper.iSup_le_rowOrdinal_of_certified (fun p : FragmentPresentation n => p.toPresentation)
    wide extract

/-- The terminal gate rules and the outer set-binder rules together extract
a bounded-width program from the given Hilbert proof. -/
theorem finite_extraction (n : Nat) (hn : 1 ≤ n) : ProgramExtraction n (n+1) := by
  apply NodeAssembly.extraction_of_leaves n hn
  intro o
  letI := ProofSearch.Arithmetic.palette o (ProofSearch.Arithmetic.Comparison.primitives o)
  exact GateTerminal.leaves
    (ProofSearch.Arithmetic.gate_operations o (ProofSearch.Arithmetic.Comparison.primitives o)) (by omega)

theorem pto_le_next_row (n : Nat) (hn : 1 ≤ n) : pto n ≤ rowLimit (n+1) :=
  upper_of_extraction (by omega) (finite_extraction n hn)

theorem aca_le_two_rows : pto 0 ≤ rowLimit 2 :=
  upper_of_extraction (Nat.le_refl 2) FiniteExtraction.certify_aca

theorem pi12_le_three_rows : pto 2 ≤ rowLimit 3 := pto_le_next_row 2 (by decide)

/-- An unconditional positive-row lower bound from one-row descent and
    ordinal exponentiation of recursive presentations in the first fragment. -/
theorem one_row_le_pto {n : Nat} (positive : 1 ≤ n) : rowLimit 1 ≤ pto n :=
  OneRowRank.one_row_le_epsilon.trans (OrdinalPowerType.epsilon_le_pto_one.trans (pto_mono positive))

theorem pi12_row_bounds : rowLimit 1 ≤ pto 2 ∧ pto 2 ≤ rowLimit 3 :=
  ⟨one_row_le_pto (by decide), pi12_le_three_rows⟩

theorem fragment_lt_full_bms (n : Nat) : pto n < Z2BM4.bm4Ordinal := by
  rw [← Z2BM4.z2_eq_bm4]
  cases n with
  | zero => exact aca_le_two_rows.trans_lt (rowLimit_lt_z2Ordinal 2)
  | succ n => exact (pto_le_next_row (n+1) (by omega)).trans_lt (rowLimit_lt_z2Ordinal _)

theorem finiteRowBounds_of_charts (n : Nat) (hn : 2 ≤ n)
    (charts : ∀ t, Nonempty (HilbertDerivation (theory n) [] (finiteChartSentence (n-1) t))) :
    rowLimit (n-1) ≤ pto n ∧ pto n ≤ rowLimit (n+1) :=
  ⟨rowLimit_le_pto_of_finiteChartDerivations (fun t => Classical.choice (charts t)), pto_le_next_row n (by omega)⟩

/-- Paper bounds, conditional on the two fragment-specific constructions.
Increasing the row limit on the upper side does not supply the lower proofs. -/
theorem finiteRowBounds_of_derivations_and_extraction (n : Nat) (hn : 2 ≤ n)
    (covers : DiagonalDerivations n (n-1)) (extract : ProgramExtraction n (n+1)) :
    rowLimit (n-1) ≤ pto n ∧ pto n ≤ rowLimit (n+1) :=
  ⟨lower_of_derivations covers, upper_of_extraction (by omega) extract⟩

/-- The original unrestricted compiler gives a finite row bound for each
individual fragment presentation, with a height depending on its proof. -/
theorem exists_row_bound_for_presentation {n} (p : FragmentPresentation n) :
    ∃ h : Nat, Ordinal.type p.toPresentation.lt < rowLimit h := by
  exact ⟨_, (Upper.type_lt_rowOrdinal_proofCap p.toPresentation).trans_eq
    (rowOrdinal_eq_rowLimit _)⟩

#print axioms finiteRowBounds_of_derivations_and_extraction
#print axioms exists_row_bound_for_presentation
#print axioms pto_le_next_row
#print axioms pi12_le_three_rows
#print axioms pi12_row_bounds
#print axioms aca_le_two_rows
#print axioms fragment_lt_full_bms
#print axioms finiteRowBounds_of_charts
#print axioms ArithmeticMatrix.compile_correct
#print axioms Copying.rowLimit_le_pto_of_label_cliques
#print axioms rowLimit_zero_le_pto

end BMSBounds

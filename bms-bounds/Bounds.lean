import MatrixCut
import Cofinality
import Forest
import ACA
import Ramified
import SeedIndependence
import Copying
import FiniteRowUpper
import ArithmeticMatrix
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

/-! Exact calibration of the comprehension fragments by generated BM4 row limits.
The main theorem is `pto_eq_rowLimit` in `Forest`. We also retain the earlier bounds. -/
namespace BMSBounds

open YesMetaZFC.Logic.FirstOrder Item1IntrinsicSevenChallenger

/-- One object-level proof of the padded diagonal cut per external width. -/
def DiagonalDerivations (n h : Nat) : Prop :=
  ∀ t, Nonempty (HilbertDerivation (theory n) [] (sentence (diagonalFormula h t)))

theorem lower_of_derivations {n h : Nat} (covers : DiagonalDerivations n h) :
    rowLimit h ≤ pto n :=
  rowLimit_le_pto_of_diagonal_proofs (fun t => Classical.choice (covers t))

/-- An unconditional positive-row lower bound from one-row descent and
    ordinal exponentiation of recursive presentations in the first fragment. -/
theorem one_row_le_pto {n : Nat} (positive : 1 ≤ n) : rowLimit 1 ≤ pto n :=
  OneRowRank.one_row_le_epsilon.trans (OrdinalPowerType.epsilon_le_pto_one.trans (pto_mono positive))

theorem pi12_row_bounds : rowLimit 1 ≤ pto 2 ∧ pto 2 ≤ rowLimit 3 :=
  ⟨one_row_le_pto (by decide), pi12_le_three_rows⟩

/-- The lower endpoint holds for every natural index. Level zero
only uses the order type of the generated zero-row order. -/
theorem rowLimit_le_pto (n : Nat) : rowLimit n ≤ pto n := by
  match n with
  | 0 => exact rowLimit_zero_le_pto 0
  | 1 => exact one_row_le_pto le_rfl
  | d+2 =>
    exact rowLimit_le_pto_of_finite_reflection (d+2) (by omega) (fixedReflection _ (by omega))

/-- The original interval, indexed by the comprehension fragment.
See `pto_eq_rowLimit` for the exact value. -/
theorem finiteRowBounds (n : Nat) (hn : 1 ≤ n) :
    rowLimit n ≤ pto n ∧ pto n ≤ rowLimit (n+1) :=
  ⟨rowLimit_le_pto n,pto_le_next_row n hn⟩

/-- The original interval, indexed by the number of rows.
See `rowLimit_succ_eq_pto` for the exact value. -/
theorem rowLimitBounds (n : Nat) (hn : 2 ≤ n) :
    pto (n-1) ≤ rowLimit n ∧ rowLimit n ≤ pto n := by
  have lo := pto_le_next_row (n-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at lo
  exact ⟨lo,rowLimit_le_pto n⟩

/-- A consequence of the original interval. See `rowLimit_lt_pto_all` for strictness
at the very same fragment. -/
theorem rowLimit_lt_next_pto (n : Nat) : rowLimit n < pto (n+1) :=
  (rowLimit_strictMono (Nat.lt_succ_self n)).trans_le (rowLimit_le_pto _)

theorem pi12_tight_row_bounds : rowLimit 2 ≤ pto 2 ∧ pto 2 ≤ rowLimit 3 :=
  finiteRowBounds 2 (by decide)

theorem three_row_bounds : pto 2 ≤ rowLimit 3 ∧ rowLimit 3 ≤ pto 3 :=
  rowLimitBounds 3 (by decide)

/-- One-row interval, using finite relative reflection on the lower side. -/
theorem finiteRowBounds_of_reflection (n : Nat) (hn : 1 ≤ n)
    (refl : ColumnDescent.FragmentReflection n) :
    rowLimit n ≤ pto n ∧ pto n ≤ rowLimit (n+1) :=
  ⟨rowLimit_le_pto_of_reflection n hn refl, pto_le_next_row n hn⟩

theorem finiteRowBounds_of_finite_reflection (n : Nat) (hn : 1 ≤ n)
    (a : FixedReflection n) : rowLimit n ≤ pto n ∧ pto n ≤ rowLimit (n+1) :=
  finiteRowBounds_of_reflection n hn a.fragment

/-- The model-theoretic hypothesis uses only the two-sorted syntax
of the fragment and ordinary ACA₀ models, with no BM4 condition. -/
theorem finiteRowBounds_of_beta_chains (n : Nat) (hn : 1 ≤ n)
    (a : BetaReflection n) : rowLimit n ≤ pto n ∧ pto n ≤ rowLimit (n+1) :=
  finiteRowBounds_of_finite_reflection n hn a.fixed

/-- Order the same inequalities around the limit of *all* matrices
of the given height. -/
theorem rowLimitBounds_of_beta_chains (n : Nat) (hn : 2 ≤ n)
    (a : BetaReflection n) : pto (n-1) ≤ rowLimit n ∧ rowLimit n ≤ pto n := by
  have lo := pto_le_next_row (n-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at lo
  exact ⟨lo,rowLimit_le_pto_of_beta_chains n (by omega) a⟩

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

#print axioms rowLimit_le_pto
#print axioms finiteRowBounds
#print axioms rowLimitBounds
#print axioms rowLimit_lt_next_pto
#print axioms pi12_tight_row_bounds
#print axioms three_row_bounds
#print axioms finiteRowBounds_of_derivations_and_extraction
#print axioms finiteRowBounds_of_reflection
#print axioms finiteRowBounds_of_finite_reflection
#print axioms finiteRowBounds_of_beta_chains
#print axioms rowLimitBounds_of_beta_chains
#print axioms pi12_row_bounds
#print axioms finiteRowBounds_of_charts
#print axioms ArithmeticMatrix.compile_correct
#print axioms Copying.rowLimit_le_pto_of_label_cliques
#print axioms rowLimit_zero_le_pto

end BMSBounds

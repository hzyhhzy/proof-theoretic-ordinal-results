import ACA
import Forest.Pullback
import Ramified
import Ramified.First
import FiniteRowUpper

/-! Exact calibration of the projective comprehension fragments by
generated BM4 row limits. The lower bound uses the first physical row
as a forest and the remaining rows as pointers into a path. At zero
there are no pointer rows and ACA₀ suffices for each fixed spine. -/

namespace BMSBounds

/-- At level one use simultaneous search. Higher levels use the
ramified construction. -/
theorem positive_reflection (n : ℕ) (hn : 1 ≤ n) : FixedReflection n := by
  rcases Nat.eq_or_lt_of_le hn with e | lt
  · subst n
    exact first_fixedReflection
  exact fixedReflection n lt

/-- The original relative-reflection scheme suffices for one *more*
row of matrices, with no increase in the comprehension index. -/
theorem next_row_le_pto_of_reflection (n : ℕ) (hn : 1 ≤ n)
    (ref : FixedReflection n) : rowLimit (n+1) ≤ pto n :=
  Forest.Uniform.next_row_le hn ref

/-- A separate strict lower bound for each external diagonal width. -/
theorem next_diagonal_lt_pto (n t : ℕ) (hn : 1 ≤ n) :
    matrixRank (diagonal (n+1) t) < pto n :=
  Forest.Uniform.diagonal_lt (by omega) (positive_reflection n hn) t

/-- The full next row limit is the proof-theoretic ordinal. -/
theorem pto_eq_next_row (n : ℕ) (hn : 1 ≤ n) : pto n = rowLimit (n+1) :=
  le_antisymm (pto_le_next_row n (by omega))
    (next_row_le_pto_of_reflection n (by omega) (positive_reflection n hn))

theorem pi11_eq_two_rows : pto 1 = rowLimit 2 := pto_eq_next_row 1 le_rfl

theorem pi12_eq_three_rows : pto 2 = rowLimit 3 := pto_eq_next_row 2 (by decide)

theorem pi13_eq_four_rows : pto 3 = rowLimit 4 := pto_eq_next_row 3 (by decide)

theorem row_eq_previous_pto (h : ℕ) (hh : 2 ≤ h) : rowLimit h = pto (h-1) := by
  rw [pto_eq_next_row (h-1) (by omega),Nat.sub_add_cancel (by omega)]

theorem pto_strict_at (n : ℕ) (hn : 1 ≤ n) : pto n < pto (n+1) := by
  rw [pto_eq_next_row n hn,pto_eq_next_row (n+1) (by omega)]
  exact rowLimit_strictMono (Nat.lt_succ_self _)

theorem rowLimit_lt_pto (n : ℕ) (hn : 1 ≤ n) : rowLimit n < pto n :=
  (rowLimit_strictMono (Nat.lt_succ_self _)).trans_eq (pto_eq_next_row n hn).symm

theorem rowLimit_le_pto_iff (h n : ℕ) (hn : 1 ≤ n) : rowLimit h ≤ pto n ↔ h ≤ n+1 := by
  rw [pto_eq_next_row n hn,rowLimit_strictMono.le_iff_le]

theorem pto_le_rowLimit_iff (n h : ℕ) (hn : 1 ≤ n) : pto n ≤ rowLimit h ↔ n+1 ≤ h := by
  rw [pto_eq_next_row n hn,rowLimit_strictMono.le_iff_le]

/-- The same formula holds at every natural index, including ACA₀. -/
theorem pto_eq_rowLimit (n : ℕ) : pto n = rowLimit (n+1) := by
  cases n with
  | zero => exact aca_eq_one_row
  | succ m => exact pto_eq_next_row (m+1) (by omega)

theorem rowLimit_succ_eq_pto (n : ℕ) : rowLimit (n+1) = pto n :=
  (pto_eq_rowLimit n).symm

theorem pto_strictMono : StrictMono pto := by
  intro n m h
  rw [pto_eq_rowLimit n,pto_eq_rowLimit m]
  exact rowLimit_strictMono (Nat.succ_lt_succ h)

theorem rowLimit_lt_pto_all (n : ℕ) : rowLimit n < pto n :=
  (rowLimit_strictMono (Nat.lt_succ_self _)).trans_eq (pto_eq_rowLimit n).symm

theorem rowLimit_le_pto_iff_all (h n : ℕ) : rowLimit h ≤ pto n ↔ h ≤ n+1 := by
  rw [pto_eq_rowLimit n,rowLimit_strictMono.le_iff_le]

theorem pto_le_rowLimit_iff_all (n h : ℕ) : pto n ≤ rowLimit h ↔ n+1 ≤ h := by
  rw [pto_eq_rowLimit n,rowLimit_strictMono.le_iff_le]

theorem pto_eq_rowLimit_iff (n h : ℕ) : pto n = rowLimit h ↔ n+1 = h := by
  rw [pto_eq_rowLimit n,rowLimit_strictMono.injective.eq_iff]

section
open YesMetaZFC.BMS StabilityFrame Z2BM4
attribute [local instance] generatedDescentWellOrder

/-- The first excluded seed has exactly the ordinal of the fragment. -/
theorem pto_eq_seedRank (n : ℕ) :
    pto n = matrixRank (Item1Reduction.Oracle.seedMatrix (n+2)) :=
  (pto_eq_rowLimit n).trans (rowLimit_eq_seedRank (n+1))

/-- This classifies ranks of generated matrices, independently of the
choice of an arithmetic formula presenting a given initial segment. -/
theorem matrixRank_lt_pto_iff (n : ℕ) (a : GeneratedArray) :
    matrixRank a < pto n ↔ HeightDescent.height_l a.val ≤ n+1 := by
  rw [pto_eq_seedRank n]
  exact (Ordinal.typein_lt_typein _).trans (rows_iff_below_seed _ _).symm

theorem matrixRank_eq_pto_iff (n : ℕ) (a : GeneratedArray) :
    matrixRank a = pto n ↔ a = Item1Reduction.Oracle.seedMatrix (n+2) := by
  rw [pto_eq_seedRank n]
  exact Ordinal.typein_inj _

theorem next_diagonal_lt_pto_all (n t : ℕ) :
    matrixRank (diagonal (n+1) t) < pto n :=
  (matrixRank_lt_pto_iff n _).mpr (diagonal_height _ _)

end

#print axioms pto_eq_rowLimit
#print axioms rowLimit_succ_eq_pto
#print axioms pto_strictMono
#print axioms rowLimit_lt_pto_all
#print axioms rowLimit_le_pto_iff_all
#print axioms pto_le_rowLimit_iff_all
#print axioms pto_eq_rowLimit_iff
#print axioms pto_eq_seedRank
#print axioms matrixRank_lt_pto_iff
#print axioms matrixRank_eq_pto_iff
#print axioms next_diagonal_lt_pto_all
#print axioms positive_reflection
#print axioms rowLimit_lt_pto
#print axioms rowLimit_le_pto_iff
#print axioms pto_le_rowLimit_iff
#print axioms pi11_eq_two_rows
#print axioms next_diagonal_lt_pto
#print axioms pto_eq_next_row
#print axioms pi12_eq_three_rows
#print axioms pi13_eq_four_rows
#print axioms row_eq_previous_pto
#print axioms pto_strict_at

end BMSBounds

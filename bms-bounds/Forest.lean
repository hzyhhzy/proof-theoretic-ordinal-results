import Forest.Pullback
import Ramified
import Ramified.First
import FiniteRowUpper

/-! Exact calibration of the projective comprehension fragments by
generated BM4 row limits. The lower bound uses the first physical row
as a forest and the remaining rows as pointers into a path. -/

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

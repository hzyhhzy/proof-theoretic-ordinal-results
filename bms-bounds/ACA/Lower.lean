import OneRowRank.Exact
import Forest.OneRow

/-! The one-row diagonals realize all finite towers in the arithmetic fragment. -/

namespace BMSBounds.ACA
open Ordinal

theorem tower_lt_aca (t : ℕ) :
    (fun x : Ordinal.{0} => omega0^x)^[t+1] 0 < pto 0 := by
  rw [← OneRowRank.diagonal_rank]
  exact Forest.Uniform.one_diagonal_lt t

theorem epsilon_le_aca : epsilon 0 ≤ pto 0 :=
  OneRowRank.epsilon_le_one_row.trans Forest.Uniform.one_row_le_aca

#print axioms tower_lt_aca
#print axioms epsilon_le_aca

end BMSBounds.ACA

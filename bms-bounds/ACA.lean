import ACA.Lower
import ACA.Countermodel

/-! The arithmetic fragment and the first generated row limit. -/

namespace BMSBounds

theorem aca_eq_epsilon : pto 0 = Ordinal.epsilon 0 :=
  le_antisymm ACA.aca_le_epsilon ACA.epsilon_le_aca

theorem aca_eq_one_row : pto 0 = rowLimit 1 :=
  aca_eq_epsilon.trans OneRowRank.one_row_eq_epsilon.symm

#print axioms aca_eq_epsilon
#print axioms aca_eq_one_row

end BMSBounds

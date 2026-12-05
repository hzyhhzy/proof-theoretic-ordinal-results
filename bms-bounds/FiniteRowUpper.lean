import GateTerminal
import RowLimit

/-! The proof-theoretic ordinal of the `n`th comprehension fragment is at most
    the order type of generated BM4 matrices with at most `n + 1` rows (`n ≥ 1`). -/
namespace BMSBounds

/-- Every object-level proof of a minimum principle in the fragment admits
a fixed-cap program, with its own numerical operations and finite grade. -/
def ProgramExtraction (n v : Nat) : Prop :=
  ∀ p : FragmentPresentation n, Upper.CertifiedAt p.toPresentation v

theorem rowOrdinal_eq_rowLimit (h : Nat) : BM4PassiveRules.rowOrdinal h = rowLimit h :=
  (rowLimit_eq_seedRank h).symm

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

theorem fragment_lt_full_bms (n : Nat) : pto n < Z2BM4.bm4Ordinal := by
  rw [← Z2BM4.z2_eq_bm4]
  cases n with
  | zero => exact aca_le_two_rows.trans_lt (rowLimit_lt_z2Ordinal 2)
  | succ n => exact (pto_le_next_row (n+1) (by omega)).trans_lt (rowLimit_lt_z2Ordinal _)

/-- The original unrestricted compiler gives a finite row bound for each
individual fragment presentation, with a height depending on its proof. -/
theorem exists_row_bound_for_presentation {n} (p : FragmentPresentation n) :
    ∃ h : Nat, Ordinal.type p.toPresentation.lt < rowLimit h := by
  exact ⟨_, (Upper.type_lt_rowOrdinal_proofCap p.toPresentation).trans_eq
    (rowOrdinal_eq_rowLimit _)⟩

#print axioms pto_le_next_row
#print axioms pi12_le_three_rows
#print axioms aca_le_two_rows
#print axioms fragment_lt_full_bms
#print axioms exists_row_bound_for_presentation

end BMSBounds

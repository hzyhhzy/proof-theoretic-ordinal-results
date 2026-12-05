import Copying
import UpperBound
import ArithmeticMatrix

/-! The finite-fragment comparison. Both project-specific proof obligations
are in the type of the main declaration. -/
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
#print axioms ArithmeticMatrix.compile_correct
#print axioms Copying.rowLimit_le_pto_of_label_cliques
#print axioms rowLimit_zero_le_pto

end BMSBounds

import Forest
import Primitive.Comparison

/-! Restricting the standard comparisons to primitive recursive relations
does not change any of the suprema. The object-language proofs are still
finite Hilbert derivations for the particular arithmetic formulas. -/

namespace BMSBounds

open Z2BM4

/-- A proof with an additional external certificate for the actual
binary relation on the standard naturals. -/
abbrev PrimitivePresentation (n : ℕ) :=
  {p : FragmentPresentation n // PrimrecRel p.toPresentation.lt}

noncomputable def primitivePto (n : ℕ) : Ordinal.{0} :=
  ⨆ p : PrimitivePresentation n, Ordinal.type p.1.toPresentation.lt

theorem primitivePto_le (n : ℕ) : primitivePto n ≤ pto n :=
  Ordinal.iSup_le fun p => presentation_le_pto p.1

namespace Primitive

open Primrec

theorem cut_pr {r : ℕ → ℕ → Prop} (hr : PrimrecRel r) (c : ℕ) : PrimrecRel (CutLT r c) := by
  have l := hr.comp (fst (α:=ℕ) (β:=ℕ)) (const c)
  have m := hr.comp (snd (α:=ℕ) (β:=ℕ)) (const c)
  exact (l.and (m.and (hr.comp fst snd))).or
    ((l.and m.not).or (l.not.and (m.not.and (nat_lt.comp fst snd))))

theorem fixed_pr (h : ℕ) : PrimrecRel (fixedHeightPresentation h).lt := by
  apply (padded_pr h).of_eq
  intro y x
  exact (CertifiedPresentation.Raw.standard h y x).symm

end Primitive

/-- Each diagonal proof is witnessed by a comparison that is
primitive recursive in the actual coding of this project. -/
theorem GuardedDiagonal.primitive {n h t : ℕ} (p : GuardedDiagonal n h t) :
    ∃ q : PrimitivePresentation n, matrixRank (diagonal h t) < Ordinal.type q.1.toPresentation.lt := by
  obtain ⟨g,a,u,e⟩ := p
  let f := guardedCutPresentation (fixedHeightPresentation h) (diagonalCode h t) g a u e
  have pr : PrimrecRel f.toPresentation.lt := by
    apply (Primitive.cut_pr (Primitive.fixed_pr h) (diagonalCode h t)).of_eq
    intro y x
    exact (guardedCut_standard _ _ _ u y x).symm
  exact ⟨⟨f,pr⟩,diagonalRank_lt_guardedCutType g a u e⟩

theorem next_guarded_diagonal (n t : ℕ) : GuardedDiagonal n (n+1) t := by
  cases n with
  | zero => exact Forest.Uniform.one_diagonal_guard t
  | succ m =>
    exact Forest.Uniform.diagonal_guard (by omega) (positive_reflection _ (by omega)) t

theorem primitivePto_eq_rowLimit (n : ℕ) : primitivePto n = rowLimit (n+1) := by
  refine le_antisymm ((primitivePto_le n).trans_eq (pto_eq_rowLimit n)) ?_
  rw [rowLimit_eq_iSup_diagonal]
  apply Ordinal.iSup_le
  intro t
  obtain ⟨q,v⟩ := (next_guarded_diagonal n t).primitive
  exact (Order.succ_le_iff.mpr v).trans
    (Ordinal.le_iSup (fun p : PrimitivePresentation n => Ordinal.type p.1.toPresentation.lt) q)

theorem primitivePto_eq_pto (n : ℕ) : primitivePto n = pto n :=
  (primitivePto_eq_rowLimit n).trans (pto_eq_rowLimit n).symm

#print axioms Primitive.fixed_pr
#print axioms GuardedDiagonal.primitive
#print axioms next_guarded_diagonal
#print axioms primitivePto_eq_rowLimit
#print axioms primitivePto_eq_pto

end BMSBounds

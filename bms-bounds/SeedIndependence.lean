import SeedPadding
import Forest

/-! The minimum principle below the seed of height n+2 is independent of fragment n. A guarded version is provable two fragments higher. -/

namespace BMSBounds.Segment
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramFormula (N S NT)
open DiagramColumns (Num Real member below)
open CertifiedPresentation (Binary Unary Rel Holds at₁ at₂ at₁_read at₂_read comparison_read)
open Item1IntrinsicSevenChallenger (sentence)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open FormalEndpoint (number)
variable {M : Structure.{0,0,0,0} sig} {n h t : Nat}

/-- Independence refers to actual finite Hilbert proofs of both polarities. -/
def Independent (n : Nat) (s : Sentence sig) :=
  (¬Nonempty (HilbertDerivation (theory n) [] s)) ∧
    ¬Nonempty (HilbertDerivation (theory n) [] (.neg s))

theorem forget_guard (g : (widthGuard h t).TrueIn M)
    (q : (sentence (guarded h t)).TrueIn M) : (sentence (segment h t)).TrueIn M :=
  (minimum_iff _).mpr (restrict ((minimum_iff _).mp q)
    (fun y x v => (guarded_read _ _ y x).mpr ⟨g,v⟩))

theorem under_guard (hm : Theory.Models M (theory h)) (hh : 2 ≤ h)
    (g : (widthGuard h t).TrueIn M) : (sentence (segment h t)).TrueIn M := by
  apply (padding hm h t).mpr
  cases h with
  | zero => omega
  | succ n =>
    have chain := (fixedReflection (n+1) hh).fragment M hm
    have s := ColumnDescent.supply_of_reflection hm (by omega : 1 ≤ n+1) chain t
    exact cutMinimumOfStops hm (rowActive (n+1)) (rowStep (n+1)) (diagonalCode (n+1) t)
      (CertifiedPresentation.Raw.arithmetic (n+1)) (fun a => ColumnDescent.stops hm g a s)

/-- Each external width has a separate derivation in the same fragment. -/
noncomputable def proof (h t : Nat) (hh : 2 ≤ h) :
    HilbertDerivation (theory h) [] (sentence (guarded h t)) :=
  fragmentDerive (by
    intro M hm
    apply (minimum_iff _).mpr
    by_cases g : (widthGuard h t).TrueIn M
    · exact restrict ((minimum_iff _).mp (under_guard hm hh g))
        (fun y x v => ((guarded_read _ _ y x).mp v).2)
    · rintro _ ⟨x,u⟩
      exact ⟨x,u,fun y v _ => g ((guarded_read _ _ y x).mp v).1⟩)

theorem strict_of_proof (d : HilbertDerivation (theory n) [] (sentence (guarded h t))) :
    matrixRank (diagonal h t) < pto n := by
  apply diagonalRank_lt_of_guard (widthGuard h t) (widthGuard_arithmetic h t)
    (widthGuard_standard h t)
  intro M hm g
  exact (padding hm h t).mp (forget_guard g (d.sound hm Env.empty))

theorem strict_of_plain (d : HilbertDerivation (theory n) [] (sentence (segment h t))) :
    matrixRank (diagonal h t) < pto n := by
  let k := fragmentDerive (n:=n) (s:=sentence (diagonalFormula h t))
    (fun _ hm => (padding hm h t).mp (d.sound hm Env.empty))
  exact (diagonalRank_lt_cutType k).trans_le (presentation_le_pto _)

theorem full_models (n : Nat) : Theory.Models fullModel (theory n) :=
  fun s v => fullModel_models s (theory_sub_z2 n v)

theorem no_refutation {s : Sentence sig} (v : s.TrueIn fullModel) (n : Nat) :
    ¬Nonempty (HilbertDerivation (theory n) [] (.neg s)) := by
  rintro ⟨d⟩
  exact (show ¬s.TrueIn fullModel from d.sound (full_models n) Env.empty) v

theorem independent_of_bound (hh : 2 ≤ h)
    (b : pto n ≤ matrixRank (diagonal h t)) :
    Independent n (sentence (segment h t)) ∧ Independent n (sentence (guarded h t)) := by
  have w : (sentence (guarded h t)).TrueIn fullModel :=
    (proof h t hh).sound (full_models h) Env.empty
  have u := forget_guard (widthGuard_standard h t) w
  exact ⟨⟨fun ⟨d⟩ => (strict_of_plain d).not_ge b,no_refutation u n⟩,
    ⟨fun ⟨d⟩ => (strict_of_proof d).not_ge b,no_refutation w n⟩⟩

/-- Every individual presentation lies strictly below the next row.
The supremum in the definition of pto need not inherit strictness. -/
theorem presentation_lt_next_row (hn : 1 ≤ n) (q : FragmentPresentation n) :
    Ordinal.type q.toPresentation.lt < rowLimit (n+1) :=
  (Upper.type_lt_rowOrdinal_of_certified q.toPresentation (by omega : 2 ≤ n+1)
    (finite_extraction n hn q)).trans_eq (rowOrdinal_eq_rowLimit _)

/-- Each individual proof yields a strict bound, including at level zero. -/
theorem presentation_lt_pto (q : FragmentPresentation n) :
    Ordinal.type q.toPresentation.lt < pto n := by
  cases n with
  | zero => rw [aca_eq_epsilon]; exact ACA.presentation_lt_epsilon q
  | succ m => rw [pto_eq_rowLimit]; exact presentation_lt_next_row (by omega) q

theorem seed_type_eq_pto (n : ℕ) : Ordinal.type (lt (n+2) 1) = pto n :=
  (seed_type (n+1)).trans (rowLimit_succ_eq_pto n)

/-- The strict cut at A_(n+2) has type β_(n+1). Both presentations
of its minimum principle are independent of T_n. -/
theorem independent (n : Nat) (hn : 1 ≤ n) :
    Independent n (sentence (segment (n+2) 1)) ∧
    Independent n (sentence (guarded (n+2) 1)) := by
  apply independent_of_bound (by omega)
  rw [FragmentSeeds.rank_diagonal_one (n+1)]
  exact pto_le_next_row n hn

/-- Uniform independence at the exact boundary, starting at A₂ for ACA₀. -/
theorem independent_all (n : Nat) :
    Independent n (sentence (segment (n+2) 1)) ∧
    Independent n (sentence (guarded (n+2) 1)) := by
  apply independent_of_bound (by omega)
  rw [FragmentSeeds.rank_diagonal_one (n+1)]
  exact (pto_eq_rowLimit n).le

theorem a2_independent :
    Independent 0 (sentence (segment 2 1)) ∧ Independent 0 (sentence (guarded 2 1)) :=
  independent_all 0

theorem a3_independent :
    Independent 1 (sentence (segment 3 1)) ∧ Independent 1 (sentence (guarded 3 1)) :=
  independent_all 1

theorem a4_independent :
    Independent 2 (sentence (segment 4 1)) ∧ Independent 2 (sentence (guarded 4 1)) :=
  independent 2 (by decide)

theorem a4_guarded_provable :
    Nonempty (HilbertDerivation (theory 4) [] (sentence (guarded 4 1))) :=
  ⟨proof 4 1 (by decide)⟩

#print axioms presentation_lt_pto
#print axioms seed_type_eq_pto
#print axioms independent_all
#print axioms a2_independent
#print axioms a3_independent
#print axioms presentation_lt_next_row
#print axioms proof
#print axioms independent
#print axioms a4_independent
#print axioms a4_guarded_provable

end BMSBounds.Segment

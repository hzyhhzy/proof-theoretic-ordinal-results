import OrdinalPowerLower
import OrdinalDigits
import Mathlib.SetTheory.Ordinal.Veblen

/-! Encoding the finite Cantor coefficients in actual numerical β-arrays
embeds the entire power of ω into the fragment presentation. -/
namespace BMSBounds.OrdinalPowerType

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open Ordinal OrdinalPowerLower StandardCertificateTrace

private noncomputable def span (f : Nat →₀ Nat) := f.support.sup Nat.succ

private def entries (f : Nat →₀ Nat) (n : Nat) : Fin (n+1) → Nat :=
  Fin.cases n (fun i => f i.val)

private noncomputable def encode (f : Nat →₀ Nat) : Nat := vector (entries f (span f))

private theorem encoded_entry (f : Nat →₀ Nat) (i : Fin (span f + 1)) :
    (encode f).beta i = entries f (span f) i :=
  (betaEntry _ _ _).mp ((vectorEntry _ i _).mpr rfl)

theorem encode_read (f : Nat →₀ Nat) (i : Nat) : coefficient (encode f) i = f i := by
  have len : (encode f).beta 0 = span f := encoded_entry f 0
  rw [coefficient,len]
  by_cases hi : i < span f
  · rw [if_pos hi]
    exact encoded_entry f (Fin.succ ⟨i,hi⟩)
  · rw [if_neg hi]
    by_contra ne
    have mem := Finsupp.mem_support_iff.mpr (Ne.symm ne)
    have le := Finset.le_sup (s:=f.support) (f:=Nat.succ) mem
    exact hi le

private theorem image_less (p : Presentation) {x y : Ordinal.{0}} (xy : x<y) (bound : y < omega0 ^ type p.lt) :
    interprets (formula p.formula) (encode (OrdinalDigits.indexed p.lt x)) (encode (OrdinalDigits.indexed p.lt y)) := by
  obtain ⟨w,lt,above⟩ := OrdinalDigits.indexed_difference p.lt xy bound
  apply (standard p _ _).mpr
  exact .inr ⟨w,by simpa only [encode_read] using lt,fun j h => by simpa only [encode_read] using above j h⟩

theorem orderType_of_formula (p : Presentation) (q : Presentation) (eq : q.formula = formula p.formula) :
    omega0 ^ type p.lt ≤ type q.lt := by
  let o := omega0 ^ type p.lt
  change o ≤ type q.lt; rw [← type_toType o]
  apply type_le_iff'.mpr
  refine ⟨RelEmbedding.ofMonotone (fun x : o.ToType => encode (OrdinalDigits.indexed p.lt (typein (α:=o.ToType) (·<·) x))) ?_⟩
  intro x y xy
  change interprets q.formula _ _
  rw [eq]
  exact image_less p ((typein_lt_typein _).mpr xy) (typein_lt_self _)

private theorem epsilon_le_of_power {n : Nat} (operation : FragmentPresentation n → FragmentPresentation n)
    (correct : ∀ p, (operation p).formula = formula p.formula) : epsilon 0 ≤ pto n := by
  rw [epsilon_zero_eq_nfp]
  apply nfp_le
  intro k
  let v := naturalPresentation n
  have stages (i : Nat) : (fun a : Ordinal.{0} => omega0 ^ a)^[i] 0 ≤
      type (operation^[i] v).toPresentation.lt := by
    induction i with
    | zero => exact zero_le
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact ((isNormal_opow one_lt_omega0).monotone ih).trans
        (orderType_of_formula _ _ (correct (operation^[i] v)))
  exact (stages k).trans (presentation_le_pto _)

theorem power_type_lower (p : FragmentPresentation 1) :
    omega0 ^ type p.toPresentation.lt ≤ type (power p).toPresentation.lt :=
  orderType_of_formula _ _ rfl

theorem epsilon_le_pto_one : epsilon 0 ≤ pto 1 :=
  epsilon_le_of_power power (fun _ => rfl)

#print axioms epsilon_le_pto_one
end BMSBounds.OrdinalPowerType

import ColumnDescent
import RelativeChains.Beta

/-! Applying ordinary relative β-model chains to generated BM4 row limits. -/

namespace BMSBounds
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open RelativeChains

/-- A concrete sufficient fragment of relative reflection. Its matrix
is arithmetical by `RelativeChains.finiteAr`. -/
def FixedReflection (n : Nat) :=
  ∀ M : Structure.{0,0,0,0} sig, Theory.Models M (theory n) → Reflection M n

/-- Finite relative β-model reflection with ordinary Σ¹ₙ formulas.
This is the model-existence input to the comparison. -/
def BetaReflection (n : Nat) :=
  ∀ M : Structure.{0,0,0,0} sig, Theory.Models M (theory n) → BetaChains M n

theorem BetaReflection.fixed {n : Nat} (a : BetaReflection n) : FixedReflection n :=
  fun M hm => reflection_of_beta hm (a M hm)

theorem FixedReflection.fragment {n : Nat} (a : FixedReflection n) :
    ColumnDescent.FragmentReflection n := fun M hm => ofReflection hm (a M hm)

theorem rowLimit_le_pto_of_finite_reflection (n : Nat) (hn : 1 ≤ n)
    (a : FixedReflection n) : rowLimit n ≤ pto n :=
  rowLimit_le_pto_of_reflection n hn a.fragment

theorem rowLimit_le_pto_of_beta_chains (n : Nat) (hn : 1 ≤ n)
    (a : BetaReflection n) : rowLimit n ≤ pto n :=
  rowLimit_le_pto_of_finite_reflection n hn a.fixed

theorem rowLimit_lt_next_pto_of_beta_chains (n : Nat) (a : BetaReflection (n+1)) :
    rowLimit n < pto (n+1) :=
  rowLimit_lt_next_pto_of_reflection n a.fixed.fragment

#print axioms BetaReflection.fixed
#print axioms FixedReflection.fragment
#print axioms rowLimit_le_pto_of_beta_chains
#print axioms rowLimit_lt_next_pto_of_beta_chains
end BMSBounds

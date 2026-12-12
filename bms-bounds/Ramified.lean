import Ramified.Chart.Supply
import RelativeChains

/-! Construction of fixed-length relative chains in arbitrary models of the original fragment. -/

namespace BMSBounds
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge

theorem finite_reflection_of_supply (d : Nat)
    (a : ∀ M : Structure.{0,0,0,0} sig, Theory.Models M (theory (d+2)) →
      Ramified.Supply M (d+2)) : FixedReflection (d+2) :=
  fun M hm => Ramified.reflect hm le_rfl (a M hm)

/-- No chain-existence or model-existence hypothesis is needed. -/
theorem fixedReflection (n : Nat) (hn : 2 ≤ n) : FixedReflection n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  exact finite_reflection_of_supply d fun _ hm => Ramified.Chart.supply hm (by omega) _

#print axioms finite_reflection_of_supply
#print axioms fixedReflection

end BMSBounds

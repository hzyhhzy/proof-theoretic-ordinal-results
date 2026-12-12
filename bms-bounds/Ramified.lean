import Ramified.Criterion
import RelativeChains

/-! A reduction of the same-height comparison to an internal construction
of a family of names. The choice argument and the descent argument are
both internal to models of the original fragment. -/

namespace BMSBounds
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge

theorem finite_reflection_of_supply (d : Nat)
    (a : ∀ M : Structure.{0,0,0,0} sig, Theory.Models M (theory (d+2)) →
      Ramified.Supply M (d+2)) : FixedReflection (d+2) :=
  fun M hm => Ramified.reflect hm le_rfl (a M hm)

#print axioms finite_reflection_of_supply

end BMSBounds

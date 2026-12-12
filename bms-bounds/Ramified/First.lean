import Ramified.First.Saturation
import RelativeChains

/-! The first comprehension level supplies fixed relative reflection by
simultaneous arithmetic search, without a second comprehension block. -/

namespace BMSBounds
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge

namespace Ramified.First
open ColumnDescent (Present bits owns Bits)
open RelativeChains (eligible)
variable {M : Structure.{0,0,0,0} sig} {n : Nat} {X Y : Bits M}

theorem model (hm : Theory.Models M (theory n)) (hn : 1 ≤ n)
    (cx : Present X) (cy : Present Y) :
    ∃ U, Present U ∧ eligible X U ∧ Correct X 1 Present U ∧ owns U Y := by
  obtain ⟨U,p,x,y,r⟩ := saturated hm hn cx cy
  have g := goodCode hm r (present_rich hm cx) x
  exact ⟨U,p,g.1,g.2,y⟩

theorem progress (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (cx : Present X) :
    Progress X 1 Present := by
  constructor
  · obtain ⟨U,p,e,c,_⟩ := model hm hn cx cx
    exact ⟨U,p,e,c⟩
  · rintro _ ⟨Y,y,r⟩
    obtain ⟨U,p,e,c,m⟩ := model hm hn cx y
    exact ⟨U,Y,p,e,c,m,r⟩

theorem reflection (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) :
    RelativeChains.Reflection M 1 := fun X =>
  (progress hm hn (show Present (bits X) from ⟨X,rfl⟩)).instanceAt hm (fun p => p)

end Ramified.First

theorem first_fixedReflection : FixedReflection 1 :=
  fun _ hm => Ramified.First.reflection hm le_rfl

#print axioms first_fixedReflection
end BMSBounds

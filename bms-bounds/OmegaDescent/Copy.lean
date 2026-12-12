import OmegaDescent.Test

/-! Preservation of the positive diagram. -/
namespace BMSBounds.OmegaDescent
open YesMetaZFC.BMS StabilityFrame

namespace Table
variable (t : Table) {H : Nat} {X : Real}

theorem reflect (p : t.Projects) (names : t.Names H) :
    FiniteReflectionPrinciple (t.frame H X) := by
  intro n m I
  let a := I.lowerBound
  let b := I.upperBound
  let f (i : Fin n) := (I.lower i).val
  let y (j : Fin m) := (I.upper j).val
  have ha : t.good a.val := a.property.1
  have hb : t.good b.val := b.property.1
  have cut : t.row I.level a.val b.val := I.lowerBound_stableLt_upperBound.2
  have far (i) : t.owns a.val (f i) := I.lower_lt_lowerBound i
  have fy (i j) : t.owns (y j) (f i) := by
    rcases I.lowerBound_le_upper j with lt|eq
    · exact t.passed p (I.upper j).property.1 (far i) lt
    · change t.owns (I.upper j).val (f i)
      rw [← eq]
      exact far i
  let q : Mask H I.level n m := {
      into := fun i j s => t.row s.val (f i) (y j)
      ord := fun i j => t.owns (y j) (y i)
      rel := fun i j s => t.row s.val (y i) (y j)
      up := fun j s => t.row s.val (y j) b.val }
  have atB : t.query q X f b.val :=
    ⟨y, I.upper_lt_upperBound,
      ⟨fun j => (I.upper j).property, fy, fun _ _ _ e => e,
       fun _ _ e => e, fun _ _ _ e => e⟩, fun _ _ e => e⟩
  obtain ⟨e, he⟩ := names I.lowerBound_stableLt_upperBound.1 q
  have ev : t.ask I.level e (vec X f) b.val :=
    (he X f b.val hb b.property.2
      (fun i => t.passed p hb (far i) cut.1)).mpr atB
  have goodVec (i) : t.owns a.val (vec X f i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [vec, Fin.cases_zero] using a.property.2
    · simpa only [vec, Fin.cases_succ] using far j
  have atA := (he X f a.val ha a.property.2 far).mp
    (cut.2 I.level (Nat.le_refl _) e (vec X f) goodVec ev)
  obtain ⟨z, below, ⟨nodes, earlier, into, ord, rel⟩, up⟩ := atA
  refine ⟨⟨fun j => ⟨z j, nodes j⟩, earlier, below, ?_, ?_, ?_, ?_⟩⟩
  · intro i j s e
    exact ⟨e.1,into i j ⟨s,e.1⟩ e.2⟩
  · intro i j e
    exact ord i j e
  · intro i j s e
    exact ⟨e.1,rel i j ⟨s,e.1⟩ e.2⟩
  · intro j s lt e
    exact ⟨e.1,up j ⟨s,lt⟩ e.2⟩

#print axioms reflect
end Table
end BMSBounds.OmegaDescent

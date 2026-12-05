import Lower

/-! The last physical row of a fixed-height diagonal is bounded by its external
width parameter throughout its entire downward closure. Normalization may erase
a zero row. -/
namespace BMSBounds.DiagonalLastRow
open YesMetaZFC.BMS StabilityFrame Z2BM4

/-- A missing coordinate represents zero, which is below every bound. -/
def Bounded (a : BMSArray) (r k : Nat) := ∀ c ∈ a, ∀ v, c[r]? = some v → v ≤ k

private theorem trim {a : BMSArray} {r k : Nat} (h : Bounded a r k) : Bounded (trimZeroRows a) r k := by
  intro c hc v hv
  obtain ⟨col,hcol,rfl⟩ := List.mem_map.mp hc
  by_cases keep : r < trimHeight a
  · exact h col hcol v ((List.getElem?_take_of_lt keep).symm.trans hv)
  · have cut : (col.take (trimHeight a)).length ≤ r := by simp only [List.length_take]; omega
    rw [List.getElem?_eq_none cut] at hv
    contradiction

private theorem copied {arr block : BMSArray} {p m l r k : Nat} {last : List Nat}
    (row : m ≤ r) (h : Bounded block r k) : Bounded (copyBlock arr block m p l last) r k := by
  intro c hc v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_mapIdx.mp hc
  have unchanged (j : Nat) : ascending arr m p j r = false := by simp [ascending,Nat.not_lt.mpr row]
  rw [List.getElem?_mapIdx] at hv
  cases got : (block[i])[r]? with
  | none => simp [got] at hv
  | some u =>
    have eq : u=v := by simpa [got,unchanged] using hv
    exact eq ▸ h _ (List.getElem_mem hi) _ got

/-- Any row whose index is at least the last physical row retains its numerical
bound under a genuine expansion. -/
theorem expand {a : ValidArray} {r k : Nat} (small : HeightDescent.height_l a ≤ r+1)
    (h : Bounded a.raw r k) (i : Nat) : Bounded (a.expand i).raw r k := by
  rw [ValidArray.raw_expand,YesMetaZFC.BMS.expand]
  apply trim
  cases tag : maximalParentRow a.raw with
  | none =>
    rw [expandRaw]
    split
    · exact fun _ hc => (List.not_mem_nil hc).elim
    · rw [tag]
      exact fun _ hc => h _ (List.mem_of_mem_take hc)
  | some m =>
    obtain ⟨c⟩ := exists_expansionContext_of_maximalParentRow_eq_some tag
    obtain ⟨_,_,_,found,_⟩ := parent_some_entry_lt c.parent_eq
    have pos := row_lt_uniformHeight_of_entry?_eq_some (HeightDescent.uniform_l a) found
    have row : c.maximalRow ≤ r := by omega
    rw [c.expandRaw_eq_blocks]
    intro col hc
    rcases List.mem_append.mp hc with old|new
    · exact h col (List.mem_of_mem_take old)
    · obtain ⟨j,_,copy⟩ := List.mem_flatMap.mp new
      exact copied row (fun _ hb => h _ (List.mem_of_mem_drop (List.mem_of_mem_take hb))) col copy

theorem diagonal_bound (r k : Nat) : Bounded (diagonal (r+1) k).val.raw r k := by
  change Bounded ((validSeed ((r+1)+1)).expand k).raw r k
  rw [SeedExpansion.expand_l,SeedExpansion.raw_l]
  apply trim
  intro c hc v hv
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
  have get : (List.replicate (r+1) j ++ [0])[r]? = some j := by
    rw [List.getElem?_append_left (by simp),List.getElem?_replicate,if_pos (by omega)]
  have eq := Option.some.inj (get.symm.trans hv)
  have := List.mem_range.mp hj
  omega

/-- Every matrix strictly below D_(r+1)(k) in the actual generated BM4 order
has each entry in physical row r at most k. -/
theorem below_diagonal {r k : Nat} {a : GeneratedArray} (less : GeneratedStrictDescent a (diagonal (r+1) k)) :
    Bounded a.val.raw r k := by
  have transport {x y : GeneratedArray} (lt : GeneratedStrictDescent x y)
      (ht : HeightDescent.height_l y.val ≤ r+1) (bound : Bounded y.val.raw r k) :
      Bounded x.val.raw r k := by
    induction lt with
    | single s =>
      obtain ⟨i,eq⟩ := s.1
      exact eq ▸ expand ht bound i
    | tail _ s ih =>
      obtain ⟨i,eq⟩ := s.1
      apply ih ((HeightDescent.step_le_l s).trans ht)
      exact eq ▸ expand ht bound i
  exact transport less (diagonal_height _ _) (diagonal_bound r k)

end BMSBounds.DiagonalLastRow

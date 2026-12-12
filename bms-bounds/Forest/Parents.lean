import Forest.Depth

/-! Derive direct-parent transport from the ancestry and locality clauses
of Hunter's Lemma 2.5. A parent, when present, is the largest ancestor. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (eligible Closed)

namespace Picture
open Encodable (encode)
open YesMetaZFC.BMS Word
variable {A B : BMSArray} {a : ValidArray} {h i j k r l m x y : ℕ}

theorem upper_parent (anc : isAncestor A r i j = true) :
    ∃ b, parent r A j = some b ∧ i ≤ b := by
  cases q : parent r A j with
  | none => rw [isAncestor_eq_false_of_parent_none q] at anc; cases anc
  | some b => exact ⟨b,rfl,ancestor_le_parent q anc⟩

theorem transport {f : ℕ → ℕ} (inc : StrictMono f)
    (up : ∀ u, parent r A i = some u → isAncestor B r (f u) j = true)
    (down : ∀ v, parent r B j = some v → ∃ u, isAncestor A r u i = true ∧ v = f u) :
    parent r B j = (parent r A i).map f := by
  cases p : parent r A i with
  | none =>
    cases q : parent r B j with
    | none => rfl
    | some v =>
      obtain ⟨_,a,_⟩ := down _ q
      rw [isAncestor_eq_false_of_parent_none p] at a
      cases a
  | some u =>
    obtain ⟨v,q,t⟩ := upper_parent (up _ p)
    obtain ⟨w,b,rfl⟩ := down v q
    have e := Nat.le_antisymm (inc.monotone (ancestor_le_parent p b)) t
    rw [q,e]; rfl

variable (c : ExpansionContext a)
open ExpansionContext

def relocate (c : ExpansionContext a) (n b : ℕ) : ℕ :=
  if b < c.parentColumn then b else b + n*c.blockLength

theorem increasing (n : ℕ) : StrictMono (relocate c n) := by
  intro i j ij
  simp only [relocate]
  split <;> split <;> omega

theorem relocate_local (n j : ℕ) :
    relocate c n (c.parentColumn+j) = c.copyPosition n j := by
  unfold relocate copyPosition copyStart
  split <;> omega

theorem anc_local (n r : ℕ) (b : j < c.blockLength) (t : i < c.lastIndex) :
    isAncestor a.raw r i (c.parentColumn+j) =
      isAncestor (a.expand n).raw r (relocate c n i) (c.copyPosition n j) := by
  rw [← anc_before c _ n r (in_block c b),← c.copyPosition_zero j]
  by_cases p : i < c.parentColumn
  · rw [show relocate c n i = i by simp [relocate,p]]
    exact (c.lemma25_all n r).good_to_copy p b
  · let u := i - c.parentColumn
    have eq : i = c.parentColumn + u := (Nat.add_sub_of_le (Nat.le_of_not_lt p)).symm
    have bound : u < c.blockLength := by
      have := block_end c
      omega
    rw [eq,relocate_local,← c.copyPosition_zero u]
    exact (c.lemma25_all n r).inside_copy bound b

theorem parent_local (n r : ℕ) (b : j < c.blockLength) (pos : 0 < j) :
    parent r (a.expand n).raw (c.copyPosition n j) =
      (parent r a.raw (c.parentColumn+j)).map (relocate c n) := by
  apply transport (increasing c n)
  · intro u p
    rw [← anc_local c _ _ b (lt_trans (parent_some_lt p) (in_block c b))]
    exact direct_parent_isAncestor p
  · intro v p
    have pre : ∃ u, u < c.lastIndex ∧ v = relocate c n u := by
      rcases (c.lemma25_all n r).parent_locality pos b p with le|loc
      · exact ⟨v,lt_trans le c.parentColumn_lt_lastIndex,by simp [relocate,le]⟩
      · obtain ⟨i,lim,rfl⟩ := c.inCopy_iff_exists_copyPosition.mp loc
        exact ⟨_,in_block c lim,(relocate_local c n i).symm⟩
    obtain ⟨u,l,rfl⟩ := pre
    exact ⟨u,(anc_local c n r b l).trans (direct_parent_isAncestor p),rfl⟩

theorem parent_high (n : ℕ) (le : c.maximalRow ≤ r) :
    parent r (a.expand n).raw (c.copyPosition n 0) = parent r a.raw c.parentColumn := by
  rw [← c.parent_first_copies_eq_of_maximalRow_le le
      (fun s _ _ h => (c.lemma25_all n s).good_to_copy h c.blockLength_pos),
      c.copyPosition_zero,Nat.add_zero,ValidArray.raw_expand,expand,parent_trim]
  exact c.parent_expandRaw_eq_of_lt_lastIndex n r c.parentColumn_lt_lastIndex

theorem anc_prev (n : ℕ) (lt : r < c.maximalRow) (b : j < c.blockLength) :
    isAncestor a.raw r (c.parentColumn+j) c.lastIndex =
    isAncestor (a.expand (n+1)).raw r (c.copyPosition n j) (c.copyPosition (n+1) 0) :=
  (c.lemma25_all (n+1) r).previous_to_next (Nat.succ_pos _) lt b

/-- The new first column points into the immediately preceding block
on every row strictly below the active row. -/
theorem parent_low (n : ℕ) (lt : r < c.maximalRow) :
    ∃ u, u < c.blockLength ∧
      parent r a.raw c.lastIndex = some (c.parentColumn+u) ∧
      parent r (a.expand (n+1)).raw (c.copyPosition (n+1) 0) = some (c.copyPosition n u) := by
  obtain ⟨b,p,h⟩ := upper_parent (isAncestor_of_lt_row lt (direct_parent_isAncestor c.parent_eq))
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  have ub : u < c.blockLength := by
    have := parent_some_lt p
    have e := block_end c
    omega
  refine ⟨u,ub,p,?_⟩
  obtain ⟨v,q,le⟩ := upper_parent ((anc_prev c n lt ub).symm.trans (direct_parent_isAncestor p))
  have inside : c.InCopy n v := by
    refine ⟨le_trans (c.copyPosition_in_block ub).1 le,?_⟩
    exact parent_some_lt q
  obtain ⟨w,wlt,rfl⟩ := c.inCopy_iff_exists_copyPosition.mp inside
  have prev := ancestor_le_parent p ((anc_prev c n lt wlt).trans (direct_parent_isAncestor q))
  have wu : w = u := by unfold copyPosition at le; omega
  exact wu ▸ q

end Picture

end BMSBounds.Forest

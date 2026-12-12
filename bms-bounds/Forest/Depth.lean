import Forest.Picture

/-! The first coordinate along a bad block. Only strict increase from
the root to each interior point is used. No assumption about unit jumps
in the first coordinate is needed. -/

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

variable (c : ExpansionContext a)
open ExpansionContext

def baseDepth (c : ExpansionContext a) := depth a.raw c.parentColumn
def endDepth (c : ExpansionContext a) := depth a.raw c.lastIndex
def delta (c : ExpansionContext a) := if c.maximalRow = 0 then 0 else endDepth c - baseDepth c

include c

theorem block_end : c.parentColumn + c.blockLength = c.lastIndex := by
  unfold blockLength
  have := c.parentColumn_lt_lastIndex
  omega

theorem in_block (b : j < c.blockLength) : c.parentColumn+j < c.lastIndex := by
  have := block_end c
  omega

theorem root_above : isAncestor a.raw 0 c.parentColumn c.lastIndex = true :=
  below_first (direct_parent_isAncestor c.parent_eq)

theorem rise : baseDepth c < endDepth c := depth_lt (root_above c)

theorem has_row : c.maximalRow < HeightDescent.height_l a := by
  obtain ⟨_,_,_,t,_⟩ := parent_some_entry_lt c.parent_eq
  exact row_lt_uniformHeight_of_entry?_eq_some (HeightDescent.uniform_l a) t

theorem has_zero : 0 < HeightDescent.height_l a :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (has_row c)

theorem interior (b : j < c.blockLength) (pos : 0 < j) :
    isAncestor a.raw 0 c.parentColumn (c.parentColumn+j) = true := by
  have h := in_block c b
  have le : c.parentColumn+j < a.raw.length := by rw [c.array_length]; omega
  exact isAncestor_of_ancestorBelow_between (root_above c)
    (fun _ no => (Nat.not_lt_zero _ no).elim) (by omega) h
    (exists_entry_of_uniformHeight (HeightDescent.uniform_l a) le (has_zero c))

theorem inside_lt (b : j < c.blockLength) (pos : 0 < j) :
    baseDepth c < depth a.raw (c.parentColumn+j) := depth_lt (interior c b pos)

theorem inside_le (b : j < c.blockLength) : baseDepth c ≤ depth a.raw (c.parentColumn+j) := by
  rcases Nat.eq_zero_or_pos j with rfl|pos
  · exact le_rfl
  · exact (inside_lt c b pos).le

theorem before_lt (b : j < c.blockLength) (e : i < c.parentColumn)
    (p : parent r a.raw (c.parentColumn+j) = some i) :
    depth a.raw i < baseDepth c := by
  have anc := below_first (direct_parent_isAncestor p)
  rcases Nat.eq_zero_or_pos j with rfl|pos
  · exact depth_lt anc
  · exact depth_lt ((isAncestor_iff_of_intermediate e (interior c b pos)).mp anc)

theorem anc_before (j k r : ℕ) (b : j < c.lastIndex) :
    isAncestor (a.expand k).raw r i j = isAncestor a.raw r i j := by
  apply isAncestor_congr_below
  intro t tj
  rw [ValidArray.raw_expand,expand,parent_trim]
  exact c.parent_expandRaw_eq_of_lt_lastIndex k r (lt_of_le_of_lt tj b)

theorem depth_before (m : ℕ) (b : j < c.lastIndex) :
    depth (a.expand m).raw j = depth a.raw j := by
  rw [ValidArray.raw_expand,expand,depth_trim,depth,c.entry?_expandRaw_eq_of_lt_lastIndex _ b]
  rfl

theorem depth_copy {m : ℕ} (km : k ≤ m) (b : j < c.blockLength) :
    depth (a.expand m).raw (c.copyPosition k j) =
    depth a.raw (c.parentColumn+j) + k * delta c := by
  have u := HeightDescent.uniform_l a
  obtain ⟨col,v,t,q⟩ := c.exists_badPart_entry u b (has_zero c)
  have orig : entry? a.raw (c.parentColumn+j) 0 = some v := by
    rw [← c.entry?_badPart b,entry?,t]
    exact q
  obtain ⟨f,l,pf,pl,_⟩ := ancestor_entries_lt (root_above c)
  have first : (c.badPart.head?.getD [])[0]? = some f := by
    rw [List.head?_eq_getElem?]
    apply getD_getElem?_of_entry?_eq_some
    rw [c.entry?_badPart c.blockLength_pos]; exact pf
  have last := getD_getElem?_of_entry?_eq_some a.raw pl
  have ascend : ascending a.raw c.maximalRow c.parentColumn j 0 =
      decide (0 < c.maximalRow) := by
    rcases Nat.eq_zero_or_pos j with rfl|pos
    · simp [ascending]
    · simp [ascending,interior c b pos]
  rw [ValidArray.raw_expand,expand,depth_trim,depth,c.entry?_expandRaw_copy km b,
      entry?_copyBlock _ _ _ _ _ _ _ _ _ _ t q,copiedValue,ascend]
  by_cases zero : c.maximalRow = 0
  · simp [delta,zero,depth,orig]
  · simp [delta,zero,show 0 < c.maximalRow by omega,first,last,endDepth,baseDepth,
      depth,orig,pf,pl]

theorem show_before (m : ℕ) (b : j < c.lastIndex) :
    point h (a.expand m).raw j = point h a.raw j := by
  rw [ValidArray.raw_expand,expand,point_trim]
  apply point_eq
  · intro i le r
    exact c.entry?_expandRaw_eq_of_lt_lastIndex m (lt_of_le_of_lt le b)
  · rw [c.length_expandRaw,Nat.succ_mul]
    have := block_end c
    omega
  · rw [c.array_length]; omega

theorem show_earlier (km : k ≤ m) (b : j < (a.expand k).raw.length) :
    point h (a.expand k).raw j = point h (a.expand m).raw j := by
  have bm := lt_of_lt_of_le b (c.length_expand_mono km)
  rw [ValidArray.raw_expand,ValidArray.raw_expand,expand,expand,point_trim,point_trim]
  apply point_eq
  · intro i le r
    exact c.entry?_expandRaw_indices_eq_of_lt_length km (lt_of_le_of_lt le b)
  · rwa [ValidArray.raw_expand,expand,length_trimZeroRows] at b
  · rwa [ValidArray.raw_expand,expand,length_trimZeroRows] at bm

end Picture

end BMSBounds.Forest

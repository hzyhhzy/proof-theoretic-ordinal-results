import Forest.Drift
import Forest.Parents

/-! Transport of complete headers. In a new block the first column inherits
the old last column's lower pointers and the old first column's upper ones. -/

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

theorem tip_copy (n r : ℕ) (b : j < c.blockLength) (pos : 0 < j) :
    tip (a.expand n).raw (c.copyPosition n j) r =
      (idx (drift c))^[n] (tip a.raw (c.parentColumn+j) r) := by
  cases p : parent r a.raw (c.parentColumn+j) with
  | none =>
    rw [tip_none p,tip_none (by rw [parent_local c n r b pos,p]; rfl)]
    exact (drift_near c (Nat.zero_le _) n).symm
  | some y =>
    have q : parent r (a.expand n).raw (c.copyPosition n j) = some (relocate c n y) := by
      rw [parent_local c n r b pos,p]; rfl
    rw [tip_eq q,tip_eq p]
    by_cases pre : y < c.parentColumn
    · rw [show relocate c n y = y by simp [relocate,pre],
          depth_before c n (lt_trans pre c.parentColumn_lt_lastIndex),
          drift_near c (Nat.succ_le_of_lt (before_lt c b pre p))]
    · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt pre)
      have xlt : x < c.blockLength := by
        have := parent_some_lt p
        omega
      rw [relocate_local,depth_copy c le_rfl xlt]
      exact nonzero_tip_shift c (inside_le c xlt) n

theorem point_copy (h n : ℕ) (b : j < c.blockLength) (pos : 0 < j) :
    point h (a.expand n).raw (c.copyPosition n j) =
      (act (drift c))^[n] (point h a.raw (c.parentColumn+j)) := by
  rw [act_iter]
  apply Prod.ext
  · exact (depth_copy c le_rfl b).trans (drift_far c (inside_lt c b pos) n).symm
  · apply digits_ext
    · simp only [point,rename_sz,header_length]
    · intro k kh
      simp only [point,header_length] at kh
      simp only [point,get_iter (drift_zero c),get_header,if_pos kh]
      exact tip_copy c n (k+1) b pos

theorem tip_high (n : ℕ) (le : c.maximalRow ≤ r) :
    tip (a.expand n).raw (c.copyPosition n 0) r = tip a.raw c.parentColumn r := by
  unfold tip
  rw [parent_high c n le]
  cases p : parent r a.raw c.parentColumn with
  | none => rfl
  | some i =>
    simp only [Option.map_some,Option.getD_some,
      depth_before c n (lt_trans (parent_some_lt p) c.parentColumn_lt_lastIndex)]

theorem tip_static (n r : ℕ) :
    (idx (drift c))^[n] (tip a.raw c.parentColumn r) = tip a.raw c.parentColumn r := by
  apply drift_near c
  cases p : parent r a.raw c.parentColumn with
  | none => rw [tip_none p]; exact Nat.zero_le _
  | some i =>
    rw [tip_eq p]
    exact Nat.succ_le_of_lt (depth_lt (below_first (direct_parent_isAncestor p)))

theorem tip_low (n : ℕ) (lt : r < c.maximalRow) :
    tip (a.expand (n+1)).raw (c.copyPosition (n+1) 0) r =
      (idx (drift c))^[n] (tip a.raw c.lastIndex r) := by
  obtain ⟨u,b,p,q⟩ := parent_low c n lt
  rw [tip_eq q,tip_eq p,depth_copy c (Nat.le_succ n) b]
  exact nonzero_tip_shift c (inside_le c b) n

theorem start_flat (h n : ℕ) (z : c.maximalRow = 0) :
    point h (a.expand n).raw (c.copyPosition n 0) = point h a.raw c.parentColumn := by
  apply Prod.ext
  · simpa only [point,delta,z,if_true,mul_zero,Nat.add_zero] using
      depth_copy c (le_refl n) c.blockLength_pos
  · have keep (r : ℕ) := tip_high c n (r:=r) (by omega)
    simp only [point,header,keep]

def firstHeader (h : ℕ) (c : ExpansionContext a) :=
  mix (c.maximalRow-1) (header h a.raw c.parentColumn) (header h a.raw c.lastIndex)

theorem last_mark (lt : c.maximalRow < h+1) (pos : 0 < c.maximalRow) :
    mark (header h a.raw c.lastIndex) (c.maximalRow-1) (baseDepth c) := by
  rw [mark,get_header,if_pos (by omega),Nat.sub_add_cancel pos,tip_eq c.parent_eq]; rfl

theorem first_length (lt : c.maximalRow < h+1) :
    (digits (firstHeader h c)).length = h := by
  simp only [firstHeader,mix,digits_code,List.length_append,List.length_take,List.length_drop,
    header_length]
  omega

theorem start_raised (n : ℕ) (lt : c.maximalRow < h+1) (pos : 0 < c.maximalRow) :
    point h (a.expand (n+1)).raw (c.copyPosition (n+1) 0) =
      (act (drift c))^[n] (endDepth c,firstHeader h c) := by
  rw [act_iter]
  apply Prod.ext
  · change depth _ _ = (idx (drift c))^[n] (endDepth c)
    rw [depth_copy c le_rfl c.blockLength_pos,drift_far c (rise c),Nat.succ_mul,
      Nat.add_zero,delta,if_neg pos.ne']
    change baseDepth c + (n * _ + _) = _
    have := rise c
    omega
  · apply digits_ext
    · simp only [point,rename_sz,header_length,first_length c lt]
    · intro k kh
      simp only [point,header_length] at kh
      simp only [point,get_iter (drift_zero c),firstHeader,get_mix (last_mark c lt pos),
        get_header,if_pos kh]
      split
      · exact tip_low c n (by omega)
      · rw [tip_high c (n+1) (by omega),tip_static]

end Picture

end BMSBounds.Forest

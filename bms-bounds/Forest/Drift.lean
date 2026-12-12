import Forest.Depth
import Forest.Maps

/-! Iterating a parameter insertion shifts precisely the depths on the
far side of the cut. This describes a whole chain of copies at once. -/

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

theorem digits_ext {e v : ℕ} (sz : (digits e).length = (digits v).length)
    (p : ∀ i, i < (digits e).length → Word.get e i = Word.get v i) : e = v := by
  have eq : digits e = digits v := by
    refine List.ext_getElem sz ?_
    intro i le lv
    simpa [Word.get,le,lv] using p i le
  exact (code_digits _).symm.trans ((congrArg encode eq).trans (code_digits _))

theorem rename_sz (t n f : ℕ) :
    (digits ((rename t)^[n] f)).length = (digits f).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simpa only [rename,digits_code,List.length_map] using ih

theorem get_iter {t : ℕ} (z : idx t 0 = 0) (n f k : ℕ) :
    Word.get ((rename t)^[n] f) k = (idx t)^[n] (Word.get f k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',get_rename z,ih,Function.iterate_succ_apply']

theorem act_iter (t n : ℕ) (x : Point) :
    (act t)^[n] x = ((idx t)^[n] x.1,(rename t)^[n] x.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',Function.iterate_succ_apply']
    rfl

theorem shift_iter (t n : ℕ) (w : Text) : (shift t)^[n] w = w.map ((act t)^[n]) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,shift,List.map_map,Function.iterate_succ']

theorem shift_sum (t n : ℕ) (v w : Text) :
    (shift t)^[n] (v ++ w) = (shift t)^[n] v ++ (shift t)^[n] w := by
  simp only [shift_iter,List.map_append]

variable (c : ExpansionContext a)
open ExpansionContext

def drift (c : ExpansionContext a) := insert (baseDepth c) (baseDepth c + delta c)

theorem drift_zero : idx (drift c) 0 = 0 := by simp [drift,idx_insert]

theorem drift_near (le : x ≤ baseDepth c) (n : ℕ) : (idx (drift c))^[n] x = x := by
  apply Function.iterate_fixed
  rw [drift,idx_insert,if_pos (by omega)]

theorem drift_far (lt : baseDepth c < x) (n : ℕ) :
    (idx (drift c))^[n] x = x + n * delta c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,drift,idx_insert,Nat.succ_mul]
    split <;> omega

theorem drift_flat (z : c.maximalRow = 0) (j : ℕ) : idx (drift c) j = j := by
  simp only [drift,idx_insert,delta,if_pos z,Nat.add_zero]
  split <;> omega

theorem drift_pos (pos : 0 < c.maximalRow) :
    drift c = insert (baseDepth c) (endDepth c) := by
  simp only [drift,delta,if_neg pos.ne',Nat.add_sub_of_le (rise c).le]

theorem nonzero_tip_shift {v : ℕ} (x : baseDepth c ≤ v) (n : ℕ) :
    v + n * delta c + 1 = (idx (drift c))^[n] (v+1) := by
  rw [drift_far c (by omega)]
  omega

end Picture

end BMSBounds.Forest

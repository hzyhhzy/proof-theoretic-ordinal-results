import Forest.Pointers

/-! Assemble the column identities. Going from expansion index n to n+1
just appends the new last copy, including in the presence of trimming. -/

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

theorem copies_back (w : Text) (n : ℕ) : copies w (n+1) = copies w n ++ w := by
  induction n with
  | zero => simp [copies_succ,copies_zero]
  | succ n ih =>
    conv => lhs; rw [copies_succ,ih,← List.append_assoc,← copies_succ]

theorem branches_back (w : Text) (i l e n : ℕ) :
    branches w i l e (n+1) = branches w i l e n ++
      (shift (insert i l))^[n] ((l,e) :: shift (insert i l) w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv => lhs; rw [branches_succ,ih]
    conv => rhs; rw [Function.iterate_succ_apply',branches_succ]
    simp only [graft,shift,List.map_append,List.append_assoc,List.cons_append]

variable (c : ExpansionContext a)
open ExpansionContext

def front (h : ℕ) (c : ExpansionContext a) := span h a.raw 0 c.parentColumn
def tail (h : ℕ) (c : ExpansionContext a) :=
  span h a.raw (c.parentColumn+1) (c.blockLength-1)

theorem tail_high (h : ℕ) : high (baseDepth c+1) (tail h c) := by
  intro x mem
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  have := List.mem_range.mp hj
  rw [Nat.add_assoc,add_comm 1 j]
  exact inside_lt c (j:=j+1) (by omega) (by omega)

theorem split_input (h : ℕ) : render h a.raw =
    front h c ++ point h a.raw c.parentColumn :: (tail h c ++ [point h a.raw c.lastIndex]) := by
  have eq : c.lastIndex = c.parentColumn + ((c.blockLength-1)+1) := by
    have := block_end c
    have := c.blockLength_pos
    omega
  rw [render,c.array_length,span_cat,span_one,zero_add,eq,span_cat,zero_add,span_succ,
      List.append_assoc,List.cons_append]
  rfl

theorem first (h : ℕ) : render h (a.expand 0).raw =
    front h c ++ point h a.raw c.parentColumn :: tail h c := by
  have eq : c.lastIndex = c.parentColumn + ((c.blockLength-1)+1) := by
    have := block_end c
    have := c.blockLength_pos
    omega
  rw [ValidArray.raw_expand,expand_zero_eq_trimmed_take_pred,render_take _ _ _ (Nat.sub_le ..),
      c.array_length,Nat.add_sub_cancel,eq,span_cat,zero_add,span_succ]
  rfl

theorem next_tail (h n : ℕ) :
    span h (a.expand n).raw (c.copyStart n+1) (c.blockLength-1) =
      (shift (drift c))^[n] (tail h c) := by
  rw [shift_iter,tail,span,span,List.map_map]
  apply List.map_congr_left
  intro j hj
  have := List.mem_range.mp hj
  rw [Function.comp_apply,Nat.add_assoc,Nat.add_assoc]
  exact point_copy c h n (j:=1+j) (by omega) (by omega)

theorem next (h n : ℕ) : render h (a.expand (n+1)).raw =
    render h (a.expand n).raw ++
    point h (a.expand (n+1)).raw (c.copyPosition (n+1) 0) ::
      (shift (drift c))^[n+1] (tail h c) := by
  have len : (a.expand (n+1)).raw.length =
      (a.expand n).raw.length + ((c.blockLength-1)+1) := by
    rw [c.length_expand,c.length_expand,Nat.succ_mul]
    have := c.blockLength_pos
    omega
  have first_part : span h (a.expand (n+1)).raw 0 (a.expand n).raw.length =
      render h (a.expand n).raw := by
    apply span_eq
    intro i _ le
    exact (show_earlier c (Nat.le_succ n) (by omega)).symm
  rw [render,len,span_cat,first_part,zero_add,span_succ,
      show (a.expand n).raw.length = c.copyStart (n+1) from c.length_expand n,next_tail c]
  rfl

theorem flat (z : c.maximalRow = 0) (h n : ℕ) :
    render h (a.expand n).raw =
      front h c ++ copies (point h a.raw c.parentColumn :: tail h c) (n+1) := by
  induction n with
  | zero => rw [first c,copies_succ,copies_zero,List.append_nil]
  | succ n ih =>
    rw [next c,ih,start_flat c _ _ z,Function.iterate_fixed (shift_id (drift_flat c z) _),
      copies_back _ (n+1),List.append_assoc]

theorem raised (lt : c.maximalRow < h+1) (pos : 0 < c.maximalRow) (n : ℕ) :
    render h (a.expand n).raw =
      front h c ++ point h a.raw c.parentColumn ::
        branches (tail h c) (baseDepth c) (endDepth c) (firstHeader h c) n := by
  induction n with
  | zero => exact first c h
  | succ n ih =>
    rw [next c,ih,start_raised c n lt pos,branches_back,← drift_pos c pos,List.append_assoc,
        List.cons_append,Function.iterate_succ_apply (shift (drift c)),shift_iter _ n (_ :: _),
        List.map_cons,← shift_iter]

end Picture

end BMSBounds.Forest

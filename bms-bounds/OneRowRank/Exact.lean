import OneRowRank

/-! On the descendants of each one-row diagonal the scan computes the
actual order type of the strict initial segment. The diagonal values are
precisely the finite nonempty towers of ω (starting with 1). -/

namespace BMSBounds.OneRowRank
open YesMetaZFC.BMS StabilityFrame Z2BM4 Ordinal
open OneRowWords (word)

local instance : IsWellOrder GeneratedArray GeneratedStrictDescent where
  wf := bm4WellOrdered.wellFounded
  trichotomous x y f g := (bm4WellOrdered.trichotomy x y).resolve_right (fun s => s.elim f g)

private def child (a : GeneratedArray) (m : Nat) : GeneratedArray :=
  ⟨a.val.expand m,.expand a.property _⟩

private theorem smaller {a : GeneratedArray} {h m : Nat}
    (lt : rank h (word (a.val.expand m)) < rank h (word a.val)) :
    GeneratedStrictDescent (child a m) a := by
  exact .single ⟨⟨m,rfl⟩,fun eq => lt.ne (congrArg (fun b => rank h (word b)) eq)⟩

private theorem child_below {b a : GeneratedArray} (e : GeneratedStrictDescent b a) :
    matrixRank b < matrixRank a := (typein_lt_typein _).mpr e

private def Starts (w : List Nat) := w=[] ∨ w[0]? = some 0

private theorem copy_starts {p mid : List Nat} {u d : Nat} (m : Nat)
    (s : Starts (p ++ (u::mid) ++ [d])) :
    Starts (p ++ (List.replicate (m+1) (u::mid)).flatten) := by
  cases p <;> simp_all [Starts,List.replicate_succ]

private theorem copy_bound {p mid : List Nat} {h u d : Nat} (m : Nat)
    (bd : ∀ i ∈ (p ++ (u::mid) ++ [d]), i<h) :
    ∀ i ∈ (p ++ (List.replicate m (u::mid)).flatten), i<h := by
  intro i hi
  rcases List.mem_append.mp hi with before | blocks
  · exact bd _ (List.mem_append_left _ (List.mem_append_left _ before))
  obtain ⟨l,e,w⟩ := List.mem_flatten.mp blocks
  obtain rfl := List.eq_of_mem_replicate e
  exact bd _ (List.mem_append_left _ (List.mem_append_right _ w))

/-- The lower estimate requires only a starting depth of zero and a
bound on all depths. It does not require any normal form for the word. -/
theorem rank_le_matrix (a : GeneratedArray) (one : HeightDescent.height_l a.val ≤ 1)
    (starts : word a.val=[] ∨ (word a.val)[0]? = some 0)
    (bd : ∀ d ∈ word a.val, d<h) : rank h (word a.val) ≤ matrixRank a := by
  induction a using bm4WellOrdered.wellFounded.induction with
  | h a ih =>
    rcases starts with empty | first
    · rw [empty,rank_nil]
      exact zero_le
    cases tag : maximalParentRow a.val.raw with
    | none =>
      have eq := OneRowWords.root_deletion first tag
      rw [eq] at first bd ⊢
      have pos : 0<h := bd 0 (by simp)
      have st : Starts (word (a.val.expand 0)) := by
        cases e : word (a.val.expand 0) <;> simp_all only [Starts,List.cons_append,
          List.getElem?_cons_zero,or_true,true_or]
      have e : GeneratedStrictDescent (child a 0) a := by
        apply smaller (h:=h)
        conv_rhs => rw [eq]
        exact delete_lt _ _ pos
      have v := ih _ e ((height_le_of_descent e).trans one) st
        (fun i m => bd i (List.mem_append_left _ m))
      rw [rank_last_zero pos,←Order.succ_eq_add_one]
      exact Order.succ_le_iff.mpr (v.trans_lt (child_below e))
    | some r =>
      obtain ⟨c⟩ := exists_expansionContext_of_maximalParentRow_eq_some tag
      obtain ⟨p,u,mid,d,ud,above,src,dst⟩ := OneRowWords.expansion_blocks c one
      rw [src] at first bd ⊢
      have dh := bd d (by simp)
      rw [rank_copy _ _ _ ud dh above]
      apply Ordinal.iSup_le
      intro m
      have e : GeneratedStrictDescent (child a m) a := by
        apply smaller (h:=h)
        rw [src,dst]
        exact copy_lt _ _ _ ud dh above _
      have q : word (child a m).val = _ := dst m
      rw [←q]
      apply le_trans _ (child_below e).le
      apply ih _ e ((height_le_of_descent e).trans one)
      · rw [q]
        exact copy_starts (d:=d) m (.inr first)
      · rw [q]
        exact copy_bound _ bd

theorem diagonal_rank (t : Nat) : matrixRank (diagonal 1 t) =
    (fun x : Ordinal.{0} => omega0^x)^[t+1] 0 := by
  have bd : ∀ d ∈ word (diagonal 1 t).val, d < t+1 := by
    simp [OneRowWords.diagonal_word]
  have first : (word (diagonal 1 t).val)[0]? = some 0 := by
    rw [OneRowWords.diagonal_word,List.range_eq_range',List.range'_succ]
    rfl
  have eq := le_antisymm (matrix_le_rank _ (diagonal_height 1 t) bd)
    (rank_le_matrix _ (diagonal_height 1 t) (.inr first) bd)
  rw [eq,OneRowWords.diagonal_word,rank_range]

theorem epsilon_le_one_row : epsilon 0 ≤ rowLimit 1 := by
  rw [epsilon_zero_eq_nfp,rowLimit_eq_iSup_diagonal]
  apply nfp_le
  rintro (_|t)
  · exact zero_le
  · rw [←diagonal_rank]
    exact (Order.le_succ _).trans (Ordinal.le_iSup _ t)

theorem one_row_eq_epsilon : rowLimit 1 = epsilon 0 :=
  le_antisymm one_row_le_epsilon epsilon_le_one_row

#print axioms diagonal_rank
#print axioms one_row_eq_epsilon
end BMSBounds.OneRowRank

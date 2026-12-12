import Forest.Depth

/-! A bounded lexicographic comparison for generated BM4 matrices.
All entries before the last column are preserved by expansion. At the
first new column the active row drops, and the lower-indexed entries
agree with the old last column. -/

namespace BMSBounds.Primitive
open YesMetaZFC.BMS StabilityFrame Z2BM4
open Forest.Picture
open ExpansionContext

variable {A B C : BMSArray} {a b : ValidArray} {h i j k r m : ℕ}

/-- Missing columns compare below present zero columns. A trimmed entry
of a present column is still read as zero. -/
def digit (A : BMSArray) (i r : ℕ) : ℕ :=
  if i < A.length then (entry? A i r).getD 0 + 1 else 0

/-- A bounded lexicographic test, also valid at height zero. -/
def Earlier (h : ℕ) (A B : BMSArray) : Prop :=
  ∃ j < B.length, (∀ i < j, ∀ k < h+1, digit A i k = digit B i k) ∧
    ∃ r < h+1, (∀ k < r, digit A j k = digit B j k) ∧ digit A j r < digit B j r

theorem Earlier.irrefl (h : ℕ) (A : BMSArray) : ¬Earlier h A A := by
  rintro ⟨_,_,_,_,_,_,e⟩
  exact (lt_irrefl _ e)

theorem Earlier.trans (ab : Earlier h A B) (bc : Earlier h B C) : Earlier h A C := by
  obtain ⟨i,_,s,k,hk,t,u⟩ := ab
  obtain ⟨j,hj,v,l,hl,w,x⟩ := bc
  rcases lt_trichotomy i j with a|rfl|a
  · exact ⟨i,a.trans hj,fun d b r q => (s d b r q).trans (v d (b.trans a) r q),
      k,hk,fun r q => (t r q).trans (v i a r (q.trans hk)),u.trans_eq (v i a k hk)⟩
  · refine ⟨i,hj,fun d b r q => (s d b r q).trans (v d b r q),?_⟩
    rcases lt_trichotomy k l with a|rfl|a
    · exact ⟨k,hk,fun r q => (t r q).trans (w r (q.trans a)),u.trans_eq (w k a)⟩
    · exact ⟨k,hk,fun r q => (t r q).trans (w r q),u.trans x⟩
    · exact ⟨l,hl,fun r q => (t r (q.trans a)).trans (w r q),(t l a).trans_lt x⟩
  · exact ⟨j,hj,fun d b r q => (s d (b.trans a) r q).trans (v d b r q),
      l,hl,fun r q => (s j a r (q.trans hl)).trans (w r q),(s j a l hl).trans_lt x⟩

theorem digit_trim (A : BMSArray) (i r : ℕ) : digit (trimZeroRows A) i r = digit A i r := by
  unfold digit
  rw [length_trimZeroRows]
  by_cases b : r < trimHeight A
  · rw [entry?_trimZeroRows_of_lt _ _ _ b]
  rw [entry?_trimZeroRows_eq_none_of_le _ _ _ (Nat.le_of_not_lt b)]
  cases e : entry? A i r with
  | none => rfl
  | some n =>
    have : n = 0 := by
      by_contra p
      exact b (row_lt_trimHeight_of_entry?_eq_some_of_ne_zero e p)
    subst n; rfl

theorem trim_earlier : Earlier h (trimZeroRows A) B ↔ Earlier h A B := by
  simp only [Earlier,digit_trim]

theorem delete (len : A.length = j+1) (h : ℕ) : Earlier h (A.take j) A := by
  refine ⟨j,by omega,fun i q k _ => ?_,0,by omega,fun _ b => (Nat.not_lt_zero _ b).elim,?_⟩
  · simp [digit,List.length_take,entry?,q,len,show i<j+1 by omega]
  · simp [digit,List.length_take,len]

section
variable (c : ExpansionContext a)
include c

theorem copy_column (m : ℕ) (le : r ≤ c.maximalRow) :
    ∃ u v, entry? (expandRaw a.raw (m+1)) c.lastIndex r =
        some (if r < c.maximalRow then v else u) ∧
      entry? a.raw c.lastIndex r = some v ∧ u < v := by
  have anc := direct_parent_isAncestor c.parent_eq
  have t : isAncestor a.raw r c.parentColumn c.lastIndex = true := by
    rcases le.eq_or_lt with e|lt
    · rw [e]; exact anc
    · exact isAncestor_of_lt_row lt anc
  obtain ⟨u,v,root,last,lt⟩ := ancestor_entries_lt t
  obtain ⟨col,z,y,d⟩ := c.exists_badPart_entry (HeightDescent.uniform_l a)
    c.blockLength_pos (le.trans_lt (has_row c))
  have init : entry? c.badPart 0 r = some u := by
    rw [c.entry?_badPart c.blockLength_pos,Nat.add_zero,root]
  have first : (c.badPart.head?.getD [])[r]? = some u := by
    rw [List.head?_eq_getElem?]
    exact getD_getElem?_of_entry?_eq_some _ init
  have val : z = u := by simpa [entry?,y,d] using init
  have atOne : c.copyPosition 1 0 = c.lastIndex := by simp [copyPosition,copyStart,block_end c]
  refine ⟨u,v,?_,last,lt⟩
  rw [←atOne,c.entry?_expandRaw_copy (by omega) c.blockLength_pos,
    entry?_copyBlock _ _ _ _ _ _ _ _ _ _ y d,copiedValue]
  by_cases q : r < c.maximalRow
  · simp [ascending,q,first,getD_getElem?_of_entry?_eq_some _ last,val,Nat.add_sub_of_le lt.le]
  · simp [ascending,q,val]

theorem earlier_expand (ht : HeightDescent.height_l a ≤ h) (m : ℕ) :
    Earlier h (expandRaw a.raw m) a.raw := by
  have len := c.array_length
  have e := block_end c
  have w := c.length_expandRaw m
  rw [Nat.succ_mul] at w
  refine ⟨c.lastIndex,by omega,?_,?_⟩
  · intro i l k _
    simp only [digit,if_pos (show i < a.raw.length by omega),
      if_pos (show i < (expandRaw a.raw m).length by omega),
      c.entry?_expandRaw_eq_of_lt_lastIndex m l]
  cases m with
  | zero =>
    simp only [Nat.zero_mul] at w
    refine ⟨0,by omega,fun _ q => (Nat.not_lt_zero _ q).elim,?_⟩
    simp [digit,show ¬c.lastIndex < (expandRaw a.raw 0).length by omega,len]
  | succ m =>
    have b : c.lastIndex < (expandRaw a.raw (m+1)).length := by
      rw [Nat.succ_mul] at w
      have := c.blockLength_pos
      omega
    have l : c.lastIndex < a.raw.length := by omega
    refine ⟨c.maximalRow,(has_row c).trans_le (by omega),?_,?_⟩
    · intro r q
      obtain ⟨_,_,first,last,_⟩ := copy_column c m q.le
      simp [digit,b,l,first,last,q]
    · obtain ⟨_,_,first,last,t⟩ := copy_column c m le_rfl
      simp [digit,b,l,first,last,t]

end

theorem earlier_step (ht : HeightDescent.height_l a ≤ h) (p : Step b a) :
    Earlier h b.raw a.raw := by
  obtain ⟨⟨m,rfl⟩,ne⟩ := p
  rw [ValidArray.raw_expand,expand,trim_earlier]
  cases v : maximalParentRow a.raw with
  | some r =>
    obtain ⟨c⟩ := exists_expansionContext_of_maximalParentRow_eq_some v
    exact earlier_expand c ht m
  | none =>
    cases len : a.raw.length with
    | zero =>
      exfalso
      apply ne
      apply ValidArray.ext
      rw [ValidArray.raw_expand,expand,expandRaw,len]
      have e := List.length_eq_zero_iff.mp len
      rw [e]; rfl
    | succ l =>
      have eq : expandRaw a.raw m = a.raw.take l := by simp [expandRaw,len,v]
      rw [eq]
      exact delete len h

theorem earlier_of_descent {x y : GeneratedArray} (p : GeneratedStrictDescent x y)
    (ht : HeightDescent.height_l y.val ≤ h) : Earlier h x.val.raw y.val.raw := by
  induction p with
  | single s => exact earlier_step ht s
  | tail _ s ih =>
    exact (ih ((HeightDescent.step_le_l s).trans ht)).trans (earlier_step ht s)

/-- The standard expansion order restricted to generated matrices of
bounded height can be decided using only the first differing column and row. -/
theorem descent_iff {x y : GeneratedArray}
    (hx : HeightDescent.height_l x.val ≤ h) (hy : HeightDescent.height_l y.val ≤ h) :
    GeneratedStrictDescent x y ↔ Earlier h x.val.raw y.val.raw := by
  refine ⟨fun s => earlier_of_descent s hy,fun e => ?_⟩
  rcases bm4WellOrdered.trichotomy x y with rfl|p|q
  · exact (Earlier.irrefl _ _ e).elim
  · exact p
  · exact (Earlier.irrefl _ _ (e.trans (earlier_of_descent q hx))).elim

#print axioms descent_iff

end BMSBounds.Primitive

import Lower

/-! At height at most one, expansion deletes the last entry or repeats the
block beginning at its nearest smaller predecessor. Empty columns read as zero
even when normalization trims the only row. -/
namespace BMSBounds.OneRowWords

open YesMetaZFC.BMS StabilityFrame Z2BM4

def entry (c : List Nat) : Nat := c[0]?.getD 0
def word (a : ValidArray) : List Nat := a.raw.map entry

inductive Rewrite : List Nat → List Nat → Prop where
  | delete (pre : List Nat) (d : Nat) : Rewrite pre (pre ++ [d])
  | copy (pre : List Nat) (u : Nat) (mid : List Nat) (d m : Nat) (lt : u<d)
      (high : ∀ z ∈ mid, d≤z) :
      Rewrite (pre ++ (List.replicate m (u::mid)).flatten) (pre ++ (u::mid) ++ [d])

private theorem trim (a : BMSArray) : (trimZeroRows a).map entry = a.map entry := by
  simp only [trimZeroRows,List.map_map]
  apply List.map_congr_left
  intro c hc
  have bound := supportHeight_le_trimHeight_of_mem hc
  cases h : trimHeight a with
  | zero =>
    cases c with
    | nil => rfl
    | cons v tail =>
      have small : supportHeight (v::tail) = 0 := by omega
      have v0 : v=0 := by
        by_contra pos
        simp [supportHeight_cons_l,pos] at small
        split at small <;> omega
      simp [entry,v0]
  | succ k => cases c <;> rfl

private theorem copyZero (a block : BMSArray) (p k : Nat) (last : List Nat) :
    copyBlock a block 0 p k last = block := by
  simp only [copyBlock,ascending,Nat.not_lt_zero,decide_false,Bool.false_and, Bool.false_eq_true,ite_false]
  apply List.mapIdx_eq_iff.mpr
  intro i
  cases hi : block[i]? with
  | none => simp
  | some c =>
    simp only [Option.map_some,Option.some.injEq]
    symm
    apply List.mapIdx_eq_iff.mpr
    intro j
    cases c[j]? <;> rfl

private theorem constBlocks (js : List Nat) (b : BMSArray) :
    js.flatMap (fun _ => b) = (List.replicate js.length b).flatten := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [ih,List.replicate_succ]

private theorem raw_join (a : ValidArray) (c : ExpansionContext a) :
    a.raw = c.goodPart ++ c.badPart ++ [a.raw[c.lastIndex]'(by have := c.array_length; omega)] := by
  have len := c.array_length
  have lt := c.parentColumn_lt_lastIndex
  change _ = a.raw.take c.parentColumn ++ (a.raw.drop c.parentColumn).take (c.lastIndex-c.parentColumn) ++ _
  rw [← List.take_add,Nat.add_sub_of_le lt.le,← List.take_succ_eq_append_getElem,← len,List.take_length]

private theorem existsEntry (a : ValidArray) {i : Nat} (hi : i<a.raw.length) (pos : 0<HeightDescent.height_l a) :
    entry? a.raw i 0 = some (entry a.raw[i]) := by
  have len := HeightDescent.uniform_l a a.raw[i] (List.getElem_mem hi)
  have p : 0<a.raw[i].length := by omega
  simp [entry?,List.getElem?_eq_getElem hi,entry,List.getElem?_eq_getElem p]

private theorem atBlock (a : ValidArray) (c : ExpansionContext a) (i : Nat) (hi : i<c.badPart.length) :
    entry c.badPart[i] = entry (a.raw[c.parentColumn+i]'(by
      have := c.array_length; have := c.parentColumn_lt_lastIndex
      rw [c.length_badPart] at hi; unfold ExpansionContext.blockLength at hi; omega)) := by
  have eq := c.getElem?_badPart (localColumn:=i) (c.length_badPart ▸ hi)
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem (by
    have := c.array_length; have := c.parentColumn_lt_lastIndex
    rw [c.length_badPart] at hi; unfold ExpansionContext.blockLength at hi; omega)] at eq
  exact congrArg entry (Option.some.inj eq)

/-- All the children use the same block. The multiplicity varies through
the positive natural numbers. -/
theorem expansion_blocks {a : ValidArray} (c : ExpansionContext a)
    (single : HeightDescent.height_l a ≤ 1) :
    ∃ (pre : List Nat) (u : Nat) (mid : List Nat) (d : Nat),
      u < d ∧ (∀ z ∈ mid, d ≤ z) ∧ word a = pre ++ (u::mid) ++ [d] ∧
      ∀ i : Nat, word (a.expand i) = pre ++ (List.replicate (i+1) (u::mid)).flatten := by
  obtain ⟨_,v,_,found,_⟩ := parent_some_entry_lt c.parent_eq
  have row := row_lt_uniformHeight_of_entry?_eq_some (HeightDescent.uniform_l a) found
  have r0 : c.maximalRow = 0 := by omega
  have pos : 0<HeightDescent.height_l a := by omega
  have par : parent 0 a.raw c.lastIndex = some c.parentColumn := r0 ▸ c.parent_eq
  have len := c.array_length
  have lt := c.parentColumn_lt_lastIndex
  have p0 : c.parentColumn<a.raw.length := by omega
  have last : c.lastIndex<a.raw.length := by omega
  let d := entry a.raw[c.lastIndex]
  let u := entry a.raw[c.parentColumn]
  have ltu : u<d := by
    have ⟨_,x,y,l,r,xy⟩ := parent_zero_some_spec par
    rw [existsEntry _ p0 pos] at l
    rw [existsEntry _ last pos] at r
    change entry _ < entry _
    rw [Option.some.inj l,Option.some.inj r]
    exact xy
  have after (j : Nat) (p : c.parentColumn<j) (q : j<c.lastIndex) : d≤entry (a.raw[j]'(by omega)) := by
    by_contra! smaller
    have eligible : parentEligible 0 a.raw c.lastIndex j = true := by
      simp only [parentEligible_zero_eq_entryLess,entryLess,existsEntry _ (by omega : j<a.raw.length) pos,
        existsEntry _ last pos]
      exact decide_eq_true smaller
    have := parent_some_isGreatest par j q eligible
    omega
  let pre := c.goodPart.map entry
  let block := c.badPart.map entry
  have blkLen : block.length = c.lastIndex-c.parentColumn := by simp [block,ExpansionContext.blockLength]
  have nz : 0<block.length := by omega
  have first : block[0] = u := by simpa [block,u] using atBlock a c 0 (by simpa [block] using nz)
  have tail (z : Nat) (hz : z∈block.drop 1) : d≤z := by
    obtain ⟨j,jl,eq⟩ := List.getElem_of_mem hz
    have jj : 1+j<block.length := by simp only [List.length_drop] at jl; omega
    have bd : 1+j<c.badPart.length := by simpa only [block,List.length_map] using jj
    have p := after (c.parentColumn+(1+j)) (by omega) (by omega)
    rw [List.getElem_drop] at eq
    have bb : block[1+j] = entry c.badPart[1+j] := by simp [block]
    rw [bb,atBlock a c _ bd] at eq
    exact eq ▸ p
  have cut : block=u::block.drop 1 := by simpa [first] using List.drop_eq_getElem_cons (l:=block) nz
  have src : word a = pre ++ block ++ [d] := by
    change a.raw.map entry = _
    conv_lhs => rw [raw_join a c]
    simp [pre,block,d]
  refine ⟨pre,u,block.drop 1,d,ltu,tail,?_,?_⟩
  · rw [src]
    exact congrArg (fun w => pre ++ w ++ [d]) cut
  · intro i
    have dst : word (a.expand i) = pre ++ (List.replicate (i+1) block).flatten := by
      simp only [word,ValidArray.raw_expand,expand,trim,c.expandRaw_eq_blocks,r0,copyZero,constBlocks,
        List.length_range,List.map_append,List.map_flatten,List.map_replicate]
      rfl
    exact dst.trans (congrArg (fun w => pre ++ (List.replicate (i+1) w).flatten) cut)

private theorem blockRewrite {a : ValidArray} (c : ExpansionContext a) (i : Nat) (single : HeightDescent.height_l a ≤ 1) :
    Rewrite (word (a.expand i)) (word a) := by
  obtain ⟨pre,u,mid,d,lt,high,src,dst⟩ := expansion_blocks c single
  rw [src,dst]
  exact .copy pre u mid d (i+1) lt high

theorem step {a b : GeneratedArray} (s : GeneratedStep a b) (single : HeightDescent.height_l b.val ≤ 1) :
    Rewrite (word a.val) (word b.val) := by
  obtain ⟨i,eq⟩ := s.1
  by_cases empty : b.val.raw=[]
  · have same : b.val.expand i = b.val := ValidArray.ext (by simp [ValidArray.raw_expand,expand,expandRaw,empty,trimZeroRows])
    exact (s.2 (eq.trans same)).elim
  cases tag : maximalParentRow b.val.raw with
  | some row =>
    obtain ⟨c⟩ := exists_expansionContext_of_maximalParentRow_eq_some tag
    rw [eq]
    exact blockRewrite c i single
  | none =>
    obtain ⟨k,len⟩ : ∃ k, b.val.raw.length=k+1 := by
      cases h : b.val.raw.length with
      | zero => exact (empty (List.length_eq_zero_iff.mp h)).elim
      | succ k => exact ⟨_,rfl⟩
    have hi : k<b.val.raw.length := by omega
    have eqPre : b.val.raw.take k ++ [b.val.raw[k]] = b.val.raw := by
      rw [← List.take_succ_eq_append_getElem,←len,List.take_length]
    have src := congrArg (List.map entry) eqPre
    simp only [List.map_append,List.map_cons,List.map_nil] at src
    rw [eq]
    change Rewrite ((expand b.val.raw i).map entry) _
    simp only [expand,trim,expandRaw,len,tag]
    change Rewrite ((b.val.raw.take k).map entry) (b.val.raw.map entry)
    rw [← src]
    exact .delete _ _

/-- When a word starts at zero, deletion with no parent removes
another zero. No assumption about consecutive differences is needed. -/
theorem root_deletion {a : ValidArray} (first : (word a)[0]? = some 0)
    (tag : maximalParentRow a.raw = none) :
    word a = word (a.expand 0) ++ [0] := by
  obtain ⟨k,len⟩ : ∃ k, a.raw.length = k+1 := by
    cases h : a.raw.length with
    | zero => simp [word,List.length_eq_zero_iff.mp h] at first
    | succ k => exact ⟨_,rfl⟩
  have hi : k < a.raw.length := by omega
  have h0 : 0 < a.raw.length := by omega
  have start : entry a.raw[0] = 0 := by
    simpa only [word,List.getElem?_map,List.getElem?_eq_getElem h0,Option.map_some,
      Option.some.injEq] using first
  have last : entry a.raw[k] = 0 := by
    by_contra ne
    have lt : entry a.raw[0] < entry a.raw[k] := start.symm ▸ Nat.pos_of_ne_zero ne
    have hk : 0 < k := by
      by_contra! no
      obtain rfl := Nat.eq_zero_of_le_zero no
      exact ne start
    have large : 0 < a.raw[k].length := by
      have nz : a.raw[k] ≠ [] := fun e => ne (by rw [e]; rfl)
      exact List.length_pos_of_ne_nil nz
    have height : 0 < HeightDescent.height_l a := by
      have := HeightDescent.uniform_l a _ (List.getElem_mem hi)
      omega
    have none' : parent 0 a.raw k = none := by
      unfold maximalParentRow at tag
      simp only [len,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some] at tag
      have h := (greatestBelow?_eq_none_iff.mp tag) 0 large
      cases e : parent 0 a.raw k with
      | none => rfl
      | some j => simp [e] at h
    rw [parent_eq_greatestBelow?,if_pos hi] at none'
    have bad := (greatestBelow?_eq_none_iff.mp none') 0 hk
    simp [parentEligible_zero_eq_entryLess,entryLess,existsEntry a h0 height,
      existsEntry a hi height,lt] at bad
  have eq : a.raw.take k ++ [a.raw[k]] = a.raw := by
    rw [←List.take_succ_eq_append_getElem,←len,List.take_length]
  have src := congrArg (List.map entry) eq
  simp only [List.map_append,List.map_cons,List.map_nil,last] at src
  simpa only [word,ValidArray.raw_expand,expand,trim,expandRaw,len,tag] using src.symm

theorem diagonal_word (t : Nat) : word (diagonal 1 t).val = List.range (t+1) := by
  simp only [word,diagonal,SeedExpansion.expand_l,SeedExpansion.raw_l,trim,List.map_map]
  exact List.map_id _

#print axioms step
end BMSBounds.OneRowWords

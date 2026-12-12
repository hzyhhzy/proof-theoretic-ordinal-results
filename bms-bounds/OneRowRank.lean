import OneRowWords
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.SetTheory.Ordinal.Principal

/-! A rank for one-row expansion. In a right-to-left scan the entry at
    depth d records the ordinal sum of the pending sibling trees at d. -/
namespace BMSBounds.OneRowRank

noncomputable section
open Ordinal
abbrev Store := Nat → Ordinal.{0}

private def subtotal (s : Store) (lo : Nat) : Nat → Ordinal.{0}
  | 0 => 0
  | h+1 => (if lo ≤ h then s h else 0) + subtotal s lo h

private theorem subtotal_congr {s t : Store} (lo : Nat) (eq : ∀ i, lo ≤ i → s i = t i) (h : Nat) :
    subtotal s lo h = subtotal t lo h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [subtotal,ih]
    by_cases lt : lo ≤ h <;> simp [lt,eq]

private theorem subtotal_zero {s : Store} (lo h : Nat) (hz : ∀ i, i < h → s i = 0) :
    subtotal s lo h = 0 := by
  induction h with
  | zero => rfl
  | succ h ih => simp [subtotal,hz h (by omega),ih (fun i hi => hz i (by omega))]

private theorem cut {s : Store} {d h lo : Nat} (inRange : d < h) (includes : lo ≤ d)
    (zeros : ∀ j, j < d → s j = 0) : subtotal s lo h = subtotal s (d+1) h + s d := by
  induction h with
  | zero => omega
  | succ h ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ inRange) with lt | rfl
    · simp only [subtotal,if_pos (show lo ≤ h by omega),if_pos (show d+1 ≤ h by omega),ih lt,add_assoc]
    · simp [subtotal,includes,subtotal_zero _ _ zeros]

private def node (h d : Nat) (s : Store) (i : Nat) : Ordinal.{0} :=
  if i < d then s i else if i = d then omega0 ^ subtotal s (d+1) h + s d else 0

private def scan (h : Nat) (w : List Nat) (s : Store) : Store := w.foldr (node h) s

private theorem scan_append (h : Nat) (l r : List Nat) (s : Store) :
    scan h (l++r) s = scan h l (scan h r s) := List.foldr_append

def rank (h : Nat) (w : List Nat) : Ordinal.{0} := subtotal (scan h w 0) 0 h

private def Increase (h : Nat) (s t : Store) : Prop :=
  ∃ d < h, (∀ i, i < d → s i = 0 ∧ t i = 0) ∧ s d < t d ∧ ∀ i, d < i → s i = t i

private theorem total_lt {h d lo : Nat} {s t : Store} (dh : d < h) (ld : lo ≤ d)
    (zero : ∀ i, i < d → s i = 0 ∧ t i = 0) (diff : s d < t d) (same : ∀ i, d < i → s i = t i) :
    subtotal s lo h < subtotal t lo h := by
  rw [cut dh ld (fun i hi => (zero i hi).1),cut dh ld (fun i hi => (zero i hi).2)]
  rw [subtotal_congr (d+1) (fun i hi => same i hi) h]
  exact add_lt_add_right diff _

private theorem node_increase {h s t} (increase : Increase h s t) (k : Nat) :
    Increase h (node h k s) (node h k t) := by
  obtain ⟨d,dh,zero,diff,same⟩ := increase
  rcases lt_trichotomy k d with kd | eq | dk
  · refine ⟨k,by omega,fun i hi => by simpa [node,hi] using zero i (by omega),?_,fun i hi => by
      simp [node,show ¬ i < k by omega,show i ≠ k by omega]⟩
    have lt := total_lt dh (show k+1 ≤ d by omega) zero diff same
    simp only [node,lt_irrefl,if_false,(zero k kd).1,(zero k kd).2,add_zero]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr lt
  · subst k
    refine ⟨d,dh,fun i hi => by simpa [node,hi] using zero i hi,?_,fun i hi => by
      simp [node,show ¬i < d by omega,show i ≠ d by omega]⟩
    simp only [node,lt_irrefl,if_false,subtotal_congr (d+1) (fun i hi => same i hi) h]
    exact add_lt_add_right diff _
  · refine ⟨d,dh,fun i hi => by simpa [node,show i < k by omega] using zero i hi,by simpa [node,dk] using diff,?_⟩
    intro i hi
    simp only [node,subtotal_congr (k+1) (fun j hj => same j (by omega)) h,same k dk,same i hi]

private theorem prefix_increase (h : Nat) (p : List Nat) {s t} (inc : Increase h s t) :
    Increase h (scan h p s) (scan h p t) := by
  induction p with | nil => exact inc | cons d p ih => exact node_increase ih d

private def park (s : Store) (d : Nat) (a : Ordinal.{0}) (i : Nat) := if i = d then s i+a else s i

private theorem park_node (h : Nat) {d k : Nat} (dk : d ≤ k) (s : Store) (a : Ordinal.{0}) :
    node h k (park s d a) = park (node h k s) d a := by
  funext i
  have top : subtotal (park s d a) (k+1) h = subtotal s (k+1) h :=
    subtotal_congr _ (fun j hj => by simp [park,show j ≠ d by omega]) _
  rcases lt_trichotomy i k with ik | rfl | ki
  · simp [node,ik,park]
  · simp only [node,lt_irrefl,if_false,top,park]
    by_cases eq : i = d <;> simp [eq,add_assoc]
  · simp [node,park,show ¬i < k by omega,show i ≠ k by omega,show i ≠ d by omega]

private theorem park_scan {h d} {w : List Nat} (bounds : ∀ j ∈ w, d ≤ j) (s : Store) (a : Ordinal.{0}) :
    scan h w (park s d a) = park (scan h w s) d a := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    change node h k (scan h w (park s d a)) = _
    rw [ih (fun j hj => bounds j (.tail _ hj))]
    exact park_node h (bounds k (.head _)) _ a

private theorem low_unchanged (h : Nat) {w : List Nat} {i : Nat} (low : ∀ j ∈ w,i < j) (s : Store) :
    scan h w s i = s i := by
  induction w with
  | nil => rfl
  | cons d w ih => simpa [scan,node,low d (.head _)] using ih (fun j hj => low j (.tail _ hj))

private def unit (d : Nat) (a : Ordinal.{0}) : Store := park 0 d a

private theorem singleton (h d : Nat) : node h d 0 = unit d 1 := by
  funext i
  have z (k) : subtotal (0 : Store) (k+1) h = 0 := subtotal_zero _ _ (fun _ _ => rfl)
  rcases lt_trichotomy i d with id | rfl | di
  · simp [node,unit,park,id,id.ne]
  · simp [node,unit,park,z]
  · simp [node,unit,park,di.not_gt,di.ne']

private theorem root (h u : Nat) {s : Store} (zero : ∀ j, j ≤ u → s j = 0) :
    node h u s = unit u (omega0 ^ subtotal s (u+1) h) := by
  funext i
  rcases lt_trichotomy i u with iu | rfl | ui
  · simp [node,unit,park,iu,iu.ne,zero i iu.le]
  · simp [node,unit,park,zero _ le_rfl]
  · simp [node,unit,park,ui.not_gt,ui.ne']

private theorem unit_lt {h d} {a b : Ordinal.{0}} (dh : d < h) (lt : a < b) :
    Increase h (unit d a) (unit d b) := by
  refine ⟨d,dh,fun i hi => ?_,?_,fun i hi => ?_⟩ <;> simp_all [unit,park,ne_of_lt,ne_of_gt]

private theorem copies {w : List Nat} {u h : Nat} (lo : ∀ i ∈ w,u ≤ i) (a : Ordinal.{0})
    (one : scan h w 0 = unit u a) (m : Nat) :
    scan h (List.replicate m w).flatten 0 = unit u (a*m) := by
  induction m with
  | zero => funext i; simp [scan,unit,park]
  | succ m ih =>
    rw [List.replicate_succ,List.flatten_cons,scan_append]
    rw [ih,unit,park_scan lo,one]
    funext i
    by_cases eq : i = u
    · subst i
      simp only [unit,park,if_true,Pi.zero_apply,zero_add]
      have e : (↑(m+1) : Ordinal.{0}) = 1 + (m : Ordinal.{0}) := by rw [Nat.add_comm m 1,Nat.cast_add,Nat.cast_one]
      rw [e,mul_add,mul_one]
    · simp [unit,park,eq]

theorem delete_lt (h : Nat) (p : List Nat) {d : Nat} (dh : d < h) : rank h p < rank h (p++[d]) := by
  have before : (0 : Store) = unit d 0 := by funext i; simp [unit,park]
  have inc := prefix_increase h p (unit_lt dh (show (0 : Ordinal.{0}) < 1 from zero_lt_one))
  rw [← before,← singleton] at inc
  obtain ⟨i,ih,zeros,lt,same⟩ := inc
  simpa [rank,scan,List.foldr_append] using total_lt ih (Nat.zero_le _) zeros lt same

private theorem copy_values (h : Nat) (mid : List Nat) {u d : Nat} (ud : u < d) (dh : d < h)
    (above : ∀ j ∈ mid,d ≤ j) :
    ∃ a : Ordinal.{0}, (∀ m : Nat, scan h (List.replicate m (u::mid)).flatten 0 =
      unit u (omega0^a * m)) ∧ scan h ((u::mid)++[d]) 0 = unit u (omega0^(a+1)) := by
  let s := scan h mid 0
  have zero {i} (id : i < d) : s i = 0 := low_unchanged h (fun j hj => lt_of_lt_of_le id (above j hj)) 0
  have top := root h u (s := s) (fun j ju => zero (by omega))
  let a := subtotal s (u+1) h
  have one : scan h (u::mid) 0 = unit u (omega0^a) := top
  have bounds : ∀ j ∈ u::mid,u ≤ j := by
    intro j hj; rcases List.mem_cons.mp hj with rfl|mem
    · exact le_rfl
    · exact ud.le.trans (above j mem)
  have changed : scan h ((u::mid)++[d]) 0 = unit u (omega0^(a+1)) := by
    rw [scan_append]
    change node h u (scan h mid (node h d 0)) = _
    rw [singleton,unit,park_scan above]
    let v := park s d 1
    have vz {i} (id : i < d) : v i = 0 := by simp [v,park,ne_of_lt id,zero id]
    rw [root h u (fun j ju => vz (by omega))]
    change unit u (omega0^subtotal v (u+1) h) = _
    have twin : subtotal v (d+1) h = subtotal s (d+1) h :=
      subtotal_congr _ (fun j hj => by simp [v,park,show j ≠ d by omega]) h
    rw [cut dh ud (fun _ less => vz less),twin]
    simp only [v,park,if_true,a,cut dh ud (fun _ less => zero less),add_assoc]
  exact ⟨a,copies bounds _ one,changed⟩

theorem copy_lt (h : Nat) (p mid : List Nat) {u d : Nat} (ud : u < d) (dh : d < h)
    (above : ∀ j ∈ mid,d ≤ j) (m : Nat) :
    rank h (p++(List.replicate m (u::mid)).flatten) < rank h (p++(u::mid)++[d]) := by
  obtain ⟨a,f,changed⟩ := copy_values h mid ud dh above
  have sn := f m
  have delta : omega0^a * m < omega0^(a+1) := by
    rw [← Order.succ_eq_add_one,opow_succ]
    exact mul_lt_mul_of_pos_left (natCast_lt_omega0 m) (opow_pos a omega0_pos)
  have inc := prefix_increase h p (unit_lt (ud.trans dh) delta)
  rw [← sn,← changed] at inc
  obtain ⟨i,ih,zeros,lt,same⟩ := inc
  simpa only [rank,scan,List.foldr_append,List.append_assoc] using total_lt ih (Nat.zero_le _) zeros lt same

private theorem eps_add {a b : Ordinal.{0}} (ha : a < epsilon 0) (hb : b < epsilon 0) :
    a + b < epsilon 0 := by
  have principal := isPrincipal_add_omega0_opow (epsilon 0 : Ordinal.{0})
  rw [omega0_opow_epsilon] at principal
  exact principal ha hb

private theorem subtotal_lt (s : Store) (all : ∀ i, s i < epsilon 0) (lo h : Nat) : subtotal s lo h < epsilon 0 := by
  induction h with
  | zero => exact epsilon_pos _
  | succ h ih =>
    apply eps_add _ ih
    split <;> first | exact all _ | exact epsilon_pos _

theorem rank_lt_epsilon (h : Nat) (w : List Nat) : rank h w < epsilon 0 := by
  apply subtotal_lt
  induction w with
  | nil => exact fun _ => epsilon_pos _
  | cons d w ih =>
    intro i
    change node h d (scan h w 0) i < epsilon 0
    unfold node
    split
    · exact ih _
    split
    · apply eps_add _ (ih _)
      exact ((opow_lt_opow_iff_right one_lt_omega0).mpr (subtotal_lt _ ih _ _)).trans_eq (omega0_opow_epsilon _)
    · exact epsilon_pos _

private def Bounded (h : Nat) (w : List Nat) := ∀ d∈w,d<h

private theorem ranked_rewrite {u v : List Nat} (r : OneRowWords.Rewrite u v) (bound : Bounded h v) :
    Bounded h u ∧ rank h u < rank h v := by
  cases r with
  | delete p d =>
    exact ⟨fun j hj => bound j (List.mem_append_left _ hj),delete_lt h _ (bound d (by simp))⟩
  | copy p u mid d m ud above =>
    refine ⟨?_,copy_lt h _ mid ud (bound d (by simp)) above m⟩
    intro i hi
    rcases List.mem_append.mp hi with inP | repeatBlock
    · exact bound i (List.mem_append_left _ (List.mem_append_left _ inP))
    · obtain ⟨block,old,atBlock⟩ := List.mem_flatten.mp repeatBlock
      obtain rfl := List.eq_of_mem_replicate old
      exact bound i (List.mem_append_left _ (List.mem_append_right _ atBlock))

open YesMetaZFC.BMS StabilityFrame
open OneRowWords (word)

private theorem along {a b : GeneratedArray} (path : GeneratedStrictDescent a b)
    (one : HeightDescent.height_l b.val ≤ 1) (bound : Bounded h (word b.val)) :
    HeightDescent.height_l a.val ≤ 1 ∧ Bounded h (word a.val) ∧ rank h (word a.val) < rank h (word b.val) := by
  induction path with
  | single st => exact ⟨(HeightDescent.step_le_l st).trans one,ranked_rewrite (OneRowWords.step st one) bound⟩
  | tail _ st ih =>
    obtain ⟨bounded,lt⟩ := ranked_rewrite (OneRowWords.step st one) bound
    obtain ⟨height,aBound,small⟩ := ih ((HeightDescent.step_le_l st).trans one) bounded
    exact ⟨height,aBound,small.trans lt⟩

local instance : IsWellOrder GeneratedArray GeneratedStrictDescent where
  wf := Z2BM4.bm4WellOrdered.wellFounded
  trichotomous x y f g := (Z2BM4.bm4WellOrdered.trichotomy x y).resolve_right (fun s => s.elim f g)

theorem matrix_le_rank (a : GeneratedArray) (one : HeightDescent.height_l a.val ≤ 1)
    (bound : ∀ d ∈ word a.val, d < h) : matrixRank a ≤ rank h (word a.val) := by
  induction a using Z2BM4.bm4WellOrdered.wellFounded.induction with
  | h a ih =>
    by_contra! small
    obtain ⟨b,eq⟩ := Ordinal.typein_surj GeneratedStrictDescent
      (small.trans (Ordinal.typein_lt_type GeneratedStrictDescent a))
    have ba : GeneratedStrictDescent b a := (Ordinal.typein_lt_typein _).mp (eq ▸ small)
    obtain ⟨height,old,less⟩ := along ba one bound
    have impossible : Ordinal.typein GeneratedStrictDescent b < rank h (word a.val) :=
      (ih b ba height old).trans_lt less
    rw [eq] at impossible
    exact lt_irrefl _ impossible

/-- The supremum over all generated one-row matrices is at most ε₀. -/
theorem one_row_le_epsilon : rowLimit 1 ≤ epsilon 0 := by
  rw [rowLimit_eq_iSup_diagonal]
  apply Ordinal.iSup_le
  intro t
  apply Order.succ_le_iff.mpr
  let w := word (diagonal 1 t).val
  let h := w.foldr max 0 + 1
  have maxBound (l : List Nat) (v : Nat) (mem : v∈l) : v≤l.foldr max 0 := by
    induction l with
    | nil => cases mem
    | cons x xs ih =>
      rcases List.mem_cons.mp mem with rfl | rest
      · exact Nat.le_max_left _ _
      · exact (ih rest).trans (Nat.le_max_right _ _)
  exact (matrix_le_rank (diagonal 1 t) (diagonal_height 1 t)
    (fun d hd => Nat.lt_succ_of_le (maxBound w d hd))).trans_lt (rank_lt_epsilon h w)

/-! The preceding upper bound is attained. The same scan preserves
suprema in its active position and gives exactly the rank at a copy. -/

private def Spread (h : Nat) (s : Nat → Store) (t : Store) : Prop :=
  ∃ d < h, (∀ i, i < d → t i = 0 ∧ ∀ m, s m i = 0) ∧
    t d = ⨆ m, s m d ∧ ∀ i, d < i → ∀ m, t i = s m i

private theorem subtotal_sup {h lo d : Nat} {s : Nat → Store} {t : Store}
    (dh : d < h) (ld : lo ≤ d) (low : ∀ i, i < d → t i = 0 ∧ ∀ m, s m i = 0)
    (focus : t d = ⨆ m, s m d) (same : ∀ i, d < i → ∀ m, t i = s m i) :
    subtotal t lo h = ⨆ m, subtotal (s m) lo h := by
  rw [cut dh ld (fun i hi => (low i hi).1),focus,add_iSup]
  apply congrArg iSup
  funext m
  rw [cut dh ld (fun i hi => (low i hi).2 m)]
  exact congrArg (· + s m d) (subtotal_congr _ (fun i hi => same i hi m) h)

private theorem spread_node {h s t} (p : Spread h s t) (k : Nat) :
    Spread h (fun m => node h k (s m)) (node h k t) := by
  obtain ⟨d,dh,lo,focus,same⟩ := p
  rcases lt_trichotomy k d with kd | rfl | dk
  · refine ⟨k,by omega,fun i hi => by simpa [node,hi] using lo i (by omega),?_,?_⟩
    · simp only [node,lt_irrefl,if_false,(lo k kd).1,(lo k kd).2,add_zero]
      rw [subtotal_sup dh kd lo focus same]
      exact (isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small
    · intro i hi m
      simp [node,hi.not_gt,hi.ne']
  · refine ⟨k,dh,fun i hi => by simpa [node,hi] using lo i hi,?_,?_⟩
    · simp only [node,lt_irrefl,if_false,if_true,focus,add_iSup]
      apply congrArg iSup
      funext m
      rw [subtotal_congr (k+1) (fun i hi => same i hi m) h]
    · intro i hi m
      simp [node,hi.not_gt,hi.ne']
  · refine ⟨d,dh,fun i hi => by simpa [node,hi.trans dk] using lo i hi,by
      simpa [node,dk] using focus,?_⟩
    intro i hi m
    simp only [node,subtotal_congr (k+1) (fun j hj => same j (by omega) m) h,same k dk m,
      same i hi m]

private theorem spread_scan (h : Nat) (p : List Nat) {s t} (st : Spread h s t) :
    Spread h (fun m => scan h p (s m)) (scan h p t) := by
  induction p with
  | nil => exact st
  | cons k _ ih => exact spread_node ih k

private theorem power_sup (a : Ordinal.{0}) :
    omega0^(a+1) = ⨆ m : Nat, omega0^a * (↑(m+1) : Ordinal.{0}) := by
  have eq : omega0 = ⨆ m : Nat, (↑(m+1) : Ordinal.{0}) := by
    apply le_antisymm _ (Ordinal.iSup_le fun i => (natCast_lt_omega0 (i+1)).le)
    rw [←iSup_natCast]
    exact Ordinal.iSup_le fun i =>
      (Nat.cast_le.mpr (Nat.le_succ i)).trans (Ordinal.le_iSup (fun m : Nat =>
        (↑(m+1) : Ordinal.{0})) i)
  rw [←Order.succ_eq_add_one,opow_succ,←mul_iSup,←eq]

theorem rank_copy (h : Nat) (p mid : List Nat) {u d : Nat} (ud : u < d) (dh : d < h)
    (above : ∀ j ∈ mid,d ≤ j) :
    rank h (p++(u::mid)++[d]) = ⨆ m : Nat, rank h (p++(List.replicate (m+1) (u::mid)).flatten) := by
  obtain ⟨a,f,changed⟩ := copy_values h mid ud dh above
  have sp : Spread h (fun m : Nat => unit u (omega0^a * (↑(m+1) : Ordinal.{0})))
      (unit u (omega0^(a+1))) := by
    refine ⟨u,ud.trans dh,?_,?_,?_⟩
    · intro i hi
      simp [unit,park,hi.ne]
    · simpa only [unit,park,if_true,Pi.zero_apply,zero_add] using power_sup a
    · intro i hi m
      simp [unit,park,hi.ne']
  obtain ⟨i,ih,lo,focus,same⟩ := spread_scan h p sp
  have q := subtotal_sup ih (Nat.zero_le _) lo focus same
  simp only [rank,List.append_assoc,scan_append,changed,f] at q ⊢
  exact q

theorem rank_last_zero {h : Nat} (pos : 0 < h) (p : List Nat) :
    rank h (p ++ [0]) = rank h p + 1 := by
  rw [rank,scan_append]
  change subtotal (scan h p (node h 0 0)) 0 h = _
  rw [singleton,unit,park_scan (fun _ _ => Nat.zero_le _)]
  have top : subtotal (park (scan h p 0) 0 1) 1 h = subtotal (scan h p 0) 1 h :=
    subtotal_congr _ (fun j hj => by simp [park,show j ≠ 0 by omega]) h
  rw [cut pos le_rfl (fun _ l => (Nat.not_lt_zero _ l).elim),top,rank,
    cut pos le_rfl (fun _ l => (Nat.not_lt_zero _ l).elim)]
  simp [park,add_assoc]

theorem rank_nil (h : Nat) : rank h [] = 0 :=
  subtotal_zero _ _ (fun _ _ => rfl)

private theorem total_unit {h d : Nat} (lt : d<h) (a : Ordinal.{0}) :
    subtotal (unit d a) d h = a := by
  have high : subtotal (unit d a) (d+1) h = 0 := by
    rw [subtotal_congr (t:=0) _ (fun j hj => by simp [unit,park,show j ≠ d by omega]) h]
    exact subtotal_zero _ _ (fun _ _ => rfl)
  rw [cut lt le_rfl (fun i hi => by simp [unit,park,hi.ne]),high]
  simp [unit,park]

private theorem range_unit (d k h : Nat) (bound : d+k ≤ h) :
    scan h (List.range' d k) 0 = unit d ((fun x : Ordinal.{0} => omega0^x)^[k] 0) := by
  induction k generalizing d with
  | zero => funext i; simp [scan,unit,park]
  | succ k ih =>
    rw [List.range'_succ,Function.iterate_succ_apply']
    change node h d (scan h (List.range' (d+1) k) 0) = _
    rw [root h d (by
      intro j jd
      exact low_unchanged h (fun i hi => by
        obtain ⟨m,_,e⟩ := List.mem_range'.mp hi
        simp only [Nat.one_mul] at e
        omega) 0)]
    cases k with
    | zero => simp [scan,subtotal_zero (s:=0) (d+1) h (fun _ _ => rfl)]
    | succ k => rw [ih _ (by omega),total_unit (by omega)]

theorem rank_range (t : Nat) :
    rank (t+1) (List.range (t+1)) =
      (fun x : Ordinal.{0} => omega0^x)^[t+1] 0 := by
  rw [rank,List.range_eq_range',range_unit _ _ _ (by omega),total_unit (by omega)]

#print axioms one_row_le_epsilon
end
end BMSBounds.OneRowRank

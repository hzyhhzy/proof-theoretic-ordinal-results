import Forest.Words
import Z2BM4.Source.Foundation.BMS.Lemma25

/-! Represent one BM4 column by its first coordinate and the first
coordinates, plus one, of its higher-row parents. Zero denotes no parent.
The representation is unchanged by trimming. -/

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

def depth (A : BMSArray) (j : ℕ) := (entry? A j 0).getD 0
def tip (A : BMSArray) (j r : ℕ) :=
  ((parent r A j).map (fun b => depth A b + 1)).getD 0
def header (h : ℕ) (A : BMSArray) (j : ℕ) :=
  encode ((List.range h).map (fun k => tip A j (k+1)))
def point (h : ℕ) (A : BMSArray) (j : ℕ) : Point := (depth A j,header h A j)
def span (h : ℕ) (A : BMSArray) (i m : ℕ) : Text :=
  (List.range m).map (fun j => point h A (i+j))
def render (h : ℕ) (A : BMSArray) := span h A 0 A.length

theorem depth_lt (v : isAncestor A 0 i j = true) : depth A i < depth A j := by
  obtain ⟨l,u,e,f,lt⟩ := ancestor_entries_lt v
  simpa only [depth,e,f,Option.getD_some] using (show l < u from lt)

theorem below_first (v : isAncestor A r i j = true) : isAncestor A 0 i j = true := by
  cases r with
  | zero => exact v
  | succ r => exact isAncestor_of_lt_row (by omega) v

theorem tip_eq (p : parent r A j = some i) : tip A j r = depth A i + 1 := by
  simp [tip,p]

theorem tip_none (p : parent r A j = none) : tip A j r = 0 := by simp [tip,p]

theorem depth_trim (A : BMSArray) (j : ℕ) :
    depth (trimZeroRows A) j = depth A j := by
  unfold depth
  by_cases b : 0 < trimHeight A
  · rw [entry?_trimZeroRows_of_lt _ _ _ b]
  rw [entry?_trimZeroRows_eq_none_of_le _ _ _ (Nat.le_of_not_lt b)]
  cases e : entry? A j 0 with
  | none => rfl
  | some n =>
    have : n = 0 := by
      by_contra h
      exact b (row_lt_trimHeight_of_entry?_eq_some_of_ne_zero e h)
    subst n; rfl

theorem parent_trim (A : BMSArray) (j r : ℕ) :
    parent r (trimZeroRows A) j = parent r A j := by
  by_cases b : r < trimHeight A
  · exact parent_trimZeroRows_of_lt _ b _
  rw [parent_trimZeroRows_eq_none_of_le _ (Nat.le_of_not_lt b)]
  cases e : parent r A j with
  | none => rfl
  | some n =>
    obtain ⟨_,y,_,q,lt⟩ := parent_some_entry_lt e
    exact (b (row_lt_trimHeight_of_entry?_eq_some_of_ne_zero q (by omega))).elim

@[simp] theorem point_trim (h : ℕ) (A : BMSArray) (j : ℕ) :
    point h (trimZeroRows A) j = point h A j := by
  simp only [point,header,tip,depth_trim,parent_trim]

theorem point_eq (e : ∀ b, b ≤ j → ∀ r, entry? A b r = entry? B b r)
    (u : j < A.length) (v : j < B.length) :
    point h A j = point h B j := by
  have depth_eq b (le : b ≤ j) : depth A b = depth B b := by rw [depth,e b le]; rfl
  have tip_eq' (r : ℕ) : tip A j r = tip B j r := by
    unfold tip
    rw [← parent_eq_of_entry?_eq_below u v e r]
    cases p : parent r A j with
    | none => rfl
    | some i => simp [depth_eq i (parent_some_lt p).le]
  simp only [point,depth_eq _ le_rfl,header,tip_eq']

theorem get_header (h : ℕ) (A : BMSArray) (j k : ℕ) :
    get (header h A j) k = if k < h then tip A j (k+1) else 0 := by
  by_cases p : k < h
  · simp [Word.get,header,p]
  · simp only [Word.get,header,digits_code,if_neg p]
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem header_length (h : ℕ) (A : BMSArray) (j : ℕ) :
    (digits (header h A j)).length = h := by simp [header]

theorem scope (h : ℕ) (A : BMSArray) (j : ℕ) {k i} (p : mark (header h A j) k i) :
    k < h ∧ i < depth A j := by
  unfold mark at p
  rw [get_header] at p
  split at p
  · cases e : parent (k+1) A j with
    | none => rw [tip_none e] at p; cases p
    | some b =>
      rw [tip_eq e] at p
      obtain rfl := Nat.succ.inj p
      exact ⟨by assumption,depth_lt (below_first (direct_parent_isAncestor e))⟩
  · cases p

theorem span_eq (i m : ℕ)
    (eq : ∀ j, i ≤ j → j < i+m → point h A j = point h B j) :
    span h A i m = span h B i m := by
  apply List.map_congr_left
  intro j hj
  have := List.mem_range.mp hj
  exact eq _ (by omega) (by omega)

theorem span_cat (h : ℕ) (A : BMSArray) (i m n : ℕ) :
    span h A i (m+n) = span h A i m ++ span h A (i+m) n := by
  simp only [span,List.range_add,List.map_append,List.map_map,Function.comp_def,Nat.add_assoc]

theorem span_succ (h : ℕ) (A : BMSArray) (i m : ℕ) :
    span h A i (m+1) = point h A i :: span h A (i+1) m := by
  rw [Nat.add_comm m,span_cat]
  simp [span]

@[simp] theorem span_one (h : ℕ) (A : BMSArray) (i : ℕ) :
    span h A i 1 = [point h A i] := by simp [span]

@[simp] theorem span_trim (h : ℕ) (A : BMSArray) (i m : ℕ) :
    span h (trimZeroRows A) i m = span h A i m := by simp only [span,point_trim]

theorem render_take (h : ℕ) (A : BMSArray) (m : ℕ) (le : m ≤ A.length) :
    render h (trimZeroRows (A.take m)) = span h A 0 m := by
  rw [render,length_trimZeroRows,span_trim,List.length_take,Nat.min_eq_left le]
  apply span_eq
  intro j _ lt
  apply point_eq
  · intro b bj r
    simp [entry?,show b < m by omega]
  · rw [List.length_take]; omega
  · omega

end Picture

end BMSBounds.Forest

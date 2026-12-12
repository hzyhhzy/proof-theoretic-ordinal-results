import Forest.Rules

/-! Concrete words of pairs (depth, header). All words, even malformed ones,
have unique codes. We only need a lower bound on the depths in a forest
and an exact value for its first depth, when it has one. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (eligible Closed)

namespace Word
open Encodable (encode)
open Denumerable (ofNat)

abbrev Point := ℕ × ℕ
abbrev Text := List Point
abbrev Index := ℕ × ℕ × List ℕ

def word := ofNat Text
def digits := ofNat (List ℕ)

@[simp] theorem word_code (w : Text) : word (encode w) = w := Denumerable.ofNat_encode _
@[simp] theorem code_word (n : ℕ) : encode (word n) = n := Denumerable.encode_ofNat _
@[simp] theorem digits_code (w : List ℕ) : digits (encode w) = w := Denumerable.ofNat_encode _
@[simp] theorem code_digits (n : ℕ) : encode (digits n) = n := Denumerable.encode_ofNat _

def get (t i : ℕ) := ((digits t)[i]?).getD 0
def mark (e k i : ℕ) : Prop := get e k = i+1

def high (d : ℕ) (w : Text) := ∀ x ∈ w, d ≤ x.1
def ok (d : ℕ) (w : Text) := high d w ∧ ∀ x z, w = x :: z → x.1 = d

def idx (t i : ℕ) : ℕ :=
  let s := ofNat Index t
  if i < s.1 then (s.2.2[i]?).getD 0 else s.2.1 + (i - s.1)
def emb (d m t : ℕ) :=
  idx t 0 = 0 ∧ StrictMono (idx t) ∧ ∀ r : ℕ, idx t (d+r) = m+r
def table (d m : ℕ) (f : ℕ → ℕ) := encode (d, m, (List.range d).map f)
def insert (i l : ℕ) := table (i+1) (l+1) id

def rename (t f : ℕ) := encode ((digits f).map (idx t))
def act (t : ℕ) (x : Point) := (idx t x.1, rename t x.2)
def shift (t : ℕ) (w : Text) := w.map (act t)
def mix (r e v : ℕ) := encode ((digits v).take r ++ (digits e).drop r)

def graft (w : Text) (i l a : ℕ) (b : Text) :=
  w ++ (l,a) :: shift (insert i l) b

def copies (w : Text) (m : ℕ) := (List.replicate m w).flatten
def branches (w : Text) (i l a m : ℕ) := (graft w i l a)^[m] w

def slot (g : Text) (i e : ℕ) (b z : Text) : Prop :=
  ∃ w l v r, g = w ++ [(l,v)] ∧ mark v r i ∧ high (i+1) b ∧ z = graft w i l (mix r e v) b

def step (d : ℕ) (g z : Text) : Prop :=
  (∃ x, g = z ++ [x]) ∨
  ∃ p i e w l v, g = p ++ (i,e) :: (w ++ [(l,v)]) ∧ d ≤ i ∧ i < l ∧ high (i+1) w ∧
    ((∃ m, z = p ++ copies ((i,e) :: w) m) ∨
     ∃ r m, mark v r i ∧ z = p ++ (i,e) :: branches w i l (mix r e v) m)

/-- The arithmetic guard will use these operations only in the standard model. -/
def ground : Ops fullModel where
  nil := encode ([] : Text)
  valid d g := ok d (word g)
  edge := mark
  join f g := encode (word f ++ word g)
  node d e g := encode ((d,e) :: word g)
  emb := emb
  idx := idx
  move t g := encode (shift t (word g))
  step d g z := step d (word g) (word z)
  hole g i e b z := slot (word g) i e (word b) (word z)
  atTime := get

theorem at_table (d m : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    idx (table d m f) i = if i < d then f i else m + (i-d) := by
  simp only [idx,table,Denumerable.ofNat_encode]
  split
  · rename_i hi
    simp [hi]
  · rfl

theorem tabulate {d m : ℕ} (f : ℕ → ℕ) (tail : ∀ r, f (d+r) = m+r) :
    idx (table d m f) = f := by
  funext i
  rw [at_table]
  split
  · rfl
  · rename_i hi
    simpa only [Nat.add_sub_of_le (Nat.le_of_not_lt hi)] using (tail (i-d)).symm

theorem idx_insert (i l j : ℕ) :
    idx (insert i l) j = if j < i+1 then j else l+1+(j-(i+1)) := at_table ..

theorem emb_insert {i l : ℕ} (il : i < l) : emb (i+1) (l+1) (insert i l) := by
  refine ⟨by simp [idx_insert], ?_, ?_⟩
  · intro a b ab
    simp only [idx_insert]
    split <;> split <;> omega
  · intro r
    rw [idx_insert, if_neg (by omega)]
    omega

theorem emb.top {d m t : ℕ} (w : emb d m t) : idx t d = m := w.2.2 0

theorem branches_zero (w : Text) (i l a : ℕ) : branches w i l a 0 = w := rfl

theorem branches_succ (w : Text) (i l a m : ℕ) :
    branches w i l a (m+1) = graft w i l a (branches w i l a m) :=
  Function.iterate_succ_apply' ..

theorem copies_zero (w : Text) : copies w 0 = [] := rfl

theorem copies_succ (w : Text) (m : ℕ) :
    copies w (m+1) = w ++ copies w m := by simp [copies,List.replicate_succ]

end Word

end BMSBounds.Forest

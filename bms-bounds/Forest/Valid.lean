import Forest.Words

/-! Depth invariants for prefixes, substitutions and both kinds of expansion. -/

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

variable {i d l a e m : ℕ} {p q w g z : Text} {x : Point}

@[simp] theorem high_nil : high d [] := by simp [high]
@[simp] theorem high_cons : high d (x::w) ↔ d ≤ x.1 ∧ high d w := by simp [high]
@[simp] theorem high_cat : high d (w ++ g) ↔ high d w ∧ high d g := by
  simp only [high,List.mem_append]
  grind

theorem high.lower (h : high d w) (le : i ≤ d) : high i w :=
  fun y m => le.trans (h y m)

@[simp] theorem ok_nil : ok d [] := by simp [ok]
@[simp] theorem ok_cons : ok d (x::w) ↔ x.1 = d ∧ high d w := by
  simp [ok]
  aesop

theorem ok.cat (f : ok d w) (b : ok d g) : ok d (w++g) := by
  cases w with
  | nil => exact b
  | cons y w =>
    obtain ⟨eq,h⟩ := ok_cons.mp f
    exact ok_cons.mpr ⟨eq,high_cat.mpr ⟨h,b.1⟩⟩

theorem ok.left (f : ok d (w++g)) : ok d w := by
  cases w with
  | nil => exact ok_nil
  | cons y w =>
    obtain ⟨eq,h⟩ := ok_cons.mp f
    exact ok_cons.mpr ⟨eq,(high_cat.mp h).1⟩

theorem ok.sub (h : ok d (p ++ x :: w)) (a : ok x.1 z) : ok d (p ++ z) := by
  cases p with
  | nil =>
    have eq := (ok_cons.mp h).1
    simpa only [List.nil_append,eq] using a
  | cons y p =>
    obtain ⟨eq,h'⟩ := ok_cons.mp h
    obtain ⟨hp,rest⟩ := high_cat.mp h'
    exact ok_cons.mpr ⟨eq, high_cat.mpr ⟨hp,a.1.lower (high_cons.mp rest).1⟩⟩

theorem high.shifted (h : high (i+1) w) (l : ℕ) : high (l+1) (shift (insert i l) w) := by
  intro y hy
  unfold shift at hy
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp hy
  simp only [act, idx_insert,if_neg (Nat.not_lt.mpr (h x m))]
  exact Nat.le_add_right ..

theorem high.grafted (h : high (i+1) w) (il : i < l) (hb : high (i+1) g) :
    high (i+1) (graft w i l a g) :=
  high_cat.mpr ⟨h,high_cons.mpr ⟨il,(hb.shifted l).lower (by omega)⟩⟩

theorem high.branches (h : high (i+1) w) (il : i < l) (a m) :
    high (i+1) (Word.branches w i l a m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [branches_succ]
    exact h.grafted il ih

theorem ok.copies (h : ok d w) (m : ℕ) : ok d (Word.copies w m) := by
  induction m with
  | zero => exact ok_nil
  | succ m ih =>
    rw [copies_succ]
    exact h.cat ih

theorem slot.valid (s : slot w i e g z) (h : ok d w) : ok d z := by
  obtain ⟨p,l,v,r,rfl,_,hg,rfl⟩ := s
  exact h.sub (ok_cons.mpr ⟨rfl,(hg.shifted l).lower (Nat.le_succ _)⟩)

theorem step.valid (s : step d g z) (h : ok d g) : ok d z := by
  rcases s with ⟨x,rfl⟩ | ⟨p,i,e,w,l,v,rfl,_,il,hw,
    (⟨m,rfl⟩|⟨r,m,_,rfl⟩)⟩
  · exact h.left
  · exact h.sub ((ok_cons.mpr ⟨rfl,hw.lower (Nat.le_succ _)⟩).copies m)
  · exact h.sub (ok_cons.mpr ⟨rfl,(hw.branches il _ _).lower (Nat.le_succ _)⟩)

theorem no_slot (i e g z) : ¬slot [] i e g z := by
  rintro ⟨w,l,v,r,eq,_⟩
  simp at eq

theorem no_step (d z) : ¬step d [] z := by
  rintro (⟨x,eq⟩|⟨p,i,e,w,l,v,eq,_⟩) <;> simp at eq


end Word

end BMSBounds.Forest

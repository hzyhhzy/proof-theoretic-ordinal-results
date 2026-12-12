import ACA.Calculus

/-! Invert the disjunctive side. Recurse only along the other
proof, reserving the fixed initial height β+1 for the inverted premise. -/

namespace BMSBounds.ACA
open Ordinal
variable {R : ℕ → ℕ → Prop} {k : ℕ} {α β : Ordinal.{0}}

open Form
variable {Γ Δ : Ctx} {f : ℕ → Form}

/-- Inverting a disjunction costs no height. The context may contain
an additional copy, as occurs when the principal formula was retained. -/
theorem Der.invert (p : Der R k Γ α) (j : ℕ) (s : Γ ⊆ insert (any f) Δ)
    (u : f j ∈ Δ) : Der R k Δ α := by
  induction p generalizing Δ with
  | bad m => exact .bad ((Set.mem_insert_iff.mp (s m)).resolve_left (by simp))
  | clash x y =>
    exact .clash ((Set.mem_insert_iff.mp (s x)).resolve_left (by simp))
      ((Set.mem_insert_iff.mp (s y)).resolve_left (by simp))
  | pick m i lt _ ih =>
    exact .pick ((Set.mem_insert_iff.mp (s m)).resolve_left (by simp)) i lt
      (ih (add_extra s _) (.inr u))
  | split m lt _ ih =>
    rcases s m with eq | a
    · obtain rfl := Form.any.inj eq
      exact (ih j (Set.insert_subset (Set.mem_insert_of_mem _ u) s) u).raise (lt j).le
    · exact .split a lt fun i => ih i (add_extra s _) (.inr u)
  | first lt _ ih => exact .first lt fun i => ih i (add_extra s _) (.inr u)
  | down m lt _ ih =>
    exact .down ((Set.mem_insert_iff.mp (s m)).resolve_left (by simp)) lt
      fun i r => ih i r (add_extra s _) (.inr u)
  | cut h a b _ _ ih jh =>
    exact .cut h a b
      (ih (add_extra s _) (.inr u)) (jh (add_extra s _) (.inr u))

def Main : Form → Prop
  | test b => b = true
  | lit _ b => b = false
  | all _ => True
  | any _ => False

theorem orient (a : Form) : Main a ∨ Main a.dual := by
  cases a with
  | test b | lit _ b => cases b <;> simp [Main,dual]
  | all f | any f => simp [Main,dual]

theorem stored {a b : Form} (s : Γ ⊆ insert a Δ) (p : Main a) (no : ¬ Main b)
    (m : b ∈ Γ) : b ∈ Δ :=
  (Set.mem_insert_iff.mp (s m)).resolve_left fun e => no (e.symm ▸ p)

theorem Der.reduce {a : Form} (p : Der R k Γ α) (main : Main a) (small : Small (k+1) a)
    (s : Γ ⊆ insert a Δ) (q : Der R k (insert a.dual Δ) β) :
    Der R k Δ (β+1+α) := by
  induction p generalizing Δ with
  | bad m => exact .bad (stored s main (by simp [Main]) m)
  | clash yes no =>
    have t := stored s main (by simp [Main]) yes
    rcases s no with e | h
    · subst a
      exact (q.weak (Set.insert_subset t Set.Subset.rfl)).raise
        ((le_self_add : β ≤ β+1).trans le_self_add)
    exact .clash t h
  | pick m i lt _ ih =>
    rcases s m with eq | h
    · subst a
      have u := ih (add_extra s _) (q.extra _)
      have v := q.invert i (Set.insert_subset_insert (Set.subset_insert ..)) (Set.mem_insert _ _)
      exact .cut (small i) (add_lt_add_right lt _) (lt_of_lt_of_le
        (lt_add_one β) le_self_add) u v
    exact .pick h i (add_lt_add_right lt _) (ih (add_extra s _) (q.extra _))
  | split m lt _ ih =>
    exact .split (stored s main (by simp [Main]) m)
      (fun i => add_lt_add_right (lt i) (β+1)) fun i => ih i (add_extra s _) (q.extra _)
  | first lt _ ih =>
    exact .first (fun i => add_lt_add_right (lt i) (β+1))
      fun i => ih i (add_extra s _) (q.extra _)
  | down m lt _ ih =>
    exact .down (stored s main (by simp [Main]) m) (fun i r => add_lt_add_right (lt i r) (β+1))
      fun i r => ih i r (add_extra s _) (q.extra _)
  | cut h l r _ _ ih jh =>
    exact .cut h (add_lt_add_right l _) (add_lt_add_right r _)
      (ih (add_extra s _) (q.extra _)) (jh (add_extra s _) (q.extra _))

#print axioms Der.reduce

end BMSBounds.ACA

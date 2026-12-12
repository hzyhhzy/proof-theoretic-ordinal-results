import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.SetTheory.Ordinal.Principal

/-! A one-sided infinitary refutation calculus. Literals refer to a
single distinguished set, required to be nonempty and to have a smaller
member below each of its members. Other predicates will be expanded into
finite-depth formulas. -/

namespace BMSBounds.ACA
open Ordinal
variable {R : ℕ → ℕ → Prop} {k : ℕ} {α β : Ordinal.{0}}

inductive Form where
  | test (value : Bool)
  | lit (i : ℕ) (value : Bool)
  | all (f : ℕ → Form)
  | any (f : ℕ → Form)

namespace Form

def dual : Form → Form
  | test b => test (!b)
  | lit i b => lit i (!b)
  | all f => any fun i => (f i).dual
  | any f => all fun i => (f i).dual

@[simp] theorem dual_dual (a : Form) : a.dual.dual = a := by
  induction a with
  | test b | lit _ b => simp [dual]
  | all f ih | any f ih => simp [dual,ih]

/-- Strict upper bound on the logical depth. -/
def Small : ℕ → Form → Prop
  | 0, _ => False
  | _+1, test _ | _+1, lit _ _ => True
  | k+1, all f | k+1, any f => ∀ i, Small k (f i)

theorem Small.dual {a : Form} (h : Small k a) : Small k a.dual := by
  induction k generalizing a with
  | zero => exact h.elim
  | succ k ih =>
    cases a with
    | test | lit => trivial
    | all f | any f => exact fun i => ih (h i)

theorem Small.up {a : Form} {l : ℕ} (h : Small k a) (le : k ≤ l) : Small l a := by
  induction k generalizing a l with
  | zero => exact h.elim
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      cases a with
      | test | lit => trivial
      | all f | any f => exact fun i => ih (h i) (by omega)

end Form

open Form
abbrev Ctx := Set Form

/-- A derivation refutes all the requirements in the context taken
together. No side condition about effectiveness of a proof tree is needed. -/
inductive Der (R : ℕ → ℕ → Prop) (k : ℕ) : Ctx → Ordinal.{0} → Prop where
  | bad {Γ α} (m : test false ∈ Γ) : Der R k Γ α
  | clash {Γ α i} (yes : lit i true ∈ Γ) (no : lit i false ∈ Γ) : Der R k Γ α
  | pick {Γ α β f} (m : all f ∈ Γ) (i : ℕ) (lt : β < α) (p : Der R k (insert (f i) Γ) β) :
      Der R k Γ α
  | split {Γ α f} {b : ℕ → Ordinal.{0}} (m : any f ∈ Γ)
      (lt : ∀ i, b i < α) (p : ∀ i, Der R k (insert (f i) Γ) (b i)) : Der R k Γ α
  | first {Γ α} {b : ℕ → Ordinal.{0}} (lt : ∀ i, b i < α)
      (p : ∀ i, Der R k (insert (lit i true) Γ) (b i)) : Der R k Γ α
  | down {Γ α x} {b : ℕ → Ordinal.{0}} (m : lit x true ∈ Γ) (lt : ∀ i, R i x → b i < α)
      (p : ∀ i, R i x → Der R k (insert (lit i true) Γ) (b i)) : Der R k Γ α
  | cut {Γ α β γ a} (size : Small k a) (l : β < α) (r : γ < α)
      (p : Der R k (insert a Γ) β) (q : Der R k (insert a.dual Γ) γ) : Der R k Γ α

variable {Γ Δ : Ctx} {l : ℕ}

theorem Der.enlarge (p : Der R k Γ α) (s : Γ ⊆ Δ) (t : k ≤ l) (u : α ≤ β) :
    Der R l Δ β := by
  induction p generalizing Δ β with
  | bad m => exact .bad (s m)
  | clash x y => exact .clash (s x) (s y)
  | pick m i lt _ ih => exact .pick (s m) i (lt.trans_le u) (ih (Set.insert_subset_insert s) le_rfl)
  | split m lt _ ih =>
    exact .split (s m) (fun i => (lt i).trans_le u)
      (fun i => ih i (Set.insert_subset_insert s) le_rfl)
  | first lt _ ih =>
    exact .first (fun i => (lt i).trans_le u)
      (fun i => ih i (Set.insert_subset_insert s) le_rfl)
  | down m lt _ ih =>
    exact .down (s m) (fun i r => (lt i r).trans_le u)
      (fun i r => ih i r (Set.insert_subset_insert s) le_rfl)
  | cut h a b _ _ ih jh =>
    exact .cut (h.up t) (a.trans_le u) (b.trans_le u)
      (ih (Set.insert_subset_insert s) le_rfl) (jh (Set.insert_subset_insert s) le_rfl)

theorem Der.weak (p : Der R k Γ α) (s : Γ ⊆ Δ) : Der R k Δ α := p.enlarge s le_rfl le_rfl
theorem Der.raise (p : Der R k Γ α) (s : α ≤ β) : Der R k Γ β := p.enlarge Set.Subset.rfl le_rfl s
theorem Der.grade (p : Der R k Γ α) (s : k ≤ l) : Der R l Γ α := p.enlarge Set.Subset.rfl s le_rfl

theorem add_extra {a : Form} (s : Γ ⊆ insert a Δ) (b : Form) :
    insert b Γ ⊆ insert a (insert b Δ) := by
  rw [Set.insert_comm a]
  exact Set.insert_subset_insert s

theorem Der.add (p : Der R k Γ α) (a : Form) : Der R k (insert a Γ) α :=
  p.weak (Set.subset_insert ..)

theorem Der.extra {a : Form} (p : Der R k (insert a Γ) α) (b : Form) :
    Der R k (insert a (insert b Γ)) α := p.weak (Set.insert_subset_insert (Set.subset_insert ..))

#print axioms Der.enlarge

end BMSBounds.ACA

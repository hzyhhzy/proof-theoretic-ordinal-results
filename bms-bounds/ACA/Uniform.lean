import ACA.Elimination
import ACA.Names

/-! The height and cut bound of a refutation must work simultaneously
for every numerical assignment. These bounds need only be uniform for
one fixed finite list of requirements. -/

namespace BMSBounds.ACA
open Ordinal
variable {R : ℕ → ℕ → Prop} {k : ℕ} {α β : Ordinal.{0}}

open Form
variable {Γ : Ctx} {a : Form}

def cost : ℕ → Ordinal.{0}
  | 0 => 0
  | n+1 => cost n + 1 + 1

theorem add_small (a : α < epsilon 0) (b : β < epsilon 0) : α + β < epsilon 0 := by
  have p := isPrincipal_add_omega0_opow (epsilon 0 : Ordinal.{0})
  rw [omega0_opow_epsilon] at p
  exact p a b

theorem inc_small (h : α < epsilon 0) : α+1 < epsilon 0 :=
  add_small h (one_lt_omega0.trans (omega0_lt_epsilon _))

theorem cost_small (k : ℕ) : cost k < epsilon 0 := by
  induction k with
  | zero => exact epsilon_pos _
  | succ _ ih => exact inc_small (inc_small ih)

theorem Der.identity {n : ℕ} (size : Small n a) (m : a ∈ Γ) (q : a.dual ∈ Γ) :
    Der R k Γ (cost n) := by
  induction n generalizing a Γ with
  | zero => exact size.elim
  | succ n ih =>
    cases a with
    | test b =>
      cases b
      · exact .bad m
      · exact .bad q
    | lit i b =>
      cases b
      · exact .clash q m
      · exact .clash m q
    | all f =>
      change any (fun i => (f i).dual) ∈ Γ at q
      apply Der.split (b:=fun _ => cost n+1) q (fun _ => lt_add_one _)
      intro i
      apply Der.pick (Set.mem_insert_of_mem _ m) i (lt_add_one _)
      exact ih (size i) (Set.mem_insert ..) (Set.mem_insert_of_mem _ (Set.mem_insert ..))
    | any f =>
      change all (fun i => (f i).dual) ∈ Γ at q
      apply Der.split (b:=fun _ => cost n+1) m (fun _ => lt_add_one _)
      intro i
      apply Der.pick (Set.mem_insert_of_mem _ q) i (lt_add_one _)
      exact ih (size i) (Set.mem_insert_of_mem _ (Set.mem_insert ..)) (Set.mem_insert ..)

abbrev Family := Val → Ctx
def Refutes (R : ℕ → ℕ → Prop) (P : Family) :=
  ∃ k α, α < epsilon 0 ∧ ∀ v, Der R k (P v) α
def Uniform (p : Val → Form) := ∃ k, ∀ v, Small k (p v)

variable {P Q : Family} {p : Val → Form}

theorem Refutes.common (h : Refutes R P) (g : Refutes R Q) :
    ∃ k α, α < epsilon 0 ∧ (∀ v, Der R k (P v) α) ∧ (∀ v, Der R k (Q v) α) := by
  obtain ⟨k,α,a,u⟩ := h
  obtain ⟨l,β,b,w⟩ := g
  exact ⟨max k l,max α β,max_lt a b,
    fun v => (u v).enlarge Set.Subset.rfl (le_max_left ..) (le_max_left ..),
    fun v => (w v).enlarge Set.Subset.rfl (le_max_right ..) (le_max_right ..)⟩

theorem refute_cut (u : Uniform p)
    (h : Refutes R (fun v => insert (p v) (P v)))
    (g : Refutes R (fun v => insert (p v).dual (P v))) : Refutes R P := by
  obtain ⟨n,a⟩ := u
  obtain ⟨k,α,b,r,s⟩ := h.common g
  exact ⟨max n k,α+1,inc_small b,fun v =>
    .cut ((a v).up (le_max_left ..)) (lt_add_one _) (lt_add_one _)
      ((r v).grade (le_max_right ..)) ((s v).grade (le_max_right ..))⟩

theorem refute_empty [IsWellOrder ℕ R] (w : epsilon 0 ≤ type R) :
    ¬Refutes R (fun _ => ∅) := by
  rintro ⟨_,_,s,p⟩
  exact w.not_gt (type_lt_of_derivation (p (fun _ => 0)) s)

#print axioms refute_empty

end BMSBounds.ACA

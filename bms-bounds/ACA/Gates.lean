import ACA.Diagram

/-! The gate for ∀y ¬(l(y) ∧ r(y)) has a two-way test when present,
and a fresh number witnessing both inputs when absent. -/

namespace BMSBounds.ACA
open Ordinal
variable {R : ℕ → ℕ → Prop} {k : ℕ} {α β : Ordinal.{0}}

open Form
variable {Γ : Ctx} {l r : ℕ → Form}

theorem Der.positive (u : gateForm l r ∈ Γ) (y : ℕ)
    (p : Der R k (insert (l y).dual Γ) α)
    (q : Der R k (insert (r y).dual Γ) α) : Der R k Γ (α+1+1) := by
  apply Der.pick u y (lt_add_one _)
  apply Der.split (b:=fun _ => α) (Set.mem_insert ..) (fun _ => lt_add_one _)
  intro i
  simp only [branch]
  split
  · exact p.extra _
  · exact q.extra _

theorem Der.negative (u : (gateForm l r).dual ∈ Γ)
    (p : ∀ y, Der R k (insert (l y) (insert (r y) Γ)) α) : Der R k Γ (α+1+1+1) := by
  change any (fun y => all (fun i => (branch (l y) (r y) i).dual)) ∈ Γ at u
  apply Der.split (b:=fun _ => α+1+1) u (fun _ => lt_add_one _)
  intro y
  have h := Set.mem_insert (all (fun i => (branch (l y) (r y) i).dual)) Γ
  apply Der.pick h 1 (lt_add_one _)
  apply Der.pick (Set.mem_insert_of_mem _ h) 0 (lt_add_one _)
  simp only [branch,if_true,Nat.one_ne_zero,if_false,dual_dual]
  exact (p y).weak (Set.insert_subset_insert (Set.insert_subset_insert (Set.subset_insert ..)))

variable [ops : BM4Numeric.Palette]
open ProofSearch GateSaturation
variable {G : Names} {D : List Literal} {i : ℕ} {s : Spec}

def LHS (s : Spec) (t u : NumericTerm) := s.left.fact s.params t u
def RHS (s : Spec) (t u : NumericTerm) := s.right.fact s.params t u

theorem gate_pos (e : G i = gate G s) (t u : NumericTerm)
    (l : Refutes R (context G ((LHS s t u).opposite :: .member i t :: D)))
    (r : Refutes R (context G ((RHS s t u).opposite :: .member i t :: D))) :
    Refutes R (context G (.member i t :: D)) := by
  obtain ⟨k,α,h,p,q⟩ := l.common r
  refine ⟨k,α+1+1,inc_small (inc_small h),fun v => ?_⟩
  have m := here G v (D:=.member i t :: D) (.head _)
  rw [read,e] at m
  apply Der.positive m (u.eval v)
  · simpa only [context,LHS,read_opposite,read_atom] using p v
  · simpa only [context,RHS,read_opposite,read_atom] using q v

theorem gate_neg (e : G i = gate G s) (t : NumericTerm)
    (all : ∀ u : NumericTerm,
      Refutes R (context G (LHS s t u :: RHS s t u :: .absent i t :: D))) :
    Refutes R (context G (.absent i t :: D)) := by
  have f := ((contextLocal G (.absent i t :: D)).both (termLocal t) Prod.mk).both
    ((atomLocal G s.params s.left).both (atomLocal G s.params s.right) Prod.mk) Prod.mk
  obtain ⟨j,fix⟩ := f.fresh
  obtain ⟨k,α,h,p⟩ := all (.var j)
  refine ⟨k,α+1+1+1,inc_small (inc_small (inc_small h)),fun v => ?_⟩
  have m := here G v (D:=.absent i t :: D) (.head _)
  rw [read,e] at m
  apply Der.negative m
  intro y
  obtain ⟨⟨c,num⟩,⟨left,right⟩⟩ := (Prod.mk.inj (fix v y)).imp Prod.mk.inj Prod.mk.inj
  have r := p (Function.update v j y)
  let w := Function.update v j y
  change Der R k (insert (read G w (LHS s t (.var j)))
    (insert (read G w (RHS s t (.var j))) (context G (.absent i t :: D) w))) α at r
  simp only [w,LHS,RHS,read_atom,NumericTerm.eval,Function.update_self,c,num,left,right] at r
  exact r

theorem gate_step (e : G i = gate G s) (t u : NumericTerm) (p : Possible R G D) :
    Possible R G ((LHS s t u).opposite :: .member i t :: D) ∨
    Possible R G ((RHS s t u).opposite :: .member i t :: D) ∨
    ∃ w, Possible R G (LHS s t w :: RHS s t w :: .absent i t :: D) := by
  unfold Possible
  by_contra! no
  rcases decision p (.member i t) with a | b
  · exact a (gate_pos e t u no.1 no.2.1)
  · exact b (gate_neg e t no.2.2)

#print axioms gate_step

end BMSBounds.ACA

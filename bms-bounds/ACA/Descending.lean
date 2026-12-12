import ACA.Diagram

/-! Realize the two requirements on the distinguished set. The
comparison is the very same numerical comparison used in the term model. -/

namespace BMSBounds.ACA
open Ordinal
variable {R : ℕ → ℕ → Prop} {k : ℕ} {α β : Ordinal.{0}}

open Form

theorem Der.discard {Γ : Ctx} (p : Der R k (insert (test true) Γ) α) :
    Der R (k+1) Γ (α+1) := by
  apply Der.cut (a:=test true) (β:=α) (γ:=α) (by trivial) (lt_add_one _) (lt_add_one _)
  · exact p.grade (Nat.le_succ _)
  · exact .bad (Set.mem_insert ..)

variable [ops : BM4Numeric.Palette]
open ProofSearch RootSearch
variable {G : Names} {D : List Literal}

theorem first_step (g : Registered G) (p : Possible R G D) :
    ∃ y, Possible R G (.member 0 y :: D) := by
  unfold Possible
  by_contra! no
  obtain ⟨j,f⟩ := (contextLocal G D).fresh
  obtain ⟨k,α,h,u⟩ := no (.var j)
  apply p
  refine ⟨k,α+1,inc_small h,fun v => ?_⟩
  apply Der.first (b:=fun _ => α) (fun _ => lt_add_one _)
  intro i
  let w := Function.update v j i
  have r := u w
  change Der R k (insert ((G 0).read w (w j)) (context G D w)) α at r
  rw [g.base] at r
  simpa only [root,w,Function.update_self,f] using r

theorem refute_member (g : Registered G) (cmpR : ∀ y x, R y x → RootSearch.cmp y x = 0)
    (t : NumericTerm)
    (no : ∀ y, Refutes R (context G (less y t :: .member 0 y :: D))) :
    Refutes R (context G (.member 0 t :: D)) := by
  obtain ⟨j,f⟩ := ((contextLocal G D).both (termLocal t) Prod.mk).fresh
  obtain ⟨k,α,h,u⟩ := no (.var j)
  refine ⟨k+1,α+1+1,inc_small (inc_small h),fun v => ?_⟩
  change Der R _ (insert ((G 0).read v (t.eval v)) (context G D v)) _
  rw [g.base]
  apply Der.down (x:=t.eval v) (b:=fun _ => α+1) (Set.mem_insert ..) (fun _ _ => lt_add_one _)
  intro i lt
  let w := Function.update v j i
  obtain ⟨c,a⟩ := Prod.mk.inj (f v i)
  have r := u w
  change Der R k (insert (test (decide (RootSearch.cmp (w j) (t.eval w) = 0)))
    (insert ((G 0).read w (w j)) (context G D w))) α at r
  simp only [g.base,root,w,Function.update_self,c,a,cmpR _ _ lt,decide_true] at r
  exact r.discard.extra _

theorem smaller_step (g : Registered G) (cmpR : ∀ y x, R y x → RootSearch.cmp y x = 0)
    (t : NumericTerm) (p : Possible R G D) :
    Possible R G (.absent 0 t :: D) ∨
      ∃ y, Possible R G (less y t :: .member 0 y :: D) := by
  unfold Possible
  by_contra! no
  rcases decision p (.member 0 t) with u | v
  · exact u (refute_member g cmpR t no.2)
  exact v no.1

#print axioms smaller_step

end BMSBounds.ACA

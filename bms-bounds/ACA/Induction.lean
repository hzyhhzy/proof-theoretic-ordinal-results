import ACA.Diagram

/-! Use finitely many cuts on each standard numerical instance of a
name, with common height bound α+ω over all instances. -/

namespace BMSBounds.ACA
open Ordinal
variable {R : ℕ → ℕ → Prop} {k : ℕ} {α β : Ordinal.{0}}

open Form

theorem Der.number {Γ : Ctx} {f : ℕ → Form}
    (size : ∀ x, Small k (f x)) (zero : Der R k (insert (f 0).dual Γ) α)
    (step : ∀ x, Der R k (insert (f x) (insert (f (x+1)).dual Γ)) α) :
    ∀ x, Der R k (insert (f x).dual Γ) (α+(x:Ordinal.{0})) := by
  intro x
  induction x with
  | zero => simpa using zero
  | succ x ih =>
    rw [Nat.cast_succ,←add_assoc]
    exact .cut (size x) (le_self_add.trans_lt (lt_add_one _))
      (lt_add_one _) (step x) (ih.extra _)

variable [ops : BM4Numeric.Palette]
open ProofSearch InductionSearch
variable {G : Names} {D : List Literal} {i : ℕ}

theorem refute_failure (a : GateCompiler.ArithmeticOperations ops)
    (base : Refutes R (context G (.absent i (.numeral 0) :: D)))
    (step : ∀ u, Refutes R (context G (.member i u :: .absent i (nextNum u) :: D)))
    (t : NumericTerm) : Refutes R (context G (.absent i t :: D)) := by
  obtain ⟨j,x⟩ := ((contextLocal G D).both (G i).support Prod.mk).fresh
  obtain ⟨l,α,h,b,s⟩ := base.common (step (.var j))
  obtain ⟨n,m⟩ := (G i).depth
  let k := max n l
  refine ⟨k,α+omega0,add_small h (omega0_lt_epsilon _),fun v => ?_⟩
  let f := (G i).read v
  have all (y : ℕ) : Der R k (insert (f y) (insert (f (y+1)).dual (context G D v))) α := by
    let w := Function.update v j y
    have e : (nextNum (.var j)).eval w = y+1 := by
      change ops.applyIndex 3 (ops.pairCode (w j) 1) = _
      rw [a.pair_eq,a.add]
      simp [w]
    obtain ⟨c,r⟩ := Prod.mk.inj (x v y)
    have q := s w
    change Der R l (insert ((G i).read w (w j))
      (insert ((G i).read w ((nextNum (.var j)).eval w)).dual (context G D w))) α at q
    rw [e] at q
    simp only [w,Function.update_self,c,r] at q
    exact q.grade (le_max_right ..)
  have run := Der.number (f:=f) (fun y => (m v y).up (le_max_left ..))
    ((b v).grade (le_max_right ..)) all (t.eval v)
  exact run.raise (add_lt_add_right (natCast_lt_omega0 _) _).le

theorem induction_step (a : GateCompiler.ArithmeticOperations ops)
    (i : ℕ) (t : NumericTerm) (p : Possible R G D) :
    Possible R G (.absent i (.numeral 0) :: D) ∨ Possible R G (.member i t :: D) ∨
    ∃ u, Possible R G (.member i u :: .absent i (nextNum u) :: D) := by
  unfold Possible
  by_contra! no
  rcases decision p (.member i t) with u | v
  · exact u no.2.1
  exact v (refute_failure a no.1 no.2.2 t)

#print axioms induction_step

end BMSBounds.ACA

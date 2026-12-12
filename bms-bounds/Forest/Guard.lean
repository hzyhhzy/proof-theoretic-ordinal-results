import Forest.Oracle

/-! A true arithmetic guard is compositional. Apply the record constructor
and discharge its fields one at a time with numerical formulas. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open CertifiedPresentation (Binary Unary Rel Holds at₁ at₂ at₁_read at₂_read)

namespace Uniform


open Scene
variable {C : Scene} {D : Algebra}

theorem last (C : Scene) : C.more.Val (fun _ v => v.2) := (Tm.last C).val
theorem origin (C : Scene) : C.Val (fun M _ => zero M) := (Tm.zero C).val
theorem numeral (C : Scene) (i : ℕ) : C.Val (fun M _ => number M i) := (Tm.number C i).val

theorem drop {x : C.more.Arguments}
    (eq : ∀ M p i, x M (p,i) = x M (p,zero M))
    (a : C.Val (fun M p => x M (p,zero M))) : C.more.Val x := by
  rw [show x = fun M s => x M (s.1,zero M) from funext fun M => funext fun s => eq M s.1 s.2]
  exact a.wk

macro "num_atom" : tactic => `(tactic|
  first
  | assumption
  | apply Uniform.last
  | apply Uniform.origin
  | apply Uniform.numeral
  | apply Val.succ
  | apply Ar.and
  | apply Ar.or
  | apply Ar.neg
  | apply Ar.all
  | apply Ar.ex
  | apply Ar.imp
  | apply Val.below
  | apply Val.eq
  | apply Val.ne
  | refine Uniform.drop (fun _ _ _ => rfl) ?_)

macro "numeric" e:ident : tactic => `(tactic|
  repeat' with_reducible (first
    | apply Effective.nil $e
    | apply Effective.valid $e
    | apply Effective.edge $e
    | apply Effective.join $e
    | apply Effective.node $e
    | apply Effective.emb $e
    | apply Effective.idx $e
    | apply Effective.move $e
    | apply Effective.step $e
    | apply Effective.hole $e
    | apply Effective.atTime $e
    | num_atom))

def Guard (p : Model → Prop) : Prop :=
  ∃ φ : Sentence sig, Arithmetic φ ∧ φ.TrueIn fullModel ∧ ∀ M, φ.TrueIn M → p M

variable {p q : Model → Prop}

theorem Guard.ofTrue (a : ∀ M, p M) : Guard p :=
  ⟨.truth,trivial,trivial,fun M _ => a M⟩

theorem Guard.ofAr (a : closed.Ar (fun M _ => p M)) (b : p fullModel) : Guard p := by
  obtain ⟨φ,t,h⟩ := sentence a
  exact ⟨φ,t,(h _).mpr b,fun M => (h M).mp⟩

theorem Guard.apply (f : Guard (fun M => p M → q M)) (a : Guard p) : Guard q := by
  obtain ⟨φ,t,h,u⟩ := f
  obtain ⟨ψ,w,b,v⟩ := a
  exact ⟨.conj φ ψ,⟨t,w⟩,⟨h,b⟩,fun M e => u M e.1 (v M e.2)⟩

theorem Guard.use (f : Guard (fun M => p M → q M)) (a : closed.Ar (fun M _ => p M))
    (b : p fullModel) : Guard q := f.apply (.ofAr a b)

theorem Guard.both (a : Guard p) (b : Guard q) : Guard (fun M => p M ∧ q M) :=
  ((Guard.ofTrue (p:=fun M => p M → q M → p M ∧ q M) (fun _ => And.intro)).apply a).apply b

theorem protectHorizontal (e : Effective D) (u : Horizontal (D fullModel)) :
    Guard (fun M => Horizontal (D M)) := by
  have t0 := Guard.ofTrue (fun M => @Horizontal.mk M (D M))
  have t1 := t0.use (by numeric e) u.empty
  have t2 := t1.use (by numeric e) u.join
  have t3 := t2.use (by numeric e) u.right
  have t4 := t3.use (by numeric e) u.node
  have t5 := t4.use (by numeric e) u.stop
  have t6 := t5.use (by numeric e) u.stopHole
  have t7 := t6.use (by numeric e) u.step
  have t8 := t7.use (by numeric e) u.hole
  exact t8

end Uniform

end BMSBounds.Forest

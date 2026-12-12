import Forest.Frames

/-! Uniform arithmetic syntax for the true numerical guard. Quantifiers
range over numbers of the current model. A single formula is chosen
before the model and environment. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open CertifiedPresentation (Binary Unary Rel Holds at₁ at₂ at₁_read at₂_read)

namespace Uniform


abbrev Model := Structure.{0,0,0,0} sig

structure Scene where
  D : Model → Type
  B : SortContext sig
  F : SortContext sig
  env : ∀ M, D M → Env M B F

namespace Scene

abbrev more (C : Scene) : Scene :=
  ⟨fun M => C.D M × Num M,N::C.B,C.F,fun M v => (C.env M v.1).pushBound (sort:=N) v.2⟩
abbrev Arguments (C : Scene) := ∀ M, C.D M → Num M
abbrev Test (C : Scene) := ∀ M, C.D M → Prop

def Tm (C : Scene) (f : C.Arguments) : Prop :=
  ∃ t : NT C.B C.F, ∀ M v, t.eval (C.env M v) = f M v
def Ar (C : Scene) (P : C.Test) : Prop :=
  ∃ φ : Formula sig C.B C.F, Arithmetic φ ∧ ∀ M v, φ.satisfies (C.env M v) ↔ P M v
def Val (C : Scene) (f : C.Arguments) : Prop :=
  C.more.Ar (fun M v => f M v.1 = v.2)

variable {C : Scene} {x y : C.Arguments} {p q : C.Test}

theorem Ar.congr (b : C.Ar p) (e : ∀ M v, p M v ↔ q M v) : C.Ar q := by
  obtain ⟨φ,a,h⟩ := b
  exact ⟨φ,a,fun M v => (h M v).trans (e M v)⟩

theorem Ar.and (a : C.Ar p) (b : C.Ar q) : C.Ar (fun M v => p M v ∧ q M v) := by
  obtain ⟨φ,u,h⟩ := a
  obtain ⟨ψ,w,g⟩ := b
  exact ⟨.conj φ ψ,⟨u,w⟩,fun M v => and_congr (h M v) (g M v)⟩

theorem Ar.or (a : C.Ar p) (b : C.Ar q) : C.Ar (fun M v => p M v ∨ q M v) := by
  obtain ⟨φ,u,h⟩ := a
  obtain ⟨ψ,w,g⟩ := b
  exact ⟨.disj φ ψ,⟨u,w⟩,fun M v => or_congr (h M v) (g M v)⟩

theorem Ar.imp (a : C.Ar p) (b : C.Ar q) : C.Ar (fun M v => p M v → q M v) := by
  obtain ⟨φ,u,h⟩ := a
  obtain ⟨ψ,w,g⟩ := b
  exact ⟨.imp φ ψ,⟨u,w⟩,fun M v => imp_congr (h M v) (g M v)⟩

theorem Ar.neg (a : C.Ar p) : C.Ar (fun M v => ¬p M v) := by
  obtain ⟨φ,u,h⟩ := a
  exact ⟨.neg φ,u,fun M v => not_congr (h M v)⟩

theorem Ar.ex {f : ∀ M, C.D M → Num M → Prop}
    (a : C.more.Ar (fun M v => f M v.1 v.2)) : C.Ar (fun M v => ∃ j, f M v j) := by
  obtain ⟨φ,u,h⟩ := a
  exact ⟨.existsE N φ,⟨rfl,u⟩,fun M v => exists_congr (fun j => h M (v,j))⟩

theorem Ar.all {f : ∀ M, C.D M → Num M → Prop}
    (a : C.more.Ar (fun M v => f M v.1 v.2)) : C.Ar (fun M v => ∀ j, f M v j) := by
  obtain ⟨φ,u,h⟩ := a
  exact ⟨.forallE N φ,⟨rfl,u⟩,fun M v => forall_congr' (fun j => h M (v,j))⟩

theorem Tm.last (C : Scene) : C.more.Tm (fun _ v => v.2) := ⟨.bvar .here,fun _ _ => rfl⟩

theorem Tm.wk (a : C.Tm x) : C.more.Tm (fun M v => x M v.1) := by
  obtain ⟨t,u⟩ := a
  exact ⟨t.weakenBound N,fun M v => (Term.eval_weakenBound ..).trans (u M v.1)⟩

theorem Tm.number (C : Scene) (n : ℕ) : C.Tm (fun M _ => number M n) :=
  ⟨cutNumeral n,fun _ _ => cutNumeral_model ..⟩

theorem Tm.zero (C : Scene) : C.Tm (fun M _ => zero M) := Tm.number C 0

theorem Tm.succ (a : C.Tm x) : C.Tm (fun M v => succ (x M v)) := by
  obtain ⟨t,u⟩ := a
  exact ⟨.app (σ:=sig) Func.succ (.cons t .nil),fun M v => congrArg (DiagramColumns.succ (M:=M)) (u M v)⟩

theorem Tm.eq (a : C.Tm x) (b : C.Tm y) : C.Ar (fun M v => x M v = y M v) := by
  obtain ⟨t,u⟩ := a
  obtain ⟨s,w⟩ := b
  exact ⟨.equal t s,rfl,fun M v => Iff.of_eq (congrArg₂ Eq (u M v) (w M v))⟩

theorem Tm.below (a : C.Tm x) (b : C.Tm y) :
    C.Ar (fun M v => below (x M v) (y M v)) := by
  obtain ⟨t,u⟩ := a
  obtain ⟨s,w⟩ := b
  exact ⟨DiagramColumns.belowAt t s,⟨rfl,rfl⟩,fun M v => (DiagramColumns.below_read ..).trans
    (Iff.of_eq (congrArg₂ (DiagramColumns.below (M:=M)) (u M v) (w M v)))⟩

theorem Tm.rel {r : Binary} (h : Arithmetic r) (a : C.Tm x) (b : C.Tm y) :
    C.Ar (fun M v => Rel r (x M v) (y M v)) := by
  obtain ⟨t,u⟩ := a
  obtain ⟨s,w⟩ := b
  refine ⟨at₂ r t s,arithmetic_subst _ _ h,fun M v => (at₂_read ..).trans ?_⟩
  rw [u,w]

theorem Tm.holds {r : Unary} (h : Arithmetic r) (a : C.Tm x) :
    C.Ar (fun M v => Holds r (x M v)) := by
  obtain ⟨t,u⟩ := a
  refine ⟨at₁ r t,arithmetic_subst _ _ h,fun M v => (at₁_read ..).trans ?_⟩
  rw [u]

theorem Tm.val (a : C.Tm x) : C.Val x := a.wk.eq (Tm.last _)

theorem Val.wk (a : C.Val x) : C.more.Val (fun M v => x M v.1) := by
  obtain ⟨φ,h,g⟩ := a
  let s : Substitution sig (N::C.B) C.F (N::N::C.B) C.F :=
    .map (fun i => match i with
      | .here => .bvar .here | .there j => .bvar (.there (.there j))) (fun i => .fvar i)
  refine ⟨φ.substitute s,arithmetic_subst _ _ h,fun M v => ?_⟩
  rw [Formula.satisfies_substitute]
  apply Iff.trans _ (g M (v.1.1,v.2))
  apply Iff.of_eq
  apply congrArg φ.satisfies
  apply Env.ext
  · intro _ i
    cases i <;> rfl
  · intros; rfl

theorem Val.bind (a : C.Val x) (f : ∀ M, C.D M → Num M → Prop)
    (b : C.more.Ar (fun M v => f M v.1 v.2)) :
    C.Ar (fun M v => f M v (x M v)) := by
  refine (Ar.ex (f:=fun M v i => x M v = i ∧ f M v i) (Ar.and a b)).congr ?_
  exact fun M v => ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩

theorem Val.pairTest (a : C.Val x) (b : C.Val y)
    (f : ∀ M, Num M → Num M → Prop)
    (test : ∀ {Z : Scene} {u v}, Z.Tm u → Z.Tm v →
      Z.Ar (fun M z => f M (u M z) (v M z))) :
    C.Ar (fun M z => f M (x M z) (y M z)) :=
  a.bind (fun M z i => f M i (y M z))
    (b.wk.bind (fun M z j => f M z.2 j) (test (Tm.last _).wk (Tm.last _)))

theorem Val.eq (a : C.Val x) (b : C.Val y) : C.Ar (fun M v => x M v = y M v) :=
  a.pairTest b (fun _ => Eq) Tm.eq

theorem Val.ne (a : C.Val x) (b : C.Val y) : C.Ar (fun M v => x M v ≠ y M v) :=
  (a.eq b).neg

theorem Val.below (a : C.Val x) (b : C.Val y) :
    C.Ar (fun M v => below (x M v) (y M v)) :=
  a.pairTest b (fun _ => DiagramColumns.below) Tm.below

theorem Val.succ (a : C.Val x) : C.Val (fun M v => succ (x M v)) :=
  a.wk.bind (fun _ v i => DiagramColumns.succ i = v.2)
    ((Tm.last _).succ.eq (Tm.last _).wk)

end Scene

def closed : Scene := ⟨fun _ => Unit,[],[],fun _ _ => Env.empty⟩

theorem sentence {p : Model → Prop} (a : closed.Ar (fun M _ => p M)) :
    ∃ φ : Sentence sig, Arithmetic φ ∧ ∀ M, φ.TrueIn M ↔ p M := by
  obtain ⟨φ,h,e⟩ := a
  exact ⟨φ,h,fun M => e M ()⟩

end Uniform

end BMSBounds.Forest

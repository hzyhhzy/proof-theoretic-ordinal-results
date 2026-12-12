import FragmentPairing
import FragmentTests

/-! Arithmetic with external parameters, in the original two-sorted
signature. A bit predicate need not be a primitive set variable: it may
itself be a fibre of a formula. All quantifiers introduced here are over
the number sort, including when that sort is nonstandard. -/

namespace BMSBounds.ColumnDescent
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
variable {M : Structure.{0,0,0,0} sig}

abbrev Bits (M : Structure.{0,0,0,0} sig) := Num M → Prop
def bits (R : Real M) : Bits M := fun i => member i R
def part (R : Bits M) (i : Num M) : Bits M := fun x => R (pair i x)
def owns (A X : Bits M) := ∃ i, part A i = X

structure Context (M : Structure.{0,0,0,0} sig) where
  D : Type
  B : SortContext sig
  F : SortContext sig
  atEnv : D → Env M B F

namespace Context
abbrev more (C : Context M) : Context M :=
  ⟨C.D × Num M, N::C.B, C.F, fun p => (C.atEnv p.1).pushBound (sort := N) p.2⟩
def Tm (C : Context M) (f : C.D → Num M) :=
  ∃ t : NT C.B C.F, ∀ x, t.eval (C.atEnv x) = f x
def Ar (C : Context M) (p : C.D → Prop) :=
  ∃ a : Formula sig C.B C.F, ArithMatrix a ∧ ∀ x, a.satisfies (C.atEnv x) ↔ p x
def V (C : Context M) (X : C.D → Bits M) :=
  C.more.Ar (fun v => X v.1 v.2)

variable {C : Context M} {p q : C.D → Prop} {f g : C.D → Num M} {X Y : C.D → Bits M}

theorem Tm.last (C : Context M) : C.more.Tm (fun v => v.2) :=
  ⟨.bvar .here, fun _ => rfl⟩

theorem Tm.wk (h : C.Tm f) : C.more.Tm (fun v => f v.1) := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t.weakenBound N, fun v => (Term.eval_weakenBound ..).trans (ht v.1)⟩

theorem Tm.zero (C : Context M) : C.Tm (fun _ => DiagramColumns.zero M) :=
  ⟨.app Func.zero .nil, fun _ => rfl⟩

theorem Tm.succ (u : C.Tm f) : C.Tm (fun v => DiagramColumns.succ (f v)) := by
  obtain ⟨t,ht⟩ := u
  exact ⟨.app (σ := sig) Func.succ (.cons t .nil),fun v => congrArg DiagramColumns.succ (ht v)⟩

theorem Tm.number (C : Context M) (n : Nat) : C.Tm (fun _ => FormalEndpoint.number M n) := by
  induction n with
  | zero => exact Tm.zero _
  | succ _ ih => exact ih.succ

theorem Tm.pair (u : C.Tm f) (v : C.Tm g) :
    C.Tm (fun x => DiagramColumns.pair (f x) (g x)) := by
  obtain ⟨a,ha⟩ := u
  obtain ⟨b,hb⟩ := v
  exact ⟨DiagramColumns.pairAt a b,fun x => congrArg₂ DiagramColumns.pair (ha x) (hb x)⟩

theorem Tm.add (u : C.Tm f) (v : C.Tm g) :
    C.Tm (fun x => DiagramPairing.add (f x) (g x)) := by
  obtain ⟨a,ha⟩ := u
  obtain ⟨b,hb⟩ := v
  exact ⟨.app (σ := sig) Func.add (.cons a (.cons b .nil)),fun x => congrArg₂ DiagramPairing.add (ha x) (hb x)⟩

theorem Ar.congr (h : C.Ar p) (hp : ∀ v, p v ↔ q v) : C.Ar q := by
  obtain ⟨a,ha,sa⟩ := h
  exact ⟨a,ha,fun v => (sa v).trans (hp v)⟩

theorem Ar.wk (h : C.Ar p) : C.more.Ar (fun v => p v.1) := by
  obtain ⟨a,ha,ea⟩ := h
  let r : Substitution sig C.B C.F (N::C.B) C.F :=
    .map (fun i => .bvar (.there i)) (fun i => .fvar i)
  refine ⟨a.substitute r, HenkinGateGraphs.substitute_arith _ ha _,fun v => ?_⟩
  rw [Formula.satisfies_substitute]
  apply Iff.trans _ (ea v.1)
  apply Iff.of_eq
  apply congrArg a.satisfies
  apply Env.ext <;> intros <;> rfl

theorem Ar.and (u : C.Ar p) (v : C.Ar q) : C.Ar (fun x => p x ∧ q x) := by
  obtain ⟨a,ha,sa⟩ := u
  obtain ⟨b,hb,sb⟩ := v
  exact ⟨.conj a b,⟨ha,hb⟩,fun x => and_congr (sa x) (sb x)⟩

theorem Ar.or (u : C.Ar p) (v : C.Ar q) : C.Ar (fun x => p x ∨ q x) := by
  obtain ⟨a,ha,sa⟩ := u
  obtain ⟨b,hb,sb⟩ := v
  exact ⟨.disj a b,⟨ha,hb⟩,fun x => or_congr (sa x) (sb x)⟩

theorem Ar.imp (u : C.Ar p) (v : C.Ar q) : C.Ar (fun x => p x → q x) := by
  obtain ⟨a,ha,sa⟩ := u
  obtain ⟨b,hb,sb⟩ := v
  exact ⟨.imp a b,⟨ha,hb⟩,fun x => imp_congr (sa x) (sb x)⟩

theorem Ar.iff (u : C.Ar p) (v : C.Ar q) : C.Ar (fun x => p x ↔ q x) := by
  obtain ⟨a,ha,sa⟩ := u
  obtain ⟨b,hb,sb⟩ := v
  exact ⟨.iff a b,⟨ha,hb⟩,fun x => iff_congr (sa x) (sb x)⟩

theorem Ar.neg (u : C.Ar p) : C.Ar (fun x => ¬p x) := by
  obtain ⟨a,ha,sa⟩ := u
  exact ⟨.neg a,ha,fun x => not_congr (sa x)⟩

theorem Ar.false (C : Context M) : C.Ar (fun _ => False) :=
  ⟨.falsum,trivial,fun _ => Iff.rfl⟩

theorem Ar.eq (u : C.Tm f) (v : C.Tm g) : C.Ar (fun x => f x = g x) := by
  obtain ⟨a,sa⟩ := u
  obtain ⟨b,sb⟩ := v
  exact ⟨.equal a b,rfl,fun x => Iff.of_eq (congrArg₂ Eq (sa x) (sb x))⟩

theorem Ar.all {u : C.D → Num M → Prop} (h : C.more.Ar (fun v => u v.1 v.2)) :
    C.Ar (fun x => ∀ i, u x i) := by
  obtain ⟨a,ha,ea⟩ := h
  exact ⟨.forallE N a,⟨rfl,ha⟩,fun x => forall_congr' (fun i => ea (x,i))⟩

theorem Ar.ex {u : C.D → Num M → Prop} (h : C.more.Ar (fun v => u v.1 v.2)) :
    C.Ar (fun x => ∃ i, u x i) := by
  obtain ⟨a,ha,ea⟩ := h
  exact ⟨.existsE N a,⟨rfl,ha⟩,fun x => exists_congr (fun i => ea (x,i))⟩

theorem Ar.below (h : C.Tm f) (k : C.Tm g) :
    C.Ar (fun x => DiagramColumns.below (f x) (g x)) :=
  Ar.ex (u := fun x i => DiagramPairing.add (f x) (succ i) = g x)
    (Ar.eq (h.wk.add (Tm.last C).succ) k.wk)

theorem V.ofTerm (t : ST C.B C.F) : C.V (fun x => bits (t.eval (C.atEnv x))) := by
  let φ : Formula sig (N::C.B) C.F := .rel () (.cons (.bvar .here) (.cons (t.weakenBound N) .nil))
  refine ⟨φ, trivial, fun v => ?_⟩
  exact Iff.of_eq (congrArg (member v.2) (Term.eval_weakenBound ..))

theorem V.wk (h : C.V X) : C.more.V (fun v => X v.1) := by
  obtain ⟨a,ha,ea⟩ := h
  let r : Substitution sig (N::C.B) C.F (N::N::C.B) C.F :=
    .map (fun i => match i with
      | .here => .bvar .here | .there j => .bvar (.there (.there j))) (fun i => .fvar i)
  refine ⟨a.substitute r, HenkinGateGraphs.substitute_arith _ ha _,fun v => ?_⟩
  rw [Formula.satisfies_substitute]
  apply Iff.trans _ (ea (v.1.1,v.2))
  apply Iff.of_eq
  apply congrArg a.satisfies
  apply Env.ext
  · intro _ i
    cases i <;> rfl
  · intros; rfl

theorem V.atTm (h : C.V X) (u : C.Tm f) : C.Ar (fun x => X x (f x)) := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨t,ht⟩ := u
  let r : Substitution sig (N::C.B) C.F C.B C.F :=
    .map (fun i => match i with | .here => t | .there j => .bvar j) (fun i => .fvar i)
  refine ⟨a.substitute r, HenkinGateGraphs.substitute_arith _ ha _,fun v => ?_⟩
  rw [Formula.satisfies_substitute]
  apply Iff.trans _ (ea (v,f v))
  apply Iff.of_eq
  apply congrArg a.satisfies
  apply Env.ext
  · intro _ i
    cases i with
    | here => exact ht v
    | there => rfl
  · intros; rfl

theorem V.part (h : C.V X) (u : C.Tm f) :
    C.V (fun x => ColumnDescent.part (X x) (f x)) :=
  h.wk.atTm (u.wk.pair (Tm.last C))

theorem V.eq (h : C.V X) (k : C.V Y) : C.Ar (fun x => X x = Y x) := by
  apply Ar.congr (p := fun x => ∀ i, X x i ↔ Y x i)
  · exact Ar.all (h.iff k)
  · exact fun x => ⟨fun e => funext (fun i => propext (e i)),fun e i => e ▸ Iff.rfl⟩

theorem V.owns (h : C.V X) (k : C.V Y) :
    C.Ar (fun x => ColumnDescent.owns (X x) (Y x)) :=
  Ar.ex (u := fun x i => ColumnDescent.part (X x) i = Y x)
    ((h.wk.part (Tm.last C)).eq k.wk)

theorem V.realize {n} (hm : Theory.Models M (theory n)) (h : C.V X) (x : C.D) :
    ∃ R : Real M, bits R = X x := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨R,e⟩ := HenkinGateGraphs.comprehension_of_model hm a ha (C.atEnv x)
  exact ⟨R,funext fun i => propext ((e i).trans (ea (x,i)))⟩

end Context
end BMSBounds.ColumnDescent

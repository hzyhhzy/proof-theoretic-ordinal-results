import RelativeChains.Prenex
import RealSubmodel

/-! Projective predicates with literal prenex witnesses. The same formula
is evaluated over all submodels with the given numbers and singletons. -/

namespace BMSBounds.RelativeChains
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open RealSubmodel (Family model liftEnv lift_push arithmetic)

abbrev extend (C : ColumnDescent.Context M) : ColumnDescent.Context M :=
  ⟨C.D × Real M,S::C.B,C.F,fun v => (C.atEnv v.1).pushBound (sort:=S) v.2⟩

variable {C : ColumnDescent.Context M} {b : Bool} {h : Nat}

theorem termExt {f} (ht : C.Tm f) : (extend C).Tm (fun v => f v.1) := by
  obtain ⟨t,ht⟩ := ht
  exact ⟨t.weakenBound S,fun v => (Term.eval_weakenBound ..).trans (ht _)⟩

theorem valueExt {f} (ht : C.V f) : (extend C).V (fun v => f v.1) := by
  obtain ⟨a,ha,r⟩ := ht
  refine ⟨a.substitute (Prenex.ren _ (Prenex.shift C.B)),
    HenkinGateGraphs.substitute_arith _ ha _,fun v => ?_⟩
  exact (Prenex.shifted a (C.atEnv v.1.1) v.1.2 v.2).trans (r (v.1.1,v.2))

theorem newest (C : ColumnDescent.Context M) : (extend C).V (fun v => bits v.2) :=
  ColumnDescent.Context.V.ofTerm (C := extend C) (.bvar .here)

def field (A : Family M) : Domain M := fun x => ∃ R : Real M, A.belongs R ∧ bits R=x
def Singles (A : Family M) := ∀ i : Num M, ∃ R : Real (model A), ∀ j, member j R ↔ j=i

def Definable (C : ColumnDescent.Context M) (u : Bool) (k : Nat)
    (P : C.D → Domain M → Prop) :=
  ∃ a : Formula sig C.B C.F, Prefix u k a ∧
    ∀ (A : Family M), Singles A → ∀ (x : C.D) (e : Env (model A) C.B C.F),
      liftEnv A e = C.atEnv x → (a.satisfies e ↔ P x (field A))

namespace Definable
variable {P Q : C.D → Domain M → Prop}

theorem matrix {a} (m : C.Ar a) : Definable C b h (fun z _ => a z) := by
  obtain ⟨r,ar,eq⟩ := m
  refine ⟨r,.matrix ar,fun A _ x e he => (arithmetic A r ar e).symm.trans ?_⟩
  rw [he]; exact eq _

theorem congr (u : Definable C b h P) (r : ∀ x A, P x A ↔ Q x A) : Definable C b h Q := by
  obtain ⟨a,ha,sa⟩ := u
  exact ⟨a,ha,fun A s x e he => (sa A s x e he).trans (r _ _)⟩

theorem guard {a} (ar : C.Ar a) (u : Definable C b h P) :
    Definable C b h (fun z A => a z ∧ P z A) := by
  obtain ⟨p,pr,sp⟩ := u
  obtain ⟨r,hr,sr⟩ := ar
  obtain ⟨q,hq,sq⟩ := Prenex.guard pr hr
  refine ⟨q,hq,fun A s x e he => (sq _ _).trans (and_congr ?_ (sp A s x e he))⟩
  apply (arithmetic A r hr e).symm.trans
  rw [he]; exact sr _

theorem neg (u : Definable C b h P) : Definable C (!b) h (fun x A => ¬P x A) := by
  obtain ⟨p,pr,sp⟩ := u
  obtain ⟨q,hq,sq⟩ := Prenex.opposite pr
  exact ⟨q,hq,fun A s x e he => (sq _ _).trans (not_congr (sp A s x e he))⟩

theorem flip (u : Definable C false h P) : Definable C false (h+1) (fun x A => ¬P x A) := by
  obtain ⟨q,hq,r⟩ := u.neg
  exact ⟨q,.next hq,r⟩

theorem num {P : C.D → Num M → Domain M → Prop}
    (u : Definable C.more false (h+1) (fun v => P v.1 v.2)) :
    Definable C false (h+1) (fun x A => ∃ i, P x i A) := by
  obtain ⟨p,pr,sp⟩ := u
  obtain ⟨q,hq,sq⟩ := Prenex.num pr
  refine ⟨q,hq,fun A s x e he => (sq (model A) e s).trans (exists_congr fun i =>
    sp A s (x,i) (e.pushBound (sort:=N) i) ?_)⟩
  rw [lift_push,he]; rfl

theorem witness {P : C.D → Bits M → Domain M → Prop}
    (u : Definable (extend C) false (h+1) (fun v => P v.1 (bits v.2))) :
    Definable C false (h+1) (fun x A => someIn A (fun y => P x y A)) := by
  obtain ⟨p,pr,sp⟩ := u
  refine ⟨.existsE S p,.ex pr,fun A s x e he => ?_⟩
  have read (Y : Real (model A)) :=
    sp A s (x,Y.val) (e.pushBound (sort:=S) Y) (by rw [lift_push,he]; rfl)
  constructor
  · rintro ⟨Y,b⟩
    exact ⟨_,⟨Y.val,Y.property,rfl⟩,(read Y).mp b⟩
  · rintro ⟨_,⟨Y,hy,rfl⟩,b⟩
    exact ⟨⟨Y,hy⟩,(read _).mpr b⟩

end Definable

theorem dropValue {f : (extend C).D → Bits M} (no : ∀ v y, f v = f (v.1,y))
    (ht : ∀ y, C.V (fun v => f (v,y))) : (extend C).V f := by
  obtain ⟨Y⟩ := M.nonempty S
  have e : f = fun v => f (v.1,Y) := funext (fun v => no v Y)
  rw [e]; exact valueExt (ht Y)

theorem dropTerm {f : (extend C).D → Num M} (no : ∀ v y, f v = f (v.1,y))
    (ht : ∀ y, C.Tm (fun v => f (v,y))) : (extend C).Tm f := by
  obtain ⟨Y⟩ := M.nonempty S
  have e : f = fun v => f (v.1,Y) := funext (fun v => no v Y)
  rw [e]; exact termExt (ht Y)

macro "rc_atom" : tactic => `(tactic| first
  | apply newest
  | col_atom
  | refine dropValue (fun _ _ => rfl) (fun _ => ?_)
  | refine dropTerm (fun _ _ => rfl) (fun _ => ?_))

end BMSBounds.RelativeChains

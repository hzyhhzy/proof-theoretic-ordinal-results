import Ramified.Logic
import ProjectiveGraphs

/-! Representability in the ambient model with an exact block budget. -/

namespace BMSBounds.Ramified
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open RelativeChains (extend singles)
open RelativeChains.Prenex (opposite guard)
open HenkinGateGraphs (leftVar rightVar appendAssignment left_read right_read)

def Proj (C : ColumnDescent.Context M) (u : Bool) (k : Nat) (P : C.D → Prop) :=
  ∃ a : Formula sig C.B C.F, Prefix u k a ∧ ∀ x, a.satisfies (C.atEnv x) ↔ P x
abbrev Exist (C : ColumnDescent.Context M) (k : Nat) := Proj C false k
abbrev Univ (C : ColumnDescent.Context M) (k : Nat) := Proj C true k

variable {C : ColumnDescent.Context M} {b : Bool} {h k : Nat} {P Q : C.D → Prop}

namespace Proj

theorem ar (p : C.Ar P) : Proj C b h P := by
  obtain ⟨a,ha,r⟩ := p
  exact ⟨a,.matrix ha,r⟩

theorem toAr (p : Proj C b 0 P) : C.Ar P := by
  obtain ⟨a,ha,r⟩ := p
  exact ⟨a,Logic.zero ha,r⟩

theorem congr (p : Proj C b h P) (eq : ∀ x, P x ↔ Q x) : Proj C b h Q := by
  obtain ⟨a,ha,r⟩ := p
  exact ⟨a,ha,fun x => (r x).trans (eq x)⟩

theorem weaken (p : Proj C b h P) : Proj C b (h+1) P := by
  obtain ⟨a,ha,r⟩ := p
  exact ⟨a,.weaken ha,r⟩

theorem up (p : Proj C b h P) (le : h ≤ k) : Proj C b k P := by
  induction le with
  | refl => exact p
  | step _ ih => exact ih.weaken

theorem turn (p : Proj C b h P) : Proj C (!b) (h+1) P := by
  obtain ⟨a,ha,r⟩ := p
  cases b <;> exact ⟨a,.next ha,r⟩

theorem neg (p : Proj C b h P) : Proj C (!b) h (fun x => ¬P x) := by
  obtain ⟨a,ha,r⟩ := p
  obtain ⟨d,hd,s⟩ := opposite ha
  exact ⟨d,hd,fun x => (s M _).trans (not_congr (r x))⟩

theorem both (p : Proj C b h P) (q : Proj C b h Q) : Proj C b h (fun x => P x ∧ Q x) := by
  obtain ⟨a,ha,r⟩ := p
  obtain ⟨d,hd,s⟩ := q
  obtain ⟨f,hf,t⟩ := Logic.combine ha hd
  exact ⟨f,hf,fun x => (t M _).trans (and_congr (r x) (s x))⟩

theorem either (p : Proj C b h P) (q : Proj C b h Q) : Proj C b h (fun x => P x ∨ Q x) := by
  have u := (p.neg.both q.neg).neg
  rw [Bool.not_not] at u
  exact u.congr fun _ => by tauto

theorem imp (p : Proj C (!b) h P) (q : Proj C b h Q) : Proj C b h (fun x => P x → Q x) := by
  have u := p.neg
  rw [Bool.not_not] at u
  exact (u.either q).congr fun _ => by tauto

theorem num (hm : Theory.Models M (theory n)) {R : C.D → Num M → Prop}
    (p : Exist C.more (h+1) (fun x => R x.1 x.2)) :
    Exist C (h+1) (fun x => ∃ i, R x i) := by
  obtain ⟨a,ha,r⟩ := p
  obtain ⟨f,hf,s⟩ := RelativeChains.Prenex.num ha
  exact ⟨f,hf,fun x => (s M _ (singles hm)).trans (exists_congr fun i => r (x,i))⟩

theorem all (hm : Theory.Models M (theory n)) {R : C.D → Num M → Prop}
    (p : Univ C.more (h+1) (fun x => R x.1 x.2)) :
    Univ C (h+1) (fun x => ∀ i, R x i) :=
  (num (R:=fun x i => ¬R x i) hm p.neg).neg.congr fun _ => by simp

theorem set {R : C.D → Bits M → Prop}
    (p : Exist (extend C) (h+1) (fun x => R x.1 (bits x.2))) :
    Exist C (h+1) (fun x => ∃ Y, Present Y ∧ R x Y) := by
  obtain ⟨a,ha,r⟩ := p
  refine ⟨.existsE S a,.ex ha,fun x => ?_⟩
  constructor
  · rintro ⟨Y,w⟩
    exact ⟨_,⟨Y,rfl⟩,(r (x,Y)).mp w⟩
  · rintro ⟨_,⟨Y,rfl⟩,w⟩
    exact ⟨Y,(r (x,Y)).mpr w⟩

theorem every {R : C.D → Bits M → Prop}
    (p : Univ (extend C) (h+1) (fun x => R x.1 (bits x.2))) :
    Univ C (h+1) (fun x => ∀ Y, Present Y → R x Y) :=
  (set (R:=fun x Y => ¬R x Y) p.neg).neg.congr fun _ => by simp

theorem collect (hm : Theory.Models M (theory n)) (le : h ≤ n)
    {P : C.more.D → Prop} (p : Proj C.more b h P) (x : C.D) :
    ∃ Y : Real M, ∀ i, member i Y ↔ P (x,i) := by
  obtain ⟨a,ha,r⟩ := p.up le
  let s : Substitution sig (N::C.B) C.F [] (N::(C.B++C.F)) :=
    .map (fun v => match v with
      | .here => .fvar .here
      | .there t => .fvar (.there (leftVar C.F t)))
      (fun v => .fvar (.there (rightVar C.B v)))
  let e := C.atEnv x
  let η : Env M [] (C.B++C.F) :=
    ⟨Assignment.empty,appendAssignment C.B e.boundVal e.freeVal⟩
  have eq (i : Num M) :
      (η.pushFree (sort:=N) i).pullback s = e.pushBound (sort:=N) i := by
    apply Env.ext
    · intro _ v
      cases v with
      | here => rfl
      | there w => exact left_read e.boundVal e.freeVal w
    · intro _ v; exact right_read e.boundVal e.freeVal v
  have read : ∃ Y : Real M, ∀ i : Num M, member i Y ↔
      (a.substitute s).satisfies (η.pushFree (sort:=N) i) := by
    cases b with
    | true => exact DiagramColumns.comprehension_read (a.substitute s) (hm _ (.comprehension _ (Logic.subst ha s))) η
    | false => exact ProjectiveGraphs.sigma hm _ (Logic.subst ha s) η
  obtain ⟨Y,t⟩ := read
  refine ⟨Y,fun i => (t i).trans ?_⟩
  rw [Formula.satisfies_substitute,eq]
  exact r (x,i)

theorem realize (hm : Theory.Models M (theory n)) (le : h ≤ n) (x : C.D)
    {R : Bits M} (p : Proj C.more b h (fun t => R t.2)) : Present R := by
  obtain ⟨Y,q⟩ := collect hm le p x
  exact ⟨Y,funext fun i => propext (q i)⟩

end Proj

#print axioms Proj.collect

end BMSBounds.Ramified

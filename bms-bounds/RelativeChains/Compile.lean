import RelativeChains.Program

/-! Compile the literal arithmetic formulas of the two-sorted signature.
Number binders extend the assignment by the same pairing polynomial
that appears in the object language. -/

namespace BMSBounds.RelativeChains
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

namespace Inputs
open Item1StructuralExample (SortName)
variable {D : Type} {I : Inputs M D} {B F : SortContext sig} {η : D → Env M B F}
variable {P Q : D → Prop}

structure Handles (I : Inputs M D) (η : D → Env M B F) : Prop where
  bn : ∀ i : Variable B N, I.Computes (fun d => (η d).boundVal i)
  bs : ∀ i : Variable B S, I.Source (fun d => bits ((η d).boundVal i))
  fn : ∀ i : Variable F N, I.Computes (fun d => (η d).freeVal i)
  fs : ∀ i : Variable F S, I.Source (fun d => bits ((η d).freeVal i))

theorem Handles.extend (hm : Theory.Models M (theory n)) (h : I.Handles η) :
    I.bind.Handles (fun d => (η d.1).pushBound (sort := N) d.2) := by
  constructor
  · intro i
    cases i with
    | here => exact Computes.last hm I
    | there i => exact (h.bn i).wk hm
  · intro i
    cases i with
    | there i => exact (h.bs i).wk
  · exact fun i => (h.fn i).wk hm
  · exact fun i => (h.fs i).wk

def Tracks (I : Inputs M D) : (s : SortName) → (D → M.Carrier s) → Prop
  | .num, f => I.Computes f
  | .set, f => I.Source (fun d => bits (f d))

theorem Handles.term (h : I.Handles η) :
    {s : SortName} → (a : Term sig B F s) → I.Tracks s (fun d => a.eval (η d))
  | .num, .bvar i => h.bn i
  | .num, .fvar i => h.fn i
  | .set, .bvar i => h.bs i
  | .set, .fvar i => h.fs i
  | _, .app Func.zero .nil => Computes.zero _
  | _, .app Func.succ (.cons a .nil) => Computes.succ (h.term a)
  | _, .app Func.add (.cons a (.cons b .nil)) => Computes.add (h.term a) (h.term b)
  | _, .app Func.mul (.cons a (.cons b .nil)) => Computes.times (h.term a) (h.term b)

theorem Handles.nt (h : I.Handles η) (a : NT B F) : I.Computes (fun d => a.eval (η d)) :=
  h.term a

theorem Handles.st (h : I.Handles η) (a : ST B F) : I.Source (fun d => bits (a.eval (η d))) :=
  h.term a

theorem Handles.membership (h : I.Handles η) (ts : Arguments sig B F [N,S]) :
    I.Decides (fun d => (Formula.rel () ts).satisfies (η d)) := by
  match ts with
  | .cons a (.cons b .nil) => exact Decides.mem (h.nt a) (h.st b)

theorem Decides.or (p : I.Decides P) (q : I.Decides Q) :
    I.Decides (fun d => P d ∨ Q d) :=
  (p.neg.and q.neg).neg.congr fun _ => by tauto

theorem Decides.imp (p : I.Decides P) (q : I.Decides Q) :
    I.Decides (fun d => P d → Q d) :=
  (p.and q.neg).neg.congr fun _ => by tauto

theorem Decides.iff (p : I.Decides P) (q : I.Decides Q) :
    I.Decides (fun d => P d ↔ Q d) :=
  ((p.imp q).and (q.imp p)).congr fun _ => iff_def.symm

theorem Decides.all {R : D → Num M → Prop}
    (a : I.bind.Decides (fun z => R z.1 z.2)) : I.Decides (fun d => ∀ i, R d i) :=
  (Decides.ex (R := fun d i => ¬ R d i) a.neg).neg.congr (fun _ => by simp)

theorem compile (hm : Theory.Models M (theory n)) (a : Formula sig B F) (ar : ArithMatrix a)
    (h : I.Handles η) : I.Decides (fun d => a.satisfies (η d)) := by
  induction a generalizing D with
  | truth => exact Decides.truth _
  | falsum => exact (Decides.truth I).neg.congr fun _ => by simp [Formula.satisfies]
  | rel r ts => cases r; exact h.membership ts
  | @equal _ _ s x y => cases s with
    | num => exact Decides.equal (h.nt x) (h.nt y)
    | set => cases ar
  | neg _ ih => exact (ih ar h).neg
  | conj _ _ ih jh => exact (ih ar.1 h).and (jh ar.2 h)
  | disj _ _ ih jh => exact (ih ar.1 h).or (jh ar.2 h)
  | imp _ _ ih jh => exact (ih ar.1 h).imp (jh ar.2 h)
  | iff _ _ ih jh => exact (ih ar.1 h).iff (jh ar.2 h)
  | forallE s a ih =>
    cases s with
    | set => cases ar.1
    | num =>
      exact Decides.all (I := I) (R := fun d i => a.satisfies ((η d).pushBound (sort := N) i))
        (ih ar.2 (h.extend hm))
  | existsE s a ih =>
    cases s with
    | set => cases ar.1
    | num =>
      exact Decides.ex (I := I) (R := fun d i => a.satisfies ((η d).pushBound (sort := N) i))
        (ih ar.2 (h.extend hm))

theorem decides (hm : Theory.Models M (theory n)) {C : Context M}
    {I : Inputs M C.D} {u} (h : I.Handles C.atEnv) (p : C.Ar u) : I.Decides u := by
  obtain ⟨a,ar,s⟩ := p
  exact (compile hm a ar h).congr s

#print axioms compile
end Inputs

end BMSBounds.RelativeChains

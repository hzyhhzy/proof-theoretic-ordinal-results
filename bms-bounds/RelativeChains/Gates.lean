import ColumnDescent.Principle

/-! A finite basis for evaluating arithmetic relations on assignments.
A graph has two numeric arguments, the packed assignment and a proposed
output. Formula graphs ignore the proposed output. -/

namespace BMSBounds.RelativeChains
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

abbrev Graph (M : Structure.{0,0,0,0} sig) := Num M → Num M → Prop
def graph (D : Bits M) : Graph M := fun i j => D (pair i j)
def mul (a b : Num M) : Num M := M.funcInterp .mul (.cons a (.cons b .nil))

theorem mulAr {C : Context M} {f g} (u : C.Tm f) (v : C.Tm g) :
    C.Tm (fun x => mul (f x) (g x)) := by
  obtain ⟨a,ha⟩ := u
  obtain ⟨b,hb⟩ := v
  exact ⟨.app (σ := sig) Func.mul (.cons a (.cons b .nil)),fun x => congrArg₂ mul (ha x) (hb x)⟩

inductive Op where
  | last | shift | z | next | add | times
  | oracle | param | witness | eq | con | neg | ex
  deriving DecidableEq, Repr

namespace Op

def tag : Op → Nat
  | .last => 0 | .shift => 1 | .z => 2 | .next => 3 | .add => 4 | .times => 5
  | .oracle => 6 | .param => 7 | .witness => 8 | .eq => 9 | .con => 10
  | .neg => 11 | .ex => 12

theorem tag_inj : Function.Injective tag := by
  intro a b
  cases a <;> cases b <;> decide

def allOps : List Op :=
  [.last,.shift,.z,.next,.add,.times,.oracle,.param,.witness,.eq,.con,.neg,.ex]

theorem listed (a : Op) : a ∈ allOps := by cases a <;> decide

def eval (g : Op) (X p v : Bits M) (a b : Graph M) (q y : Num M) : Prop :=
  match g with
  | .last => ∃ i, q = pair i y
  | .shift => ∃ i j, q = pair i j ∧ a i y
  | .z => y = zero M
  | .next => ∃ i, a q i ∧ y = succ i
  | .add => ∃ i j, a q i ∧ b q j ∧ y = DiagramPairing.add i j
  | .times => ∃ i j, a q i ∧ b q j ∧ y = mul i j
  | .oracle => ∃ i, a q i ∧ X i
  | .param => ∃ i, a q i ∧ p i
  | .witness => ∃ i, a q i ∧ v i
  | .eq => ∃ i, a q i ∧ b q i
  | .con => a q y ∧ b q y
  | .neg => ¬a q y
  | .ex => ∃ i, a (pair q i) y

set_option maxHeartbeats 800000 in
theorem evalAr (g : Op) {C : Context M} {X p v a b q y} (hX : C.V X) (hp : C.V p)
    (hv : C.V v) (ha : C.V a) (hb : C.V b) (hq : C.Tm q) (hy : C.Tm y) :
    C.Ar (fun z => g.eval (X z) (p z) (v z) (graph (a z)) (graph (b z)) (q z) (y z)) := by
  cases g <;> simp only [eval,graph] <;> repeat' with_reducible (first | apply mulAr | col_atom)

/-- A syntactic node has the code of an operation and two subexpressions.
Only standard expressions require a semantic adequacy proof. -/
def node (g : Op) (l r : Num M) := succ (pair (number M g.tag) (pair l r))

theorem nodeAr {C : Context M} (g : Op) {l r} (a : C.Tm l) (b : C.Tm r) :
    C.Tm (fun v => g.node (l v) (r v)) :=
  ((Context.Tm.number _ g.tag).pair (a.pair b)).succ

theorem node_inj (hm : Theory.Models M (theory n)) {g f : Op} {a b c d : Num M}
    (eq : g.node a b = f.node c d) : g = f ∧ a = c ∧ b = d := by
  have inj : ∀ i j : Num M, succ i = succ j → i = j := hm _ .injective
  obtain ⟨eq₁,eq₂⟩ := FragmentPairing.injective hm (inj _ _ eq)
  exact ⟨tag_inj (FiniteLabels.number_injective hm eq₁),FragmentPairing.injective hm eq₂⟩

theorem exAr {C : Context M} {P : C.D → Op → Prop} (h : ∀ g, C.Ar (fun x => P x g)) :
    C.Ar (fun x => ∃ g, P x g) := by
  have finite (gs : List Op) : C.Ar (fun x => ∃ g ∈ gs, P x g) := by
    induction gs with
    | nil => simpa using Context.Ar.false C
    | cons g gs ih =>
      apply ((h g).or ih).congr
      intro x
      simp
  exact (finite allOps).congr fun _ => ⟨fun ⟨g,_,u⟩ => ⟨g,u⟩,
    fun ⟨g,u⟩ => ⟨g,listed g,u⟩⟩

theorem allAr {C : Context M} {P : C.D → Op → Prop} (h : ∀ g, C.Ar (fun x => P x g)) :
    C.Ar (fun x => ∀ g, P x g) := by
  apply (exAr (P := fun x g => ¬P x g) (fun g => (h g).neg)).neg.congr
  simp

end Op
end BMSBounds.RelativeChains

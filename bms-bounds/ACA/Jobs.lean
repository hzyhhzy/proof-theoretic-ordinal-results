import ACA.Fair
import ACA.Gates
import ACA.Induction
import ACA.Descending

/-! Denseness of the witness, induction and arithmetic comprehension
requirements in one and the same class of finite diagrams. -/

namespace BMSBounds.ACA
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open ProofSearch
open ArithmeticSearch (Address Atom numParam setParam)
open DeclarationSearch (Params)
open GateSaturation (Spec)
open Form
variable [ops : BM4Numeric.Palette]
variable {G : Names} {R : ℕ → ℕ → Prop} {D : List Literal}
open Ordinal

open InductionSearch (nextNum)
open RootSearch (obligation less)

abbrev Job := Option NumericTerm ⊕ (ℕ × NumericTerm) ⊕ (Spec × NumericTerm × NumericTerm)

def demand (index : Spec → ℕ) : Job → Req
  | .inl r => obligation r
  | .inr (.inl (i,t)) => fun L =>
    L (.absent i (.numeral 0)) ∨ L (.member i t) ∨
      ∃ u, L (.member i u) ∧ L (.absent i (nextNum u))
  | .inr (.inr (s,t,u)) => fun L =>
    (L (.member (index s) t) ∧ (L (LHS s t u).opposite ∨ L (RHS s t u).opposite)) ∨
      (L (.absent (index s) t) ∧ ∃ w, L (LHS s t w) ∧ L (RHS s t w))

theorem root_dense (g : Registered G) (cmpR : ∀ y x, R y x → RootSearch.cmp y x = 0)
    (r : Option NumericTerm) : Dense R G (obligation r) := by
  cases r with
  | none =>
    refine ⟨fun h ⟨u,t⟩ => ⟨u,h _ t⟩,?_⟩
    intro D p
    obtain ⟨y,q⟩ := first_step g p
    exact ⟨_,fun _ m => .tail _ m,q,y,.head _⟩
  | some t =>
    refine ⟨fun h => Or.imp (h _) (fun ⟨u,a,b⟩ => ⟨u,h _ a,h _ b⟩),?_⟩
    intro D p
    rcases smaller_step g cmpR t p with no | ⟨y,q⟩
    · exact ⟨_,fun _ m => .tail _ m,no,.inl (.head _)⟩
    · exact ⟨_,fun _ m => .tail _ (.tail _ m),q,.inr ⟨y,.head _,.tail _ (.head _)⟩⟩

theorem dense (g : Registered G) (cmpR : ∀ y x, R y x → RootSearch.cmp y x = 0)
    (a : GateCompiler.ArithmeticOperations ops)
    {index : Spec → ℕ} (idx : ∀ s, G (index s) = gate G s) :
    ∀ j, Dense R G (demand index j) := by
  rintro (r | ⟨i,t⟩ | ⟨s,t,u⟩)
  · exact root_dense g cmpR r
  · refine ⟨fun h => Or.imp (h _) (Or.imp (h _) (fun ⟨u,l,r⟩ => ⟨u,h _ l,h _ r⟩)),?_⟩
    intro D p
    rcases induction_step a i t p with base | target | ⟨u,bad⟩
    · exact ⟨_,fun _ m => .tail _ m,base,.inl (.head _)⟩
    · exact ⟨_,fun _ m => .tail _ m,target,.inr (.inl (.head _))⟩
    · exact ⟨_,fun _ m => .tail _ (.tail _ m),bad,
        .inr (.inr ⟨u,.head _,.tail _ (.head _)⟩)⟩
  · refine ⟨fun h => Or.imp (And.imp (h _) (Or.imp (h _) (h _)))
      (And.imp (h _) (fun ⟨w,l,r⟩ => ⟨w,h _ l,h _ r⟩)),?_⟩
    intro D p
    rcases gate_step (idx s) t u p with l | r | ⟨w,b⟩
    · exact ⟨_,fun _ m => .tail _ (.tail _ m),l,
        .inl ⟨.tail _ (.head _),.inl (.head _)⟩⟩
    · exact ⟨_,fun _ m => .tail _ (.tail _ m),r,
        .inl ⟨.tail _ (.head _),.inr (.head _)⟩⟩
    · exact ⟨_,fun _ m => .tail _ (.tail _ (.tail _ m)),b,
        .inr ⟨.tail _ (.tail _ (.head _)),w,.head _,.tail _ (.head _)⟩⟩

theorem all_jobs [IsWellOrder ℕ R] (w : epsilon 0 ≤ type R)
    (a : GateCompiler.ArithmeticOperations ops) (cmpR : ∀ y x, R y x → RootSearch.cmp y x = 0) :
    ∃ (index : Spec → ℕ) (b : AtomicBranch), ∀ j, demand index j b.facts := by
  obtain ⟨G,g⟩ := register
  choose index idx using g.find
  letI : Countable NumericTerm := NumericTerm.code_injective.countable
  letI : Nonempty Job := ⟨.inl none⟩
  exact ⟨index,schedule (demand index) (dense g cmpR a idx) (refute_empty w)⟩

#print axioms all_jobs

end BMSBounds.ACA

import FiniteExtraction

/-! Combine the comprehension instances of a finite Hilbert proof with the
gate, induction and challenger requests before choosing the open branch. -/
namespace BMSBounds.UniformExtraction

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open ProofSearch ProofSearch.Arithmetic DeclarationSearch GrowingSearch
open BM4UpperIntrinsicQuantified (N)

section Packages
variable [BM4Numeric.Palette]

/-- Both facts are established by the gate and induction requests on the
very branch on which the comprehension witnesses are interpreted. -/
structure Background (b : AtomicBranch) (marks : Entry → Prop := fun _ => False) : Prop where
  aca : Theory.Models (Comparison.model b) (theory 0)
  gates : HenkinGates.GateClosure (HenkinQuotient.expansion b).machine
  equation_at : ∀ (s : GateSaturation.Spec) name, marks ⟨name,s.family⟩ → GateSaturation.Equation b s name

theorem Background.forget (g : Background b m) : Background b :=
  ⟨g.aca,g.gates,fun _ _ h => h.elim⟩

/-- A countable family of genuine open-diagram rules. The last field is
the truth lemma needed for this particular family of rules. -/
structure Package (V : Nat) (goal : AtomicBranch → Prop) where
  Request : Type
  countable : Countable Request
  task : GrowingSearch.Task Request
  rules : Rules V RootSearch.base task
  ensures : ∀ b marks, Background b marks →
    (∀ r, Triggered task r marks b.facts → task.done r marks b.facts) → goal b

def Package.map (p : Package V g) (f : ∀ b, g b → h b) : Package V h :=
  { p with ensures := fun b m bg hit => f b (p.ensures b m bg hit) }

def Package.and (p : Package V g) (q : Package V h) : Package V (fun b => g b ∧ h b) where
  Request := p.Request ⊕ q.Request
  countable := by letI := p.countable; letI := q.countable; infer_instance
  task := p.task.sum q.task
  rules := p.rules.sum q.rules
  ensures b m bg hit := ⟨p.ensures b m bg (fun r ready => hit (.inl r) ready),
    q.ensures b m bg (fun r ready => hit (.inr r) ready)⟩

def Package.ofBackground (f : ∀ b, Background b → g b) : Package V g where
  Request := Empty
  countable := inferInstance
  task := declarations (Empty.elim : Empty → Family)
  rules r := nomatch r
  ensures b _ bg _ := f b bg.forget

theorem collect {A : Type} (l : List A) (goal : A → AtomicBranch → Prop)
    (supplies : ∀ a ∈ l, Nonempty (Package V (goal a))) :
    Nonempty (Package V (fun b => ∀ a ∈ l, goal a b)) := by
  induction l with
  | nil => exact ⟨.ofBackground (fun _ _ _ h => by simp at h)⟩
  | cons a rest ih =>
    obtain ⟨head⟩ := supplies a (.head _)
    obtain ⟨tail⟩ := ih (fun x hx => supplies x (.tail _ hx))
    exact ⟨(head.and tail).map (fun _ both x hx =>
      (List.mem_cons.mp hx).elim (fun eq => eq ▸ both.1) (both.2 x))⟩

/-- One member of the quotient's actual set domain for every tuple of
parameters. The output variable has the source axiom's free convention. -/
def NamedWitness (a : OpenFormula sig (N::F)) (b : AtomicBranch) : Prop :=
  ∀ η : Env (Comparison.model b) [] F, ∃ name : Nat, ∀ t : Quotient b.numberEquality,
    b.extension name t ↔ a.satisfies (@Env.pushFree sig (Comparison.model b) [] F N η t)

end Packages

/-- Only nonarithmetical comprehension axioms in this particular finite
proof require additional rules. All arithmetic axioms hold on the joint
branch as a consequence of its gate and induction requests. -/
theorem certify_of_used_tasks {V n} (wide : 2 ≤ V) (p : FragmentPresentation n)
    (supply : letI := palette p.toPresentation (Comparison.primitives p.toPresentation)
      ∀ {F} (a : OpenFormula sig (N::F)), Prefix true n a → ¬ArithMatrix a →
        Comparison.axiomSentence (Z2.comprehension a) ∈ FiniteExtraction.used p.proof →
        Nonempty (Package V (NamedWitness a))) : Upper.CertifiedAt p.toPresentation V := by
  classical
  let o := p.toPresentation
  letI := palette o (Comparison.primitives o)
  let axioms := FiniteExtraction.used p.proof
  let trueIn (s : Sentence sig) (b : AtomicBranch) := s.TrueIn (Comparison.model b)
  have each (s : Sentence sig) (member : s ∈ axioms) : Nonempty (Package V (trueIn s)) := by
    have law := FiniteExtraction.used_in p.proof s member
    cases law with
    | comprehension a pref =>
      by_cases ar : ArithMatrix a
      · exact ⟨.ofBackground (fun b bg => bg.aca _ (.comprehension a (.matrix ar)))⟩
      · obtain ⟨task⟩ := supply a pref ar member
        exact ⟨task.map (fun b named => Comparison.comprehension_of_names b a named)⟩
    | _ => exact ⟨.ofBackground (fun b bg => bg.aca _ (by constructor))⟩
  obtain ⟨proofTask⟩ := collect axioms trueIn each
  letI := proofTask.countable
  by_contra uncertified
  have op : ¬ClosedAt V RootSearch.base [] := fun closed =>
    uncertified (RootSearch.certify o (fun y x rel => (comparison_zero o _ y x).mpr rel) closed)
  let arith := gate_operations o (Comparison.primitives o)
  obtain ⟨b,M,inh,down,ind,decl,eqAt,completed⟩ :=
    GateSaturation.registered_gates_with wide arith proofTask.task proofTask.rules op
  have eqs : ArithmeticSearch.Equations b := by
    intro F p l r
    obtain ⟨name,mark⟩ := decl ⟨F,p,l,r⟩
    exact ⟨name,eqAt ⟨F,p,l,r⟩ name mark⟩
  have bg : Background b M := ⟨FiniteExtraction.aca_of_equations o b ind eqs,
    QuotientGates.closure_of_equations b arith eqs,eqAt⟩
  have allTrue := proofTask.ensures b M bg completed
  have proven := (FiniteExtraction.restrict p.proof).sound (fun s hs => allTrue s hs) Env.empty
  exact FiniteExtraction.challenger_falsifies o b inh down proven

/-- A separate rule family for each source prefix is sufficient. Every
proof uses only finitely many families and the row width never grows. -/
theorem extraction_of_prefix_tasks (n : Nat) (hn : 1 ≤ n)
    (supply : ∀ o : Z2BM4.Presentation, letI := palette o (Comparison.primitives o)
      ∀ {F} (a : OpenFormula sig (N::F)), Prefix true n a → ¬ArithMatrix a →
        Nonempty (Package (n+1) (NamedWitness a))) :
    ∀ p : FragmentPresentation n, Upper.CertifiedAt p.toPresentation (n+1) := by
  intro p
  exact certify_of_used_tasks (by omega) p (fun a pref ar _ => supply p.toPresentation a pref ar)

#print axioms extraction_of_prefix_tasks
end BMSBounds.UniformExtraction

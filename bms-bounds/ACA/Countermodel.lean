import ACA.Jobs

/-! Read the simultaneous diagram as a Henkin model of the original
arithmetic fragment, with a counterexample to the given minimum principle. -/

namespace BMSBounds.ACA
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open ProofSearch
open ArithmeticSearch (Address Atom numParam setParam)
open DeclarationSearch (Params)
open GateSaturation (Spec)
open Form
open Ordinal

open FiniteExtraction (IsInductive aca_of_equations challenger_falsifies)
open GrowingSearch (incompatible)
open Arithmetic (palette)
open Arithmetic.Comparison (primitives)
open Item1IntrinsicSevenChallenger (sentence)

section
variable [ops : BM4Numeric.Palette]
variable {index : Spec → ℕ} {b : AtomicBranch} (met : ∀ j, demand index j b.facts)

private theorem consistent {l : Literal} (u : b.facts l) (v : b.facts l.opposite) : False := by
  obtain ⟨x,s,h⟩ := b.locallyRealizable [l,l.opposite] (by simp [u,v])
  exact (l.holds_opposite x s).mp (h _ (.tail _ (.head _))) (h _ (.head _))

include met

theorem equations : ArithmeticSearch.Equations b := by
  intro F p l r
  let s : Spec := ⟨F,p,l,r⟩
  refine ⟨index s,?_⟩
  intro t
  constructor
  · intro yes u pair
    rcases met (.inr (.inr (s,t,u))) with ⟨_,no|no⟩ | ⟨m,_⟩
    · exact consistent pair.1 no
    · exact consistent pair.2 no
    · exact incompatible m yes
  · intro ok
    rcases met (.inr (.inr (s,t,.numeral 0))) with ⟨yes,_⟩ | ⟨_,u,both⟩
    · exact yes
    · exact (ok u both).elim

theorem induction_law : IsInductive b := by
  intro i z step q
  induction q using Quotient.inductionOn with
  | _ t =>
    rcases met (.inr (.inl (i,t))) with no | yes | ⟨u,p,r⟩
    · exact (incompatible no z).elim
    · exact yes
    · exact (incompatible r (step (Quotient.mk _ u) p)).elim

theorem failure : (∃ q, b.extension 0 q) ∧
    ∀ x, b.extension 0 x → ∃ y, RootSearch.order b y x ∧ b.extension 0 y := by
  obtain ⟨u,h⟩ := met (.inl none)
  refine ⟨⟨Quotient.mk _ u,h⟩,?_⟩
  intro x
  induction x using Quotient.inductionOn with
  | _ t =>
    intro yes
    rcases met (.inl (some t)) with no | ⟨y,e,m⟩
    · exact (incompatible no yes).elim
    · exact ⟨Quotient.mk _ y,Quotient.sound e,m⟩

end

theorem countermodel (o : Z2BM4.Presentation) (h : epsilon 0 ≤ type o.lt) :
    ∃ M : Structure.{0,0,0,0} sig, Theory.Models M (theory 0) ∧
      ¬(sentence o.formula).TrueIn M := by
  letI := palette o (primitives o)
  have cmp (y x) : o.lt y x → RootSearch.cmp y x = 0 :=
    (Arithmetic.comparison_zero o _ y x).mpr
  obtain ⟨_,b,hit⟩ := all_jobs h (Arithmetic.gate_operations o (primitives o)) cmp
  obtain ⟨u,r⟩ := failure hit
  exact ⟨_,aca_of_equations o b (induction_law hit) (equations hit),challenger_falsifies o b u r⟩

/-- A *strict* bound on each order, prior to taking the supremum. -/
theorem presentation_lt_epsilon (p : FragmentPresentation 0) :
    type p.toPresentation.lt < epsilon 0 := by
  by_contra! large
  obtain ⟨M,hm,no⟩ := countermodel p.toPresentation large
  exact no (p.proof.sound hm Env.empty)

theorem aca_le_epsilon : pto 0 ≤ epsilon 0 := by
  exact Ordinal.iSup_le fun p => (presentation_lt_epsilon p).le

#print axioms countermodel
#print axioms presentation_lt_epsilon
#print axioms aca_le_epsilon

end BMSBounds.ACA

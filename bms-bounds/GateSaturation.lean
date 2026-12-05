import ArithmeticSearch
import GrowingSearch

/-! Simultaneous existence and correctness of all numerical gate sets in the
challenger quotient, including gates parameterized by names of earlier gates. -/
namespace BMSBounds.GateSaturation

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Item1StructuralExample (SortName)
open ProofSearch InductionSearch DeclarationSearch GrowingSearch
open ArithmeticSearch (Address Atom)

structure Spec where
  free : SortContext sig
  params : Params free
  left : Atom free
  right : Atom free

def Spec.family (q : Spec) := ArithmeticSearch.recipe q.params q.left q.right

private theorem variable_injective {F : List SortName} {s} : Function.Injective (@Variable.index _ F s) := by
  intro x y eq
  induction x with
  | here => cases y with | here => rfl | there => cases eq
  | there t ih =>
    cases y with
    | here => cases eq
    | there u => exact congrArg Variable.there (ih (Nat.succ.inj eq))

private def addressCode : Address F → Nat
  | .atNumber => Nat.pair 0 0
  | .witness => Nat.pair 1 0
  | .param v => Nat.pair 2 v.index
  | .literal n => Nat.pair 3 n
  | .pair a b => Nat.pair 4 (Nat.pair (addressCode a) (addressCode b))
  | .index k a => Nat.pair 5 (Nat.pair k (addressCode a))

private theorem address_injective {F} : Function.Injective (@addressCode F) := by
  intro a
  induction a with
  | atNumber | witness | literal =>
    intro b eq; cases b <;> simp_all [addressCode,Nat.pair_eq_pair]
  | param v =>
    intro b eq; cases b <;> simp [addressCode,Nat.pair_eq_pair] at eq ⊢
    exact variable_injective eq
  | pair l r hl hr =>
    intro b eq; cases b <;> simp [addressCode,Nat.pair_eq_pair] at eq ⊢
    exact ⟨hl eq.1,hr eq.2⟩
  | index i a ih =>
    intro b eq; cases b <;> simp [addressCode,Nat.pair_eq_pair] at eq ⊢
    exact ⟨eq.1,ih eq.2⟩

private def atomCode : Atom F → Nat
  | .equals l r => Nat.pair 0 (Nat.pair (addressCode l) (addressCode r))
  | .bit v a => Nat.pair 1 (Nat.pair v.index (addressCode a))

private theorem atom_injective {F} : Function.Injective (@atomCode F) := by
  intro a b eq
  cases a <;> cases b <;> simp [atomCode,Nat.pair_eq_pair] at eq ⊢
  · exact ⟨address_injective eq.1,address_injective eq.2⟩
  · exact ⟨variable_injective eq.1,address_injective eq.2⟩

private def paramCode : {F : SortContext sig} → Params F → List Nat
  | _, .nil => []
  | _, .num t p => t.code :: paramCode p
  | _, .set i p => i :: paramCode p

private theorem params_injective {F} : Function.Injective (@paramCode F) := by
  intro p
  induction p with
  | nil => intro q eq; cases q; rfl
  | num t p ih =>
    intro q eq; cases q with
    | num w r =>
      simp only [paramCode,List.cons.injEq] at eq
      obtain ⟨left,right⟩ := eq
      cases NumericTerm.code_injective left
      cases ih right
      rfl
  | set i p ih =>
    intro q eq; cases q with
    | set j r =>
      simp only [paramCode,List.cons.injEq] at eq
      obtain ⟨rfl,right⟩ := eq
      cases ih right
      rfl

instance : Countable Spec := by
  letI : Countable SortName := (show Function.Injective (fun s : SortName => match s with
      | .num => (0 : Nat) | .set => 1) from by intro a b h; cases a <;> cases b <;> simp_all).countable
  letI (F : SortContext sig) : Countable (Params F) := params_injective.countable
  letI (F : SortContext sig) : Countable (Atom F) := atom_injective.countable
  let data (s : Spec) : Σ F : SortContext sig, Params F × Atom F × Atom F :=
    ⟨s.free,s.params,s.left,s.right⟩
  apply Function.Injective.countable (f := data)
  rintro ⟨f,p,l,r⟩ ⟨g,q,a,b⟩ eq
  cases eq
  rfl

def queryTask (family : α → Spec) : GrowingSearch.Task (α × Nat × NumericTerm × NumericTerm) where
  marks r := [⟨r.2.1,(family r.1).family⟩]
  atoms _ := []
  done r _ L :=
    let s := family r.1
    let name := r.2.1
    let t := r.2.2.1
    let z := r.2.2.2
    (L (.member name t) ∧ (L (s.left.fact s.params t z).opposite ∨ L (s.right.fact s.params t z).opposite)) ∨
    (L (.absent name t) ∧ ∃ u, L (s.left.fact s.params t u) ∧ L (s.right.fact s.params t u))
  mono := fun _ {_ _ _ _} _ inc => Or.imp (And.imp (inc _) (Or.imp (inc _) (inc _)))
    (And.imp (inc _) (fun ⟨u,x,y⟩ => ⟨u,inc _ x,inc _ y⟩))

theorem query_rules [BM4Numeric.Palette] (wide : 2 ≤ V) (family : α → Spec) {base : Base}
    (support : FiniteNames base) : Rules V base (queryTask family) := by
  intro r d op ready
  let s := family r.1
  obtain ⟨E,older,after,hit⟩ := ArithmeticSearch.inspect wide support s.params s.left s.right r.2.1
    (ready.1 _ (.head _)) r.2.2.1 r.2.2.2 op
  exact ⟨⟨d.marks,E⟩,⟨fun _ h => h,older⟩,after,hit⟩

private theorem inconsistent [BM4Numeric.Palette] (b : AtomicBranch) (l : Literal)
    (yes : b.facts l) (no : b.facts l.opposite) : False := by
  obtain ⟨v,s,ok⟩ := b.locallyRealizable [l,l.opposite] (by simpa using And.intro yes no)
  exact (l.holds_opposite v s).mp (ok _ (.tail _ (.head _))) (ok _ (.head _))

/-- Satisfaction of one gate at every element of the term-model number sort.
Quantification over numerical terms here covers every quotient class. -/
def Equation [BM4Numeric.Palette] (b : AtomicBranch) (s : Spec) (name : Nat) : Prop :=
  ∀ t, b.extension name (Quotient.mk _ t) ↔
    ∀ u, ¬(b.facts (s.left.fact s.params t u) ∧ b.facts (s.right.fact s.params t u))

/-- Every typed literal gate has its own authentic witness. All witnesses,
all their numerical instances, the induction axioms, and the failure of the
order's minimum principle occur on one common branch. -/
theorem registered_gates_with [ops : BM4Numeric.Palette] {α : Type} [Countable α]
    (wide : 2 ≤ V) (arithmetic : GateCompiler.ArithmeticOperations ops)
    (job : GrowingSearch.Task α) (rules : Rules V RootSearch.base job)
    (op : ¬ClosedAt V RootSearch.base []) :
    ∃ (b : AtomicBranch) (M : Entry → Prop), (∃ q, b.extension 0 q) ∧
      (∀ x, b.extension 0 x → ∃ y, RootSearch.order b y x ∧ b.extension 0 y) ∧
      (∀ i, b.extension i (Quotient.mk _ (.numeral 0)) →
        (∀ q, b.extension i q → b.extension i (success q)) → ∀ q, b.extension i q) ∧
      (∀ s : Spec, ∃ name : Nat, M ⟨name,s.family⟩) ∧
      (∀ (s : Spec) name, M ⟨name,s.family⟩ → Equation b s name) ∧
      ∀ r, Triggered job r M b.facts → job.done r M b.facts := by
  letI : Countable NumericTerm := NumericTerm.code_injective.countable
  have decRule := declaration_rules (f := Spec.family) 1 rootSetSupport (fun s => by
    obtain ⟨F,p,l,r⟩ := s
    cases l <;> cases r <;> exact (show 1 ≤ V by omega))
  have allRules := decRule.sum (query_rules wide id (base := RootSearch.base) ⟨0,fun _ _ _ _ _ => rfl⟩)
  obtain ⟨b,M,first,desc,ind,completed⟩ := at_root wide arithmetic _ (allRules.sum rules) op
  let gates := (declarations Spec.family).sum (queryTask id)
  have hit (r) (ready : Triggered gates r M b.facts) : gates.done r M b.facts := completed (.inl r) ready
  refine ⟨b,M,first,desc,ind,(fun s => hit (.inl s) (by constructor <;> simp [gates,Task.sum,declarations])),
    (fun s name mark t => ?_),fun r ready => completed (.inr r) ready⟩
  have query (z : NumericTerm) := hit (.inr (s,name,t,z)) (by
    constructor
    · simpa only [gates,Task.sum,Sum.elim_inr,queryTask,List.mem_singleton,forall_eq,id_eq] using mark
    · simp [gates,Task.sum,queryTask])
  change b.facts (.member name t) ↔ _
  constructor
  · intro yes u pair
    rcases query u with ⟨_,no | no⟩ | ⟨absent,_⟩
    · exact inconsistent b _ pair.1 no
    · exact inconsistent b _ pair.2 no
    · exact incompatible absent yes
  · intro all
    rcases query (.numeral 0) with ⟨yes,_⟩ | ⟨_,u,both⟩
    · exact yes
    · exact (all u both).elim

theorem all_gates_with [ops : BM4Numeric.Palette] {α : Type} [Countable α]
    (wide : 2 ≤ V) (arithmetic : GateCompiler.ArithmeticOperations ops)
    (job : GrowingSearch.Task α) (rules : Rules V RootSearch.base job) (op : ¬ClosedAt V RootSearch.base []) :
    ∃ (b : AtomicBranch) (M : Entry → Prop), (∃ q, b.extension 0 q) ∧
      (∀ x, b.extension 0 x → ∃ y, RootSearch.order b y x ∧ b.extension 0 y) ∧
      (∀ i, b.extension i (Quotient.mk _ (.numeral 0)) →
        (∀ q, b.extension i q → b.extension i (success q)) → ∀ q, b.extension i q) ∧
      (∀ s : Spec, ∃ name : Nat, M ⟨name,s.family⟩ ∧ Equation b s name) ∧
      ∀ r, Triggered job r M b.facts → job.done r M b.facts := by
  obtain ⟨b,M,first,desc,ind,decl,eqs,done⟩ := registered_gates_with wide arithmetic job rules op
  exact ⟨b,M,first,desc,ind,(fun s => (decl s).imp (fun i mark => ⟨mark,eqs s i mark⟩)),done⟩

theorem all_gates [ops : BM4Numeric.Palette] (wide : 2 ≤ V) (arithmetic : GateCompiler.ArithmeticOperations ops)
    (op : ¬ClosedAt V RootSearch.base []) :
    ∃ (b : AtomicBranch) (M : Entry → Prop), (∃ q, b.extension 0 q) ∧
      (∀ x, b.extension 0 x → ∃ y, RootSearch.order b y x ∧ b.extension 0 y) ∧
      (∀ i, b.extension i (Quotient.mk _ (.numeral 0)) →
        (∀ q, b.extension i q → b.extension i (success q)) → ∀ q, b.extension i q) ∧
      ∀ s : Spec, ∃ name : Nat, M ⟨name,s.family⟩ ∧ Equation b s name := by
  let job := declarations (Empty.elim : Empty → Family)
  obtain ⟨b,M,first,desc,ind,all,_⟩ := all_gates_with wide arithmetic job (fun r => nomatch r) op
  exact ⟨b,M,first,desc,ind,all⟩

theorem root_equations [ops : BM4Numeric.Palette] (wide : 2 ≤ V) (a : GateCompiler.ArithmeticOperations ops)
    (op : ¬ClosedAt V RootSearch.base []) :
    ∃ b : AtomicBranch, (∃ q, b.extension 0 q) ∧
      (∀ x, b.extension 0 x → ∃ y, RootSearch.order b y x ∧ b.extension 0 y) ∧
      (∀ i, b.extension i (Quotient.mk _ (.numeral 0)) →
        (∀ q, b.extension i q → b.extension i (success q)) → ∀ q, b.extension i q) ∧
      ArithmeticSearch.Equations b := by
  obtain ⟨b,_,root,desc,ind,eqs⟩ := all_gates wide a op
  refine ⟨b,root,desc,ind,fun {F} p l r => ?_⟩
  obtain ⟨i,_,correct⟩ := eqs ⟨F,p,l,r⟩
  exact ⟨i,correct⟩

end BMSBounds.GateSaturation

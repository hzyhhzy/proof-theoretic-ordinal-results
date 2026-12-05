import DeclarationSearch
import RootSearch

/-! Fair proof search with a growing list of authentic declaration markers.
The schedule revisits every request cofinally, including inspections whose
marker did not yet exist on its first visit. -/
namespace BMSBounds.GrowingSearch

open ProofSearch InductionSearch DeclarationSearch
open BM4UpperIntrinsicQuantified (N S)
open BM4FixedCap (B K Seq)
open Item1IntrinsicCode (Var Vars)

structure Diagram where
  marks : List Entry
  atoms : List Literal

def Diagram.Extends (d e : Diagram) : Prop :=
  (∀ m ∈ d.marks, m ∈ e.marks) ∧ (∀ l ∈ d.atoms, l ∈ e.atoms)

theorem Diagram.Extends.refl (d : Diagram) : d.Extends d :=
  ⟨fun _ h => h,fun _ h => h⟩

theorem Diagram.Extends.trans {d e f : Diagram} (p : d.Extends e) (q : e.Extends f) : d.Extends f :=
  ⟨fun m h => q.1 m (p.1 m h),fun l h => q.2 l (p.2 l h)⟩

def Open [BM4Numeric.Palette] (V : Nat) (base : Base) (d : Diagram) : Prop :=
  ¬ClosedAt V (withMarkers d.marks base) d.atoms

/-- Both trigger lists are finite. The result may contain existential
witnesses for new names or numerical eigenparameters. -/
structure Task (α : Type) where
  marks : α → List Entry
  atoms : α → List Literal
  done : α → (Entry → Prop) → (Literal → Prop) → Prop
  mono : ∀ r {M L M' L'}, (∀ m, M m → M' m) → (∀ l, L l → L' l) → done r M L → done r M' L'

def Triggered (job : Task α) (r : α) (M : Entry → Prop) (L : Literal → Prop) : Prop :=
  (∀ m ∈ job.marks r, M m) ∧ (∀ l ∈ job.atoms r, L l)

def Rules [BM4Numeric.Palette] (V : Nat) (base : Base) (job : Task α) : Prop :=
  ∀ r d, Open V base d → Triggered job r (· ∈ d.marks) (· ∈ d.atoms) →
    ∃ e, d.Extends e ∧ Open V base e ∧ job.done r (· ∈ e.marks) (· ∈ e.atoms)

def Task.sum (left : Task α) (right : Task β) : Task (α ⊕ β) where
  marks := Sum.elim left.marks right.marks
  atoms := Sum.elim left.atoms right.atoms
  done := Sum.elim left.done right.done
  mono := fun r => by cases r with | inl a => exact left.mono a | inr b => exact right.mono b

theorem Rules.sum [BM4Numeric.Palette] {V base a b} (left : Rules V base (a : Task α))
    (right : Rules V base (b : Task β)) : Rules V base (a.sum b) := by
  intro r
  cases r with | inl i => exact left i | inr j => exact right j

def decisions : Task Literal where
  marks _ := []
  atoms _ := []
  done l _ L := L l ∨ L l.opposite
  mono := fun _ {_ _ _ _} _ inc => Or.imp (inc _) (inc _)

theorem decision_rules [BM4Numeric.Palette] (wide : 1 ≤ V) (base : Base) : Rules V base decisions := by
  classical
  intro l d op _
  by_cases h : Open V base ⟨d.marks,l::d.atoms⟩
  · exact ⟨⟨d.marks,l::d.atoms⟩,⟨fun _ hl => hl,fun _ hl => .tail _ hl⟩,h,.inl (.head _)⟩
  · have other : Open V base ⟨d.marks,l.opposite::d.atoms⟩ := by
      intro dual
      exact op (close_decision wide l (Classical.not_not.mp h) dual)
    exact ⟨⟨d.marks,l.opposite::d.atoms⟩,⟨fun _ hl => hl,fun _ hl => .tail _ hl⟩,other,.inr (.head _)⟩

private theorem cofinal_schedule (α : Type) [Countable α] [Nonempty α] :
    ∃ f : Nat → α, ∀ r n, ∃ k ≥ n, f k = r := by
  obtain ⟨f,surj⟩ := exists_surjective_nat α
  refine ⟨fun k => f k.unpair.1, fun r n => ?_⟩
  obtain ⟨j,rfl⟩ := surj r
  exact ⟨Nat.pair j n,Nat.right_le_pair ..,by simp⟩

private theorem finite_stage {α : Type} (series : Nat → List α)
    (mono : ∀ {i j}, i ≤ j → ∀ {x}, x ∈ series i → x ∈ series j)
    (list : List α) (inUnion : ∀ x ∈ list, ∃ n, x ∈ series n) :
    ∃ n, ∀ x ∈ list, x ∈ series n := by
  induction list with
  | nil => exact ⟨0,by simp⟩
  | cons a tail ih =>
    obtain ⟨i,head⟩ := inUnion a (.head _)
    obtain ⟨j,rest⟩ := ih (fun x hx => inUnion x (.tail _ hx))
    refine ⟨max i j,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | later
    · exact mono (Nat.le_max_left ..) head
    · exact mono (Nat.le_max_right ..) (rest x later)

/-- Unlike a single visit to each request, this assertion activates a rule
even when its finitely many triggers arrive at widely separated later stages.
The finite diagrams in the proof are actual unclosed machine sequents. -/
theorem saturate [BM4Numeric.Palette] {V base} (wide : 1 ≤ V) {α : Type} [Countable α]
    (job : Task α) (rules : Rules V base job) (start : Diagram) (op : Open V base start) :
    ∃ (b : AtomicBranch) (M : Entry → Prop), (∀ m ∈ start.marks, M m) ∧
      (∀ l ∈ start.atoms, b.facts l) ∧
      ∀ r, Triggered job r M b.facts → job.done r M b.facts := by
  classical
  letI : Countable Literal := Literal.code_injective.countable
  letI : Nonempty (Literal ⊕ α) := ⟨.inl (.equal (.numeral 0) (.numeral 0))⟩
  let all := decisions.sum job
  have extend := (decision_rules wide base).sum rules
  obtain ⟨agenda,repeats⟩ := cofinal_schedule (Literal ⊕ α)
  let State := {d : Diagram // Open V base d}
  let next (r : Literal ⊕ α) (d : State) :
      ∃ e : State, d.1.Extends e.1 ∧ (Triggered all r (· ∈ d.1.marks) (· ∈ d.1.atoms) →
        all.done r (· ∈ e.1.marks) (· ∈ e.1.atoms)) := by
    by_cases on : Triggered all r (· ∈ d.1.marks) (· ∈ d.1.atoms)
    · obtain ⟨e,inc,opened,met⟩ := extend r d.1 d.2 on
      exact ⟨⟨e,opened⟩,inc,fun _ => met⟩
    · exact ⟨d,Diagram.Extends.refl d.1,fun h => (on h).elim⟩
  let path (n : Nat) : State := Nat.rec (motive := fun _ => State) ⟨start,op⟩
    (fun i d => (next (agenda i) d).choose) n
  have inc {i j} (h : i ≤ j) : (path i).1.Extends (path j).1 := by
    induction h with
    | refl => exact Diagram.Extends.refl _
    | step prior ih => exact ih.trans (next _ _).choose_spec.1
  let M (m : Entry) := ∃ n, m ∈ (path n).1.marks
  let L (l : Literal) := ∃ n, l ∈ (path n).1.atoms
  have met (r : Literal ⊕ α) (on : Triggered all r M L) : all.done r M L := by
    obtain ⟨i,markers⟩ := finite_stage (fun n => (path n).1.marks) (fun h => (inc h).1 _) _ on.1
    obtain ⟨j,atoms⟩ := finite_stage (fun n => (path n).1.atoms) (fun h => (inc h).2 _) _ on.2
    obtain ⟨k,big,eq⟩ := repeats r (max i j)
    have ready : Triggered all r (· ∈ (path k).1.marks) (· ∈ (path k).1.atoms) :=
      ⟨fun m hm => (inc (Nat.le_trans (Nat.le_max_left ..) big)).1 m (markers m hm),
       fun l hl => (inc (Nat.le_trans (Nat.le_max_right ..) big)).2 l (atoms l hl)⟩
    subst r
    have hit := (next (agenda k) (path k)).choose_spec.2 ready
    exact all.mono _ (fun m hm => ⟨k+1,hm⟩) (fun l hl => ⟨k+1,hl⟩) hit
  let b : AtomicBranch := {
    facts := L
    decides := fun l => met (.inl l) (by constructor <;> simp [all,decisions,Task.sum])
    locallyRealizable := fun D seen => by
      obtain ⟨n,here⟩ := finite_stage (fun n => (path n).1.atoms) (fun h => (inc h).2 _) D seen
      exact open_realizes wide (path n).2 D here }
  exact ⟨b,M,fun m hm => ⟨0,hm⟩,fun l hl => ⟨0,hl⟩,fun r t => met (.inr r) t⟩

def declarations (f : α → Family) : Task α where
  marks _ := []
  atoms _ := []
  done r M _ := ∃ name, M ⟨name,f r⟩
  mono := fun _ {_ _ _ _} inc _ ⟨i,h⟩ => ⟨i,inc _ h⟩

theorem declaration_rules [BM4Numeric.Palette] {V base} {f : α → Family}
    (k : Nat) (support : SetSupport base k) (cap : ∀ r, (f r).body.weight ≤ V) :
    Rules V base (declarations f) := by
  intro r d openD _
  let e : Entry := ⟨newName k d.atoms d.marks (f r),f r⟩
  refine ⟨⟨e::d.marks,d.atoms⟩,⟨fun _ h => .tail _ h,fun _ h => h⟩,
    declare_open k support (f r) (cap r) openD,⟨_,.head _⟩⟩

def inductions : Task (Nat × NumericTerm) where
  marks _ := []
  atoms _ := []
  done r _ L := L (.absent r.1 (.numeral 0)) ∨ L (.member r.1 r.2) ∨
    ∃ u, L (.member r.1 u) ∧ L (.absent r.1 (nextNum u))
  mono := fun _ {_ _ _ _} _ inc =>
    Or.imp (inc _) (Or.imp (inc _) (fun ⟨u,p,q⟩ => ⟨u,inc _ p,inc _ q⟩))

theorem induction_rules [ops : BM4Numeric.Palette] {V base} (wide : 2 ≤ V)
    (a : GateCompiler.ArithmeticOperations ops) (support : FiniteNames base) : Rules V base inductions := by
  intro r d opened _
  obtain ⟨e,inc,op,hit⟩ := induction_step wide a (marker_num_support base support d.marks) r.1 r.2 opened
  exact ⟨⟨d.marks,e⟩,⟨fun _ h => h,inc⟩,op,hit⟩

theorem incompatible [BM4Numeric.Palette] {b : AtomicBranch} {i t}
    (absent : b.facts (.absent i t)) (present : b.facts (.member i t)) : False := by
  obtain ⟨_,_,ok⟩ := b.locallyRealizable [.member i t,.absent i t] (by simp [absent,present])
  exact ok (.absent i t) (by simp) (ok (.member i t) (by simp))

private theorem induction_truth [BM4Numeric.Palette] (b : AtomicBranch) (M : Entry → Prop)
    (met : ∀ r, inductions.done r M b.facts) (i : Nat)
    (zero : b.extension i (Quotient.mk _ (.numeral 0)))
    (step : ∀ q, b.extension i q → b.extension i (success q)) (q : Quotient b.numberEquality) :
    b.extension i q := by
  induction q using Quotient.inductionOn with
  | _ t =>
    rcases met (i,t) with base | target | ⟨u,yes,no⟩
    · exact (incompatible base zero).elim
    · exact target
    · exact (incompatible no (step (Quotient.mk _ u) yes)).elim

section Root

variable [ops : BM4Numeric.Palette]
local notation "Machine" => BM4Numeric.model
local notation "Tok" => BM4NumericInduction.Token

def rootTask : Task (Option NumericTerm) where
  marks _ := []
  atoms _ := []
  done r _ L := RootSearch.obligation r L
  mono := fun r {_ _ _ _} _ inc =>
    match r with
    | none => fun ⟨u,h⟩ => ⟨u,inc _ h⟩
    | some _ => Or.imp (inc _) (fun ⟨u,p,q⟩ => ⟨u,inc _ p,inc _ q⟩)

theorem rootSetSupport : SetSupport RootSearch.base 1 := by
  intro i nonzero v s Y
  change [_,_] = [_,_]
  simp only [Function.update_of_ne (show 0 ≠ i by omega)]

private theorem rootNumSupport : FiniteNames RootSearch.base := ⟨0,fun _ _ _ _ _ => rfl⟩

private noncomputable def rootSlots (d : Diagram) (v s) :
    Vars (d.atoms.map (Literal.tag v s) ++ withMarkers d.marks RootSearch.base v s)
      (RootSearch.base v s) :=
  selectSlots _ (fun _ h => List.mem_append_right _ (List.mem_append_right _ h))

theorem root_rules (wide : 2 ≤ V) : Rules V RootSearch.base rootTask := by
  classical
  intro r d unresolved _
  let base := withMarkers d.marks RootSearch.base
  obtain ⟨k₀,support⟩ := marker_num_support RootSearch.base rootNumSupport d.marks
  cases r with
  | none =>
    let k := max k₀ (listBound d.atoms)
    let u := NumericTerm.var k
    let l := Literal.member 0 u
    refine ⟨⟨d.marks,l::d.atoms⟩,⟨fun _ h => h,fun _ h => .tail _ h⟩,?_,⟨u,.head _⟩⟩
    rintro ⟨g,⟨pg⟩⟩
    apply unresolved
    refine ⟨_,⟨fun v s => RootSearch.first (g := g) wide (s 0) ((rootSlots d v s).get .newest)
      (fun y => ?_)⟩⟩
    let w := Function.update v k y
    have et : u.eval w = y := Function.update_self ..
    have ce : d.atoms.map (Literal.tag w s) = d.atoms.map (Literal.tag v s) :=
      diagram_update _ v s (Nat.le_max_right ..) y
    have be : base w s = base v s := support k (Nat.le_max_left ..) v s y
    have same : (l::d.atoms).map (Literal.tag w s) ++ base w s =
        B (Tok (s 0) y) :: (d.atoms.map (Literal.tag v s) ++ base v s) := by
      simp only [List.map_cons,List.cons_append,l,Literal.tag,et,ce,be]
    intro Γ g fuel refs
    exact pg w s fuel (same.symm ▸ refs)
  | some t =>
    let k := max k₀ (max (listBound d.atoms) (bound t))
    let u := NumericTerm.var k
    let l := Literal.absent 0 t
    let p := RootSearch.less u t
    let q := Literal.member 0 u
    by_cases closed : ClosedAt V base (l::d.atoms)
    · refine ⟨⟨d.marks,p::q::d.atoms⟩,⟨fun _ h => h,fun _ h => .tail _ (.tail _ h)⟩,
        ?_,.inr ⟨u,.head _,.tail _ (.head _)⟩⟩
      rintro ⟨h,⟨ph⟩⟩
      obtain ⟨g,⟨pg⟩⟩ := closed
      apply unresolved
      refine ⟨_,⟨fun v s => RootSearch.smaller (g := g) (h := h) wide (s 0) (t.eval v)
        ((rootSlots d v s).get (.weaken .newest)) (pg v s) (fun y => ?_)⟩⟩
      let w := Function.update v k y
      have eu : u.eval w = y := Function.update_self ..
      have et : t.eval w = t.eval v := eval_update t v
        (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) y
      have ce : d.atoms.map (Literal.tag w s) = d.atoms.map (Literal.tag v s) :=
        diagram_update _ v s (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) y
      have be : base w s = base v s := support k (Nat.le_max_left ..) v s y
      have same : (p::q::d.atoms).map (Literal.tag w s) ++ base w s =
          B (BM4PassiveRules.edge RootSearch.cmp y (t.eval v)) :: B (Tok (s 0) y) ::
            (d.atoms.map (Literal.tag v s) ++ base v s) := by
        simp only [List.map_cons,List.cons_append,p,q,RootSearch.less,Literal.tag,NumericTerm.eval,et,
          ce,be,RootSearch.cmp,BM4PassiveRules.edge]
        change B (BM4UpperIntrinsicQuantified.eqv (I := Machine) (s := N)
          (ops.applyIndex 0 (ops.pairCode (u.eval w) (t.eval v))) 0) ::
            B (Tok (s 0) (u.eval w)) :: _ = _
        rw [eu]
      intro Γ grade fuel refs
      exact ph w s fuel (same.symm ▸ refs)
    · exact ⟨⟨d.marks,l::d.atoms⟩,⟨fun _ h => h,fun _ h => .tail _ h⟩,closed,.inl (.head _)⟩

/-- User rules, set induction, and both order challenges hold together in
one open quotient with possibly infinitely many declarations. -/
theorem at_root {α : Type} [Countable α] (wide : 2 ≤ V) (a : GateCompiler.ArithmeticOperations ops)
    (job : Task α) (rules : Rules V RootSearch.base job) (op : ¬ClosedAt V RootSearch.base []) :
    ∃ (b : AtomicBranch) (M : Entry → Prop),
      (∃ q, b.extension 0 q) ∧
      (∀ x, b.extension 0 x → ∃ y, RootSearch.order b y x ∧ b.extension 0 y) ∧
      (∀ i, b.extension i (Quotient.mk _ (.numeral 0)) →
        (∀ q, b.extension i q → b.extension i (success q)) → ∀ q, b.extension i q) ∧
      ∀ r, Triggered job r M b.facts → job.done r M b.facts := by
  letI : Countable NumericTerm := NumericTerm.code_injective.countable
  have allRules := ((root_rules wide).sum (induction_rules wide a rootNumSupport)).sum rules
  obtain ⟨b,M,_,_,hit⟩ := saturate (show 1 ≤ V by omega) _ allRules ⟨[],[]⟩ op
  have rt (r) : rootTask.done r M b.facts := hit (.inl (.inl r)) (by constructor <;> simp [Task.sum,rootTask])
  have it (r) : inductions.done r M b.facts := hit (.inl (.inr r)) (by constructor <;> simp [Task.sum,inductions])
  obtain ⟨u,found⟩ := rt none
  refine ⟨b,M,⟨Quotient.mk _ u,found⟩,?_,induction_truth b M it,fun r ready => hit (.inr r) ready⟩
  intro x
  induction x using Quotient.inductionOn with
  | _ t =>
    intro present
    rcases rt (some t) with absent | ⟨y,edge,bit⟩
    · exact (incompatible absent present).elim
    · exact ⟨Quotient.mk _ y,Quotient.sound edge,bit⟩

end Root

def complementQueries : Task (Nat × Nat × NumericTerm) where
  marks r := [⟨r.1,Complement.recipe r.2.1⟩]
  atoms _ := []
  done r _ L := (L (.member r.1 r.2.2) ∧ L (.absent r.2.1 r.2.2)) ∨
    (L (.member r.2.1 r.2.2) ∧ L (.absent r.1 r.2.2))
  mono := fun _ {_ _ _ _} _ inc => Or.imp (And.imp (inc _) (inc _)) (And.imp (inc _) (inc _))

theorem complement_rules [BM4Numeric.Palette] (wide : 2 ≤ V) (base : Base) :
    Rules V base complementQueries := by
  intro r d opened ready
  have marker : (⟨r.1,Complement.recipe r.2.1⟩ : Entry) ∈ d.marks := ready.1 _ (.head _)
  rcases Complement.inspect wide marker r.2.2 opened with left | right
  · exact ⟨⟨d.marks,.member r.1 r.2.2 :: .absent r.2.1 r.2.2 :: d.atoms⟩,
      ⟨fun _ h => h,fun _ h => .tail _ (.tail _ h)⟩,left,.inl ⟨.head _,.tail _ (.head _)⟩⟩
  · exact ⟨⟨d.marks,.member r.2.1 r.2.2 :: .absent r.1 r.2.2 :: d.atoms⟩,
      ⟨fun _ h => h,fun _ h => .tail _ (.tail _ h)⟩,right,.inr ⟨.head _,.tail _ (.head _)⟩⟩

/-- The same open branch realizes complements of *all* its sets, with one
uniformly selected name per source set and a genuine inspection at every
number. Thus this case goes beyond any fixed finite table of witnesses. -/
theorem all_complements [ops : BM4Numeric.Palette] (wide : 2 ≤ V)
    (arithmetic : GateCompiler.ArithmeticOperations ops) (op : ¬ClosedAt V RootSearch.base []) :
    ∃ b : AtomicBranch, (∃ q, b.extension 0 q) ∧
      (∀ x, b.extension 0 x → ∃ y, RootSearch.order b y x ∧ b.extension 0 y) ∧
      (∀ i, b.extension i (Quotient.mk _ (.numeral 0)) →
        (∀ q, b.extension i q → b.extension i (success q)) → ∀ q, b.extension i q) ∧
      ∀ old, ∃ new, ∀ q, b.extension new q ↔ ¬b.extension old q := by
  letI : Countable NumericTerm := NumericTerm.code_injective.countable
  have decRule := declaration_rules (f := Complement.recipe) 1 rootSetSupport (fun _ => by
    change 1 ≤ V
    omega)
  have allRules := decRule.sum (complement_rules wide RootSearch.base)
  obtain ⟨b,M,existsP,desc,ind,hit⟩ := at_root wide arithmetic _ allRules op
  refine ⟨b,existsP,desc,ind,fun old => ?_⟩
  obtain ⟨new,registered⟩ := hit (.inl old) (by constructor <;> simp [Task.sum,declarations])
  refine ⟨new,fun q => ?_⟩
  induction q using Quotient.inductionOn with
  | _ t =>
    have pair := hit (.inr (new,old,t)) (by
      constructor
      · simpa only [Task.sum,Sum.elim_inr,complementQueries,List.mem_singleton,forall_eq] using registered
      · simp [Task.sum,complementQueries])
    change b.facts (.member new t) ↔ ¬b.facts (.member old t)
    rcases pair with ⟨yes,no⟩ | ⟨other,against⟩
    · exact ⟨fun _ h => incompatible no h,fun _ => yes⟩
    · exact ⟨fun h => (incompatible against h).elim,fun absent => (absent other).elim⟩

end BMSBounds.GrowingSearch

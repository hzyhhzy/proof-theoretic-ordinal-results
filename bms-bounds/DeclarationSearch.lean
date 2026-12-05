import InductionSearch

/-! Actual Henkin declaration steps, with finite symbolic supports. A set
symbol denotes any machine name whatsoever. Only its declaration marker,
not the membership predicate of its external Lean value, can justify reads. -/
namespace BMSBounds.DeclarationSearch

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open BM4UpperIntrinsicQuantified (N S RowFormula mem clash)
open BM4UpperIntrinsicDescriptor (Tag)
open Item1IntrinsicCode (Var Vars)
open BM4FixedCap (B K Seq)
open ProofSearch InductionSearch

variable [ops : BM4Numeric.Palette]
local notation "M" => BM4Numeric.model

inductive Params : SortContext sig → Type where
  | nil : Params []
  | num (t : NumericTerm) (rest : Params F) : Params (N :: F)
  | set (name : Nat) (rest : Params F) : Params (S :: F)

def Params.env (v : Nat → Nat) (s : Nat → BM4Numeric.model.Carrier S) : {F : SortContext sig} → Params F → Env M [] F
  | _, .nil => Env.empty
  | _, .num t rest => (rest.env v s).pushFree (sort := N) (t.eval v)
  | _, .set i rest => (rest.env v s).pushFree (sort := S) (s i)

def Params.numBound : {F : SortContext sig} → Params F → Nat
  | _, .nil => 0
  | _, .num t p => max (bound t) p.numBound
  | _, .set _ p => p.numBound

def Params.setBound : {F : SortContext sig} → Params F → Nat
  | _, .nil => 0
  | _, .num _ p => p.setBound
  | _, .set i p => max (i+1) p.setBound

theorem Params.num_update (p : Params F) (v s) {k} (room : p.numBound ≤ k) (y : Nat) :
    p.env (Function.update v k y) s = p.env v s := by
  induction p with
  | nil => rfl
  | num t p ih =>
    simp only [Params.env,eval_update t v (Nat.max_le.mp room).1 y,ih (Nat.max_le.mp room).2]
  | set i p ih => simp only [Params.env,ih room]

theorem Params.set_update (p : Params F) (v s) {k} (room : p.setBound ≤ k) (Y : BM4Numeric.model.Carrier S) :
    p.env v (Function.update s k Y) = p.env v s := by
  induction p with
  | nil => rfl
  | num t p ih => simp only [Params.env,ih room]
  | set i p ih =>
    have ne : i ≠ k := by have := (Nat.max_le.mp room).1; omega
    simp only [Params.env,Function.update_of_ne ne,ih (Nat.max_le.mp room).2]

structure Family where
  free : SortContext sig
  body : RowFormula (N :: free) []
  params : Params free

structure Entry where
  name : Nat
  family : Family

def Entry.tag (entry : Entry) (v : Nat → Nat) (s : Nat → BM4Numeric.model.Carrier S) : Tag M :=
  .marker (s entry.name) entry.family.body.weight
    (fun n => entry.family.body.value ((entry.family.params.env v s).pushFree (sort := N) n))

def Entry.setBound (e : Entry) := max (e.name+1) e.family.params.setBound

def withMarkers (m : List Entry) (base : Base) : Base :=
  fun v s => m.map (fun e => e.tag v s) ++ base v s

def maxBound (weight : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => max (weight x) (maxBound weight xs)

omit ops in
theorem le_maxBound {f : α → Nat} {D : List α} {x : α} (mem : x ∈ D) : f x ≤ maxBound f D := by
  induction D with
  | nil => cases mem
  | cons a D ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih later) (Nat.le_max_right ..)

def literalSet : Literal → Nat
  | .member i _ | .absent i _ => i+1
  | _ => 0

def SetSupport (base : Base) (k : Nat) : Prop :=
  ∀ i ≥ k, ∀ v s (Y : BM4Numeric.model.Carrier S), base v (Function.update s i Y) = base v s

theorem marker_num_support (base : Base) (finite : FiniteNames base) (m : List Entry) :
    FiniteNames (withMarkers m base) := by
  obtain ⟨k,stable⟩ := finite
  refine ⟨max k (maxBound (fun e : Entry => e.family.params.numBound) m), ?_⟩
  intro i large v s y
  apply congrArg₂ List.append _ (stable i (Nat.le_trans (Nat.le_max_left ..) large) v s y)
  apply List.map_congr_left
  intro e he
  have room := Nat.le_trans (le_maxBound (f := fun e : Entry => e.family.params.numBound) he)
    (Nat.le_trans (Nat.le_max_right ..) large)
  simp only [Entry.tag, e.family.params.num_update v s room y]

theorem marker_set_support (base : Base) (k : Nat) (finite : SetSupport base k) (m : List Entry) :
    SetSupport (withMarkers m base) (max k (maxBound Entry.setBound m)) := by
  intro i large v s Y
  apply congrArg₂ List.append _ (finite i (Nat.le_trans (Nat.le_max_left ..) large) v s Y)
  apply List.map_congr_left
  intro e he
  have room := Nat.le_trans (le_maxBound (f := Entry.setBound) he) (Nat.le_trans (Nat.le_max_right ..) large)
  have ne : e.name ≠ i := by have := (Nat.max_le.mp room).1; omega
  simp only [Entry.tag,Function.update_of_ne ne,e.family.params.set_update v s (Nat.max_le.mp room).2 Y]

def diagramBase (D : List Literal) (base : Base) : Base := fun v s => D.map (Literal.tag v s) ++ base v s

theorem diagram_set_support (base : Base) (k : Nat) (finite : SetSupport base k) (D : List Literal) :
    SetSupport (diagramBase D base) (max k (maxBound literalSet D)) := by
  intro i large v s Y
  apply congrArg₂ List.append _ (finite i (Nat.le_trans (Nat.le_max_left ..) large) v s Y)
  apply List.map_congr_left
  intro l hl
  have room := Nat.le_trans (le_maxBound (f := literalSet) hl) (Nat.le_trans (Nat.le_max_right ..) large)
  cases l with
  | equal | distinct => rfl
  | member j t | absent j t =>
    have ne : j ≠ i := by change j+1 ≤ i at room; omega
    simp only [Literal.tag,Function.update_of_ne ne]

/-- Replacing at or above this index leaves the base, every old literal,
every old marker, and every parameter of the new declaration unchanged. -/
def newName (baseBound : Nat) (D : List Literal) (m : List Entry) (f : Family) :=
  max (max (max baseBound (maxBound Entry.setBound m)) (maxBound literalSet D)) f.params.setBound

/-- If the extended symbolic state closed at a uniform finite grade, a
genuine machine `.fresh` instruction would close its parent. Its continuation
works for *every* name returned by the allocation. -/
theorem declare_open {V base D m} (k : Nat) (finite : SetSupport base k) (f : Family)
    (cap : f.body.weight ≤ V) (op : ¬ClosedAt V (withMarkers m base) D) :
    ¬ClosedAt V (withMarkers (⟨newName k D m f,f⟩ :: m) base) D := by
  classical
  intro shut
  obtain ⟨g,⟨program⟩⟩ := shut
  apply op
  refine ⟨g+1,⟨fun v s => BM4PassiveRules.declare f.body (f.params.env v s) cap (fun Y => ?_)⟩⟩
  let i := newName k D m f
  let changed := Function.update s i Y
  have nameEq : changed i = Y := Function.update_self ..
  have paramsEq : f.params.env v changed = f.params.env v s :=
    f.params.set_update v s (Nat.le_max_right ..) Y
  have older := diagram_set_support (withMarkers m base) _ (marker_set_support base k finite m) D i
    (Nat.le_max_left ..) v s Y
  change D.map (Literal.tag v changed) ++ withMarkers m base v changed =
    D.map (Literal.tag v s) ++ withMarkers m base v s at older
  intro Γ d enough env
  apply program v changed enough
  apply env.bind
  apply selectSlots
  intro tag present
  change tag ∈ D.map (Literal.tag v changed) ++
    (Entry.tag ⟨i,f⟩ v changed :: withMarkers m base v changed) at present
  rcases List.mem_append.mp present with atom | dec
  · apply List.mem_cons_of_mem
    exact older ▸ List.mem_append_left _ atom
  · rcases List.mem_cons.mp dec with new | previous
    · apply List.mem_cons.mpr
      left
      simpa only [Entry.tag,nameEq,paramsEq] using new
    · apply List.mem_cons_of_mem
      exact older ▸ List.mem_append_right _ previous

/-- Finite prescriptions may depend on the names chosen for earlier entries,
as long as each defining formula respects the stated width. -/
def run (V k : Nat) (D : List Literal) (m : List Entry) :
    List (List Entry → {f : Family // f.body.weight ≤ V}) → List Entry
  | [] => m
  | next :: tail =>
    let f := next m
    run V k D (⟨newName k D m f.1,f.1⟩ :: m) tail

theorem run_open {V base D} (k : Nat) (finite : SetSupport base k)
    (req : List (List Entry → {f : Family // f.body.weight ≤ V})) (m : List Entry)
    (op : ¬ClosedAt V (withMarkers m base) D) :
    ¬ClosedAt V (withMarkers (run V k D m req) base) D := by
  induction req generalizing m with
  | nil => exact op
  | cons next tail ih =>
    exact ih _ (declare_open k finite (next m).1 (next m).2 op)

namespace Complement

private def cell : RowFormula [N,S] [N] :=
  .raw (.rel () (.cons (.fvar .here) (.cons (.fvar (.there .here)) .nil)))

/-- The dummy universal expresses the negation of membership in the old
name. Its height is one regardless of the values passed to the allocator. -/
def recipe (old : Nat) : Family :=
  ⟨[S],.clash N cell cell,.set old .nil⟩

private def exchange {V Γ g l r} (s : Seq M V (l::r::Γ) g) : Seq M V (r::l::Γ) g :=
  BM4FixedCap.structural (.cons ⟨1,rfl⟩ (.cons .newest (Vars.id Γ).weaken.weaken)) s

private def duplicate {V Γ g l} (s : Seq M V (l::Γ) g) : Seq M V (l::l::Γ) g :=
  BM4FixedCap.structural (.cons .newest (Vars.id Γ).weaken.weaken) s

private def test (X : BM4Numeric.model.Carrier S) (t : Nat) :=
  clash (q := N) (r := 0) (s := 0) (fun _ => (mem t X).2) (fun _ => (mem t X).2)

/-- A real marker inspection enforces the complement equation at any term.
Neither the proof nor the emitted command queries the external predicates
to decide whether a particular number belongs to a name. -/
theorem inspect {V base D m new old} (wide : 2 ≤ V) (mark : ⟨new,recipe old⟩ ∈ m)
    (t : NumericTerm) (op : ¬ClosedAt V (withMarkers m base) D) :
    ¬ClosedAt V (withMarkers m base) (.member new t :: .absent old t :: D) ∨
      ¬ClosedAt V (withMarkers m base) (.member old t :: .absent new t :: D) := by
  classical
  by_cases positive : ClosedAt V (withMarkers m base) (.member new t :: .absent old t :: D)
  · right
    intro negative
    apply op
    obtain ⟨g,⟨yes⟩⟩ := positive
    obtain ⟨h,⟨no⟩⟩ := negative
    refine ⟨max ((max g (g+1)+1)+1) h + 3,⟨fun v s => ?_⟩⟩
    let C := D.map (Literal.tag v s) ++ withMarkers m base v s
    let f := fun n => (test (s old) n).2
    have available : Tag.marker (s new) 1 f ∈ C :=
      List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem
        (f := fun e : Entry => e.tag v s) mark))
    let slot : Var C (Tag.marker (s new) 1 f) :=
      (selectSlots [Tag.marker (s new) 1 f] (by simpa using available)).get .newest
    have one : 1 ≤ V := by omega
    apply BM4PassiveProof.inspectFocused (I := M) (r := 1) (s new) f (t.eval v) slot trivial one one
    · apply exchange
      exact BM4PassiveRules.clashLeft (I := M) (q := N) (r := 0) (s := 0)
        (a := fun _ => (mem (t.eval v) (s old)).2) (b := fun _ => (mem (t.eval v) (s old)).2)
        one 0 (exchange (yes v s)) (exchange (yes v s))
    · intro _
      exact duplicate (no v s)
  · exact Or.inl positive

private theorem negative_iff (b : AtomicBranch) (i : Nat) (t : NumericTerm) :
    b.facts (.absent i t) ↔ ¬b.facts (.member i t) := by
  constructor
  · intro no yes
    obtain ⟨v,s,h⟩ := b.locallyRealizable [.member i t,.absent i t] (by simpa using And.intro yes no)
    exact h (.absent i t) (by simp) (h (.member i t) (by simp))
  · intro no; exact (b.decides (.member i t)).resolve_left no

/-- On one and the same branch all listed complement declarations satisfy
their defining equation at *every* element of the possibly nonstandard
number domain. The existing set-induction search also runs on this branch. -/
theorem saturate {V base D m} (wide : 2 ≤ V) (arithmetic : GateCompiler.ArithmeticOperations ops)
    (support : FiniteNames base) (pairs : List (Nat × Nat))
    (marks : ∀ pair ∈ pairs, (⟨pair.1,recipe pair.2⟩ : Entry) ∈ m)
    (op : ¬ClosedAt V (withMarkers m base) D) :
    ∃ b : AtomicBranch, (∀ l ∈ D, b.facts l) ∧
      (∀ pair ∈ pairs, ∀ q, b.extension pair.1 q ↔ ¬b.extension pair.2 q) ∧
      ∀ i, b.extension i (Quotient.mk _ (.numeral 0)) →
        (∀ q, b.extension i q → b.extension i (success q)) → ∀ q, b.extension i q := by
  letI : Countable NumericTerm := NumericTerm.code_injective.countable
  let Request := {p : Nat × Nat // p ∈ pairs} × NumericTerm
  let req (r : Request) (P : Literal → Prop) :=
    (P (.member r.1.1.1 r.2) ∧ P (.absent r.1.1.2 r.2)) ∨
    (P (.member r.1.1.2 r.2) ∧ P (.absent r.1.1.1 r.2))
  have mono (r : Request) {P Q : Literal → Prop} (inc : ∀ l, P l → Q l) : req r P → req r Q :=
    Or.imp (And.imp (inc _) (inc _)) (And.imp (inc _) (inc _))
  have step (r : Request) (L) (opened : ¬ClosedAt V (withMarkers m base) L) :
      ∃ E, (∀ l ∈ L, l ∈ E) ∧ ¬ClosedAt V (withMarkers m base) E ∧ req r (· ∈ E) := by
    rcases inspect wide (marks r.1.1 r.1.2) r.2 opened with left | right
    · exact ⟨_,fun _ hl => .tail _ (.tail _ hl),left,.inl ⟨.head _,.tail _ (.head _)⟩⟩
    · exact ⟨_,fun _ hl => .tail _ (.tail _ hl),right,.inr ⟨.head _,.tail _ (.head _)⟩⟩
  obtain ⟨b,kept,all,ind⟩ := fair_extensions wide arithmetic (marker_num_support base support m)
    req mono step op
  refine ⟨b,kept,?_,ind⟩
  intro pair hp q
  induction q using Quotient.inductionOn with
  | _ t =>
    change b.facts (.member pair.1 t) ↔ ¬b.facts (.member pair.2 t)
    rcases all (⟨pair,hp⟩,t) with ⟨l,nr⟩ | ⟨r,nl⟩
    · exact ⟨fun _ => (negative_iff b _ _).mp nr,fun _ => l⟩
    · exact ⟨fun h => ((negative_iff b _ _).mp nl h).elim,fun n => (n r).elim⟩

end Complement

end BMSBounds.DeclarationSearch

import ProofSearch

/-! Simultaneous fair search for atomic decisions and set induction in the
    real fixed-cap machine. A successor failure introduces a fresh number
    name, with its value chosen only when the finite program is called. -/
namespace BMSBounds.InductionSearch

open ProofSearch
open BM4UpperIntrinsicQuantified (S)
open BM4UpperIntrinsicDescriptor (Tag)
open BM4FixedCap (Seq)

variable [ops : BM4Numeric.Palette]
local notation "M" => BM4Numeric.model

def bound : NumericTerm → Nat
  | .var i => i+1
  | .numeral _ => 0
  | .pair a b => max (bound a) (bound b)
  | .apply _ a => bound a

theorem eval_update (t : NumericTerm) (v : Nat → Nat) (h : bound t ≤ k) (y : Nat) :
    t.eval (Function.update v k y) = t.eval v := by
  induction t with
  | var i =>
    exact Function.update_of_ne (show i ≠ k by change i+1 ≤ k at h; omega) ..
  | numeral => rfl
  | pair a b ha hb =>
    exact congrArg₂ ops.pairCode (ha ((Nat.max_le.mp h).1)) (hb ((Nat.max_le.mp h).2))
  | apply i a ha => exact congrArg (ops.applyIndex i) (ha h)

def litBound : Literal → Nat
  | .equal a b | .distinct a b => max (bound a) (bound b)
  | .member _ a | .absent _ a => bound a

private theorem tag_update (l : Literal) (v : Nat → Nat) (s : Nat → BM4Numeric.model.Carrier S)
    (h : litBound l ≤ k) (y : Nat) : l.tag (Function.update v k y) s = l.tag v s := by
  cases l with
  | equal a b | distinct a b =>
    simp only [Literal.tag, eval_update a v (Nat.max_le.mp h).1 y,
      eval_update b v (Nat.max_le.mp h).2 y]
  | member _ a | absent _ a => simp only [Literal.tag, eval_update a v h y]

def listBound (D : List Literal) := (D.map litBound).max?.getD 0

theorem diagram_update (D : List Literal) (v : Nat → Nat) (s : Nat → BM4Numeric.model.Carrier S)
    (h : listBound D ≤ k) (y : Nat) :
    D.map (Literal.tag (Function.update v k y) s) = D.map (Literal.tag v s) := by
  apply List.map_congr_left
  intro l hl
  apply tag_update
  apply Nat.le_trans _ h
  unfold listBound
  have mem := List.mem_map_of_mem (f := litBound) hl
  cases eqn : (D.map litBound).max? with
  | none => simp_all
  | some m => exact (List.max?_eq_some_iff.mp eqn).2 _ mem

def nextNum (t : NumericTerm) : NumericTerm := .apply 3 (.pair t (.numeral 1))

def success {b : AtomicBranch} (q : Quotient b.numberEquality) : Quotient b.numberEquality :=
  b.applyValue 3 (b.pairValue q (Quotient.mk _ (.numeral 1)))

private theorem nextNum_read (a : GateCompiler.ArithmeticOperations ops) (v) (t) :
    (nextNum t).eval v = t.eval v + 1 := by
  change ops.applyIndex 3 (ops.pairCode (t.eval v) 1) = _
  rw [a.pair_eq,a.add]

abbrev Base :=
  (Nat → Nat) → (Nat → BM4Numeric.model.Carrier S) → List (Tag BM4Numeric.model)

/-- The root in the ordinal argument has no free numerical names. Finite
contexts may depend on the initial names below a specified bound. -/
def FiniteNames (base : Base) : Prop :=
  ∃ n : Nat, ∀ k ≥ n, ∀ (v : Nat → Nat) s (y : Nat), base (Function.update v k y) s = base v s

theorem induction_step {base : Base} {D : List Literal} (wide : 2 ≤ V)
    (a : GateCompiler.ArithmeticOperations ops) (support : FiniteNames base)
    (name : Nat) (t : NumericTerm) (openD : ¬ClosedAt V base D) :
    ∃ E : List Literal, (∀ l ∈ D, l ∈ E) ∧ ¬ClosedAt V base E ∧
      (.absent name (.numeral 0) ∈ E ∨ .member name t ∈ E ∨
        ∃ u, .member name u ∈ E ∧ .absent name (nextNum u) ∈ E) := by
  classical
  obtain ⟨b,hb⟩ := support
  let k := max b (listBound D)
  let fresh := NumericTerm.var k
  let z := Literal.absent name (.numeral 0)
  let endAt := Literal.member name t
  let left := Literal.member name fresh
  let right := Literal.absent name (nextNum fresh)
  by_cases hz : ClosedAt V base (z::D)
  · by_cases he : ClosedAt V base (endAt::D)
    · by_cases both : ClosedAt V base (left::right::D)
      · exfalso; apply openD
        obtain ⟨g,⟨pg⟩⟩ := hz
        obtain ⟨h,⟨ph⟩⟩ := he
        obtain ⟨i,⟨pi⟩⟩ := both
        refine ⟨_,⟨fun v s => BM4PassiveProof.inductionCompact (c := i) wide (s name) (t.eval v)
          (pg v s) (ph v s) (fun y => ?_)⟩⟩
        let w := Function.update v k y
        have e : fresh.eval w = y := Function.update_self ..
        have ctx := diagram_update D v s (Nat.le_max_right b (listBound D)) y
        change D.map (Literal.tag w s) = D.map (Literal.tag v s) at ctx
        have baseEq : base w s = base v s := hb k (Nat.le_max_left ..) v s y
        have sameContext :
            (left::right::D).map (Literal.tag w s) ++ base w s =
              BM4FixedCap.B (BM4NumericInduction.Token (s name) y) ::
              BM4FixedCap.K (BM4NumericInduction.Token (s name) (y+1)) ::
              (D.map (Literal.tag v s) ++ base v s) := by
          simp only [List.map_cons,List.cons_append,left,right,Literal.tag,nextNum_read a,e,ctx,baseEq]
        intro Γ d fuel refs
        exact pi w s fuel (sameContext.symm ▸ refs)
      · exact ⟨_, fun l hl => .tail _ (.tail _ hl), both,
          .inr (.inr ⟨fresh,.head _,.tail _ (.head _)⟩)⟩
    · exact ⟨_,fun l hl => .tail _ hl,he,.inr (.inl (.head _))⟩
  · exact ⟨_,fun l hl => .tail _ hl,hz,.inl (.head _)⟩

private abbrev Request := Literal ⊕ (Nat × NumericTerm)

private def met (r : Request) (facts : Literal → Prop) : Prop :=
  match r with
  | .inl l => facts l ∨ facts l.opposite
  | .inr (i,t) => facts (.absent i (.numeral 0)) ∨ facts (.member i t) ∨
      ∃ u, facts (.member i u) ∧ facts (.absent i (nextNum u))

omit ops in
private theorem met_mono (r : Request) {P Q : Literal → Prop} (h : ∀ l, P l → Q l) :
    met r P → met r Q := by
  cases r with
  | inl l => exact Or.imp (h _) (h _)
  | inr p =>
    obtain ⟨i,t⟩ := p
    exact Or.imp (h _) (Or.imp (h _) (fun ⟨u,l,r⟩ => ⟨u,h _ l,h _ r⟩))

private theorem next_request {base : Base} {D : List Literal} (wide : 2 ≤ V)
    (a : GateCompiler.ArithmeticOperations ops) (support : FiniteNames base)
    (r : Request) (op : ¬ClosedAt V base D) :
    ∃ E, (∀ l ∈ D, l ∈ E) ∧ ¬ClosedAt V base E ∧ met r (· ∈ E) := by
  classical
  cases r with
  | inr pair => exact induction_step wide a support pair.1 pair.2 op
  | inl l =>
    by_cases closed : ClosedAt V base (l::D)
    · exact ⟨l.opposite::D, fun _ hl => .tail _ hl, fun h => op (close_decision (by omega) l closed h),
        Or.inr (.head _)⟩
    · exact ⟨l::D,fun _ hl => .tail _ hl,closed,Or.inl (.head _)⟩

/-- Failure of a single finite-grade proof yields one quotient model on
which *every* named set satisfies set induction. The quotient can contain
nonstandard numbers. The ordinals' initial sequents satisfy FiniteNames. -/
theorem fair_extensions {α : Type} [Countable α] {base : Base} {D : List Literal} (wide : 2 ≤ V)
    (a : GateCompiler.ArithmeticOperations ops) (support : FiniteNames base)
    (req : α → (Literal → Prop) → Prop)
    (monotone : ∀ r {P Q}, (∀ l, P l → Q l) → req r P → req r Q)
    (rule : ∀ r L, ¬ClosedAt V base L → ∃ E, (∀ l ∈ L, l ∈ E) ∧ ¬ClosedAt V base E ∧ req r (· ∈ E))
    (op : ¬ClosedAt V base D) :
    ∃ b : AtomicBranch, (∀ l ∈ D, b.facts l) ∧ (∀ r, req r b.facts) ∧ ∀ name,
      b.extension name (Quotient.mk _ (.numeral 0)) →
      (∀ q, b.extension name q → b.extension name (success q)) → ∀ q, b.extension name q := by
  classical
  letI : Countable Literal := Literal.code_injective.countable
  letI : Countable NumericTerm := NumericTerm.code_injective.countable
  letI : Nonempty (Request ⊕ α) := ⟨.inl (.inr (0,.numeral 0))⟩
  let goals : Request ⊕ α → (Literal → Prop) → Prop := Sum.elim met req
  have next (r : Request ⊕ α) (L) (bad : ¬ClosedAt V base L) :
      ∃ E, (∀ l ∈ L, l ∈ E) ∧ ¬ClosedAt V base E ∧ goals r (· ∈ E) := by
    cases r with
    | inl r => exact next_request wide a support r bad
    | inr r => exact rule r L bad
  obtain ⟨agenda,allTasks⟩ := exists_surjective_nat (Request ⊕ α)
  let State := {E : List Literal // ¬ClosedAt V base E}
  let advance (n : Nat) (state : State) : State :=
    ⟨(next (agenda n) state.1 state.2).choose,(next (agenda n) state.1 state.2).choose_spec.2.1⟩
  let path (n : Nat) : State := Nat.rec (motive := fun _ => State) ⟨D,op⟩ advance n
  have inc (n) : ∀ l ∈ (path n).1, l ∈ (path (n+1)).1 :=
    (next (agenda n) (path n).1 (path n).2).choose_spec.1
  have mono {i j} (h : i ≤ j) : ∀ l ∈ (path i).1, l ∈ (path j).1 := by
    induction h with
    | refl => exact fun _ hl => hl
    | step _ ih => exact fun l hl => inc _ l (ih l hl)
  let facts (l : Literal) := ∃ n, l ∈ (path n).1
  have satAll (r : Request ⊕ α) : goals r facts := by
    have transfer {P Q : Literal → Prop} (inc : ∀ l, P l → Q l) : goals r P → goals r Q := by
      cases r with
      | inl r => exact met_mono r inc
      | inr r => exact monotone r inc
    obtain ⟨n,rfl⟩ := allTasks r
    exact transfer (fun _ hl => ⟨n+1,hl⟩) (next (agenda n) (path n).1 (path n).2).choose_spec.2.2
  have sat (r : Request) : met r facts := satAll (.inl r)
  have bounded (E : List Literal) (seen : ∀ l ∈ E, facts l) : ∃ n, ∀ l ∈ E, l ∈ (path n).1 := by
    induction E with
    | nil => exact ⟨0,by simp⟩
    | cons l E ih =>
      obtain ⟨i,head⟩ := seen l (.head _)
      obtain ⟨j,tail⟩ := ih (fun z hz => seen z (.tail _ hz))
      refine ⟨max i j,fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | later
      · exact mono (Nat.le_max_left ..) _ head
      · exact mono (Nat.le_max_right ..) _ (tail _ later)
  let b : AtomicBranch := ⟨facts,fun l => sat (.inl l),fun E seen => by
    obtain ⟨n,sub⟩ := bounded E seen
    exact open_realizes (by omega) (path n).2 E sub⟩
  have compat {i t} (ht : b.facts (.member i t)) (hf : b.facts (.absent i t)) : False := by
    obtain ⟨v,s,h⟩ := b.locallyRealizable [.member i t,.absent i t] (by simp [ht,hf])
    exact h (.absent i t) (by simp) (h (.member i t) (by simp))
  refine ⟨b, fun l hl => ⟨0,hl⟩,fun r => satAll (.inr r),fun name zero step q => ?_⟩
  induction q using Quotient.inductionOn with
  | _ t =>
    rcases sat (.inr (name,t)) with noZero | yes | ⟨u,atU,afterU⟩
    · exact (compat zero noZero).elim
    · exact yes
    · exact (compat (step (Quotient.mk _ u) atU) afterU).elim

theorem exists_branch_with_induction {base : Base} {D : List Literal} (wide : 2 ≤ V)
    (a : GateCompiler.ArithmeticOperations ops) (support : FiniteNames base)
    (op : ¬ClosedAt V base D) :
    ∃ b : AtomicBranch, (∀ l ∈ D, b.facts l) ∧ ∀ name,
      b.extension name (Quotient.mk _ (.numeral 0)) →
      (∀ q, b.extension name q → b.extension name (success q)) → ∀ q, b.extension name q := by
  obtain ⟨b,h,_,ind⟩ := fair_extensions wide a support (fun (_ : Empty) _ => True)
    (fun r => nomatch r) (fun r => nomatch r) op
  exact ⟨b,h,ind⟩

#print axioms fair_extensions

end BMSBounds.InductionSearch

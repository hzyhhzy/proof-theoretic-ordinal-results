import GateCompiler

/-! Atomic leaves of the finite proof search. Numerical terms can use an
individual indexed function, with a literal index. Set symbols are opaque.
An inconsistent finite diagram gives a width-one, grade-one program for
*every* valuation, using the real machine rules for numeric equalities and
matching membership receipts. -/

namespace BMSBounds.ProofSearch

open Item1IntrinsicCode (Var)
open BM4FixedCap (B K Seq)
open BM4UpperIntrinsicQuantified (mem eqv N S)

inductive NumericTerm where
  | var (i : Nat)
  | numeral (n : Nat)
  | pair (left right : NumericTerm)
  | apply (code : Nat) (input : NumericTerm)

def NumericTerm.eval [p : BM4Numeric.Palette] (v : Nat → Nat) : NumericTerm → Nat
  | .var i => v i
  | .numeral n => n
  | .pair l r => p.pairCode (l.eval v) (r.eval v)
  | .apply code t => p.applyIndex code (t.eval v)

/-- These are the signed requirements along a putative countermodel branch. -/
inductive Literal where
  | equal (x y : NumericTerm)
  | distinct (x y : NumericTerm)
  | member (name : Nat) (x : NumericTerm)
  | absent (name : Nat) (x : NumericTerm)

def NumericTerm.code : NumericTerm → Nat
  | .var i => Nat.pair 0 i
  | .numeral n => Nat.pair 1 n
  | .pair x y => Nat.pair 2 (Nat.pair x.code y.code)
  | .apply k x => Nat.pair 3 (Nat.pair k x.code)

theorem NumericTerm.code_injective : Function.Injective NumericTerm.code := by
  intro x
  induction x with
  | var i => intro y eq; cases y <;> simp_all [NumericTerm.code,Nat.pair_eq_pair]
  | numeral n => intro y eq; cases y <;> simp_all [NumericTerm.code,Nat.pair_eq_pair]
  | pair x y ix iy =>
    intro z eq
    cases z <;> simp [NumericTerm.code,Nat.pair_eq_pair] at eq ⊢
    exact ⟨ix eq.1,iy eq.2⟩
  | apply k x ix =>
    intro y eq
    cases y <;> simp [NumericTerm.code,Nat.pair_eq_pair] at eq ⊢
    exact ⟨eq.1,ix eq.2⟩

def Literal.code : Literal → Nat
  | .equal x y => Nat.pair 0 (Nat.pair x.code y.code)
  | .distinct x y => Nat.pair 1 (Nat.pair x.code y.code)
  | .member i x => Nat.pair 2 (Nat.pair i x.code)
  | .absent i x => Nat.pair 3 (Nat.pair i x.code)

theorem Literal.code_injective : Function.Injective Literal.code := by
  intro l q eq
  cases l <;> cases q <;>
    simp_all [Literal.code,Nat.pair_eq_pair,NumericTerm.code_injective.eq_iff]

section Numerical
variable [BM4Numeric.Palette]

def Literal.holds (v : Nat → Nat) (sets : Nat → Nat → Prop) : Literal → Prop
  | .equal x y => x.eval v = y.eval v
  | .distinct x y => x.eval v ≠ y.eval v
  | .member name x => sets name (x.eval v)
  | .absent name x => ¬ sets name (x.eval v)

def Literal.tag (v : Nat → Nat) (names : Nat → BM4Numeric.model.Carrier S) :
    Literal → BM4UpperIntrinsicDescriptor.Tag BM4Numeric.model
  | .equal x y => B (eqv (s := N) (x.eval v) (y.eval v))
  | .distinct x y => K (eqv (s := N) (x.eval v) (y.eval v))
  | .member name x => B (mem (x.eval v) (names name))
  | .absent name x => K (mem (x.eval v) (names name))

/-- For fixed numbers these exhaust the reasons a finite diagram has no set
interpretation. Only the symbolic name and the numerical index are compared. -/
def Conflict (D : List Literal) (v : Nat → Nat) : Prop :=
  (∃ x y, .equal x y ∈ D ∧ x.eval v ≠ y.eval v) ∨
  (∃ x y, .distinct x y ∈ D ∧ x.eval v = y.eval v) ∨
  (∃ name x y, .member name x ∈ D ∧ .absent name y ∈ D ∧ x.eval v = y.eval v)

theorem no_set_interpretation_iff (D : List Literal) (v : Nat → Nat) :
    (¬∃ sets : Nat → Nat → Prop, ∀ l ∈ D, l.holds v sets) ↔ Conflict D v := by
  classical
  constructor
  · intro impossible
    by_contra consistent
    apply impossible
    let sets (name value : Nat) := ∃ x, Literal.member name x ∈ D ∧ x.eval v = value
    refine ⟨sets, ?_⟩
    intro l hl
    cases l with
    | equal x y => exact Classical.byContradiction (fun ne => consistent (.inl ⟨x,y,hl,ne⟩))
    | distinct x y => exact fun eq => consistent (.inr (.inl ⟨x,y,hl,eq⟩))
    | member name x => exact ⟨x,hl,rfl⟩
    | absent name y =>
      intro member
      obtain ⟨x,hx,same⟩ := member
      exact consistent (.inr (.inr ⟨name,x,y,hx,hl,same⟩))
  · intro collision model
    obtain ⟨sets, truth⟩ := model
    rcases collision with ⟨x,y,h,ne⟩ | ⟨x,y,h,eq⟩ | ⟨name,x,y,hx,hy,eq⟩
    · exact ne (truth _ h)
    · exact (truth _ h) eq
    · have yes : sets name (x.eval v) := truth _ hx
      exact (truth _ hy) (eq ▸ yes)

omit [BM4Numeric.Palette] in
private theorem taggedSlot {D : List β} {l : β} (hl : l ∈ D)
    (f : β → α) : Nonempty (Var (D.map f) (f l)) := by
  induction D with
  | nil => cases hl
  | cons item rest ih =>
    rcases List.mem_cons.mp hl with eq | later
    · subst item
      exact ⟨Var.newest⟩
    · obtain ⟨found⟩ := ih later
      exact ⟨found.weaken⟩

/-- Close a finite atomic diagram with a grade independent of the number
of literals, numerical parameters and the actual machine interpretations
of its set symbols. Sets of positive indices are used only in the preceding
semantic lemma. The emitted code never inspects the contents of a set. -/
noncomputable def closeAtomicDiagram {V : Nat} (width : 1 ≤ V) (D : List Literal)
    (impossible : ¬∃ (v : Nat → Nat) (sets : Nat → Nat → Prop), ∀ l ∈ D, l.holds v sets)
    (v : Nat → Nat) (names : Nat → BM4Numeric.model.Carrier S) :
    Seq BM4Numeric.model V (D.map (Literal.tag v names)) 1 := by
  classical
  let f := Literal.tag v names
  let slot {l : Literal} (hl : l ∈ D) := Classical.choice (taggedSlot hl f)
  have conflict := (no_set_interpretation_iff D v).mp (fun ⟨sets,h⟩ => impossible ⟨v,sets,h⟩)
  apply Classical.choice
  rcases conflict with ⟨x,y,h,ne⟩ | ⟨x,y,h,eq⟩ | ⟨name,x,y,hx,hy,eq⟩
  · exact ⟨BM4PassiveRules.falseNumber (x.eval v) (y.eval v) ne (slot h)⟩
  · exact ⟨BM4PassiveRules.trueNumber (x.eval v) (y.eval v) eq (slot h) width⟩
  · have left : Var (D.map f) (B (mem (x.eval v) (names name))) := slot hx
    have right : Var (D.map f) (K (mem (y.eval v) (names name))) := slot hy
    rw [eq] at left
    exact ⟨fun _ env => BM4FixedCap.identityRule width left right (Nat.zero_le _) env⟩

/-- The atomic sublist can occur among other assumptions and declarations. -/
noncomputable def closeAtomicBranch {V : Nat} (width : 1 ≤ V) (D : List Literal)
    (impossible : ¬∃ (v : Nat → Nat) (sets : Nat → Nat → Prop), ∀ l ∈ D, l.holds v sets)
    (v : Nat → Nat) (names : Nat → BM4Numeric.model.Carrier S) {context}
    (lookup : Item1IntrinsicCode.Vars context (D.map (Literal.tag v names))) :
    Seq BM4Numeric.model V context 1 :=
  BM4FixedCap.structural lookup (closeAtomicDiagram width D impossible v names)

def Literal.opposite : Literal → Literal
  | .equal x y => .distinct x y
  | .distinct x y => .equal x y
  | .member name x => .absent name x
  | .absent name x => .member name x

theorem Literal.holds_opposite (l : Literal) (v : Nat → Nat) (s : Nat → Nat → Prop) :
    l.opposite.holds v s ↔ ¬l.holds v s := by
  cases l <;> simp [Literal.opposite, Literal.holds]

/-- Atomic data supplied by a branch with every ground atom decided and no
closed finite leaf. This condition allows genuinely nonstandard number
domains: realizability is required only for each finite list separately. -/
structure AtomicBranch where
  facts : Literal → Prop
  decides : ∀ l : Literal, facts l ∨ facts l.opposite
  locallyRealizable : ∀ D : List Literal, (∀ l ∈ D, facts l) →
    ∃ (v : Nat → Nat) (s : Nat → Nat → Prop), ∀ l ∈ D, l.holds v s

namespace AtomicBranch

/-- Finite semantic consequences belong to the decided branch. All valuations
here are in the *standard* numerical structure, with arbitrary set predicates. -/
theorem consequence (b : AtomicBranch) (D : List Literal) (q : Literal)
    (present : ∀ l ∈ D, b.facts l)
    (valid : ∀ v s, (∀ l ∈ D, l.holds v s) → q.holds v s) : b.facts q := by
  rcases b.decides q with proved | against
  · exact proved
  · obtain ⟨v,s,ok⟩ := b.locallyRealizable (q.opposite :: D) (by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | tail
      · exact against
      · exact present l tail)
    exact ((q.holds_opposite v s).mp (ok _ (.head _))
      (valid v s (fun l hl => ok l (.tail _ hl)))).elim

def numberEquality (b : AtomicBranch) : Setoid NumericTerm where
  r x y := b.facts (.equal x y)
  iseqv := {
    refl := fun x => b.consequence [] (.equal x x) (by simp)
      (fun _ _ _ => rfl)
    symm := fun {x y} xy => b.consequence [.equal x y] (.equal y x) (by simpa using xy)
      (fun _ _ all => Eq.symm (all (.equal x y) (by simp)))
    trans := fun {x y z} xy yz => b.consequence [.equal x y, .equal y z] (.equal x z)
      (by simpa using And.intro xy yz)
      (fun _ _ all => Eq.trans (all (.equal x y) (by simp)) (all (.equal y z) (by simp))) }

theorem apply_congr (b : AtomicBranch) (k : Nat) {x y : NumericTerm}
    (xy : b.numberEquality.r x y) : b.numberEquality.r (.apply k x) (.apply k y) :=
  b.consequence [.equal x y] _ (by simpa using (show b.facts (.equal x y) from xy)) (fun _ _ all =>
    congrArg (BM4Numeric.Palette.applyIndex k) (all (.equal x y) (by simp)))

theorem pair_congr (b : AtomicBranch) {x y z w : NumericTerm}
    (xy : b.numberEquality.r x y) (zw : b.numberEquality.r z w) :
    b.numberEquality.r (.pair x z) (.pair y w) := by
  change b.facts (.equal x y) at xy
  change b.facts (.equal z w) at zw
  apply b.consequence [.equal x y,.equal z w] _ (by simpa using And.intro xy zw)
  intro v s all
  have eq₁ : x.eval v = y.eval v := all (.equal x y) (by simp)
  have eq₂ : z.eval v = w.eval v := all (.equal z w) (by simp)
  change BM4Numeric.Palette.pairCode (x.eval v) (z.eval v) = _
  rw [eq₁, eq₂]
  rfl

theorem member_congr (b : AtomicBranch) (name : Nat) {x y : NumericTerm}
    (xy : b.numberEquality.r x y) : b.facts (.member name x) ↔ b.facts (.member name y) := by
  have forward {a c : NumericTerm} (eq : b.numberEquality.r a c)
      (fact : b.facts (.member name a)) : b.facts (.member name c) := by
    change b.facts (.equal a c) at eq
    apply b.consequence [.equal a c,.member name a] _ (by simpa using And.intro eq fact)
    intro v s all
    change s name (c.eval v)
    rw [← (show a.eval v = c.eval v from all (.equal a c) (by simp))]
    exact all (.member name a) (by simp)
  exact ⟨forward xy, forward (b.numberEquality.iseqv.symm xy)⟩

/-- Numbers are ground terms modulo their decided equalities. A set name
is interpreted by a predicate on this quotient. Hence two names with the
same extension can be identified by literal equality of their predicates. -/
def extension (b : AtomicBranch) (name : Nat) : Quotient b.numberEquality → Prop :=
  Quotient.lift (fun x => b.facts (.member name x)) (fun _ _ eq => propext (b.member_congr name eq))

theorem extension_mk (b : AtomicBranch) (name : Nat) (x : NumericTerm) :
    b.extension name (Quotient.mk _ x) ↔ b.facts (.member name x) := Iff.rfl

/-- A numerical query is read using one literal function index. -/
def query (b : AtomicBranch) (code : Nat) (t : NumericTerm) : Prop :=
  b.facts (.equal (.apply code t) (.numeral 1))

/-- The existential step of arithmetic Skolemization in the possibly
nonstandard term structure. The premise tests the standard meaning of just
three fixed numerical functions. The selected witness is itself a ground
term, so the induction never requires all members of an external standard
set, or an application at a variable function index. -/
theorem exists_query (b : AtomicBranch) (exCode matrixCode skolemCode : Nat)
    (positive : ∀ x, BM4Numeric.Palette.applyIndex exCode x = 1 →
      BM4Numeric.Palette.applyIndex matrixCode
        (BM4Numeric.Palette.pairCode x (BM4Numeric.Palette.applyIndex skolemCode x)) = 1)
    (introQuery : ∀ x y,
      BM4Numeric.Palette.applyIndex matrixCode (BM4Numeric.Palette.pairCode x y) = 1 →
      BM4Numeric.Palette.applyIndex exCode x = 1)
    (t : NumericTerm) :
    b.query exCode t ↔ ∃ u, b.query matrixCode (.pair t u) := by
  constructor
  · intro yes
    refine ⟨.apply skolemCode t, ?_⟩
    exact b.consequence [.equal (.apply exCode t) (.numeral 1)] _ (by simpa [query] using yes)
      (fun v _ all => positive (t.eval v) (all _ (.head [])))
  · rintro ⟨u,yes⟩
    exact b.consequence [.equal (.apply matrixCode (.pair t u)) (.numeral 1)] _
      (by simpa [query] using yes)
      (fun v _ all => introQuery (t.eval v) (u.eval v) (all _ (.head [])))

theorem nand_query (b : AtomicBranch) {out a c : Nat}
    (spec : ∀ x, BM4Numeric.Palette.applyIndex out x = 1 ↔
      ¬(BM4Numeric.Palette.applyIndex a x = 1 ∧ BM4Numeric.Palette.applyIndex c x = 1))
    (t : NumericTerm) : b.query out t ↔ ¬(b.query a t ∧ b.query c t) := by
  classical
  let test (k : Nat) := Literal.equal (.apply k t) (.numeral 1)
  constructor
  · rintro yes ⟨left,right⟩
    obtain ⟨v,s,ok⟩ := b.locallyRealizable [test out,test a,test c]
      (by simpa [query,test] using And.intro yes (And.intro left right))
    exact ((spec (t.eval v)).mp (ok (test out) (by simp)))
      ⟨ok (test a) (by simp),ok (test c) (by simp)⟩
  · intro no
    by_contra bad
    have negative := (b.decides (test out)).resolve_left bad
    have make {k : Nat} (side : ∀ x, BM4Numeric.Palette.applyIndex out x ≠ 1 →
        BM4Numeric.Palette.applyIndex k x = 1) : b.query k t :=
      b.consequence [(test out).opposite] (test k) (by simpa using negative)
        (fun v _ all => side (t.eval v) (all _ (.head [])))
    exact no ⟨make (fun x notOne => (not_not.mp (fun hn => notOne ((spec x).mpr hn))).1),
      make (fun x notOne => (not_not.mp (fun hn => notOne ((spec x).mpr hn))).2)⟩

def pairValue (b : AtomicBranch) :
    Quotient b.numberEquality → Quotient b.numberEquality → Quotient b.numberEquality :=
  Quotient.map₂ NumericTerm.pair (fun {_ _} sameX {_ _} sameY => b.pair_congr sameX sameY)

def applyValue (b : AtomicBranch) (i : Nat) : Quotient b.numberEquality → Quotient b.numberEquality :=
  Quotient.map (.apply i) (fun {_ _} same => b.apply_congr i same)

def queryValue (b : AtomicBranch) (k : Nat) : Quotient b.numberEquality → Prop :=
  Quotient.lift (b.query k) (fun x y same => propext <| by
    change b.numberEquality.r (.apply k x) (.numeral 1) ↔ b.numberEquality.r (.apply k y) (.numeral 1)
    have eq := b.apply_congr k same
    exact ⟨b.numberEquality.iseqv.trans (b.numberEquality.iseqv.symm eq),
      b.numberEquality.iseqv.trans eq⟩)

end AtomicBranch

section FairDecisions

open Item1IntrinsicCode (Vars)
open BM4UpperIntrinsicDescriptor (Tag)

private def cut {V C g h} (a : BM4FixedCap.T BM4Numeric.model) (cap : a.1 + 1 ≤ V)
    (no : Seq BM4Numeric.model V (K a :: C) g) (yes : Seq BM4Numeric.model V (B a :: C) h) :
    Seq BM4Numeric.model V C (max g h + 1) := by
  intro Γ d fuel refs
  cases d with
  | zero => omega
  | succ d =>
    let body : ∀ p : BM4UpperIntrinsicDescriptor.Param (K a),
        BM4UpperIntrinsicSevenCompiler.Cmd BM4Numeric.model V
          (BM4UpperIntrinsicDescriptor.args (K a) p ++ C) h :=
      fun _ => yes (Nat.le_refl _) (Vars.id _)
    let next := no (show g ≤ d by omega) (.cons .newest refs.weaken)
    refine ⟨.alloc (t := K a) (show h ≤ d by omega) cap trivial refs (fun p => (body p).1) next.1,?_⟩
    simp only [BM4UpperIntrinsicSourceTree.Sourced, BM4UpperIntrinsicSourceTree.SourcedWith]
    exact ⟨fun p => (body p).2,next.2⟩

/-- Uniformity precedes valuation: there must be one finite grade for every
assignment to all names, including eigenparameters. The rest of a sequent may
include arbitrary genuine markers and other machine formulas. -/
def ClosedAt (V : Nat)
    (base : (Nat → Nat) → (Nat → BM4Numeric.model.Carrier S) → List (Tag BM4Numeric.model))
    (D : List Literal) : Prop :=
  ∃ g : Nat, Nonempty (∀ v sets, Seq BM4Numeric.model V (D.map (Literal.tag v sets) ++ base v sets) g)

theorem close_decision {V base D} (width : 1 ≤ V) (l : Literal)
    (one : ClosedAt V base (l :: D)) (two : ClosedAt V base (l.opposite :: D)) :
    ClosedAt V base D := by
  obtain ⟨g,⟨pg⟩⟩ := one
  obtain ⟨h,⟨ph⟩⟩ := two
  refine ⟨max g h + 1, ⟨fun v s => ?_⟩⟩
  intro Γ d fuel env
  cases l with
  | equal x y =>
    exact cut (eqv (s := N) (x.eval v) (y.eval v)) width (ph v s) (pg v s) (by omega) env
  | distinct x y => exact cut (eqv (s := N) (x.eval v) (y.eval v)) width (pg v s) (ph v s) fuel env
  | member name x =>
    exact cut (mem (x.eval v) (s name)) width (ph v s) (pg v s) (by omega) env
  | absent name x => exact cut (mem (x.eval v) (s name)) width (pg v s) (ph v s) fuel env

omit [BM4Numeric.Palette] in
noncomputable def selectSlots {α : Type} {target : List α} (source : List α)
    (inc : ∀ t ∈ source, t ∈ target) : Vars target source := by
  induction source with
  | nil => exact .nil
  | cons t rest ih =>
    have hm := inc t (.head _)
    have ref : Nonempty (Var target t) := by
      have := taggedSlot hm id
      simpa using this
    exact .cons (Classical.choice ref) (ih (fun u hu => inc u (.tail _ hu)))

theorem open_realizes {V base D} (width : 1 ≤ V) (h : ¬ClosedAt V base D)
    (E : List Literal) (inc : ∀ l ∈ E, l ∈ D) :
    ∃ v sets, ∀ l ∈ E, l.holds v sets := by
  classical
  by_contra bad
  apply h
  refine ⟨1, ⟨fun v sets => closeAtomicBranch width E bad v sets (selectSlots _ ?_)⟩⟩
  intro t ht
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ht
  exact List.mem_append_left _ (List.mem_map_of_mem (inc _ hl))

/-- Fair atomic saturation above an arbitrary unresolved machine sequent.
At each step a literal cut in the real width-bounded calculus gives an
unresolved successor. Every finite diagram on the limit branch is then
realizable in the standard numbers; the valuations may depend on the finite
diagram. `enumerates` specifies the fair enumeration of signed atoms. -/
theorem fair_atomic_branch {V base D} (width : 1 ≤ V) (start : ¬ClosedAt V base D)
    (schedule : Nat → Literal) (enumerates : Function.Surjective schedule) :
    ∃ b : AtomicBranch, ∀ l ∈ D, b.facts l := by
  classical
  let State := {L : List Literal // ¬ClosedAt V base L}
  let step (n : Nat) (s : State) : State := by
    let atom := schedule n
    by_cases closed : ClosedAt V base (atom :: s.1)
    · exact ⟨atom.opposite :: s.1, fun also => s.2 (close_decision width atom closed also)⟩
    · exact ⟨atom :: s.1, closed⟩
  let path : Nat → State := fun n => Nat.rec (motive := fun _ => State) ⟨D,start⟩ step n
  have next (n : Nat) : (path (n+1)).1 = (schedule n :: (path n).1) ∨
      (path (n+1)).1 = ((schedule n).opposite :: (path n).1) := by
    change (step n (path n)).1 = _ ∨ (step n (path n)).1 = _
    dsimp only [step]
    split <;> simp
  have subset {i j} (le : i ≤ j) {l : Literal} (hl : l ∈ (path i).1) : l ∈ (path j).1 := by
    induction le with
    | refl => exact hl
    | step prior ih => rcases next _ with eq | eq <;> rw [eq] <;> exact .tail _ ih
  let facts (l : Literal) := ∃ n, l ∈ (path n).1
  have bounded (E : List Literal) (seen : ∀ l ∈ E, facts l) : ∃ n, ∀ l ∈ E, l ∈ (path n).1 := by
    induction E with
    | nil => exact ⟨0,by simp⟩
    | cons l E ih =>
      obtain ⟨i,head⟩ := seen l (.head _)
      obtain ⟨j,rest⟩ := ih (fun q hq => seen q (.tail _ hq))
      refine ⟨max i j,fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | later
      · exact subset (Nat.le_max_left ..) head
      · exact subset (Nat.le_max_right ..) (rest q later)
  refine ⟨⟨facts, ?_, ?_⟩, fun l hl => ⟨0,hl⟩⟩
  · intro l
    obtain ⟨n,rfl⟩ := enumerates l
    rcases next n with eq | eq
    · exact Or.inl ⟨n+1,eq ▸ .head _⟩
    · exact Or.inr ⟨n+1,eq ▸ .head _⟩
  · intro E seen
    obtain ⟨n,inc⟩ := bounded E seen
    exact open_realizes width (path n).2 E inc

theorem exists_atomic_branch {V base D} (width : 1 ≤ V) (start : ¬ClosedAt V base D) :
    ∃ b : AtomicBranch, ∀ l ∈ D, b.facts l := by
  letI : Countable Literal := Literal.code_injective.countable
  letI : Nonempty Literal := ⟨.equal (.numeral 0) (.numeral 0)⟩
  obtain ⟨schedule,enumerates⟩ := exists_surjective_nat Literal
  exact fair_atomic_branch width start schedule enumerates

end FairDecisions
end Numerical

namespace Arithmetic

/-- Each individual recipe uses only finite arithmetic operations, number
quantifiers, and least witnesses, relative to its named primitive numerical
functions. No single arithmetic truth predicate for all recipes is required. -/
inductive Recipe where
  | primitive (i : Nat)
  | nand (left right : Recipe)
  | existsNumber (body : Recipe)
  | witness (body : Recipe)
  deriving Inhabited

def Recipe.code : Recipe → Nat
  | .primitive i => Nat.pair 0 i
  | .nand l r => Nat.pair 1 (Nat.pair l.code r.code)
  | .existsNumber body => Nat.pair 2 body.code
  | .witness body => Nat.pair 3 body.code

theorem Recipe.code_injective : Function.Injective Recipe.code := by
  intro x
  induction x with
  | primitive i => intro y eq; cases y <;> simp_all [Recipe.code,Nat.pair_eq_pair]
  | nand l r il ir =>
    intro y eq
    cases y <;> simp [Recipe.code,Nat.pair_eq_pair] at eq ⊢
    exact ⟨il eq.1,ir eq.2⟩
  | existsNumber body ih =>
    intro y eq
    cases y <;> simp [Recipe.code,Nat.pair_eq_pair] at eq ⊢
    exact ih eq
  | witness body ih =>
    intro y eq
    cases y <;> simp [Recipe.code,Nat.pair_eq_pair] at eq ⊢
    exact ih eq

noncomputable def Recipe.run (primitive : Nat → Nat → Nat) : Recipe → Nat → Nat := by
  classical
  exact fun
    | .primitive i, x => primitive i x
    | .nand p q, x => if p.run primitive x = 1 ∧ q.run primitive x = 1 then 0 else 1
    | .existsNumber p, x => if ∃ y, p.run primitive (Nat.pair x y) = 1 then 1 else 0
    | .witness p, x => if h : ∃ y, p.run primitive (Nat.pair x y) = 1 then Nat.find h else 0

/-- Indices zero through four retain the comparison and the four operations
used by the actual gate compiler. Arithmetic recipes start at index five. -/
def Recipe.index (r : Recipe) := r.code + 5

@[instance_reducible] noncomputable def palette (order : Z2BM4.Presentation)
    (primitive : Nat → Nat → Nat) : BM4Numeric.Palette :=
  Upper.palette order (GateCompiler.operations (fun i => (Function.invFun Recipe.code i).run primitive))

theorem gate_operations (order : Z2BM4.Presentation) (pr : Nat → Nat → Nat) :
    GateCompiler.ArithmeticOperations (palette order pr) := GateCompiler.operations_correct _ _

theorem comparison_zero (order : Z2BM4.Presentation) (pr : Nat → Nat → Nat) (y x : Nat) :
    (palette order pr).applyIndex 0 (Nat.pair y x) = 0 ↔ order.lt y x :=
  Upper.palette_comparison _ _ _ _

theorem recipe_spec (order : Z2BM4.Presentation) (pr : Nat → Nat → Nat) (r : Recipe) (x : Nat) :
    (palette order pr).applyIndex r.index x = r.run pr x := by
  change (Function.invFun Recipe.code r.code).run pr x = r.run pr x
  rw [Function.leftInverse_invFun Recipe.code_injective r]

/-- Pure first-order formulas with assignments coded by iterated pairing.
The fixed primitive predicates include any arithmetic atoms that are needed,
with their argument-address maps incorporated in their codes. -/
inductive Formula where
  | atom (index : Nat)
  | nand (left right : Formula)
  | existsNumber (body : Formula)

def Formula.recipe : Formula → Recipe
  | .atom i => .primitive i
  | .nand p q => .nand p.recipe q.recipe
  | .existsNumber p => .existsNumber p.recipe

def Formula.holds (reads : Nat → A → Prop) (pair : A → A → A) : Formula → A → Prop
  | .atom i, x => reads i x
  | .nand p q, x => ¬(p.holds reads pair x ∧ q.holds reads pair x)
  | .existsNumber p, x => ∃ y, p.holds reads pair (pair x y)

theorem standard_truth (pr : Nat → Nat → Nat) (p : Formula) (x : Nat) :
    p.holds (fun i u => pr i u = 1) Nat.pair x ↔ p.recipe.run pr x = 1 := by
  classical
  induction p generalizing x with
  | atom i => rfl
  | nand l r il ir =>
    simp only [Formula.holds,Formula.recipe,Recipe.run,il,ir]
    split <;> simp_all
  | existsNumber b ib =>
    simp only [Formula.holds,Formula.recipe,Recipe.run,ib]
    split <;> simp_all

/-- Arithmetic truth in the possibly nonstandard number domain of the open
branch. Each existential quantifies over the entire quotient, including its
nonstandard elements. The witness direction supplies an actual term. -/
theorem quotient_truth (order : Z2BM4.Presentation) (pr : Nat → Nat → Nat) : letI := palette order pr
    ∀ (b : AtomicBranch) (p : Formula) (t : NumericTerm),
    p.holds (fun i => b.queryValue (Recipe.primitive i).index) b.pairValue (Quotient.mk _ t)
      ↔ b.query p.recipe.index t := by
  letI := palette order pr
  intro b p t
  induction p generalizing t with
  | atom i => rfl
  | nand l r il ir =>
    change ¬(_ ∧ _) ↔ _
    rw [il,ir]
    apply Iff.symm
    apply b.nand_query
    intro x
    simp only [Formula.recipe,recipe_spec,Recipe.run]
    split <;> simp_all
  | existsNumber p ih =>
    change (∃ y, p.holds _ _ (b.pairValue (Quotient.mk _ t) y)) ↔ _
    have transfer : (∃ y, p.holds (fun i => b.queryValue (Recipe.primitive i).index)
        b.pairValue (b.pairValue (Quotient.mk _ t) y)) ↔ ∃ u, b.query p.recipe.index (.pair t u) := by
      constructor
      · rintro ⟨q,h⟩
        induction q using Quotient.inductionOn with
        | _ u => exact ⟨u,(ih _).mp h⟩
      · rintro ⟨u,h⟩
        exact ⟨Quotient.mk _ u,(ih _).mpr h⟩
    rw [transfer]
    apply Iff.symm
    apply b.exists_query _ _ (Recipe.witness p.recipe).index
    · intro x
      simp only [Formula.recipe,recipe_spec,Recipe.run]
      split
      · rename_i h
        exact fun _ => Nat.find_spec h
      · simp
    · intro x y yes
      simp only [recipe_spec] at yes
      simp only [Formula.recipe,recipe_spec,Recipe.run]
      rw [if_pos ⟨y,yes⟩]

/-- Every true arithmetic sentence represented as an always-true predicate
of its dummy input is true for every assignment in the term model. -/
theorem transfer_standard (order : Z2BM4.Presentation) (pr : Nat → Nat → Nat) : letI := palette order pr
    ∀ (b : AtomicBranch) (p : Formula),
    (∀ x, p.holds (fun i u => pr i u = 1) Nat.pair x) → ∀ (q : Quotient b.numberEquality),
    p.holds (fun i => b.queryValue (Recipe.primitive i).index) b.pairValue q := by
  letI := palette order pr
  intro b p truth q
  induction q using Quotient.inductionOn with
  | _ t =>
    apply (quotient_truth order pr b p t).mpr
    apply b.consequence [] _ (by simp)
    intro v _ _
    exact (recipe_spec order pr p.recipe (t.eval v)).trans ((standard_truth pr p _).mp (truth _))

namespace Comparison

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open BM4GateProof.Arithmetic (Expr)
open LiteralGates (Address Atom)

private def names : GateCompiler.Names [] [N,N] [] where
  bound := fun v => nomatch v
  free := fun v => match v with
    | .here => Address.index 1 .arg
    | .there .here => Address.index 2 .arg
    | .there (.there z) => nomatch z

def source (order : Z2BM4.Presentation) : Expr (Atom []) :=
  GateCompiler.expression order.formula names

@[instance_reducible] private noncomputable def basic (order : Z2BM4.Presentation) :=
  Upper.palette order (GateCompiler.operations (fun _ _ => 0))

private theorem arithmetic_matrix {B F} (a : FirstOrder.Formula sig B F)
    (pure : Item1IntrinsicArithmeticLeaves.Arithmetic a) : ArithMatrix a := by
  induction a with
  | falsum | truth | equal => exact pure
  | rel => trivial
  | neg _ ih => exact ih pure
  | imp _ _ il ir | iff _ _ il ir | conj _ _ il ir | disj _ _ il ir =>
    exact ⟨il pure.1,ir pure.2⟩
  | forallE _ _ ih | existsE _ _ ih => exact ⟨pure.1,ih pure.2⟩

private theorem standard_source (order : Z2BM4.Presentation) (y x : Nat) :
    letI := basic order
    (source order).holds (Atom.read Assignment.empty (fun _ => False)) Nat.pair (Nat.pair y x)
      ↔ order.lt y x := by
  letI := basic order
  apply (GateCompiler.expression_correct (GateCompiler.operations_correct _ _)
    order.formula (arithmetic_matrix _ order.arithmetic) names Assignment.empty
    (fun _ => False) (Nat.pair y x)).trans
  apply iff_of_eq
  apply congrArg order.formula.satisfies
  apply Env.ext
  · intro _ v; exact nomatch v
  · intro _ v
    cases v with
    | here => change (Nat.pair y x).unpair.1 = y; simp
    | there v =>
      cases v with
      | here => change (Nat.pair y x).unpair.2 = x; simp
      | there w => exact nomatch w

/-- Give the fixed inputs of the actual translated comparison arithmetic
codes. The only set choice in this closed comparison context is empty. -/
private def addressTerm (t : NumericTerm) : Address [] → NumericTerm
  | .arg => t
  | .var v => nomatch v
  | .lit n => .numeral n
  | .pair a b => .pair (addressTerm t a) (addressTerm t b)
  | .index i a => .apply i (addressTerm t a)

private def atomicInput : Atom [] → Literal
  | .equal a b => .equal (addressTerm (.var 0) a) (addressTerm (.var 0) b)
  | .falsum | .member _ _ => .distinct (.numeral 0) (.numeral 0)

private theorem evalAddress [ops : BM4Numeric.Palette] (a : Address []) (w : Nat) :
    (addressTerm (.var 0) a).eval (fun _ => w) = a.read Assignment.empty w := by
  induction a with
  | arg | lit => rfl
  | var v => exact nomatch v
  | pair _ _ hl hr => exact congrArg₂ ops.pairCode hl hr
  | index i _ ih => exact congrArg (ops.applyIndex i) ih

private theorem evalInput [BM4Numeric.Palette] (a : Atom []) (w : Nat) :
    (atomicInput a).holds (fun _ => w) (fun _ _ => False) ↔
      a.read Assignment.empty (fun _ => False) w := by
  cases a with
  | falsum => exact ⟨fun ne => ne rfl, False.elim⟩
  | equal l r => simp only [atomicInput,Literal.holds,Atom.read,evalAddress]
  | member p set =>
    cases set with
    | none => exact ⟨fun ne => ne rfl, False.elim⟩
    | some v => exact nomatch v

noncomputable def primitives (order : Z2BM4.Presentation) (i v : Nat) : Nat := by
  classical
  letI := basic order
  letI : Nonempty Literal := ⟨.equal (.numeral 0) (.numeral 0)⟩
  exact if (Function.invFun Literal.code i).holds (fun _ => v) (fun _ _ => False) then 1 else 0

private theorem primitive_input (order : Z2BM4.Presentation) (a : Atom []) (t : Nat) :
    letI := basic order
    primitives order (atomicInput a).code t = 1 ↔ a.read Assignment.empty (fun _ => False) t := by
  classical
  letI := basic order
  letI : Nonempty Literal := ⟨.equal (.numeral 0) (.numeral 0)⟩
  unfold primitives
  rw [Function.leftInverse_invFun Literal.code_injective]
  split <;> simp_all [evalInput]

private def negated (p : Arithmetic.Formula) : Arithmetic.Formula := .nand p p

def compile : Expr (Atom []) → Arithmetic.Formula
  | .atom a => .atom (atomicInput a).code
  | .nand l r => .nand (compile l) (compile r)
  | .all body => negated (.existsNumber (negated (compile body)))

private theorem compile_correct (order : Z2BM4.Presentation) (e : Expr (Atom [])) (t : Nat) :
    letI := basic order
    (compile e).holds (fun i u => primitives order i u = 1) Nat.pair t ↔
      e.holds (Atom.read Assignment.empty (fun _ => False)) Nat.pair t := by
  classical
  letI := basic order
  induction e generalizing t with
  | atom a => exact primitive_input order a t
  | nand l r il ir => exact not_congr (and_congr (il _) (ir _))
  | all p ih => simp [compile,negated,Arithmetic.Formula.holds,Expr.holds,ih]

/-- The compiled first-order formula comes from the actual arithmetic
comparison on the presentation. Truth at a standard pair agrees with its
official `Z2BM4.interprets` semantics. -/
theorem source_correct (order : Z2BM4.Presentation) (y x : Nat) :
    (compile (source order)).holds (fun i u => primitives order i u = 1) Nat.pair (Nat.pair y x)
      ↔ order.lt y x :=
  (compile_correct order _ _).trans (standard_source order y x)

/-- On arbitrary ground-term pairs in the possibly nonstandard quotient,
the machine's comparison at reserved index zero agrees with the compiled
source formula. This follows from finite standard diagram consequences,
not extensional agreement of the two presentations postulated in the model. -/
theorem quotient_comparison (order : Z2BM4.Presentation) : letI := palette order (primitives order)
    ∀ (b : AtomicBranch) (y x : NumericTerm),
    (compile (source order)).holds (fun i => b.queryValue (Recipe.primitive i).index)
        b.pairValue (Quotient.mk _ (.pair y x)) ↔
      b.numberEquality.r (.apply 0 (.pair y x)) (.numeral 0) := by
  letI := palette order (primitives order)
  intro b y x
  let p := compile (source order)
  change p.holds _ _ _ ↔ _
  rw [quotient_truth order (primitives order)]
  let q := Literal.equal (.apply p.recipe.index (.pair y x)) (.numeral 1)
  let r := Literal.equal (.apply 0 (.pair y x)) (.numeral 0)
  have same (v : Nat → Nat) (s : Nat → Nat → Prop) : q.holds v s ↔ r.holds v s := by
    change (palette order _).applyIndex p.recipe.index (Nat.pair (y.eval v) (x.eval v)) = 1 ↔
      (palette order _).applyIndex 0 (Nat.pair (y.eval v) (x.eval v)) = 0
    rw [recipe_spec,comparison_zero,← standard_truth]
    exact source_correct order _ _
  change b.facts q ↔ b.facts r
  exact ⟨fun h => b.consequence [q] r (by simpa using h) (fun v s ok => (same v s).mp (ok _ (.head []))),
    fun h => b.consequence [r] q (by simpa using h) (fun v s ok => (same v s).mpr (ok _ (.head [])))⟩

private def fixedAddress (t : NumericTerm) : Address [] → NumericTerm
  | .arg => t
  | .var v => nomatch v
  | .lit n => .numeral n
  | .pair a c => .pair (fixedAddress t a) (fixedAddress t c)
  | .index i a => if i < 5 then .apply i (fixedAddress t a) else .numeral 0

private theorem fixed_correct (order : Z2BM4.Presentation) (pr : Nat → Nat → Nat)
    (t : NumericTerm) (a : Address []) (v : Nat → Nat) :
    @NumericTerm.eval (palette order pr) v (fixedAddress t a) =
      @Address.read (basic order) [] Assignment.empty (@NumericTerm.eval (palette order pr) v t) a := by
  induction a with
  | arg | lit => rfl
  | var v => exact nomatch v
  | pair _ _ il ir => exact congrArg₂ Nat.pair il ir
  | index i a ih =>
    cases i with
    | zero => exact congrArg ((basic order).applyIndex 0) ih
    | succ i =>
      cases i with
      | zero => exact congrArg ((basic order).applyIndex 1) ih
      | succ i =>
        cases i with
        | zero => exact congrArg ((basic order).applyIndex 2) ih
        | succ i =>
          cases i with
          | zero => exact congrArg ((basic order).applyIndex 3) ih
          | succ i =>
            cases i with
            | zero => exact congrArg ((basic order).applyIndex 4) ih
            | succ i =>
              simp only [fixedAddress, if_neg (show ¬i+5 < 5 by omega)]
              rfl

private def addressValue [BM4Numeric.Palette] (b : AtomicBranch) (t : Quotient b.numberEquality) :
    Address [] → Quotient b.numberEquality
  | .arg => t
  | .var v => nomatch v
  | .lit n => Quotient.mk _ (.numeral n)
  | .pair a c => b.pairValue (addressValue b t a) (addressValue b t c)
  | .index i a => if i < 5 then b.applyValue i (addressValue b t a) else Quotient.mk _ (.numeral 0)

private theorem addressValue_mk [BM4Numeric.Palette] (b : AtomicBranch) (t : NumericTerm) (a : Address []) :
    addressValue b (Quotient.mk _ t) a = Quotient.mk _ (fixedAddress t a) := by
  induction a with
  | arg | lit => rfl
  | var v => exact nomatch v
  | pair _ _ il ir => simp only [addressValue,fixedAddress,il,ir]; rfl
  | index i _ ih => simp only [addressValue,fixedAddress,ih]; split <;> rfl

def inputValue [BM4Numeric.Palette] (b : AtomicBranch) (a : Atom []) (q : Quotient b.numberEquality) : Prop :=
  match a with
  | .equal l r => addressValue b q l = addressValue b q r
  | .member _ _ | .falsum => False

private theorem compare_facts [BM4Numeric.Palette] (b : AtomicBranch) (l r : Literal)
    (same : ∀ v s, l.holds v s ↔ r.holds v s) : b.facts l ↔ b.facts r :=
  ⟨fun h => b.consequence [l] r (by simpa using h) (fun v s ok => (same v s).mp (ok _ (.head []))),
    fun h => b.consequence [r] l (by simpa using h) (fun v s ok => (same v s).mpr (ok _ (.head [])))⟩

private theorem quotient_input (order : Z2BM4.Presentation) : letI := palette order (primitives order)
    ∀ (b : AtomicBranch) (a : Atom []) (q : Quotient b.numberEquality),
      b.queryValue (Recipe.primitive (atomicInput a).code).index q ↔ inputValue b a q := by
  letI := palette order (primitives order)
  intro b a v
  induction v using Quotient.inductionOn with
  | _ t =>
    let l := Literal.equal (.apply (Recipe.primitive (atomicInput a).code).index t) (.numeral 1)
    have value (v : Nat → Nat) (s : Nat → Nat → Prop) :
        l.holds v s ↔ @Atom.read (basic order) [] Assignment.empty (fun _ => False) a (t.eval v) := by
      change (palette _ _).applyIndex (Recipe.primitive _).index _ = 1 ↔ _
      rw [recipe_spec]
      exact primitive_input order a (t.eval v)
    change b.facts l ↔ _
    cases a with
    | equal x y =>
      simp only [inputValue,addressValue_mk,Quotient.eq]
      apply compare_facts b l (.equal (fixedAddress t x) (fixedAddress t y))
      intro v s
      rw [value]
      simp only [Atom.read,Literal.holds,fixed_correct]
    | falsum | member =>
      apply iff_false_intro
      intro yes
      obtain ⟨v,s,ok⟩ := b.locallyRealizable [l] (by simpa using yes)
      have impossible := (value v s).mp (ok _ (.head []))
      first | exact impossible | cases ‹Option _› with
        | none => exact impossible
        | some v => exact nomatch v

private theorem compile_quotient (order : Z2BM4.Presentation) : letI := palette order (primitives order)
    ∀ (b : AtomicBranch) (e : Expr (Atom [])) (q : Quotient b.numberEquality),
      (compile e).holds (fun i => b.queryValue (Recipe.primitive i).index) b.pairValue q ↔
        e.holds (inputValue b) b.pairValue q := by
  letI := palette order (primitives order)
  intro b e q
  induction e generalizing q with
  | atom a => exact quotient_input order b a q
  | nand l r il ir => exact not_congr (and_congr (il _) (ir _))
  | all p ih => simp [compile,negated,Arithmetic.Formula.holds,Expr.holds,ih]

/-- The genuine two-sorted source structure. Its sets are precisely the
extensions of names, so extensionality holds by construction. -/
def model [BM4Numeric.Palette] (b : AtomicBranch) : Structure.{0,0,0,0} sig where
  Carrier
    | .num => Quotient b.numberEquality
    | .set => Set.range b.extension
  nonempty
    | .num => ⟨Quotient.mk _ (.numeral 0)⟩
    | .set => ⟨⟨_,⟨0,rfl⟩⟩⟩
  funcInterp
    | .zero, .nil => Quotient.mk _ (.numeral 0)
    | .succ, .cons n .nil => b.applyValue 3 (b.pairValue n (Quotient.mk _ (.numeral 1)))
    | .add, .cons n (.cons m .nil) => b.applyValue 3 (b.pairValue n m)
    | .mul, .cons n (.cons m .nil) => b.applyValue 4 (b.pairValue n m)
  relInterp | (), .cons n (.cons set .nil) => set.val n

private def readVal [BM4Numeric.Palette] (b : AtomicBranch) (q : Quotient b.numberEquality) :
    {s : Item1StructuralExample.SortName} → GateCompiler.Value [] s → (model b).Carrier s
  | .num, a => addressValue b q a
  | .set, _ => ⟨b.extension 0,⟨0,rfl⟩⟩

private def readNames [BM4Numeric.Palette] {B F : SortContext sig} (b : AtomicBranch) (q : Quotient b.numberEquality)
    (env : GateCompiler.Names B F []) : Env (model b) B F where
  boundVal v := readVal b q (env.bound v)
  freeVal v := readVal b q (env.free v)

private def shifted (a : Address []) : Address [] :=
  let env : GateCompiler.Names [] [N] [] := {
    bound := fun v => nomatch v
    free := fun v => match v with | .here => a | .there w => nomatch w }
  (GateCompiler.extend env).free Variable.here

private theorem shifted_value [BM4Numeric.Palette] (b : AtomicBranch) (q w : Quotient b.numberEquality)
    (first : b.applyValue 1 (b.pairValue q w) = q) (a : Address []) :
    addressValue b (b.pairValue q w) (shifted a) = addressValue b q a := by
  induction a with
  | arg => exact first
  | var v => exact nomatch v
  | lit => rfl
  | pair _ _ il ir => exact congrArg₂ b.pairValue il ir
  | index i a ih =>
    change (if i < 5 then b.applyValue i (addressValue b _ (shifted a)) else _) =
      (if i < 5 then b.applyValue i (addressValue b q a) else _)
    rw [ih]

private theorem projections (order : Z2BM4.Presentation) (pr : Nat → Nat → Nat) : letI := palette order pr
    ∀ (b : AtomicBranch) (q w : Quotient b.numberEquality),
    b.applyValue 1 (b.pairValue q w) = q ∧ b.applyValue 2 (b.pairValue q w) = w := by
  letI := palette order pr
  intro b q w
  induction q using Quotient.inductionOn with
  | _ a =>
    induction w using Quotient.inductionOn with
    | _ c =>
      constructor
      · exact Quotient.sound (b.consequence [] (.equal (.apply 1 (.pair a c)) a) (by simp)
          (fun v _ _ => (gate_operations order pr).previous (a.eval v) (c.eval v)))
      · exact Quotient.sound (b.consequence [] (.equal (.apply 2 (.pair a c)) c) (by simp)
          (fun v _ _ => (gate_operations order pr).last (a.eval v) (c.eval v)))

private theorem extend_names {B F : SortContext sig} (order : Z2BM4.Presentation) (pr : Nat → Nat → Nat) : letI := palette order pr
    ∀ (b : AtomicBranch) (q w : Quotient b.numberEquality) (env : GateCompiler.Names B F []),
    readNames b (b.pairValue q w) (GateCompiler.extend env) =
      @Env.pushBound sig (model b) B F N (readNames b q env) w := by
  letI := palette order pr
  intro b q w env
  apply Env.ext
  · intro s v
    cases v with
    | here => exact (projections order pr b q w).2
    | there v =>
      cases s with
      | num => exact shifted_value b q w (projections order pr b q w).1 (env.bound v)
      | set => rfl
  · intro s v
    cases s with
    | num => exact shifted_value b q w (projections order pr b q w).1 (env.free v)
    | set => rfl

private theorem sourceTerm [BM4Numeric.Palette] {B F : SortContext sig} (b : AtomicBranch) (q : Quotient b.numberEquality)
    (env : GateCompiler.Names B F []) : {s : Item1StructuralExample.SortName} → (t : Term sig B F s) →
    readVal b q (GateCompiler.term env t) = t.eval (readNames b q env)
  | _, .bvar _ | _, .fvar _ | _, .app Func.zero .nil => rfl
  | _, .app Func.succ (.cons a .nil) => by
    exact congrArg (fun v => b.applyValue 3 (b.pairValue v (Quotient.mk _ (.numeral 1)))) (sourceTerm b q env a)
  | _, .app Func.add (.cons a (.cons c .nil)) => by
    exact congrArg₂ (fun v w => b.applyValue 3 (b.pairValue v w)) (sourceTerm b q env a) (sourceTerm b q env c)
  | _, .app Func.mul (.cons a (.cons c .nil)) => by
    exact congrArg₂ (fun v w => b.applyValue 4 (b.pairValue v w)) (sourceTerm b q env a) (sourceTerm b q env c)

private theorem nandAnd (p q : Prop) : (¬(¬(p ∧ q) ∧ ¬(p ∧ q))) ↔ p ∧ q := by tauto
private theorem nandOr (p q : Prop) : (¬(¬(p ∧ p) ∧ ¬(q ∧ q))) ↔ p ∨ q := by tauto
private theorem nandImp (p q : Prop) : (¬(p ∧ ¬(q ∧ q))) ↔ (p → q) := by tauto

private theorem sourceExpression (order : Z2BM4.Presentation) (pr : Nat → Nat → Nat) :
    letI := palette order pr
    ∀ (b : AtomicBranch) {B F} (a : FirstOrder.Formula sig B F),
    Item1IntrinsicArithmeticLeaves.Arithmetic a → ∀ (env : GateCompiler.Names B F [])
      (q : Quotient b.numberEquality), (GateCompiler.expression a env).holds (inputValue b) b.pairValue q ↔
        a.satisfies (readNames b q env) := by
  letI := palette order pr
  intro b B F a
  induction a with
  | falsum =>
    intro _ env q
    exact ⟨fun h => h ⟨rfl,rfl⟩, False.elim⟩
  | truth => intro _ env q; exact iff_true_intro rfl
  | rel => intro no; exact no.elim
  | @equal _ _ s x y =>
    intro ok env q
    cases s with
    | set => cases ok
    | num =>
      change (readVal b q (GateCompiler.term env x) = readVal b q (GateCompiler.term env y)) ↔ _
      rw [sourceTerm,sourceTerm]
      rfl
  | neg p ih =>
    intro ok env q
    change ¬(_ ∧ _) ↔ ¬_
    rw [ih ok env q]; tauto
  | conj p r il ir =>
    intro ok env q
    exact (nandAnd _ _).trans (and_congr (il ok.1 env q) (ir ok.2 env q))
  | disj p r il ir =>
    intro ok env q
    exact (nandOr _ _).trans (or_congr (il ok.1 env q) (ir ok.2 env q))
  | imp p r il ir =>
    intro ok env q
    exact (nandImp _ _).trans (imp_congr (il ok.1 env q) (ir ok.2 env q))
  | iff p r il ir =>
    intro ok env q
    exact (nandAnd _ _).trans ((and_congr (nandImp _ _) (nandImp _ _)).trans
      (iff_def.symm.trans (iff_congr (il ok.1 env q) (ir ok.2 env q))))
  | forallE s p ih =>
    intro ok env q
    cases s with
    | set => cases ok.1
    | num =>
      apply forall_congr'
      intro w
      exact (ih ok.2 (GateCompiler.extend env) (b.pairValue q w)).trans (by rw [extend_names order pr b q w env])
  | existsE s p ih =>
    intro ok env q
    cases s with
    | set => cases ok.1
    | num =>
      have step (w : Quotient b.numberEquality) :=
        (ih ok.2 (GateCompiler.extend env) (b.pairValue q w)).trans
          (by rw [extend_names order pr b q w env])
      change ¬((∀ w, ¬(_ ∧ _)) ∧ (∀ w, ¬(_ ∧ _))) ↔ ∃ w, _
      simp only [step, and_self, not_forall, not_not]
      rfl

/-- At any pair of elements of the quotient, the machine's index-zero
test agrees with satisfaction of the *original* source formula in the actual
two-sorted source structure. -/
theorem source_comparison (order : Z2BM4.Presentation) : letI := palette order (primitives order)
    ∀ (b : AtomicBranch) (y x : Quotient b.numberEquality),
    order.formula.satisfies (Item1ArithmeticRoot.Order.endpoints (N := N) (model b) y x) ↔
      b.applyValue 0 (b.pairValue y x) = Quotient.mk _ (.numeral 0) := by
  letI := palette order (primitives order)
  intro b y x
  have envCorrect : readNames b (b.pairValue y x) names =
      Item1ArithmeticRoot.Order.endpoints (N := N) (model b) y x := by
    apply Env.ext
    · intro _ v; exact nomatch v
    · intro _ v
      cases v with
      | here => exact (projections order (primitives order) b y x).1
      | there v =>
        cases v with
        | here => exact (projections order (primitives order) b y x).2
        | there w => exact nomatch w
  rw [←envCorrect]
  rw [←sourceExpression order (primitives order) b order.formula order.arithmetic]
  rw [←compile_quotient order b]
  induction y using Quotient.inductionOn with
  | _ a =>
    induction x using Quotient.inductionOn with
    | _ c =>
      exact (quotient_comparison order b a c).trans Quotient.eq.symm

/-- The numerical reduct satisfies every *source-language* sentence of true
first-order arithmetic, not just the defining sentence of the comparison. -/
theorem true_arithmetic (order : Z2BM4.Presentation) (a : Sentence sig)
    (pure : Item1IntrinsicArithmeticLeaves.Arithmetic a) (standard : a.satisfies (Env.empty (M := fullModel))) :
    letI := palette order (primitives order)
    ∀ b : AtomicBranch, a.satisfies (Env.empty (M := model b)) := by
  letI := palette order (primitives order)
  intro b
  let env : GateCompiler.Names [] [] [] := { bound := fun v => nomatch v
                                             free := fun v => nomatch v }
  let e := GateCompiler.expression a env
  have eqEmpty {M : Structure.{0,0,0,0} sig} (η : Env M [] []) : η = Env.empty :=
    Env.ext (fun {_} v => nomatch v) (fun {_} v => nomatch v)
  have standardCode (x : Nat) : (compile e).holds (fun i u => primitives order i u = 1) Nat.pair x := by
    apply (compile_correct order e x).mpr
    apply (GateCompiler.expression_correct (ops := basic order) (GateCompiler.operations_correct _ _)
      a (arithmetic_matrix _ pure) env Assignment.empty (fun _ => False) x).mpr
    rwa [eqEmpty (@GateCompiler.readEnv (basic order) [] [] [] env Assignment.empty (fun _ => False) x)]
  let q : Quotient b.numberEquality := Quotient.mk _ (.numeral 0)
  have truth := transfer_standard order (primitives order) b (compile e) standardCode q
  have sourceTruth := (sourceExpression order (primitives order) b a pure env q).mp
    ((compile_quotient order b e q).mp truth)
  rwa [eqEmpty (readNames b q env)] at sourceTruth

abbrev axiomSentence {a : Sentence sig} (_ : Z2 a) := a

/-- All background axioms of the actual fragment are discharged here except
the two parts that need second-order saturation: set induction and the
declared comprehension instances. -/
theorem fragment_model (order : Z2BM4.Presentation) (n : Nat) : letI := palette order (primitives order)
    ∀ (b : AtomicBranch), (axiomSentence Z2.induction).satisfies (Env.empty (M := model b)) →
      (∀ {F} (a : OpenFormula sig (N :: F)), Prefix true n a →
        (axiomSentence (Z2.comprehension a)).satisfies (Env.empty (M := model b))) →
      Theory.Models (model b) (theory n) := by
  letI := palette order (primitives order)
  intro b ind comp φ law
  have standard := fullModel_models φ (theory_sub_z2 _ law)
  cases law with
  | nonzero | injective | predecessor | addZero | addSucc | mulZero | mulSucc =>
    apply true_arithmetic order _ _ standard b
    repeat' constructor
  | extensionality =>
    exact fun P Q same => Subtype.ext (funext (fun x => propext (same x)))
  | induction => exact ind
  | comprehension a ok => exact comp a ok

/-- This form accepts induction just for the extension of each actual name
on the numerical quotient, as delivered by an induction-saturated search. -/
theorem models_of_comprehension (order : Z2BM4.Presentation) (n : Nat) :
    letI := palette order (primitives order)
    ∀ (b : AtomicBranch),
      (∀ name, b.extension name (Quotient.mk _ (.numeral 0)) →
        (∀ q, b.extension name q →
          b.extension name (b.applyValue 3 (b.pairValue q (Quotient.mk _ (.numeral 1))))) →
        ∀ q, b.extension name q) →
      (∀ {F} (a : OpenFormula sig (N :: F)), Prefix true n a →
        (axiomSentence (Z2.comprehension a)).satisfies (Env.empty (M := model b))) →
      Theory.Models (model b) (theory n) := by
  letI := palette order (primitives order)
  intro b inductionOnNames comprehensive
  apply fragment_model order n b _ comprehensive
  rintro ⟨_,name,rfl⟩ ⟨zero,next⟩ q
  exact inductionOnNames name zero next q

private theorem close_parameters {M : Structure.{0,0,0,0} sig} {F} (a : OpenFormula sig F)
    (all : ∀ η : Env M [] F, a.satisfies η) :
    (Metatheory.Formula.forall_close a).satisfies (Env.empty (M := M)) := by
  induction F with
  | nil => exact all Env.empty
  | cons s F ih =>
    rw [Metatheory.Formula.forall_close_cons]
    exact ih _ (fun η => (FirstOrder.Formula.satisfies_forallFreeTop η a).mpr (fun x => all (η.pushFree x)))

/-- It suffices for the declaration search to supply one named witness for
every tuple of source parameters. This is the original comprehension axiom
including its closure and its capture-avoiding substitution. -/
theorem comprehension_of_names [BM4Numeric.Palette] (b : AtomicBranch) {F : SortContext sig}
    (a : OpenFormula sig (N :: F))
    (witness : ∀ η : Env (model b) [] F, ∃ name : Nat, ∀ t : Quotient b.numberEquality,
      b.extension name t ↔ a.satisfies (@Env.pushFree sig (model b) [] F N η t)) :
    (axiomSentence (Z2.comprehension a)).satisfies (Env.empty (M := model b)) := by
  apply close_parameters
  intro η
  obtain ⟨name,truth⟩ := witness η
  let X : (model b).Carrier S := ⟨b.extension name,⟨name,rfl⟩⟩
  refine ⟨X,?_⟩
  intro t
  let env := (η.pushBound (sort := S) X).pushBound (sort := N) t
  simp only [FirstOrder.Formula.satisfies]
  rw [FirstOrder.Formula.satisfies_substitute]
  change b.extension name t ↔ a.satisfies (env.pullback _)
  apply (truth t).trans
  apply Iff.of_eq
  apply congrArg a.satisfies
  apply Env.ext
  · intro _ v; exact nomatch v
  · intro _ v; cases v <;> rfl

end Comparison

end Arithmetic

end BMSBounds.ProofSearch

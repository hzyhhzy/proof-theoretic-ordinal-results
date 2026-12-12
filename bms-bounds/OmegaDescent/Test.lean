import Z2BM4.Source.Foundation.BMS.ExpansionReflectionInput
import Z2BM4.Source.Foundation.BMS.HeightDescent

/-! The underlying relation is column membership. There is no global
    well-foundedness assumption on the labels. -/
namespace BMSBounds.OmegaDescent
open YesMetaZFC.BMS StabilityFrame

abbrev Real := Nat → Prop

structure Table where
  pair : Nat → Nat → Nat
  good : Real → Prop
  /-- The test at level k has k+1 alternating blocks. The real argument is
      the finite join of the parameters in the supplied vector. -/
  ask : Nat → Nat → {n : Nat} → (Fin n → Real) → Real → Prop

namespace Table
variable (t : Table)

def col (m : Real) (i : Nat) : Real := fun b => m (t.pair i b)

def owns (m a : Real) : Prop := ∃ i, a = t.col m i

/-- ACA models can project columns from any real that they contain. -/
def Projects : Prop :=
  ∀ {m a}, t.good m → t.owns m a → ∀ i, t.owns m (t.col a i)

theorem passed (p : t.Projects) {a b c : Real} (good : t.good c)
    (ab : t.owns b a) (bc : t.owns c b) : t.owns c a := by
  obtain ⟨i,rfl⟩ := ab
  exact p good bc i

def node (X a : Real) : Prop := t.good a ∧ t.owns a X

abbrev Label (X : Real) := {a : Real // t.node X a}

/-- Only downward tests are needed. Including all lower levels makes
    the boundary requirement explicit. -/
def row (k : Nat) (a b : Real) : Prop :=
  t.owns b a ∧ ∀ i, i ≤ k → ∀ e {n : Nat} (v : Fin n → Real),
    (∀ j, t.owns a (v j)) → t.ask i e v b → t.ask i e v a

theorem step_row (p : t.Projects) {a b c : Real} (gb : t.good b) (gc : t.good c)
    {k} (ab : t.row k a b) (bc : t.row k b c) : t.row k a c := by
  refine ⟨t.passed p gc ab.1 bc.1, ?_⟩
  intro i hi e n v below test
  exact ab.2 i hi e v below
    (bc.2 i hi e v (fun j => t.passed p gb (below j) ab.1) test)

def frame (H : Nat) (X : Real) : StabilityRelations (t.Label X) where
  lt a b := t.owns b.val a.val
  stableLt k a b := k < H ∧ t.row k a.val b.val
  stableLt_lt := fun edge => edge.2.1

theorem finite (H : Nat) (X : Real) : FiniteLevelSupport (t.frame H X) :=
  fun _ _ => ⟨H, fun _ e => e.1⟩

theorem lt_trans (p : t.Projects) {H : Nat} {X : Real}
    {a b c : t.Label X} (ab : (t.frame H X).lt a b) (bc : (t.frame H X).lt b c) :
    (t.frame H X).lt a c := t.passed p c.property.1 ab bc

theorem row_trans (p : t.Projects) {H : Nat} {X : Real}
    {k : Nat} {a b c : t.Label X} (ab : (t.frame H X).stableLt k a b)
    (bc : (t.frame H X).stableLt k b c) : (t.frame H X).stableLt k a c :=
  ⟨ab.1,t.step_row p b.property.1 c.property.1 ab.2 bc.2⟩

/-- The finite bits that can be supplied as number parameters in the query.
    These types contain no real parameters or external model endpoints. -/
structure Mask (H k n m : Nat) where
  into : Fin n → Fin m → Fin H → Prop
  ord : Fin m → Fin m → Prop
  rel : Fin m → Fin m → Fin H → Prop
  up : Fin m → Fin k → Prop

/-- The part mentioning only coded submodels. -/
def atoms {H k n m : Nat} (q : Mask H k n m) (X : Real)
    (f : Fin n → Real) (z : Fin m → Real) : Prop :=
  (∀ j, t.node X (z j)) ∧
  (∀ i j, t.owns (z j) (f i)) ∧
  (∀ i j s, q.into i j s → t.row s.val (f i) (z j)) ∧
  (∀ i j, q.ord i j → t.owns (z j) (z i)) ∧
  (∀ i j s, q.rel i j s → t.row s.val (z i) (z j))

/-- Model W is the ambient universe. Only rows strictly below k
    are queried against W. -/
def query {H k n m : Nat} (q : Mask H k n m) (X : Real)
    (f : Fin n → Real) (W : Real) : Prop :=
  ∃ z : Fin m → Real, (∀ j, t.owns W (z j)) ∧ t.atoms q X f z ∧
    ∀ j s, q.up j s → t.row s.val (z j) W

def vec {n : Nat} (X : Real) (f : Fin n → Real) : Fin (n+1) → Real :=
  Fin.cases X f

/-- Adequacy of the fixed universal tests for the particular positive
    query, at level k. This is a naming hypothesis, not reflection. -/
def Names (H : Nat) : Prop :=
  ∀ {k n m}, k < H → ∀ (q : Mask H k n m), ∃ e, ∀ X (f : Fin n → Real) W,
    t.good W → t.owns W X → (∀ i, t.owns W (f i)) →
    (t.ask k e (vec X f) W ↔ t.query q X f W)

end Table
end BMSBounds.OmegaDescent

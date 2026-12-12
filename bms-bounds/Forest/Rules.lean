import RelativeChains.Universal
import FragmentLower

/-! Numerical interface for open ordered forests. Physical row zero supplies the
tree structure. A pointer of colour k records the parent in physical row k+1.
An object over d parameters may use those parameters and its own ancestors.
Contexts also have a dummy position 0. Pointer i names position i+1.

These laws have only number quantifiers. Their standard interpretation will
supply a single true arithmetic guard for each width. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (eligible Closed)
variable {M : Structure.{0,0,0,0} sig} {n h : Nat}

/-- Operations need not be total on malformed codes in a meaningful way. -/
structure Ops (M : Structure.{0,0,0,0} sig) where
  nil : Num M
  valid : Num M → Num M → Prop
  edge : Num M → Num M → Num M → Prop
  join : Num M → Num M → Num M
  node : Num M → Num M → Num M → Num M
  emb : Num M → Num M → Num M → Prop
  idx : Num M → Num M → Num M
  move : Num M → Num M → Num M
  step : Num M → Num M → Num M → Prop
  hole : Num M → Num M → Num M → Num M → Num M → Prop
  atTime : Num M → Num M → Num M

/-- An edge has a usable colour and a target in the current context. -/
def Scoped (D : Ops M) (h : Nat) (d e : Num M) : Prop :=
  ∀ k i, D.edge e k i → below k (number M h) ∧ below i d

def Copies (D : Ops M) (g z : Num M) : Prop :=
  ∃ t m, D.atTime t (zero M) = D.nil ∧ D.atTime t m = z ∧
    ∀ k, below k m → D.atTime t (succ k) = D.join g (D.atTime t k)

def Thread (D : Ops M) (d f g z : Num M) : Prop :=
  ∃ t m, D.step (succ d) g (D.atTime t (zero M)) ∧ D.node d f (D.atTime t m) = z ∧
    ∀ k, below k m → D.hole g d f (D.atTime t k) (D.atTime t (succ k))

/-- Order-preserving changes of external parameters. The map also acts on
internal positions by a shift. -/
structure Maps (D : Ops M) (h : Nat) : Prop where
  ident : ∀ d, ∃ t, D.emb d d t ∧ (∀ i, D.idx t i = i) ∧ (∀ f, D.move t f = f)
  comp : ∀ {d m l t u}, D.emb d m t → D.emb m l u →
    ∃ v, D.emb d l v ∧ (∀ i, D.idx v i = D.idx u (D.idx t i)) ∧
      (∀ f, D.move v f = D.move u (D.move t f))
  endAt : ∀ {d m t}, D.emb d m t → D.idx t d = m
  before : ∀ {d m t}, D.emb d m t → ∀ i, below i d → below (D.idx t i) m
  atZero : ∀ {m t}, D.emb (zero M) m t → m = zero M ∧ (∀ f, D.move t f = f)
  extend : ∀ {d m t}, D.emb d m t → D.emb (succ d) (succ m) t
  valid : ∀ {d m t g}, D.emb d m t → D.valid d g → D.valid m (D.move t g)
  nil : ∀ {d m t}, D.emb d m t → D.move t D.nil = D.nil
  nonempty : ∀ {d m t f}, D.emb d m t → D.valid d f → f ≠ D.nil → D.move t f ≠ D.nil
  join : ∀ {d m t f g}, D.emb d m t → D.valid d f → D.valid d g →
    D.move t (D.join f g) = D.join (D.move t f) (D.move t g)
  node : ∀ {d m t f g}, D.emb d m t → Scoped D h d f → D.valid (succ d) g →
    ∃ e, D.move t (D.node d f g) = D.node m e (D.move t g) ∧
      ∀ k i, D.edge e k i → ∃ j, D.edge f k j ∧ D.idx t (succ j) = succ i

/-- Prefixing a forest has no effect on a move made in a nonempty right
factor. A hole is an external call with a given header and argument. -/
structure Horizontal (D : Ops M) : Prop where
  empty : ∀ d, D.valid d D.nil
  join : ∀ {d f g}, D.valid d f → D.valid d g → D.valid d (D.join f g)
  right : ∀ f, D.join f D.nil = f
  node : ∀ {d f g}, D.valid (succ d) g → D.valid d (D.node d f g)
  stop : ∀ d z, ¬ D.step d D.nil z
  stopHole : ∀ i e h z, ¬ D.hole D.nil i e h z
  step : ∀ {d f g z}, D.valid d f → D.valid d g → g ≠ D.nil → D.step d (D.join f g) z →
    ∃ y, D.step d g y ∧ D.valid d y ∧ z = D.join f y
  hole : ∀ {d f g i e b z}, D.valid d f → D.valid d g → g ≠ D.nil → below i d →
    D.hole (D.join f g) i e b z → ∃ y, D.hole g i e b y ∧ D.valid d y ∧ z = D.join f y

/-- Inversion for adding one root. In a copy operation on a bare root the
new header inherits high colours from the template and low colours from
the removed leaf. -/
structure Vertical (D : Ops M) (h : Nat) : Prop where
  singleton : ∀ {d f z}, D.step d (D.node d f D.nil) z → z = D.nil
  plug : ∀ {d f i e b z}, below i d → Scoped D h d f → Scoped D h i e →
    D.hole (D.node d f D.nil) i e b z → ∃ r a t,
      D.edge f r i ∧ D.emb (succ i) (succ d) t ∧ (∀ j, below j (succ i) → D.idx t j = j) ∧
      z = D.node d a (D.move t b) ∧
      ∀ k j, D.edge a k j → D.edge e k j ∨ (below k r ∧ D.edge f k j)
  hole : ∀ {d f g i e b z}, D.valid (succ d) g → g ≠ D.nil →
    D.hole (D.node d f g) i e b z →
    ∃ y, D.hole g i e b y ∧ D.valid (succ d) y ∧ z = D.node d f y
  step : ∀ {d f g z}, D.valid (succ d) g → g ≠ D.nil → D.step d (D.node d f g) z →
    (∃ y, D.step (succ d) g y ∧ D.valid (succ d) y ∧ z = D.node d f y) ∨
    (∃ y, D.step (succ d) g y ∧ D.valid (succ d) y ∧ Copies D (D.node d f y) z) ∨
    Thread D d f g z
  stepValid : ∀ {d g z}, D.valid d g → D.step d g z → D.valid d z
  holeValid : ∀ {d g i e b z}, D.valid d g → D.hole g i e b z → D.valid d z

structure Rules (D : Ops M) (h : Nat) : Prop where
  maps : Maps D h
  hor : Horizontal D
  ver : Vertical D h

end BMSBounds.Forest

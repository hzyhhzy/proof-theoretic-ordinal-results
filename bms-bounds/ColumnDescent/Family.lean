import ColumnDescent.Diagonal
import CodedLabelSequences

/-! Relative tests on a family of subdomains of a common enumeration.
The numerical indices below range over the number sort of the Henkin
model. Every test has one real parameter and a number parameter. -/

namespace BMSBounds.ColumnDescent
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below)
open CertifiedPresentation (Rel Holds canonical)
open CertifiedPresentation.Raw (candidate tables checker)
open OrdinalChart (Code)
open FormalEndpoint (number)
open CertificateRank (Rep)
variable {M : Structure.{0,0,0,0} sig}
open CodedLabelSequences
open GraphRow (Tuple TupleBelow EntryValue)
open DiagramFormula (historyEntry)

/-- 'objects' may also contain indices of tuples and evaluation tables,
whereas 'labels' only contains indices for eligible model codes. -/
structure Family (M : Structure.{0,0,0,0} sig) (h : Nat) where
  W : Code M
  E : Real M
  atPoint : Num M → Level M
  test : Num M → Num M → Num M → Num M → Prop
  /-- The last two arguments are the real parameter and the ambient model. -/
  labels : ∀ a, member a W.field → ∀ x,
    member x (atPoint a).labels ↔ W.lt x a
  includes : ∀ {x a}, W.lt x a → member x (atPoint a).objects
  projects : ∀ {a b}, W.lt a b → ∀ p, member p (atPoint a).objects →
    member p (atPoint b).objects
  /-- An eligible code that belongs to a model is among its labels. -/
  inside : ∀ {x a}, member x W.field → member a W.field →
    member x (atPoint a).objects → W.lt x a
  append : ∀ a, member a W.field → Appends (atPoint a)
  agrees : ∀ {a b}, W.lt a b → ∀ p, member p (atPoint a).objects →
    ∀ i x, (atPoint a).entry p i x ↔ (atPoint b).entry p i x
  /-- Row k uses downward transfer at test level k (k+1 blocks). -/
  reads : ∀ k a b, member b W.field →
    (historyEntry E k a b ↔ below k (number M h) ∧ W.lt a b ∧
      ∀ e p, member p (atPoint a).objects → test k e p b → test k e p a)

namespace Family
variable {h : Nat} (A : Family M h)

theorem trans {x a b} (xa : A.W.lt x a) (ab : A.W.lt a b) : A.W.lt x b :=
  A.inside xa.1 ab.2.1 (A.projects ab _ (A.includes xa))

theorem positive : PositiveRows A.W A.E := by
  constructor
  · exact fun {k a b} bf e => ((A.reads k a b bf).mp e).2.1
  · intro k a b c bf cf e f
    obtain ⟨small,ab,down⟩ := (A.reads k a b bf).mp e
    obtain ⟨_,bc,down'⟩ := (A.reads k b c cf).mp f
    exact (A.reads k a c cf).mpr ⟨small,A.trans ab bc,fun i p pa ev =>
      down i p pa (down' i p (A.projects ab p pa) ev)⟩

/-- Flags of a finite positive diagram. These depend only on numerical
positions, never on the new witnesses. -/
structure Mask (M : Structure.{0,0,0,0} sig) where
  into : Num M → Num M → Num M → Prop
  order : Num M → Num M → Prop
  row : Num M → Num M → Num M → Prop
  up : Num M → Num M → Prop

/-- A mask read from an internally finite pair of words. Entries outside
the finite ranges of the request are not used. -/
def mask (b f g : Num M) : Mask M where
  into i j l := ∃ x y, EntryValue f i x ∧ EntryValue g j y ∧ historyEntry A.E l x y
  order i j := ∃ x y, EntryValue g i x ∧ EntryValue g j y ∧ A.W.lt x y
  row i j l := ∃ x y, EntryValue g i x ∧ EntryValue g j y ∧ historyEntry A.E l x y
  up j l := ∃ y, EntryValue g j y ∧ historyEntry A.E l y b

/-- The arithmetic part of a probe. W.lt and historyEntry between two
named objects are tested on their codes, including at the highest row. -/
structure Atoms (m : Mask M) (w z a p v : Num M) : Prop where
  total : ∀ j, below j z → ∃ y, (A.atPoint a).entry v j y ∧
    ∀ x, (A.atPoint a).entry v j x → x=y
  eligible : ∀ j, below j z → ∀ y, (A.atPoint a).entry v j y →
    member y (A.atPoint a).labels
  earlier : ∀ i, below i w → ∀ x, (A.atPoint a).entry p i x →
    ∀ j, below j z → ∀ y, (A.atPoint a).entry v j y → A.W.lt x y
  into : ∀ i, below i w → ∀ x, (A.atPoint a).entry p i x →
    ∀ j, below j z → ∀ y, (A.atPoint a).entry v j y →
    ∀ l, below l (number M h) → m.into i j l → historyEntry A.E l x y
  inside : ∀ i, below i z → ∀ x, (A.atPoint a).entry v i x →
    ∀ j, below j z → ∀ y, (A.atPoint a).entry v j y →
    (m.order i j → A.W.lt x y) ∧
      ∀ l, below l (number M h) → m.row i j l → historyEntry A.E l x y

/-- The only tests at an unnamed ambient endpoint are strictly below k. -/
def Query (m : Mask M) (k w z a p : Num M) : Prop :=
  ∃ v, member v (A.atPoint a).objects ∧ A.Atoms m w z a p v ∧
    ∀ j, below j z → ∀ y, (A.atPoint a).entry v j y →
      ∀ l, below l k → m.up j l → historyEntry A.E l y a

/-- Adequacy of the local enumeration of formulas. The number e may
encode the two widths and all finitely many flags. The lower word p is
the sole real parameter. No transfer between endpoints is hypothesized. -/
def Names : Prop :=
  ∀ k, below k (number M h) → ∀ w z b f g, Tuple w f → Tuple z g →
    ∃ e, ∀ a, member a A.W.field → ∀ p, member p (A.atPoint a).objects →
      (A.test k e p a ↔ A.Query (A.mask b f g) k w z a p)

/-- The initial submodels share their lower truths with a common end
model. There is no all-parameters correctness hypothesis about the end
model itself. -/
structure Chain (t : Nat) where
  cap : Num M
  ys : Fin (t+1) → Num M
  capIn : member cap A.W.field
  bounded : ∀ i, A.W.lt (ys i) cap
  chain : ∀ i j, i < j → A.W.lt (ys i) (ys j)
  correct : ∀ i k, below k (number M h) → ∀ e p,
    member p (A.atPoint (ys i)).objects → (A.test k e p (ys i) ↔ A.test k e p cap)

theorem clique {t} (C : A.Chain t) (k) (kh : below k (number M h))
    (i j : Fin (t+1)) (lt : i < j) : historyEntry A.E k (C.ys i) (C.ys j) := by
  have ij := C.chain i j lt
  refine (A.reads _ _ _ ij.2.1).mpr ⟨kh,ij,?_⟩
  intro e p pi hit
  exact (C.correct i k kh e p pi).mpr
    ((C.correct j k kh e p (A.projects ij p pi)).mp hit)

end Family
end BMSBounds.ColumnDescent

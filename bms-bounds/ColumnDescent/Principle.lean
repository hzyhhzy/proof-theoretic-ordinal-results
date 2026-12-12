import ColumnDescent.Tables

/-! The model-theoretic input, stated independently of matrices, recursive
orders and certificate rules. The test index k counts alternations *after*
the initial existential set quantifier. A test is arithmetic when the
ambient universe has been replaced by its enumeration.

A fixed arithmetic predicate on coded models and a fixed test at each
level suffice. The `universal` field asks to *name* a formula in one
model at a time. Only `Chain.correct` relates tests in different models. -/

namespace BMSBounds.ColumnDescent
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
variable {M : Structure.{0,0,0,0} sig}
open Context (Ar Tm V)

/-- Extensional sets realized in the ambient Henkin structure. -/
def Present (Y : Bits M) := ∃ R : Real M, bits R = Y

theorem Present.part {n} (hm : Theory.Models M (theory n)) {X : Bits M}
    (x : Present X) (i : Num M) : Present (ColumnDescent.part X i) := by
  obtain ⟨R,rfl⟩ := x
  obtain ⟨C,⟨c⟩,r,_,t,_⟩ := Context.parameters R R i i i i
  exact (r.part t).realize hm c

theorem Present.project {n} (hm : Theory.Models M (theory n)) {X Y : Bits M}
    (x : Present X) (h : owns X Y) : Present Y := by
  obtain ⟨i,rfl⟩ := h
  exact x.part hm i

/-- The positive matrix takes a number, a set parameter and one proposed
set witness. It has no access to the unnamed ambient domain. -/
abbrev Matrix (M : Structure.{0,0,0,0} sig) := Num M → Bits M → Bits M → Prop

/-- Indices l, j, i, e specify a forbidden lower-level test at the
parameter (V_j)_i. The number of tests can be internally unbounded. -/
abbrev FilterTest (M : Structure.{0,0,0,0} sig) :=
  Num M → Bits M → Bits M → Num M → Num M → Num M → Num M → Prop

def ArithmeticMatrix (X : Bits M) (p : Matrix M) :=
  ∀ {C : Context M} {d f v}, C.V (fun _ => X) → C.Tm d → C.V f → C.V v →
    C.Ar (fun x => p (d x) (f x) (v x))

def ArithmeticFilter (X : Bits M) (p : FilterTest M) :=
  ∀ {C : Context M} {d f v l j i e}, C.V (fun _ => X) → C.Tm d → C.V f → C.V v →
    C.Tm l → C.Tm j → C.Tm i → C.Tm e →
    C.Ar (fun x => p (d x) (f x) (v x) (l x) (j x) (i x) (e x))

/-- A language with a common oracle X. The extra closure operations
describe elementary properties of the columns of an ACA model. -/
structure Language (X : Bits M) (h : Nat) where
  good : Bits M → Prop
  test : Num M → Num M → Bits M → Bits M → Prop
  goodAr : ∀ {C : Context M} {a}, C.V (fun _ => X) → C.V a →
    C.Ar (fun x => good (a x))
  testAr : ∀ {C : Context M} {l e p a}, C.V (fun _ => X) → C.Tm l → C.Tm e →
    C.V p → C.V a → C.Ar (fun x => test (l x) (e x) (p x) (a x))
  contains : ∀ {a}, good a → owns a X
  project : ∀ {a v}, good a → owns a v → ∀ i, owns a (part v i)
  append : ∀ {a v u}, good a → owns a v → owns a u → ∀ i, ∃ z,
    owns a z ∧ (∀ j, below j i → part z j = part v j) ∧ part z i = u
  universal : ∀ k, below k (number M h) → ∀ (ok : Matrix M) (ban : FilterTest M),
    ArithmeticMatrix X ok → ArithmeticFilter X ban → ∃ d, ∀ e p a, Present a →
      good a → owns a p →
      (test k (pair d e) p a ↔ ∃ v, owns a v ∧ ok e p v ∧
        ∀ l, below l k → ∀ j i b, ban e p v l j i b → ¬test l b (part (part v j) i) a)

namespace Language
variable {X : Bits M} {h : Nat} (L : Language X h)

theorem down {a b c} (gc : L.good c) (ab : owns b a) (bc : owns c b) : owns c a := by
  obtain ⟨i,rfl⟩ := ab
  exact L.project gc bc i

/-- A finite sequence of relatively correct submodels of one coded
model U. No correctness of U with respect to the ambient universe. -/
structure Chain (U : Real M) (t : Nat) where
  level : Fin (t+1) → Bits M
  top : L.good (bits U)
  valid : ∀ i, L.good (level i)
  inside : ∀ i, owns (bits U) (level i)
  nested : ∀ i j, i < j → owns (level j) (level i)
  correct : ∀ i k, below k (number M h) → ∀ e p, owns (level i) p →
    (L.test k e p (level i) ↔ L.test k e p (bits U))

/-- Downward preservation, tested at two named codes. -/
def link (k : Num M) (a b : Bits M) :=
  below k (number M h) ∧ owns b a ∧
    ∀ e i, L.test k e (part a i) b → L.test k e (part a i) a

theorem linkAr {C : Context M} {k a b} (x : C.V (fun _ => X)) (u : C.Tm k)
    (v : C.V a) (w : C.V b) : C.Ar (fun z => L.link (k z) (a z) (b z)) := by
  exact (Context.Ar.below u (Context.Tm.number C h)).and <| (w.owns v).and <|
    Context.Ar.all (u := fun z e => ∀ i, L.test (k z) e (part (a z) i) (b z) →
      L.test (k z) e (part (a z) i) (a z)) <| Context.Ar.all <|
      (L.testAr x.wk.wk u.wk.wk (Context.Tm.last C).wk (v.wk.wk.part (Context.Tm.last _))
        w.wk.wk).imp
      (L.testAr x.wk.wk u.wk.wk (Context.Tm.last C).wk (v.wk.wk.part (Context.Tm.last _))
        v.wk.wk)

/-- A first-row test can express any arithmetic predicate with the
given parameters. This uses no correctness between distinct models. -/
theorem nameArithmetic (pos : below (zero M) (number M h))
    (f : Num M → Bits M → Prop)
    (ar : ∀ {C : Context M} {e p}, C.V (fun _ => X) → C.Tm e → C.V p →
      C.Ar (fun z => f (e z) (p z))) :
    ∃ d, ∀ e p a, Present a → L.good a → owns a p →
      (L.test (zero M) (pair d e) p a ↔ f e p) := by
  obtain ⟨d,spec⟩ := L.universal _ pos (fun e p _ => f e p)
    (fun _ _ _ _ _ _ _ => False) (fun x e p _ => ar x e p)
    (fun _ _ _ _ _ _ _ _ => Context.Ar.false _)
  refine ⟨d,fun e p a pa ga ap => (spec e p a pa ga ap).trans ?_⟩
  exact ⟨fun ⟨_,_,yes,_⟩ => yes,fun yes => ⟨p,ap,yes,fun _ _ _ _ _ no => no.elim⟩⟩

end Language

/-- A fixed finitely long chain for each real parameter. This is a
semantic hypothesis on M, not an additional axiom in `theory`. -/
def RelativeReflection (M : Structure.{0,0,0,0} sig) (h : Nat) :=
  ∀ (X : Real M) (t : Nat), ∃ (L : Language (bits X) h) (U : Real M),
    Nonempty (L.Chain U t)

end BMSBounds.ColumnDescent

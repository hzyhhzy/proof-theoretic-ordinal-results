import Forest.Protected
import Forest.Image

/-! The numerical bridge to the project's fixed-height presentation.
One predecessor in its strict order can be reached by first taking a
single forest move and then zero or more further BM4 moves. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open CertifiedPresentation (Binary Unary Rel Holds at₁ at₂ at₁_read at₂_read)

namespace Uniform


open Scene
variable {C : Scene} {D : Algebra} {h t : ℕ} {M : Model}

theorem activeAr {x} (h : ℕ) (u : C.Val x) :
    C.Ar (fun M s => Holds (rowActive h) (x M s)) := by
  let a : Binary := at₁ (rowActive h) (.fvar .here)
  have ar : Arithmetic a := (CertifiedPresentation.Raw.arithmetic h).1.1
  have b := u.pairTest u (fun _ => Rel a) (Tm.rel ar)
  exact b.congr (fun _ _ => at₁_read (rowActive h) (.fvar .here) _)

theorem rawAr {x y} (h : ℕ) (u : C.Val x) (v : C.Val y) :
    C.Ar (fun M s => Rel (Segment.raw h) (x M s) (y M s)) :=
  u.pairTest v (fun _ => Rel (Segment.raw h)) (Tm.rel (CertifiedPresentation.Raw.arithmetic h))

abbrev Chart (h : ℕ) := FunctionCode (Picture.image h)

def Peels (D : Ops M) (h : ℕ) (I : Num M → Num M) : Prop :=
  ∀ x y, Holds (rowActive (h+1)) x → Holds (rowActive (h+1)) y →
    Rel (Segment.raw (h+1)) y x →
    ∃ z, Holds (rowActive (h+1)) z ∧ D.step (zero M) (I x) (I z) ∧
      (y = z ∨ Rel (Segment.raw (h+1)) y z)

theorem peelsAr (e : Effective D) (b : Chart h) :
    closed.Ar (fun M _ => Peels (D M) h (b.op M)) := by
  unfold Peels
  repeat' with_reducible (first
    | apply activeAr
    | apply rawAr
    | apply FunctionCode.val b
    | apply Effective.step e
    | num_atom)

theorem peelsGuard (e : Effective D) (v : D fullModel = Word.ground) (b : Chart h) :
    Guard (fun M => Peels (D M) h (b.op M)) := by
  apply Guard.ofAr (peelsAr e b)
  rw [v]
  intro x y ax ay lt
  obtain ⟨z,az,mv,d⟩ := Picture.peel ((Segment.active _ _).mp ax) ((Segment.active _ _).mp ay) lt
  have eq (i : ℕ) : b.op fullModel i = Picture.image h i := b.std i
  exact ⟨z,(Segment.active _ _).mpr az,by rw [eq,eq]; exact mv,d⟩

def spelling (h t : ℕ) (M : Model) (j : ℕ) := number M (Picture.tag h t j)

theorem spelling_std (h t : ℕ) : spelling h t fullModel = Picture.tag h t :=
  funext fun _ => Picture.number_std _

theorem spineAr (e : Effective D) (h t j k : ℕ) (C : Scene) :
    C.Val (fun M _ => spine (D M) (spelling h t M) j k) := by
  induction k generalizing j with
  | zero => exact e.nil
  | succ k ih =>
    exact e.node (numeral _ j) (numeral _ (Picture.tag h t j)) (ih (j+1))

def Start (D : Ops M) (h t : ℕ) (I : Num M → Num M) : Prop :=
  let x := number M (diagonalCode (h+1) t)
  Holds (rowActive (h+1)) x ∧ I x = spine D (spelling h t M) 0 (t+1)

theorem startGuard (e : Effective D) (v : D fullModel = Word.ground) (b : Chart h) (t : ℕ) :
    Guard (fun M => Start (D M) h t (b.op M)) := by
  apply Guard.ofAr
  · have a := numeral closed (diagonalCode (h+1) t)
    exact (activeAr _ a).and ((b.val a).eq (spineAr e h t 0 (t+1) closed))
  · simp only [Start,Picture.number_std,v,spelling_std]
    exact ⟨(Segment.active _ _).mpr (Segment.endpoint _ _),
      (b.std _).trans (Picture.seed_code h t)⟩

def InScope (D : Ops M) (h t m : ℕ) :=
  ∀ j : ℕ, j < m → Scoped D h (number M j) (spelling h t M j)

/-- This is an externally finite conjunction. No quantification over
the external natural numbers is added to the object language. -/
theorem scopeGuard (e : Effective D) (v : D fullModel = Word.ground)
    (h t m : ℕ) (le : m ≤ t+1) : Guard (fun M => InScope (D M) h t m) := by
  induction m with
  | zero => exact .ofTrue fun _ j lt => (Nat.not_lt_zero j lt).elim
  | succ m ih =>
    have last : Guard (fun M => Scoped (D M) h (number M m) (spelling h t M m)) := by
      apply Guard.ofAr
      · unfold Scoped spelling
        numeric e
      · rw [v,spelling_std]
        exact Picture.seed_scoped h t m le
    have f : Guard (fun M => InScope (D M) h t m →
        Scoped (D M) h (number M m) (spelling h t M m) → InScope (D M) h t (m+1)) := by
      apply Guard.ofTrue
      intro M old top j lt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with sm|rfl
      · exact old j sm
      · exact top
    exact (f.apply (ih (by omega))).apply last

end Uniform

end BMSBounds.Forest

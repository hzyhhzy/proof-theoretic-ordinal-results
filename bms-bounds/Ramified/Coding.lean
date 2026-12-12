import Ramified.Collection

/-! Numerical term constructors and strong induction in a fragment model. -/

namespace BMSBounds.Ramified
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open DiagramPairing (add)
open RelativeChains (mul)
open ColumnDescent.Context (parameters ind least)

abbrev Upto (a b : Num M) := below a b ∨ a=b

variable (hm : Theory.Models M (theory n))
include hm

theorem upto_trans {a b c : Num M} (p : Upto a b) (q : Upto b c) : Upto a c := by
  rcases p with l | e
  · exact .inl (under hm l q)
  · exact e.symm ▸ q

theorem before_of {a b c : Num M} (p : Upto a b) (q : below b c) : below a c := by
  rcases p with l | e
  · exact FragmentPairing.below_trans hm l q
  · exact e.symm ▸ q

theorem no_back {a b : Num M} (p : Upto a b) : ¬below b a :=
  fun q => FragmentPairing.below_irrefl hm _ (under hm q p)

theorem le_add (a b : Num M) : Upto a (add a b) :=
  le_of_trichotomy hm (FragmentPairing.not_add_below hm a b)

theorem le_add_right (b a : Num M) : Upto a (add b a) := by
  obtain ⟨X⟩ := M.nonempty S
  obtain ⟨C,⟨x⟩,_,_,t,_⟩ := parameters X X b b b b
  have hs : ∀ i j : Num M, add i (succ j)=succ (add i j) := hm _ .addSucc
  apply ind (C:=C) hm x (fun a => Upto a (add b a)) _ _ _ a
  · unfold Upto; col_arith
  · exact le_of_trichotomy hm (FiniteLabels.below_zero hm _)
  · intro i u
    rw [hs]
    exact succ_le hm (before_of hm u (at_succ hm _))

theorem le_square (a : Num M) : Upto a (mul a a) := by
  have pred : ∀ i : Num M, i=zero M ∨ ∃ j, i=succ j := hm _ .predecessor
  have ms : ∀ i j : Num M, mul i (succ j)=add (mul i j) i := hm _ .mulSucc
  rcases pred a with rfl | ⟨j,rfl⟩
  · exact le_of_trichotomy hm (FiniteLabels.below_zero hm _)
  · rw [ms]; exact le_add_right hm _ _

theorem le_pair_left (x y : Num M) : Upto x (pair x y) :=
  upto_trans hm (upto_trans hm (le_add hm x y) (le_square hm _)) (le_add hm _ x)

theorem le_pair_right (x y : Num M) : Upto y (pair x y) :=
  upto_trans hm (upto_trans hm (le_add_right hm x y) (le_square hm _)) (le_add hm _ x)

theorem nonzero (i : Num M) : succ i ≠ zero M :=
  (show ∀ i : Num M, succ i ≠ zero M from hm _ .nonzero) i

theorem inject {i j : Num M} (eq : succ i = succ j) : i=j :=
  (show ∀ i j : Num M, succ i = succ j → i=j from hm _ .injective) i j eq

theorem induction {C : ColumnDescent.Context M} (x : C.D) (P : Num M → Prop)
    (h : C.more.Ar (fun v => P v.2)) (step : ∀ i, (∀ j, below j i → P j) → P i) :
    ∀ i, P i := by
  intro i
  by_contra no
  obtain ⟨m,hm',prev⟩ := least (C:=C) hm x (fun i => ¬P i) h.neg ⟨i,no⟩
  exact hm' (step m fun j lt => not_not.mp (prev j lt))

#print axioms le_pair_right

end BMSBounds.Ramified

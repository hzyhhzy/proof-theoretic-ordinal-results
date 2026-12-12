import Ramified.First.Stream
import Ramified.Appeals
import Ramified.Witnesses

/-! Schedule one task for every pair of previous columns and every
number. Keep the switch for a column strictly ahead of all its data. -/

namespace BMSBounds.Ramified.First
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open RelativeChains (Program matrixCode)
open ColumnDescent (ArithmeticMatrix Matrix)
variable {X Y R : Bits M} {a : Program} {i j k b : Num M}

def pos (i k b : Num M) := succ (succ (pair i (pair k b)))
def flagTime (j : Num M) := pair j j
def dataTime (j k : Num M) := pair (succ (pair j k)) (succ (succ (pair j k)))

variable (hm : Theory.Models M (theory n))
section
include hm

theorem earlier (i k b : Num M) : below i (pos i k b) ∧ below k (pos i k b) := by
  have h := FragmentPairing.below_trans hm (at_succ hm (pair i (pair k b))) (at_succ hm _)
  exact ⟨before_of hm (le_pair_left hm _ _) h,
    before_of hm (upto_trans hm (le_pair_left hm k b) (le_pair_right hm i _)) h⟩

theorem pos_unique {x y z : Num M} (e : pos i k b = pos x y z) : i=x ∧ k=y ∧ b=z := by
  obtain ⟨rfl,eq⟩ := FragmentPairing.injective hm (inject hm (inject hm e))
  exact ⟨rfl,FragmentPairing.injective hm eq⟩

theorem flag_lt (h : below i j) : below (flagTime i) (flagTime j) :=
  FragmentPairing.pair_below hm h h

theorem by_flag (h : below (flagTime i) (flagTime j)) : below i j := by
  rcases FragmentPairing.below_trichotomy hm i j with l | rfl | l
  · exact l
  · exact (FragmentPairing.below_irrefl hm _ h).elim
  exact (FragmentPairing.below_irrefl hm _
    (FragmentPairing.below_trans hm h (flag_lt hm l))).elim

theorem flag_first (i k : Num M) : below (flagTime i) (dataTime i k) := by
  have l := before_of hm (le_pair_left hm i k) (at_succ hm _)
  exact FragmentPairing.pair_below hm l (FragmentPairing.below_trans hm l (at_succ hm _))

theorem disjointTime (i j k : Num M) : flagTime i ≠ dataTime j k := by
  intro e
  obtain ⟨l,r⟩ := FragmentPairing.injective hm e
  have p := at_succ hm (succ (pair j k))
  rw [←r,←l] at p
  exact FragmentPairing.below_irrefl hm _ p

theorem data_unique {x y : Num M} (e : dataTime j k=dataTime x y) : j=x ∧ k=y :=
  FragmentPairing.injective hm (inject hm (FragmentPairing.injective hm e).1)

end

def flag (R : Bits M) := fst R
def entry (R : Bits M) (j : Num M) := part (snd R) j
def out (R : Bits M) (j : Num M) := fst (entry R j)

def valid (X Y : Bits M) (a : Program) (R : Bits M) :=
  out R (zero M) = X ∧ out R (succ (zero M)) = Y ∧
  ∀ i k b, flag R (pos i k b) →
    fst (snd (entry R (pos i k b))) = out R i ∧
    snd (snd (entry R (pos i k b))) = out R k ∧
    Search.valid a ⟨X,X,b⟩ (entry R (pos i k b))

def fit (X : Bits M) (a : Program) (R : Bits M) (t d : Num M) :=
  (∀ j, t=flagTime j → (d=zero M ↔ flag R j)) ∧
  (∀ j k, t=dataTime j k → Search.fits a ⟨X,X,zero M⟩ (entry R j) k d)

def agenda (X Y : Bits M) (a : Program) : Problem M := ⟨valid X Y a,fit X a⟩

def testsTask (X : Bits M) (a : Program) :=
  ∀ (b : Num M) (w : Bits M), Present w →
    (Search.valid a ⟨X,X,b⟩ w ↔ Task X 1 Present (fst (snd w)) (snd (snd w)) b (fst w))

include hm

theorem program (cx : Present X) : ∃ a, testsTask X a := by
  let F : Matrix M := fun b _ w => script X 1 (fst (snd w)) (snd (snd w)) b (fst w)
  have ar : ArithmeticMatrix X F := by
    intro C q p y x t _ w
    apply scriptAr 1 x _ _ t
    all_goals try unfold fst
    all_goals try unfold snd
    all_goals col_arith
  obtain ⟨X,rfl⟩ := cx
  obtain ⟨a,r⟩ := matrixCode hm ar
  exact ⟨a,fun b w pw => (r b _ w ⟨X,rfl⟩ pw (zero M)).trans (base_task hm).symm⟩

theorem fit_total (X : Bits M) (a : Program) (R : Bits M) (t : Num M) : ∃ d, fit X a R t d := by
  by_cases h : ∃ i, t=flagTime i
  · obtain ⟨i,rfl⟩ := h
    have pick : ∃ d, d=zero M ↔ flag R i := by
      by_cases y : flag R i
      · exact ⟨_,iff_of_true rfl y⟩
      exact ⟨_,iff_of_false (nonzero hm (zero M)) y⟩
    obtain ⟨d,m⟩ := pick
    refine ⟨d,?_,fun j k e => (disjointTime hm _ _ _ e).elim⟩
    intro j e
    rw [←(FragmentPairing.injective hm e).1]
    exact m
  by_cases r : ∃ j k, t=dataTime j k
  · obtain ⟨j,k,rfl⟩ := r
    obtain ⟨d,u⟩ := Search.fits_total hm a ⟨X,X,zero M⟩ (entry R j) k
    refine ⟨d,fun i e => (h ⟨i,e⟩).elim,?_⟩
    intro x y e
    obtain ⟨rfl,rfl⟩ := data_unique hm e
    exact u
  exact ⟨zero M,fun i e => (h ⟨i,e⟩).elim,fun j k e => (r ⟨j,k,e⟩).elim⟩

end BMSBounds.Ramified.First

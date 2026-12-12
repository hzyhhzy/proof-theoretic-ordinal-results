import RelativeChains.Tests

/-! Universal naming with explicit arithmetic codes. Neither a truth
axiom nor a restriction to standard number domains is required. -/

namespace BMSBounds.RelativeChains
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open ColumnDescent (Matrix FilterTest ArithmeticMatrix ArithmeticFilter Language)

variable {X : Real M} {A : Domain M} {k u : Num M} {p : Bits M} {h : Nat}

theorem block_congr {Y : Bits M} {t r : Tests M}
    (e : ∀ l, below l k → ∀ b q, t A l b q ↔ r A l b q) :
    block Y t A k u p ↔ block Y r A k u p := by
  have go (v E : Bits M) (b : Num M) :
      (∀ l, below l k → ∀ j i e, bitAt E (assignment b l j i e) →
        ¬ t A l e (part (part v j) i)) ↔
      (∀ l, below l k → ∀ j i e, bitAt E (assignment b l j i e) →
        ¬ r A l e (part (part v j) i)) := by
    constructor
    · exact fun a l lk j i b m z => a l lk j i b m ((e l lk _ _).mpr z)
    · exact fun a l lk j i b m z => a l lk j i b m ((e l lk _ _).mp z)
  simp only [block,someIn,go]

theorem unroll (hm : Theory.Models M (theory n)) {Y : Bits M} (lt : below k (number M h)) :
    tests Y h A k u p ↔ block Y (tests Y h) A k u p := by
  induction h with
  | zero => exact (FiniteLabels.below_zero hm _ lt).elim
  | succ h ih =>
    have one : tests Y (h+1) A k u p ↔ block Y (tests Y h) A k u p := by
      rcases (FiniteLabels.below_succ hm _ _).mp lt with prev | eq
      · exact (restrict hm prev).trans (ih prev)
      · rw [eq]; exact branch hm
    refine one.trans (block_congr ?_)
    intro l lk e q
    have lh : below l (number M h) := by
      rcases (FiniteLabels.below_succ hm _ _).mp lt with prev | eq
      · exact FragmentPairing.below_trans hm lk prev
      · exact eq ▸ lk
    exact (restrict hm lh).symm

def eligible (X a : Bits M) := Closed a ∧ owns a X

theorem universal (hm : Theory.Models M (theory n)) (h : Nat)
    (k : Num M) (small : below k (number M h)) (ok : Matrix M) (ban : FilterTest M)
    (hok : ArithmeticMatrix (bits X) ok) (hban : ArithmeticFilter (bits X) ban) :
    ∃ d, ∀ e p a, Present a → eligible (bits X) a → owns a p →
    (tests (bits X) h (owns a) k (pair d e) p ↔ ∃ v, owns a v ∧ ok e p v ∧
      ∀ l, below l k → ∀ j i b, ban e p v l j i b →
        ¬tests (bits X) h (owns a) l b (part (part v j) i)) := by
  obtain ⟨f,good⟩ := matrixCode hm hok
  obtain ⟨g,bad⟩ := filterCode hm hban
  refine ⟨pair (f.code M) (g.code M),fun b p a pa ga ap => ?_⟩
  have pp := pa.project hm ap
  rw [unroll hm small]
  constructor
  · rintro ⟨f',g',b',eq,v,av,F,_,D,_,G,_,E,_,cert,cert',yes,filters⟩
    obtain ⟨pairEq,rfl⟩ := FragmentPairing.injective hm eq
    obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm pairEq
    have pv := pa.project hm av
    unfold bitAt at yes filters
    rw [f.sound hm cert] at yes
    rw [g.sound hm cert'] at filters
    exact ⟨v,av,(good _ _ _ pp pv _).mp yes,fun l lk j i e be =>
      filters l lk j i e ((bad _ _ _ pp pv l j i e _).mpr be)⟩
  · rintro ⟨v,av,yes,filters⟩
    have pv := pa.project hm av
    obtain ⟨F,D,aF,aD,cert⟩ := f.available hm ga.1 ga.2 ap av
    obtain ⟨G,E,aG,aE,cert'⟩ := g.available hm ga.1 ga.2 ap av
    refine ⟨_,_,_,rfl,v,av,F,aF,D,aD,G,aG,E,aE,cert,cert',?_,?_⟩
    · unfold bitAt
      rw [f.sound hm cert]
      exact (good _ _ _ pp pv _).mpr yes
    · intro l lk j i e be
      unfold bitAt at be
      rw [g.sound hm cert'] at be
      exact filters l lk j i e ((bad _ _ _ pp pv l j i e _).mp be)

/-- An actual instance of the abstract test language. Only the ordinary
number axioms and fragment arithmetic are used in building it. -/
def language (hm : Theory.Models M (theory n)) (X : Real M) (h : Nat) :
    Language (bits X) h where
  good := eligible (bits X)
  test k e p a := tests (bits X) h (owns a) k e p
  goodAr := fun x a => (closedAr a).and (a.owns x)
  testAr := testsAr (bits X) h
  contains := fun g => g.2
  project := fun g => g.1.proj
  append := fun g => g.1.append
  universal := universal hm h

#print axioms universal
#print axioms language

end BMSBounds.RelativeChains

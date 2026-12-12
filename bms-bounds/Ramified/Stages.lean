import Ramified.Packed

/-! A sufficient closure property for constructing chains of all fixed lengths. -/

namespace BMSBounds.Ramified
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open RelativeChains (eligible tests eligibleAr relativeAr Closed)
variable {X s t p : Bits M} {A B : Domain M} {h : Nat} {r : Num M}

/-- The numeric length may be nonstandard. -/
def Series (X : Bits M) (h : Nat) (r : Num M) (s : Bits M) :=
  eligible X s ∧ ∃ w, ∀ i, below i r →
    let Y := part (part s w) i
    eligible X Y ∧ owns s Y ∧ (∀ j, below j i → owns Y (part (part s w) j)) ∧
      ∀ k, below k (number M h) → ∀ e y, tests X h (owns Y) k e (part Y y) ↔
        tests X h (owns s) k e (part Y y)

def Correct (X : Bits M) (h : Nat) (A : Domain M) (s : Bits M) :=
  ∀ k, below k (number M h) → ∀ e y,
    tests X h (owns s) k e (part s y) ↔ probe X A h k e (part s y)

def Ready (X : Bits M) (h : Nat) (r : Num M) (A : Domain M) (s : Bits M) :=
  Series X h r s ∧ Correct X h A s

theorem correct_from_rich (hm : Theory.Models M (theory n)) (b : Rich X (owns s))
    (a : ∀ p, owns s p → ∀ k e, probe X (owns s) h k e p ↔ probe X A h k e p) :
    Correct X h A s := by
  intro k _ e y
  rw [←probe_tests hm b h]
  exact a _ ⟨y,rfl⟩ k e

theorem Correct.transfer (d : Correct X h A s)
    (u : ∀ y k e, probe X A h k e (part s y) ↔ probe X B h k e (part s y)) :
    Correct X h B s :=
  fun k hk e y => (d k hk e y).trans (u y k e)

theorem Correct.link (f : Correct X h A s) (g : Correct X h A t)
    (k : Num M) (hk : below k (number M h)) (e : Num M) (u : owns s p) (v : owns t p) :
    tests X h (owns s) k e p ↔ tests X h (owns t) k e p := by
  obtain ⟨i,rfl⟩ := u
  obtain ⟨j,eq⟩ := v
  have b := g k hk e j
  rw [eq] at b
  exact (f k hk e i).trans b.symm

theorem Ready.start (hm : Theory.Models M (theory n)) (u : eligible X s)
    (r : Correct X h A s) : Ready X h (zero M) A s :=
  ⟨⟨u,zero M,fun i lt => (FiniteLabels.below_zero hm i lt).elim⟩,r⟩

theorem Ready.next (hm : Theory.Models M (theory n)) (f : Ready X h r A s)
    (u : eligible X t) (g : Correct X h A t) (st : owns t s) :
    Ready X h (succ r) A t := by
  obtain ⟨⟨ok,w,hist⟩,corr⟩ := f
  obtain ⟨_,⟨z,rfl⟩,keep,last⟩ := u.1.append (u.1.proj st w) st r
  refine ⟨⟨u,z,?_⟩,g⟩
  intro i ir
  dsimp only
  rcases (FiniteLabels.below_succ hm _ _).mp ir with lt | eq
  · rw [keep _ lt]
    obtain ⟨a,m,prev,agree⟩ := hist i lt
    have tm : owns t (part (part s w) i) := u.1.proj (u.1.proj st w) i
    refine ⟨a,tm,?_,fun k hk e y => (agree k hk e y).trans
      (corr.link g k hk e (ok.1.proj m y) (u.1.proj tm y))⟩
    intro j ji
    rw [keep j (FragmentPairing.below_trans hm ji lt)]
    exact prev _ ji
  · subst i
    rw [last]
    refine ⟨ok,st,?_,fun k hk e y => corr.link g k hk e ⟨y,rfl⟩ (u.1.proj st y)⟩
    intro j jr
    rw [keep j jr]
    exact (hist j jr).2.1

/-- A closure assertion about a single domain. It suffices to extend
*some* chain at each length. The next code may use a different chain
of that length as its starting point. -/
def Progress (X : Bits M) (h : Nat) (A : Domain M) :=
  (∃ s, A s ∧ eligible X s ∧ Correct X h A s) ∧
  ∀ r, (∃ t, A t ∧ Ready X h r A t) →
    ∃ s t, A s ∧ eligible X s ∧ Correct X h A s ∧ owns s t ∧ Ready X h r A t

theorem Progress.iterate (hm : Theory.Models M (theory n)) (c : Progress X h A) (t : Nat) :
    ∃ s, A s ∧ Ready X h (number M t) A s := by
  induction t with
  | zero =>
    obtain ⟨s,a,f,g⟩ := c.1
    exact ⟨s,a,Ready.start hm f g⟩
  | succ t ih =>
    obtain ⟨s,_,a,f,g,y,e⟩ := c.2 _ ih
    exact ⟨s,a,e.next hm f g y⟩

theorem Progress.instanceAt (hm : Theory.Models M (theory n)) (c : Progress X h A)
    (real : ∀ {x}, A x → Present x) (t : Nat) :
    ∃ U : Real M, RelativeChains.Finite h t X (bits U) := by
  obtain ⟨s,a,r,_⟩ := c.iterate hm (t+1)
  obtain ⟨U,rfl⟩ := real a
  exact ⟨U,r⟩

set_option maxHeartbeats 1000000 in
theorem seriesAr (h : Nat) {C : ColumnDescent.Context M} {x r s}
    (f : C.V x) (l : C.Tm r) (u : C.V s) :
    C.Ar (fun z => Series (x z) h (r z) (s z)) := by
  unfold Series
  repeat' with_reducible (first | apply relativeAr | apply eligibleAr | col_atom)

#print axioms Progress.instanceAt

end BMSBounds.Ramified

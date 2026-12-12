import Ramified.Optimal
import Ramified.Coding

/-! A length and one number determine every earlier digit, even for
an internally finite path through a nonstandard number domain. -/

namespace BMSBounds.Ramified.First
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open Search (chosen chosenAr extend_one)
open ColumnDescent.Context (ind parameters)
open RelativeChains (graphAr)

/-- At each step we append a single digit to the previous number.
Only the graph through the indicated length is significant. -/
def Path (test : Num M → Num M → Num M → Prop) (u : Bits M) (r c : Num M) :=
  chosen u (zero M) (zero M) ∧ chosen u r c ∧
    ∀ i, below i r → ∃ a d, chosen u i a ∧ chosen u (succ i) (pair a d) ∧ test i a d

variable {T S' : Num M → Num M → Num M → Prop}
  {u v : Bits M} {i j r c a b d e : Num M}

theorem start (hm : Theory.Models M (theory n)) (p : Present u) (T) :
    ∃ v, Present v ∧ Path T v (zero M) (zero M) := by
  obtain ⟨v,pv,_,first⟩ := extend_one hm p (zero M) (zero M)
  exact ⟨v,pv,first,first,fun i h => (FiniteLabels.below_zero hm i h).elim⟩

theorem move {t : Num M} (h : Search.Same u v t) (l : below i t) (m : chosen u i a) :
    chosen v i a := ⟨(h _ l _).mp m.1,fun j w => m.2 _ ((h _ l j).mpr w)⟩

theorem Path.append (hm : Theory.Models M (theory n)) (p : Present u)
    (s : Path T u r c) (step : T r c d) :
    ∃ v, Present v ∧ Path T v (succ r) (pair c d) := by
  obtain ⟨v,pv,eq,last⟩ := extend_one hm p (succ r) (pair c d)
  have lt (i) (ir : Upto i r) : below i (succ r) := (FiniteLabels.below_succ hm _ _).mpr ir
  refine ⟨v,pv,move eq (lt _ (le_of_trichotomy hm (FiniteLabels.below_zero hm r))) s.1,last,?_⟩
  intro i h
  rcases (FiniteLabels.below_succ hm _ _).mp h with ir | rfl
  · obtain ⟨a,b,cur,nxt,w⟩ := s.2.2 _ ir
    exact ⟨_,_,move eq h cur,move eq (lt _ (succ_le hm ir)) nxt,w⟩
  exact ⟨_,_,move eq h s.2.1,last,step⟩

theorem Path.take (hm : Theory.Models M (theory n)) (s : Path T u r c)
    (ir : Upto i r) (w : chosen u i a) : Path T u i a :=
  ⟨s.1,w,fun _ lt => s.2.2 _ (under hm lt ir)⟩

/-- If two entries differ, the injectivity of pairing forces their
successors to differ too. Propagate this assertion up to the last code
by arithmetic induction on the common number sort. -/
theorem Path.eq_of_end (hm : Theory.Models M (theory n)) (pu : Present u) (pv : Present v)
    (s : Path T u r c) (t : Path S' v r c) (ir : Upto i r)
    (x : chosen u i a) (y : chosen v i b) : a=b := by
  obtain ⟨U,rfl⟩ := pu
  obtain ⟨V',rfl⟩ := pv
  obtain ⟨C,⟨z⟩,h,k,m,l,_⟩ := parameters U V' i r i r
  by_contra diff
  let P (j : Num M) := Upto i j → Upto j r →
    ∀ p q, chosen (bits U) j p → chosen (bits V') j q → p ≠ q
  have all : ∀ j, P j := by
    apply ind (C:=C) hm z P
    · unfold P Upto
      repeat' with_reducible (first | apply chosenAr | col_atom)
    · intro iz _ p q f g eq
      obtain rfl := iz.resolve_left (FiniteLabels.below_zero hm _)
      exact diff ((x.unique f).trans (eq.trans (g.unique y)))
    intro j ih ij jr p q f g eq
    rcases ij with lt | e
    · have l₁ := (FiniteLabels.below_succ hm _ _).mp lt
      have l₂ := under hm (at_succ hm j) jr
      obtain ⟨p',d',u₁,u₂,_⟩ := s.2.2 _ l₂
      obtain ⟨q',e',v₁,v₂,_⟩ := t.2.2 _ l₂
      exact ih l₁ (.inl l₂) _ _ u₁ v₁
        (FragmentPairing.injective hm ((u₂.unique f).trans (eq.trans (g.unique v₂)))).1
    · subst i
      exact diff ((x.unique f).trans (eq.trans (g.unique y)))
  exact all _ ir (.inr rfl) c c s.2.1 t.2.1 rfl

theorem Path.transfer (hm : Theory.Models M (theory n)) (pu : Present u) (pv : Present v)
    (s : Path T u r c) (t : Path S' v r c) (ir : below i r)
    (w : chosen u (succ i) (pair a d)) : S' i a d := by
  obtain ⟨b,e,_,next,k⟩ := t.2.2 _ ir
  obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm
    (s.eq_of_end hm pu pv t (succ_le hm ir) w next)
  exact k

#print axioms Path.transfer

end BMSBounds.Ramified.First

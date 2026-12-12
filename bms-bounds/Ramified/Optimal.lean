import Ramified.Search

/-! Existence and compatibility of finite least choices. -/

namespace BMSBounds.Ramified
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open RelativeChains (Program graphAr extend newest valueExt termExt)
open ColumnDescent.Context (parameters tab₂ least)
namespace Search
variable {a : Program} {c : Query M} {v s t : Bits M} {i j r d : Num M}

def Same (s t : Bits M) (r : Num M) := ∀ i, below i r → ∀ d, graph s i d ↔ graph t i d

theorem Same.flip (h : Same s t r) : Same t s r := fun i lt d => (h i lt d).symm
theorem Same.restrict (hm : Theory.Models M (theory n)) (h : Same s t r)
    (lt : below i r) : Same s t i := fun _ l => h _ (FragmentPairing.below_trans hm l lt)

theorem best.move (h : best a c s i) (eq : Same s t i)
    (now : ∀ d, graph s i d ↔ graph t i d) : best a c t i :=
  fun w pw good pre d e u m => h w pw good (pre.change eq.flip) d e ((now d).mpr u) m

theorem extend_one (hm : Theory.Models M (theory n)) (ps : Present s) (r d : Num M) :
    ∃ t, Present t ∧ Same s t r ∧ chosen t r d := by
  obtain ⟨S,rfl⟩ := ps
  obtain ⟨C,⟨x⟩,u,_,a,b,_⟩ := parameters S S r d r d
  obtain ⟨T,e⟩ := tab₂ (C:=C) hm x
    (fun i y => (below i r ∧ graph (bits S) i y) ∨ (i=r ∧ y=d))
    (by unfold graph; col_arith)
  refine ⟨_,⟨T,rfl⟩,?_,(e r d).mpr (.inr ⟨rfl,rfl⟩),?_⟩
  · intro i ir y
    apply Iff.trans _ (e i y).symm
    have ne : i ≠ r := fun q => FragmentPairing.below_irrefl hm _ (q ▸ ir)
    simp only [ir,ne,true_and,false_and,or_false]
  · intro y m
    exact ((e r y).mp m).elim (fun h => (FragmentPairing.below_irrefl hm _ h.1).elim) And.right

theorem shortest.next (hm : Theory.Models M (theory n)) (hn : 1 ≤ n)
    (cx : Present c.X) (cp : Present c.p) (ps : Present s) (b : shortest a c s r) :
    ∃ t, Present t ∧ shortest a c t (succ r) := by
  obtain ⟨v,pv,yes,pre⟩ := b.1
  obtain ⟨C,⟨x⟩,u,w,s₀,_,k,l,_⟩ := room c.q r r cx cp ps ps
  have h : Params C (fun _ => c) := ⟨u,w,k⟩
  obtain ⟨d,ok⟩ := fits_total hm a c v r
  obtain ⟨e,⟨z,pz,p,beforeZ,chosenZ⟩,min⟩ :=
    Proj.least (C:=C) hm hn x (viable a c s r)
      (viableSigma h.wk s₀.wk l.wk (ColumnDescent.Context.Tm.last _))
      ⟨d,v,pv,yes,pre,ok⟩
  obtain ⟨t,pt,eq,sel⟩ := extend_one hm ps r e
  refine ⟨t,pt,⟨z,pz,p,?_⟩,?_⟩
  · intro i lt
    rcases (FiniteLabels.below_succ hm _ _).mp lt with ir | rfl
    · exact (beforeZ.change eq) _ ir
    exact ⟨e,sel,chosenZ⟩
  · intro i lt
    rcases (FiniteLabels.below_succ hm _ _).mp lt with ir | rfl
    · exact (b.2 i ir).move (eq.restrict hm ir) (eq _ ir)
    intro y py hy by' f g m u lt
    obtain rfl := sel.2 _ m
    exact min g lt ⟨y,py,hy,by'.change eq.flip,u⟩

theorem optimal (hm : Theory.Models M (theory n)) (hn : 2 ≤ n)
    (cx : Present c.X) (cp : Present c.p) (ok : ∃ v, Present v ∧ valid a c v) :
    ∀ r, ∃ s, Present s ∧ shortest a c s r := by
  obtain ⟨C,⟨x⟩,u,w,_,_,k,_⟩ := room c.q c.q c.q cx cp cp cp
  have h : Params C (fun _ => c) := ⟨u,w,k⟩
  apply Proj.ind (C:=C) (b:=false) hm hn x (fun r => ∃ s, Present s ∧ shortest a c s r)
  · apply Proj.set
    exact shortestSigma hm h.wk.ext (newest _) (termExt (ColumnDescent.Context.Tm.last _))
  · obtain ⟨v,pv,r⟩ := ok
    exact ⟨c.X,cx,⟨v,pv,r,fun i lt => (FiniteLabels.below_zero hm i lt).elim⟩,
      fun i lt => (FiniteLabels.below_zero hm i lt).elim⟩
  · exact fun r ⟨_,p,h⟩ => h.next hm (by omega) cx cp p

theorem agree_at (hm : Theory.Models M (theory n)) (bs : shortest a c s i)
    (bt : shortest a c t j) (ri : below r i) (rj : below r j) (eq : Same s t r) :
    ∀ d, graph s r d ↔ graph t r d := by
  obtain ⟨v,pv,uv,av⟩ := bs.1
  obtain ⟨w,pw,uw,aw⟩ := bt.1
  obtain ⟨d,md,fd⟩ := av r ri
  obtain ⟨e,me,fe⟩ := aw r rj
  have n₁ := bs.2 r ri w pw uw ((aw.mono hm rj).change eq.flip) d e md.1 fe
  have n₂ := bt.2 r rj v pv uv ((av.mono hm ri).change eq) e d me.1 fd
  have same : d=e := (le_of_trichotomy hm n₁).resolve_left n₂
  subst e
  exact fun b => ⟨fun q => (md.2 b q).symm ▸ me.1,fun q => (me.2 b q).symm ▸ md.1⟩

theorem agree (hm : Theory.Models M (theory n)) (ps : Present s) (pt : Present t)
    (bs : shortest a c s i) (bt : shortest a c t j) (ri : below r i) (rj : below r j) :
    ∀ d, graph s r d ↔ graph t r d := by
  obtain ⟨S,rfl⟩ := ps
  obtain ⟨T,rfl⟩ := pt
  obtain ⟨C,⟨x⟩,u,w,k,l,_⟩ := parameters S T i j i j
  let bad (y : Num M) := below y i ∧ below y j ∧
    ¬∀ d, graph (bits S) y d ↔ graph (bits T) y d
  by_contra no
  obtain ⟨m,⟨mi,mj,ne⟩,early⟩ := least (C:=C) hm x bad (by unfold bad graph; col_arith)
    ⟨r,ri,rj,no⟩
  exact ne (agree_at hm bs bt mi mj fun y ym => by
    by_contra fail
    exact early y ym ⟨FragmentPairing.below_trans hm ym mi,FragmentPairing.below_trans hm ym mj,fail⟩)

#print axioms optimal
#print axioms agree
end Search

end BMSBounds.Ramified

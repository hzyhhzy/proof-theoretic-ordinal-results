import Ramified.First.Greedy

/-! A present stream of digits, with arbitrarily long realizable
prefixes and a least choice at every number. -/

namespace BMSBounds.Ramified.First
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open Search (chosen)
open ColumnDescent.Context (parameters)
open RelativeChains (graphAr)
namespace Problem
variable {P : Problem M} {V' s u v : Bits M} {i j r a b c d e : Num M}

def digit (V' : Bits M) (i d : Num M) := ∃ a, reach V' (succ i) (pair a d)

theorem digit_unique (hm : Theory.Models M (theory n)) (x : digit V' i d)
    (y : digit V' i e) : d=e := by
  obtain ⟨_,_,pu,p⟩ := x
  obtain ⟨_,_,pv,q⟩ := y
  exact (FragmentPairing.injective hm (greedy_agree hm pu pv p q
    (.inr rfl) (.inr rfl) p.2.1 q.2.1)).2

def matchesTo (P : Problem M) (s w : Bits M) (r : Num M) :=
  ∀ i, below i r → ∀ d, graph s i d → P.fit w i d

structure Stream (P : Problem M) (s : Bits M) : Prop where
  real : Present s
  full : ∀ i, ∃ d, chosen s i d
  approx : ∀ r, ∃ w, Present w ∧ P.valid w ∧ P.matchesTo s w r
  minimal : ∀ w, Present w → P.valid w → ∀ i, P.matchesTo s w i →
    ∀ d e, graph s i d → P.fit w i e → ¬below e d

theorem read_digit (hm : Theory.Models M (theory n)) (pu : Present u)
    (p : Path (leastStep V') u r c) (ir : below i r)
    (w : chosen u (succ i) (pair a d)) : digit V' i d :=
  ⟨a,u,pu,p.take hm (succ_le hm ir) w⟩

theorem table_digits (hm : Theory.Models M (theory n)) (hn : 1 ≤ n)
    (pv : Present V') : ∃ s, Present s ∧ ∀ i d, graph s i d ↔ digit V' i d := by
  obtain ⟨C,⟨z⟩,a,_⟩ := room (zero M) (zero M) (zero M) pv pv pv pv
  apply Proj.tab (C:=C) hm z (digit V') _ hn
  unfold digit
  apply Proj.num hm
  apply reachSigma a.wk.wk.wk.wk <;> col_arith

theorem Table.stream (hm : Theory.Models M (theory n)) (hn : 1 ≤ n)
    (v : P.Table V') : ∃ s, P.Stream s := by
  obtain ⟨s,ps,read⟩ := table_digits hm hn v.real
  refine ⟨s,ps,?_,?_,?_⟩
  · intro i
    obtain ⟨c,_,u,pu,p⟩ := v.paths hm hn (succ i)
    obtain ⟨a,d,_,w,_⟩ := p.2.2 _ (at_succ hm i)
    have h := read_digit hm pu p (at_succ hm i) w
    exact ⟨d,(read _ _).mpr h,fun e g => digit_unique hm ((read _ _).mp g) h⟩
  · intro r
    obtain ⟨c,g,u,pu,p⟩ := v.paths hm hn r
    obtain ⟨w,pw,t,pt,ok,q⟩ := (v.read _ _).mp g
    refine ⟨w,pw,ok,?_⟩
    intro i ir d m
    obtain ⟨a,e,_,f,_⟩ := p.2.2 _ ir
    obtain rfl := digit_unique hm ((read _ _).mp m) (read_digit hm pu p ir f)
    exact p.transfer hm pu pt q ir f
  · intro w pw ok i approx d e g fit lt
    obtain ⟨a,u,pu,p⟩ := (read _ _).mp g
    obtain ⟨b,t,x,y,k⟩ := p.2.2 _ (at_succ hm i)
    obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm (p.2.1.unique y)
    have q : Path (fun j _ => P.fit w j) u i a := by
      refine ⟨p.1,x,?_⟩
      intro j ji
      have l := FragmentPairing.below_trans hm ji (at_succ hm i)
      obtain ⟨c,f,z,m,_⟩ := p.2.2 _ l
      exact ⟨c,f,z,m,approx _ ji _ ((read _ _).mpr (read_digit hm pu p l m))⟩
    obtain ⟨h,ph,u'⟩ := q.append hm pu fit
    exact k.2 e lt ((v.read _ _).mpr ⟨w,pw,h,ph,ok,u'⟩)

end Problem

#print axioms Problem.Table.stream

end BMSBounds.Ramified.First

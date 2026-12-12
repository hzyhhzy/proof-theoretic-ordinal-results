import Ramified.First.Path

/-! Use one lookup table for feasible coded prefixes. Minimizing the
next digit is then arithmetic relative to that table. -/

namespace BMSBounds.Ramified.First
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open Search (chosen chosenAr)
open ColumnDescent.Context (ind parameters least)
open RelativeChains (graphAr extend newest valueExt termExt)

def leastStep (V' : Bits M) (i a d : Num M) :=
  graph V' (succ i) (pair a d) ∧ ∀ e, below e d → ¬graph V' (succ i) (pair a e)

variable {C : ColumnDescent.Context M} {V' u v : Bits M} {i j r s a b c d : Num M}

theorem greedyAr {f g t q} (x : C.V f) (y : C.V g) (m : C.Tm t) (l : C.Tm q) :
    C.Ar (fun z => Path (leastStep (f z)) (g z) (t z) (q z)) := by
  unfold Path leastStep
  repeat' with_reducible (first | apply chosenAr | apply graphAr | col_atom)

theorem leastStep.unique (hm : Theory.Models M (theory n)) (p : leastStep V' i a c)
    (q : leastStep V' i a d) : c=d :=
  (le_of_trichotomy hm (fun lt => p.2 d lt q.1)).resolve_left fun lt => q.2 c lt p.1

theorem greedy_agree (hm : Theory.Models M (theory n)) (pu : Present u) (pv : Present v)
    (p : Path (leastStep V') u r c) (q : Path (leastStep V') v s d)
    (ir : Upto i r) (is' : Upto i s) (x : chosen u i a) (y : chosen v i b) : a=b := by
  obtain ⟨U,rfl⟩ := pu
  obtain ⟨W,rfl⟩ := pv
  obtain ⟨C,⟨z⟩,h,k,m,l,_⟩ := parameters U W r s r s
  let P (j : Num M) := Upto j r → Upto j s →
    ∀ x y, chosen (bits U) j x → chosen (bits W) j y → x=y
  have all : ∀ j, P j := by
    apply ind (C:=C) hm z P
    · unfold P Upto
      repeat' with_reducible (first | apply chosenAr | col_atom)
    · exact fun _ _ _ _ f g => (f.unique p.1).trans (q.1.unique g)
    intro j ih jr js x y f g
    have l₁ := under hm (at_succ hm j) jr
    have l₂ := under hm (at_succ hm j) js
    obtain ⟨a',d',u₁,u₂,h₁⟩ := p.2.2 _ l₁
    obtain ⟨b',e',v₁,v₂,h₂⟩ := q.2.2 _ l₂
    obtain rfl := ih (.inl l₁) (.inl l₂) _ _ u₁ v₁
    obtain rfl := h₁.unique hm h₂
    exact (f.unique u₂).trans (v₂.unique g)
  exact all _ ir is' _ _ x y

structure Problem (M : Structure.{0,0,0,0} sig) where
  valid : Bits M → Prop
  fit : Bits M → Num M → Num M → Prop

namespace Problem
variable {P : Problem M}

def feasible (P : Problem M) (i c : Num M) :=
  ∃ w, Present w ∧ ∃ t, Present t ∧ P.valid w ∧ Path (fun k _ => P.fit w k) t i c

structure Table (P : Problem M) (V' : Bits M) : Prop where
  real : Present V'
  read : ∀ i c, graph V' i c ↔ P.feasible i c
  start : ∃ w, Present w ∧ P.valid w
  total : ∀ w i, ∃ d, P.fit w i d

def reach (V' : Bits M) (i c : Num M) :=
  ∃ u, Present u ∧ Path (leastStep V') u i c

theorem reachSigma {f t q} (x : C.V f) (m : C.Tm t) (l : C.Tm q) :
    Exist C 1 (fun z => reach (f z) (t z) (q z)) := by
  unfold reach
  apply Proj.set
  exact Proj.ar (greedyAr (valueExt x) (newest _) (termExt m) (termExt l))

theorem Table.next (hm : Theory.Models M (theory n)) (v : P.Table V')
    (yes : graph V' i c) : ∃ d, leastStep V' i c d := by
  obtain ⟨w,pw,t,pt,ok,f⟩ := (v.read _ _).mp yes
  obtain ⟨d,fit⟩ := v.total w i
  obtain ⟨u,pu,h⟩ := f.append hm pt fit
  obtain ⟨C,⟨z⟩,a,_,_,_,k,l,_⟩ := room i c c v.real pw pt pu
  exact least (C:=C) hm z (fun e => graph V' (succ i) (pair c e))
    (by unfold graph; col_arith) ⟨d,(v.read _ _).mpr ⟨w,pw,u,pu,ok,h⟩⟩

theorem Table.paths (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (v : P.Table V') :
    ∀ i, ∃ c, graph V' i c ∧ reach V' i c := by
  obtain ⟨C,⟨z⟩,a,_⟩ := room (zero M) (zero M) (zero M) v.real v.real v.real v.real
  apply Proj.ind (C:=C) (b:=false) hm hn z (fun i => ∃ c, graph V' i c ∧ reach V' i c)
  · apply Proj.num hm
    apply Proj.both
    · apply Proj.ar; unfold graph; col_arith
    exact reachSigma a.wk.wk (Tm.last _).wk (Tm.last _)
  · obtain ⟨w,pw,ok⟩ := v.start
    obtain ⟨t,pt,r⟩ := First.start hm pw (fun i _ => P.fit w i)
    exact ⟨_,(v.read _ _).mpr ⟨w,pw,t,pt,ok,r⟩,First.start hm pw _⟩
  · rintro i ⟨c,g,u,pu,h⟩
    obtain ⟨d,k⟩ := v.next hm g
    exact ⟨_,k.1,h.append hm pu k⟩

end Problem

#print axioms Problem.Table.paths

end BMSBounds.Ramified.First

import Ramified.Stream

/-! A single-valued Π¹₁ graph for arithmetic choice on reals, with
a canonical auxiliary real. Existence uses only Π¹₂ comprehension. -/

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

def Outcome (a : Program) (c : Query M) (v s : Bits M) :=
  valid a c v ∧ trim s ∧ (∀ i, ∃ d, chosen s i d ∧ fits a c v i d) ∧
  ∀ i, best a c s i

def Empty (s : Bits M) := ∀ i, ¬ s i

def Pick (a : Program) (c : Query M) (v s : Bits M) :=
  Outcome a c v s ∨ (Empty v ∧ Empty s ∧ ∀ y, Present y → ¬valid a c y)

namespace Stream
variable (p : Stream a c s)
include p

omit p in
def limit (hm : Theory.Models M (theory n)) (p : Stream a c s) : Neighborhood M where
  near P := ∃ r, ∀ w, Present w → valid a c w → before a c w s r → P w
  pure h := ⟨zero M,fun w _ _ _ => h w⟩
  mono := by
    rintro _ _ ⟨x,e⟩ f
    exact ⟨x,fun w u v b => f w (e w u v b)⟩
  both := by
    rintro _ _ ⟨i,e⟩ ⟨j,f⟩
    rcases FragmentPairing.below_trichotomy hm i j with lt | rfl | gt
    · exact ⟨j,fun w u v b => ⟨e w u v (b.mono hm lt),f w u v b⟩⟩
    · exact ⟨_,fun w u v b => ⟨e w u v b,f w u v b⟩⟩
    · exact ⟨i,fun w u v b => ⟨e w u v b,f w u v (b.mono hm gt)⟩⟩
  hit := by
    rintro _ ⟨r,h⟩
    obtain ⟨v,pv,w,u⟩ := (p.initial hm r).1
    exact ⟨v,h v pv w u⟩

theorem outcome (hm : Theory.Models M (theory n)) : ∃ v, Present v ∧ Outcome a c v s := by
  obtain ⟨e,d,sel⟩ := p.digits hm
  let L := limit hm p
  let v : Bits M := fun i => e i=zero M
  have fixed (i : Num M) :
      L.near (fun w => (w i ↔ v i) ∧ sample c.X c.p w a i (d i)) := by
    refine ⟨succ i,?_⟩
    intro w _ _ b
    obtain ⟨_,m,k,l,rfl,r,t⟩ := b i (at_succ hm i)
    obtain ⟨h₁,h₂⟩ := FragmentPairing.injective hm (m.unique (sel i))
    subst k l
    exact ⟨r.symm,t⟩
  have input (i : Num M) : Stable L v (fun w => w i) :=
    L.mono (fixed i) fun _ h => h.1
  obtain ⟨probe,records⟩ := converge hm c.X c.p input a d
    (fun i => L.mono (fixed i) fun _ h => h.2)
  have yes : L.near (valid a c) := ⟨zero M,fun _ _ h _ => h⟩
  exact ⟨v,p.decode hm e d sel,(probe c.q (zero M)).actual yes,p.clean,
    fun i => ⟨_,sel i,e i,d i,rfl,Iff.rfl,records i⟩,
    fun i => (p.initial hm (succ i)).2 i (at_succ hm i)⟩

end Stream

theorem obtainPick (hm : Theory.Models M (theory n)) (hn : 2 ≤ n) (a : Program)
    (cx : Present c.X) (cp : Present c.p) :
    ∃ v s, Present v ∧ Present s ∧ Pick a c v s := by
  by_cases ok : ∃ v, Present v ∧ valid a c v
  · obtain ⟨s,h⟩ := running hm hn cx cp ok
    obtain ⟨v,pv,hv⟩ := h.outcome hm
    exact ⟨v,s,pv,h.present,.inl hv⟩
  · obtain ⟨Z,hZ⟩ := DiagramColumns.emptySet (hm _ (.comprehension _ (.matrix trivial)))
    exact ⟨_,_,⟨Z,rfl⟩,⟨Z,rfl⟩,.inr ⟨hZ,hZ,fun y py h => ok ⟨y,py,h⟩⟩⟩

theorem Pick.hit (p : Pick a c v s) (yes : ∃ w, Present w ∧ valid a c w) : valid a c v := by
  obtain ⟨w,pw,u⟩ := yes
  exact p.elim And.left (fun f => (f.2.2 w pw u).elim)

theorem Outcome.initial (pv : Present v) (h : Outcome a c v s) (i : Num M) :
    shortest a c s i := ⟨⟨v,pv,h.1,fun j _ => h.2.2.1 j⟩,fun j _ => h.2.2.2 j⟩

theorem Pick.unique (hm : Theory.Models M (theory n)) {w} (pv : Present v) (ps : Present s)
    (pw : Present w) (pt : Present t) (p : Pick a c v s) (q : Pick a c w t) :
    v=w ∧ s=t := by
  rcases p with p | p <;> rcases q with q | q
  · have eq : s=t := trimmed_equal p.2.1 q.2.1 fun i =>
      agree hm ps pt (p.initial pv (succ i)) (q.initial pw (succ i)) (at_succ hm _) (at_succ hm _)
    subst t
    refine ⟨funext fun i => propext ?_,rfl⟩
    obtain ⟨_,m,k,l,rfl,r,_⟩ := p.2.2.1 i
    obtain ⟨_,u,x,y,rfl,b,_⟩ := q.2.2.1 i
    obtain ⟨rfl,_⟩ := FragmentPairing.injective hm (m.unique u)
    exact r.symm.trans b
  · exact (q.2.2 v pv p.1).elim
  · exact (p.2.2 w pw q.1).elim
  · exact ⟨funext fun i => propext (iff_of_false (p.1 i) (q.1 i)),
      funext fun i => propext (iff_of_false (p.2.1 i) (q.2.1 i))⟩

theorem pickPi (hm : Theory.Models M (theory n)) {C : ColumnDescent.Context M} {x v s}
    (h : Params C x) (r : C.V v) (u : C.V s) :
    Univ C 1 (fun z => Pick a (x z) (v z) (s z)) := by
  unfold Pick Outcome
  apply Proj.either
  · apply Proj.both (Proj.ar (validAr h r))
    apply Proj.both
    · apply Proj.ar; unfold trim; col_arith
    apply Proj.both
    · apply Proj.ar
      repeat' with_reducible (first | apply chosenAr | apply fitsAr h.wk.wk | col_atom)
    · apply Proj.all hm
      exact bestPi h.wk u.wk (ColumnDescent.Context.Tm.last _)
  · apply Proj.both
    · apply Proj.ar; unfold Empty; col_arith
    apply Proj.both
    · apply Proj.ar; unfold Empty; col_arith
    apply Proj.every
    exact Proj.ar (validAr h.ext (newest _)).neg

#print axioms obtainPick
#print axioms Pick.unique
#print axioms pickPi
end Search

end BMSBounds.Ramified

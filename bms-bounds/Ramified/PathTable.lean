import Ramified.Paths

/-! Collect every defined value of the positive search by comprehension. -/

namespace BMSBounds.Ramified
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open RelativeChains (extend valueExt termExt newest graphAr)
open ColumnDescent.Context.Tm (last)
namespace Path
variable {R : Rule M} {X s : Bits M} {d : Nat}
variable {C : ColumnDescent.Context M}

def Level (X : Bits M) (d : Nat) (R : Rule M) :=
  ∀ {C : ColumnDescent.Context M} {x b y}, C.V (fun _ => X) → C.V x → C.Tm b → C.V y →
    Univ C (d+1) (fun z => R (x z) (b z) (y z))

theorem outV {G i} (u : C.V G) (w : C.Tm i) :
    C.V (fun z => out (G z) (i z)) :=
  (u.part w).part (ColumnDescent.Context.Tm.number _ 0)

theorem validLevel (hm : Theory.Models M (theory n)) (r : Level X d R)
    {s F G} (cx : C.V (fun _ => X)) (p : C.V s) (u : C.V F) (v : C.V G) :
    Univ C (d+1) (fun z => Valid R (s z) (F z) (G z)) := by
  unfold Valid
  apply Proj.all hm
  apply Proj.imp (Proj.ar (u.wk.atTm (last _)))
  apply Proj.either
  · apply Proj.ar; unfold out fst; col_arith
  · apply Proj.both
    · apply Proj.ar; unfold code; col_arith
    apply Proj.all hm
    apply Proj.all hm
    apply Proj.imp
    · apply Proj.ar; unfold code; col_arith
    exact r cx.wk.wk.wk (outV v.wk.wk.wk (last C.more).wk) (last _)
      (v.wk.wk.wk.part (last C).wk.wk)

theorem reachLevel (hm : Theory.Models M (theory n)) (r : Level X d R)
    {s i t} (cx : C.V (fun _ => X)) (p : C.V s) (u : C.Tm i) (v : C.V t) :
    Exist C (d+2) (fun z => Reaches R (s z) (i z) (t z)) := by
  unfold Reaches
  apply Proj.set
  apply Proj.set
  apply Proj.both (validLevel hm r (valueExt (valueExt cx)) (valueExt (valueExt p))
    (valueExt (newest _)) (newest _)).turn
  have q := termExt (termExt u)
  exact Proj.ar (((valueExt (newest _)).atTm q).and
    ((outV (newest _) q).eq (valueExt (valueExt v))))

/-- Inactive indices are tagged by F. Every active index in the table
has a genuine computation ending at its listed value. -/
structure Lists (R : Rule M) (s F G : Bits M) : Prop where
  live : Present F
  table : Present G
  exists_iff : ∀ i, F i ↔ ∃ t, Present t ∧ Reaches R s i t
  read : ∀ i, F i → Reaches R s i (part G i)

theorem collect (hm : Theory.Models M (theory n)) (le : d+2 ≤ n)
    (r : Level X d R) (det : Deterministic R) (cx : Present X) (ps : Present s) :
    ∃ F G, Lists R s F G := by
  obtain ⟨C,⟨z⟩,t,u,_⟩ := room (zero M) (zero M) (zero M) cx ps ps ps
  let A (i : Num M) := ∃ v, Present v ∧ Reaches R s i v
  have ar : Exist C.more (d+2) (fun v => A v.2) := by
    unfold A
    apply Proj.set
    exact reachLevel hm r (valueExt t.wk) (valueExt u.wk) (termExt (last _)) (newest _)
  obtain ⟨F,m⟩ := Proj.collect hm le ar z
  let B (i j : Num M) := ∃ v, Present v ∧ Reaches R s i v ∧ v j
  have br : Exist C.more.more.more (d+2) (fun v => B v.1.2 v.2) := by
    unfold B
    apply Proj.set
    apply Proj.both (reachLevel hm r (valueExt t.wk.wk.wk) (valueExt u.wk.wk.wk)
      (termExt (last C.more).wk) (newest _))
    exact Proj.ar ((newest _).atTm (termExt (last _)))
  obtain ⟨G,pg,g⟩ := Proj.tab (C:=C) hm z B br le
  refine ⟨_,G,⟨F,rfl⟩,pg,m,?_⟩
  intro i f
  obtain ⟨v,pv,a⟩ := (m i).mp f
  have e : part G i=v := by
    funext j
    exact propext ((g i j).trans ⟨fun ⟨_,_,l,h⟩ => (l.unique (R:=R) hm det a) ▸ h,
      fun h => ⟨v,pv,a,h⟩⟩)
  rw [e]; exact a

theorem Lists.covers (hm : Theory.Models M (theory n)) (det : Deterministic R) {F G}
    (h : Lists R s F G) {i y} (p : Reaches R s i y) : F i ∧ part G i=y := by
  have a := (h.exists_iff i).mpr ⟨y,p.present hm,p⟩
  exact ⟨a,(h.read i a).unique (R:=R) hm det p⟩

#print axioms collect
end Path

end BMSBounds.Ramified

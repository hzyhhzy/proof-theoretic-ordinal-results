import Ramified.Chart.Enumerate

/-! Collect canonical master answers and their observation records in one internal table. -/

namespace BMSBounds.Ramified.Chart
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V parameters)
open RelativeChains (graph Graph Domain someIn graphAr extend newest termExt valueExt)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}
variable {C : ColumnDescent.Context M}

open RelativeChains (Program)

def raw (A : Bits M) (i q : Num M) := part (part A i) q
def answer (A : Bits M) (i q : Num M) := fst (raw A i q)
def record (A : Bits M) (i q : Num M) := snd (raw A i q)
def clean (A : Bits M) := tab (fun i => tab (fun q => mix (answer A i q) (record A i q)))

def Advice (X : Bits M) (p : Program) (E A : Bits M) :=
  clean A=A ∧ ∀ i q, Search.Pick p ⟨X,part E i,q⟩ (answer A i q) (record A i q)

theorem cleanV {A} (p : C.V A) : C.V (fun z => clean (A z)) := by
  unfold clean answer record raw
  tab_arith

theorem advicePi (hm : Theory.Models M (theory n)) (p : Program)
    {X E A} (u : C.V X) (t : C.V E) (v : C.V A) :
    Univ C 1 (fun z => Advice (X z) p (E z) (A z)) := by
  unfold Advice
  apply Proj.both (Proj.ar ((cleanV v).eq v))
  apply Proj.all hm
  apply Proj.all hm
  apply Search.pickPi hm
  · exact ⟨u.wk.wk,t.wk.wk.part (ColumnDescent.Context.Tm.last C).wk,
      ColumnDescent.Context.Tm.last _⟩
  · unfold answer raw; tab_arith
  · unfold record raw; tab_arith

variable {X E A B : Bits M} {p : Program}

theorem clean_read (hm : Theory.Models M (theory n)) (A : Bits M) (i q : Num M) :
    answer (clean A) i q=answer A i q ∧ record (clean A) i q=record A i q := by
  simp only [clean,answer,record,raw,part_tab hm,fst_mix hm,snd_mix hm,and_self]

theorem advice_unique (hm : Theory.Models M (theory n)) (pa : Present A) (pb : Present B)
    (u : Advice X p E A) (v : Advice X p E B) : A=B := by
  refine u.1.symm.trans (Eq.trans ?_ v.1)
  unfold clean
  apply congrArg tab
  funext i
  apply congrArg tab
  funext q
  have a : Present (raw A i q) := (pa.part hm i).part hm q
  have b : Present (raw B i q) := (pb.part hm i).part hm q
  obtain ⟨f,g⟩ := (u.2 i q).unique hm (a.part hm _) (a.part hm _) (b.part hm _)
    (b.part hm _) (v.2 i q)
  exact congrArg₂ mix f g

theorem advise (hm : Theory.Models M (theory n)) (hn : 2 ≤ n)
    (cx : Present X) (e : Present E) (p : Program) :
    ∃ A, Present A ∧ Advice X p E A := by
  obtain ⟨C,⟨z⟩,u,v,_⟩ := room (zero M) (zero M) (zero M) cx e cx e
  let R (i q k : Num M) := ∃ y, Present y ∧ ∃ s, Present s ∧
    Search.Pick p ⟨X,part E i,q⟩ y s ∧ mix y s k
  have r : Exist C.more.more.more.more 2 (fun t => R t.1.1.2 t.1.2 t.2) := by
    unfold R
    apply Proj.set
    apply Proj.set
    apply Proj.both
    · apply Proj.turn (b:=true)
      apply Search.pickPi hm
      · constructor <;> tab_arith
      · exact valueExt (newest _)
      · exact newest _
    · apply Proj.ar
      exact (mixAr (valueExt (newest _)) (newest _)).atTm
        (termExt (termExt (ColumnDescent.Context.Tm.last _)))
  obtain ⟨T,g,t⟩ := Proj.tab₃ (C:=C) hm z R r hn
  obtain ⟨D,⟨x⟩,w,_⟩ := room (zero M) (zero M) (zero M) g g g g
  refine ⟨clean T,actual hm x (cleanV w),?_,?_⟩
  · unfold clean
    apply congrArg tab
    funext i
    apply congrArg tab
    funext q
    exact congrArg₂ mix (clean_read hm T i q).1 (clean_read hm T i q).2
  · intro i q
    obtain ⟨y,s,a,b,c⟩ := Search.obtainPick hm hn p
      (c:=⟨X,part E i,q⟩) cx (e.part hm i)
    have eq : raw T i q=mix y s := by
      funext k
      apply propext
      refine (t i q k).trans ⟨?_,fun d => ⟨y,a,s,b,c,d⟩⟩
      rintro ⟨y',a',s',b',c',f⟩
      obtain ⟨rfl,rfl⟩ := c.unique hm a b a' b' c'
      exact f
    rw [(clean_read hm T i q).1,(clean_read hm T i q).2]
    unfold answer record
    rw [eq,fst_mix hm,snd_mix hm]
    exact c

#print axioms advise

end BMSBounds.Ramified.Chart

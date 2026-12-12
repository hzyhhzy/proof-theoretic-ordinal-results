import Ramified.Chart.Closure

/-! Simultaneous comparison of a coded family. Each position is represented by the least code in its class. -/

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

def piece (D : Bits M) (i : Num M) := view (part D i)

def relates (D : Bits M) (s t : Num M) :=
  ∃ i j a b, s=pair i a ∧ t=pair j b ∧ eqAt (piece D i) (piece D j) a b

def Matches (D G : Bits M) := graph G=relates D

def Rep (G : Bits M) (i a x : Num M) :=
  graph G (pair i a) x ∧ ∀ y, below y x → ¬graph G (pair i a) y

theorem pieceSym {D i} (v : C.V D) (f : C.Tm i) :
    Symbols C (fun z => piece (D z) (i z)) := Symbols.view (v.part f)

theorem repAr {G i a x} (v : C.V G) (f : C.Tm i) (g : C.Tm a) (w : C.Tm x) :
    C.Ar (fun z => Rep (G z) (i z) (a z) (x z)) := by
  unfold Rep; tab_arith

variable {D G : Bits M} {i j a b x y : Num M}

theorem pieceInternal (hm : Theory.Models M (theory n)) (d : Present D) (i) :
    (piece D i).Internal := viewPresent hm (d.part hm i)

theorem matchTable (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (d : Present D) :
    ∃ G, Present G ∧ Matches D G := by
  obtain ⟨C,⟨z⟩,w,_⟩ := room (zero M) (zero M) (zero M) d d d d
  have r : Exist C.more.more.more 1 (fun z => relates D z.1.2 z.2) := by
    unfold relates
    apply Proj.num hm
    apply Proj.num hm
    apply Proj.num hm
    apply Proj.num hm
    apply Proj.both
    · apply Proj.ar; col_arith
    apply Proj.both
    · apply Proj.ar; col_arith
    apply eqAtSigma
    · apply pieceSym; all_goals col_arith
    · apply pieceSym; all_goals col_arith
    all_goals col_arith
  obtain ⟨G,p,e⟩ := Proj.tab (C:=C) hm z (relates D) r hn
  exact ⟨_,p,funext fun _ => funext fun _ => propext (e _ _)⟩

theorem repSmall (hm : Theory.Models M (theory n)) (g : Present G) (i : Num M) :
    Small (Rep G i) := by
  obtain ⟨C,⟨z⟩,w,_,_,_,v,_⟩ := room i i i g g g g
  exact Small.ofTab hm (tabPresent (C:=C) hm z (Rep G i) (by unfold Rep; tab_arith))

theorem Rep.unique (hm : Theory.Models M (theory n)) (r : Rep G i a x)
    (s : Rep G i a y) : x=y := by
  rcases FragmentPairing.below_trichotomy hm x y with l|e|t
  · exact (s.2 x l r.1).elim
  · exact e
  · exact (r.2 y t s.1).elim

namespace Matches
variable (m : Matches D G)
include m

theorem decode (hm : Theory.Models M (theory n)) (r : graph G (pair i a) x) :
    ∃ j b, x=pair j b ∧ eqAt (piece D i) (piece D j) a b := by
  rw [show graph G=relates D from m] at r
  obtain ⟨_,_,_,_,e,f,t⟩ := r
  obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm e
  exact ⟨_,_,f,t⟩

theorem field (hm : Theory.Models M (theory n)) (r : Rep G i a x) :
    (piece D i).field a := by
  obtain ⟨_,_,_,t⟩ := m.decode hm r.1
  exact t.left

theorem total (hm : Theory.Models M (theory n)) (d : Present D) (g : Present G)
    (f : (piece D i).field a) : ∃ x, Rep G i a x := by
  obtain ⟨C,⟨z⟩,w,_,_,_,u,v,_⟩ := room i a i g g g g
  apply ColumnDescent.Context.least (C:=C) hm z (fun x => graph G (pair i a) x)
  · tab_arith
  · rw [show graph G=relates D from m]
    exact ⟨_,i,i,a,a,rfl,rfl,refl hm (pieceInternal hm d i) f⟩

theorem forward (hm : Theory.Models M (theory n)) (e : eqAt (piece D i) (piece D j) a b)
    (r : graph G (pair i a) x) : graph G (pair j b) x := by
  obtain ⟨k,c,f,t⟩ := m.decode hm r
  rw [show graph G=relates D from m]
  exact ⟨_,_,_,_,rfl,f,(e.symm hm).trans hm t⟩

theorem shift (hm : Theory.Models M (theory n)) (e : eqAt (piece D i) (piece D j) a b)
    (r : Rep G i a x) : Rep G j b x :=
  ⟨m.forward hm e r.1,fun y l u => r.2 y l (m.forward hm (e.symm hm) u)⟩

theorem same (hm : Theory.Models M (theory n)) (r : Rep G i a x) (s : Rep G j b x) :
    eqAt (piece D i) (piece D j) a b := by
  obtain ⟨k,c,e,t⟩ := m.decode hm r.1
  obtain ⟨l,f,q,u⟩ := m.decode hm s.1
  obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm (e.symm.trans q)
  exact t.trans hm (u.symm hm)

end Matches

#print axioms matchTable
#print axioms Matches.same

end BMSBounds.Ramified.Chart

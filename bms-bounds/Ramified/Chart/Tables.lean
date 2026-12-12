import Ramified.Criterion

/-! Extensional coding of tables, with unique padding on non-pair inputs. -/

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

def tab (f : Num M → Bits M) : Bits M := fun z => ∃ i j, z=pair i j ∧ f i j
def blank (M : Structure.{0,0,0,0} sig) : Bits M := fun _ => False
def point (i : Num M) : Bits M := fun j => j=i

theorem part_tab (hm : Theory.Models M (theory n)) (f : Num M → Bits M) (i) :
    part (tab f) i=f i := by
  funext j
  apply propext
  refine ⟨?_,fun p => ⟨i,j,rfl,p⟩⟩
  rintro ⟨l,r,e,u⟩
  obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm e
  exact u

theorem graph_tab (hm : Theory.Models M (theory n)) (f : Num M → Bits M) (i j) :
    graph (tab f) i j ↔ f i j := Iff.of_eq (congrFun (part_tab hm f i) j)

theorem blankV (C : ColumnDescent.Context M) :
    C.V (fun _ => blank M) := ColumnDescent.Context.Ar.false _

theorem pointV {i} (u : C.Tm i) : C.V (fun z => point (i z)) :=
  ColumnDescent.Context.Ar.eq (ColumnDescent.Context.Tm.last _) u.wk

theorem tabV {f : C.D → Num M → Bits M}
    (h : C.more.more.more.Ar (fun z => f z.1.1.1 z.1.2 z.2)) :
    C.V (fun z => tab (f z)) := by
  unfold ColumnDescent.Context.V tab
  apply ColumnDescent.Context.Ar.ex
  apply ColumnDescent.Context.Ar.ex
  apply ColumnDescent.Context.Ar.and _ h
  col_arith

theorem actual {Y : Bits M} (hm : Theory.Models M (theory n)) (x : C.D)
    (p : C.V (fun _ => Y)) : Present Y := p.realize hm x

theorem tabPresent (hm : Theory.Models M (theory n)) (x : C.D) (f : Num M → Bits M)
    (h : C.more.more.more.Ar (fun z => f z.1.2 z.2)) :
    Present (tab f) :=
  actual hm x (tabV (C:=C) (f:=fun _ => f) h)

theorem blankPresent (hm : Theory.Models M (theory n)) : Present (blank M) := by
  obtain ⟨X⟩ := M.nonempty S
  obtain ⟨C,⟨c⟩,_⟩ := parameters X X (zero M) (zero M) (zero M) (zero M)
  exact actual hm c (blankV C)

theorem pointPresent (hm : Theory.Models M (theory n)) (i : Num M) : Present (point i) := by
  obtain ⟨Y,r⟩ := RelativeChains.singles hm i
  exact ⟨Y,funext fun j => propext (r j)⟩

theorem fstV {s} (h : C.V s) : C.V (fun z => fst (s z)) :=
  h.part (ColumnDescent.Context.Tm.number _ _)

theorem sndV {s} (h : C.V s) : C.V (fun z => snd (s z)) :=
  h.part (ColumnDescent.Context.Tm.number _ _)

theorem pairEq (hm : Theory.Models M (theory n)) {x y z w : Bits M}
    (e : mix x y=mix z w) : x=z ∧ y=w := by
  have f := congrArg fst e
  have s := congrArg snd e
  simp only [fst_mix hm,snd_mix hm] at f s
  exact ⟨f,s⟩

theorem partAr {s i j} (u : C.V s) (v : C.Tm i) (w : C.Tm j) :
    C.Ar (fun z => part (s z) (i z) (j z)) := u.atTm (v.pair w)

macro "tab_atom" : tactic => `(tactic| first
  | apply tabV | apply pointV | apply blankV
  | apply partAr | apply graphAr | apply slotTerm
  | apply mixAr | apply fstV | apply sndV
  | rc_atom)
macro "tab_arith" : tactic => `(tactic| repeat' with_reducible tab_atom)

end BMSBounds.Ramified.Chart

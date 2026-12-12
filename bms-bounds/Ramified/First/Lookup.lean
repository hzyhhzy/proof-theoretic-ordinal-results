import Ramified.First.Agenda

/-! Code the arithmetic conditions and tabulate existence of a
realization of each numerical prefix with a single existential block. -/

namespace BMSBounds.Ramified.First
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open RelativeChains (Program extend newest valueExt termExt)
open ColumnDescent.Context (parameters line)
variable {C : ColumnDescent.Context M} {a : Program} {X Y R : Bits M}

set_option maxHeartbeats 600000 in
theorem validAr {x y r} (u : C.V x) (v : C.V y) (p : C.V r) :
    C.Ar (fun z => valid (x z) (y z) a (r z)) := by
  unfold valid Search.valid out flag entry pos fst snd
  dsimp only
  repeat' with_reducible (first | apply runAr | col_atom)

set_option maxHeartbeats 600000 in
theorem fitAr {x r t d} (u : C.V x) (p : C.V r) (l : C.Tm t) (k : C.Tm d) :
    C.Ar (fun z => fit (x z) a (r z) (t z) (d z)) := by
  unfold fit Search.fits flag entry flagTime dataTime fst snd
  dsimp only
  repeat' with_reducible (first | apply sampleAr | col_atom)

theorem feasibleSigma {x y t c} (u : C.V x) (v : C.V y) (l : C.Tm t) (k : C.Tm c) :
    Exist C 1 (fun z => (agenda (x z) (y z) a).feasible (t z) (c z)) := by
  unfold Problem.feasible
  apply Proj.set
  apply Proj.set
  apply Proj.ar
  dsimp only [agenda,Path]
  repeat' with_reducible (first | apply validAr | apply fitAr | apply Search.chosenAr | rc_atom)

theorem initial (hm : Theory.Models M (theory n)) (cx : Present X) (cy : Present Y)
    (a : Program) : ∃ R, Present R ∧ valid X Y a R := by
  obtain ⟨C,⟨z⟩,_⟩ := room (zero M) (zero M) (zero M) cx cy cx cy
  obtain ⟨F,f⟩ := line (C:=C) hm z (fun _ => False) (by col_arith)
  have p := present_mix hm (show Present (bits F) from ⟨F,rfl⟩)
    (present_mix hm (present_mix hm cx cx) (present_mix hm cy cy))
  refine ⟨_,p,?_,?_,?_⟩
  · unfold out entry
    rw [snd_mix hm]
    change fst (fst (mix (mix X X) (mix Y Y))) = X
    rw [fst_mix hm,fst_mix hm]
  · unfold out entry
    rw [snd_mix hm]
    change fst (snd (mix (mix X X) (mix Y Y))) = Y
    rw [snd_mix hm,fst_mix hm]
  · intro i k b m
    unfold flag at m
    rw [fst_mix hm] at m
    exact ((f _).mp m).elim

theorem lookup (hm : Theory.Models M (theory n)) (hn : 1 ≤ n)
    (cx : Present X) (cy : Present Y) (a : Program) :
    ∃ V', (agenda X Y a).Table V' := by
  obtain ⟨C,⟨z⟩,x,y,_⟩ := room (zero M) (zero M) (zero M) cx cy cx cy
  obtain ⟨V',p,t⟩ := Proj.tab (C:=C) hm z (agenda X Y a).feasible
    (feasibleSigma x.wk.wk.wk y.wk.wk.wk (Tm.last _).wk (Tm.last _)) hn
  exact ⟨V',p,t,initial hm cx cy a,fit_total hm X a⟩

#print axioms lookup

end BMSBounds.Ramified.First

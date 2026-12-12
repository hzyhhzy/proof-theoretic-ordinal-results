import Ramified.Stability
import Ramified.Comprehension

/-! Finite optimal prefixes for an analytic search, including prefixes
of nonstandard length. Only two blocks are used in their induction. -/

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
open RelativeChains.Program (run)

namespace Search

structure Query (M : Structure.{0,0,0,0} sig) where
  X : Bits M
  p : Bits M
  q : Num M

def valid (a : Program) (c : Query M) (v : Bits M) := run c.X c.p v a c.q (zero M)
def fits (a : Program) (c : Query M) (v : Bits M) (i d : Num M) :=
  ∃ e t, d = pair e t ∧ (e = zero M ↔ v i) ∧ sample c.X c.p v a i t

def chosen (s : Bits M) (i d : Num M) := graph s i d ∧ ∀ j, graph s i j → j=d

def before (a : Program) (c : Query M) (v s : Bits M) (r : Num M) :=
  ∀ i, below i r → ∃ d, chosen s i d ∧ fits a c v i d

def best (a : Program) (c : Query M) (s : Bits M) (i : Num M) :=
  ∀ v, Present v → valid a c v → before a c v s i →
    ∀ d e, graph s i d → fits a c v i e → ¬below e d

def shortest (a : Program) (c : Query M) (s : Bits M) (r : Num M) :=
  (∃ v, Present v ∧ valid a c v ∧ before a c v s r) ∧
  ∀ i, below i r → best a c s i

def viable (a : Program) (c : Query M) (s : Bits M) (r d : Num M) :=
  ∃ v, Present v ∧ valid a c v ∧ before a c v s r ∧ fits a c v r d

variable {C : ColumnDescent.Context M}
structure Params (C : ColumnDescent.Context M) (c : C.D → Query M) : Prop where
  x : C.V (fun z => (c z).X)
  p : C.V (fun z => (c z).p)
  q : C.Tm (fun z => (c z).q)

variable {c : C.D → Query M} {a : Program}

theorem Params.wk (h : Params C c) : Params C.more (fun z => c z.1) :=
  ⟨h.x.wk,h.p.wk,h.q.wk⟩

theorem Params.ext (h : Params C c) : Params (extend C) (fun z => c z.1) :=
  ⟨valueExt h.x,valueExt h.p,termExt h.q⟩

theorem validAr {v} (h : Params C c) (u : C.V v) :
    C.Ar (fun z => valid a (c z) (v z)) :=
  runAr a h.x h.p u h.q (ColumnDescent.Context.Tm.zero _)

theorem fitsAr {v i d} (h : Params C c) (u : C.V v) (r : C.Tm i) (w : C.Tm d) :
    C.Ar (fun z => fits a (c z) (v z) (i z) (d z)) := by
  have x := h.x
  have p := h.p
  unfold fits
  repeat' with_reducible (first | apply sampleAr | col_atom)

theorem chosenAr {s i d} (r : C.V s) (u : C.Tm i) (t : C.Tm d) :
    C.Ar (fun z => chosen (s z) (i z) (d z)) := by
  unfold chosen
  repeat' with_reducible (first | apply graphAr | col_atom)

theorem beforeAr {v s r} (h : Params C c) (u : C.V v) (w : C.V s) (k : C.Tm r) :
    C.Ar (fun z => before a (c z) (v z) (s z) (r z)) := by
  unfold before
  repeat' with_reducible (first | apply fitsAr h.wk.wk | apply chosenAr | col_atom)

theorem bestPi {s i} (h : Params C c) (u : C.V s) (r : C.Tm i) :
    Univ C 1 (fun z => best a (c z) (s z) (i z)) := by
  unfold best
  apply Proj.every
  apply Proj.ar
  repeat' with_reducible (first
    | apply validAr h.ext
    | apply beforeAr h.ext
    | apply fitsAr h.ext.wk.wk
    | apply graphAr
    | rc_atom)

theorem shortestSigma (hm : Theory.Models M (theory n)) {s r}
    (h : Params C c) (u : C.V s) (t : C.Tm r) :
    Exist C 2 (fun z => shortest a (c z) (s z) (r z)) := by
  unfold shortest
  apply Proj.both
  · apply Proj.set
    apply Proj.ar
    exact (validAr h.ext (newest _)).and (beforeAr h.ext (newest _) (valueExt u) (termExt t))
  · apply Proj.turn (b:=true)
    apply Proj.all hm
    apply Proj.imp
    · apply Proj.ar; col_arith
    exact bestPi h.wk u.wk (ColumnDescent.Context.Tm.last _)

theorem viableSigma {s r d} (h : Params C c) (u : C.V s) (t : C.Tm r) (w : C.Tm d) :
    Exist C 1 (fun z => viable a (c z) (s z) (r z) (d z)) := by
  unfold viable
  apply Proj.set
  apply Proj.ar
  exact (validAr h.ext (newest _)).and ((beforeAr h.ext (newest _) (valueExt u) (termExt t)).and
    (fitsAr h.ext (newest _) (termExt t) (termExt w)))

variable {q : Query M} {v s : Bits M} {i d : Num M}

theorem fits_total (hm : Theory.Models M (theory n)) (a : Program) (q : Query M) (v : Bits M)
    (i : Num M) : ∃ d, fits a q v i d := by
  obtain ⟨t,h⟩ := sample_total hm q.X q.p v a i
  by_cases e : v i
  · exact ⟨_,zero M,t,rfl,iff_of_true rfl e,h⟩
  have nz : ∀ j : Num M, succ j ≠ zero M := hm _ .nonzero
  exact ⟨_,succ (zero M),t,rfl,iff_of_false (nz _) e,h⟩

theorem chosen.unique {d e} (x : chosen s i d) (y : chosen s i e) : d=e := y.2 _ x.1

theorem before.mono (hm : Theory.Models M (theory n)) {i j}
    (r : before a q v s j) (h : below i j) : before a q v s i :=
  fun _ e => r _ (FragmentPairing.below_trans hm e h)

theorem before.change {r t} (b : before a q v s r)
    (eq : ∀ i, below i r → ∀ d, graph s i d ↔ graph t i d) : before a q v t r := by
  intro i ir
  obtain ⟨d,⟨w,f⟩,u⟩ := b i ir
  exact ⟨d,⟨(eq i ir _).mp w,fun j m => f j ((eq i ir _).mpr m)⟩,u⟩

end Search

end BMSBounds.Ramified

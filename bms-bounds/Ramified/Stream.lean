import Ramified.Optimal

/-! Collect the compatible optimal digits by a single Σ¹₂ instance. -/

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

def trim (s : Bits M) := ∀ i, s i → ∃ j k, i=pair j k
def digit (a : Program) (c : Query M) (i d : Num M) :=
  ∃ s, Present s ∧ shortest a c s (succ i) ∧ graph s i d

structure Stream (a : Program) (c : Query M) (s : Bits M) : Prop where
  present : Present s
  clean : trim s
  read : ∀ i d, graph s i d ↔ digit a c i d
  optimal : ∀ i, ∃ t, Present t ∧ shortest a c t i

theorem trimmed_equal {s t : Bits M} (hs : trim s) (ht : trim t)
    (eq : ∀ i d, graph s i d ↔ graph t i d) : s=t := by
  funext z
  apply propext
  constructor
  · intro h
    obtain ⟨i,d,rfl⟩ := hs _ h
    exact (eq _ _).mp h
  · intro h
    obtain ⟨i,d,rfl⟩ := ht _ h
    exact (eq _ _).mpr h

theorem running (hm : Theory.Models M (theory n)) (hn : 2 ≤ n) (cx : Present c.X)
    (cp : Present c.p) (ok : ∃ v, Present v ∧ valid a c v) :
    ∃ s, Stream a c s := by
  obtain ⟨C,⟨x⟩,u,w,_,_,k,_⟩ := room c.q c.q c.q cx cp cp cp
  have h : Params C (fun _ => c) := ⟨u,w,k⟩
  let P (z : Num M) := ∃ i d, z=pair i d ∧ digit a c i d
  have ar : Exist C.more 2 (fun z => P z.2) := by
    unfold P digit
    apply Proj.num hm
    apply Proj.num hm
    apply Proj.both
    · apply Proj.ar; col_arith
    apply Proj.set
    apply Proj.both
    · apply shortestSigma hm h.wk.wk.wk.ext (newest _)
      repeat' with_reducible rc_atom
    apply Proj.ar
    apply graphAr (newest _)
    all_goals repeat' with_reducible rc_atom
  obtain ⟨S,r⟩ := Proj.collect hm hn ar x
  refine ⟨_,⟨S,rfl⟩,?_,?_,optimal hm hn cx cp ok⟩
  · intro z hz
    obtain ⟨i,d,e,_⟩ := (r z).mp hz
    exact ⟨i,d,e⟩
  · intro i d
    refine (r _).trans ⟨?_,fun p => ⟨i,d,rfl,p⟩⟩
    rintro ⟨j,b,e,h⟩
    obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm e
    exact h

namespace Stream
variable (p : Stream a c s)
include p

theorem same (hm : Theory.Models M (theory n)) (pt : Present t) (b : shortest a c t r) :
    Same s t r := by
  intro i ir d
  rw [p.read]
  constructor
  · rintro ⟨z,pz,hz,q⟩
    exact (agree hm pz pt hz b (at_succ hm _) ir d).mp q
  · intro q
    obtain ⟨z,pz,hz⟩ := p.optimal (succ i)
    exact ⟨z,pz,hz,(agree hm pz pt hz b (at_succ hm _) ir d).mpr q⟩

theorem initial (hm : Theory.Models M (theory n)) (r : Num M) : shortest a c s r := by
  obtain ⟨t,pt,b⟩ := p.optimal r
  have eq := (p.same hm pt b).flip
  obtain ⟨v,pv,ok,k⟩ := b.1
  exact ⟨⟨v,pv,ok,k.change eq⟩,fun i ir => (b.2 i ir).move (eq.restrict hm ir) (eq i ir)⟩

theorem total (hm : Theory.Models M (theory n)) (i : Num M) :
    ∃ d, chosen s i d := by
  obtain ⟨_,_,_,r⟩ := (p.initial hm (succ i)).1
  obtain ⟨d,w,_⟩ := r i (at_succ hm _)
  exact ⟨d,w⟩

theorem digits (hm : Theory.Models M (theory n)) :
    ∃ (e d : Num M → Num M), ∀ i, chosen s i (pair (e i) (d i)) := by
  have ex (i : Num M) : ∃ e d, chosen s i (pair e d) := by
    obtain ⟨_,_,_,r⟩ := (p.initial hm (succ i)).1
    obtain ⟨_,w,e,d,rfl,_⟩ := r i (at_succ hm i)
    exact ⟨e,d,w⟩
  choose e d sel using ex
  exact ⟨e,d,sel⟩

omit p in
theorem decode (p : Stream a c s) (hm : Theory.Models M (theory n))
    (e d : Num M → Num M) (sel : ∀ i, chosen s i (pair (e i) (d i))) :
    Present (fun i => e i = zero M) := by
  obtain ⟨S,rfl⟩ := p.present
  obtain ⟨C,⟨x⟩,u,_⟩ := parameters S S (zero M) (zero M) (zero M) (zero M)
  obtain ⟨V,r⟩ := ColumnDescent.Context.line (C:=C) hm x
    (fun i => ∃ t, graph (bits S) i (pair (zero M) t)) (by unfold graph; col_arith)
  refine ⟨V,funext fun i => propext ((r i).trans ⟨?_,?_⟩)⟩
  · rintro ⟨j,b⟩
    exact (FragmentPairing.injective hm ((sel i).2 _ b)).1.symm
  · intro eq
    exact ⟨d i,by rw [←eq]; exact (sel i).1⟩

end Stream
end Search

end BMSBounds.Ramified

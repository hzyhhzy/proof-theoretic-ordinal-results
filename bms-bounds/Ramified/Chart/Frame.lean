import Ramified.Chart.Tables

/-! Coded frames over the ambient numbers. Each position carries a sequence of reals. -/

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

structure Frame (M : Structure.{0,0,0,0} sig) where
  field : Bits M
  order : Bits M
  data : Bits M

namespace Frame
variable {L : Frame M}

def Internal (L : Frame M) := Present L.field ∧ Present L.order ∧ Present L.data
def lt (L : Frame M) (i j : Num M) := L.field i ∧ L.field j ∧ graph L.order i j
def entry (L : Frame M) (i j : Num M) := part (part L.data i) j
def domain (L : Frame M) (a : Num M) : Domain M :=
  fun x => ∃ i j, L.lt i a ∧ L.entry i j=x
def all (L : Frame M) : Domain M := fun x => ∃ i j, L.field i ∧ L.entry i j=x

def dump (L : Frame M) := mix L.field (mix L.order L.data)
def read (s : Bits M) : Frame M := ⟨fst s,fst (snd s),snd (snd s)⟩

theorem read_dump (hm : Theory.Models M (theory n)) (L : Frame M) : read L.dump=L := by
  simp only [read,dump,fst_mix hm,snd_mix hm]

theorem Internal.dump (hm : Theory.Models M (theory n)) (p : L.Internal) :
    Present L.dump := present_mix hm p.1 (present_mix hm p.2.1 p.2.2)

theorem Internal.entry (hm : Theory.Models M (theory n)) (p : L.Internal) (i j) :
    Present (L.entry i j) := (p.2.2.part hm _).part hm _

theorem domain_all {a x} (p : L.domain a x) : L.all x := by
  obtain ⟨i,j,q,e⟩ := p
  exact ⟨i,j,q.1,e⟩

end Frame

structure Symbols (C : ColumnDescent.Context M) (L : C.D → Frame M) : Prop where
  field : C.V (fun z => (L z).field)
  order : C.V (fun z => (L z).order)
  data : C.V (fun z => (L z).data)

namespace Symbols
variable {L : C.D → Frame M}

theorem wk (p : Symbols C L) : Symbols C.more (fun z => L z.1) :=
  ⟨p.field.wk,p.order.wk,p.data.wk⟩

theorem ext (p : Symbols C L) : Symbols (extend C) (fun z => L z.1) :=
  ⟨valueExt p.field,valueExt p.order,valueExt p.data⟩

theorem lt {i j} (p : Symbols C L) (u : C.Tm i) (v : C.Tm j) :
    C.Ar (fun z => (L z).lt (i z) (j z)) :=
  (p.field.atTm u).and ((p.field.atTm v).and (graphAr p.order u v))

theorem on {i} (p : Symbols C L) (u : C.Tm i) :
    C.Ar (fun z => (L z).field (i z)) := p.field.atTm u

theorem entry {i j} (p : Symbols C L) (u : C.Tm i) (v : C.Tm j) :
    C.V (fun z => (L z).entry (i z) (j z)) := (p.data.part u).part v

theorem read {s} (u : C.V s) : Symbols C (fun z => Frame.read (s z)) :=
  ⟨fstV u,fstV (sndV u),sndV (sndV u)⟩

theorem ofDump (hm : Theory.Models M (theory n)) {W : Frame M}
    (u : C.V (fun _ => W.dump)) : Symbols C (fun _ => W) := by
  have r := read u
  simp only [Frame.read_dump hm] at r
  exact r

theorem drop {u : C.more.D → Frame M} (no : ∀ v, u v=u (v.1,zero M))
    (s : Symbols C (fun z => u (z,zero M))) : Symbols C.more u := by
  have eq : (fun v : C.more.D => u (v.1,zero M)) = u := funext (fun z => (no z).symm)
  rw [←eq]; exact s.wk

theorem dropSet {u : (extend C).D → Frame M} (no : ∀ v y, u v=u (v.1,y))
    (s : ∀ y, Symbols C (fun z => u (z,y))) : Symbols (extend C) u := by
  obtain ⟨Y⟩ := M.nonempty S
  have eq : (fun v : (extend C).D => u (v.1,Y)) = u := funext (fun z => (no z Y).symm)
  rw [←eq]; exact (s Y).ext

end Symbols

macro "frame_atom" : tactic => `(tactic| first
  | assumption
  | apply Symbols.lt
  | apply Symbols.on
  | apply Symbols.entry
  | refine Symbols.drop (fun _ => rfl) ?_
  | refine Symbols.dropSet (fun _ _ => rfl) (fun _ => ?_)
  | tab_atom)
macro "frame_arith" : tactic => `(tactic| repeat' with_reducible frame_atom)

variable {L K : Frame M} {X F G : Bits M}

theorem oneFrame (hm : Theory.Models M (theory n)) (p : L.Internal)
    (x : Present X) (f : Present F) (g : Present G) (a b c : Num M) :
    ∃ C : ColumnDescent.Context M, Nonempty C.D ∧ Symbols C (fun _ => L) ∧
      C.V (fun _ => X) ∧ C.V (fun _ => F) ∧ C.V (fun _ => G) ∧
      C.Tm (fun _ => a) ∧ C.Tm (fun _ => b) ∧ C.Tm (fun _ => c) := by
  obtain ⟨C,d,u,t⟩ := room a b c (p.dump hm) x f g
  exact ⟨C,d,Symbols.ofDump hm u,t⟩

theorem twoFrames (hm : Theory.Models M (theory n)) (p : L.Internal) (q : K.Internal)
    (x : Present X) (f : Present F) (a b c : Num M) :
    ∃ C : ColumnDescent.Context M, Nonempty C.D ∧ Symbols C (fun _ => L) ∧
      Symbols C (fun _ => K) ∧ C.V (fun _ => X) ∧ C.V (fun _ => F) ∧
      C.Tm (fun _ => a) ∧ C.Tm (fun _ => b) ∧ C.Tm (fun _ => c) := by
  obtain ⟨C,d,u,v,t⟩ := room a b c (p.dump hm) (q.dump hm) x f
  exact ⟨C,d,Symbols.ofDump hm u,Symbols.ofDump hm v,t⟩

end BMSBounds.Ramified.Chart

import RelativeChains.Ledger

/-! External syntax and correctness of its coded evaluations. There is
no statement of induction through a nonstandard program. -/

namespace BMSBounds.RelativeChains
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

inductive Program where
  | input
  | op : Op → Program → Program → Program

namespace Program

def code (M : Structure.{0,0,0,0} sig) : Program → Num M
  | .input => zero M
  | .op g a b => g.node (code M a) (code M b)

def run (X p v : Bits M) : Program → Graph M
  | .input => Eq
  | .op g a b => g.eval X p v (run X p v a) (run X p v b)

theorem read (hm : Theory.Models M (theory n)) {X p v F D : Bits M}
    (ok : Checked X p v F D) (a : Program) {i} (mark : part F i (a.code M)) :
    graph (part D i) = run X p v a := by
  have nz : ∀ j : Num M, succ j ≠ zero M := hm _ .nonzero
  induction a generalizing i with
  | input =>
    rcases ok _ _ mark with ⟨_,eq⟩ | ⟨g,l,r,_,_,e,_⟩
    · exact funext fun q => funext fun y => propext (eq q y)
    · exact (nz _ e.symm).elim
  | op g a b ia ib =>
    rcases ok _ _ mark with ⟨e,_⟩ | ⟨g',l,r,j,k,e,hj,hk,eq⟩
    · exact (nz _ e).elim
    obtain ⟨rfl,rfl,rfl⟩ := Op.node_inj hm e
    rw [ia hj,ib hk] at eq
    exact funext fun q => funext fun y => propext (eq q y)

theorem sound (hm : Theory.Models M (theory n)) {X p v F D : Bits M} (a : Program)
    (ok : Cert X p v F D (a.code M)) :
    graph (part D (zero M)) = run X p v a :=
  a.read hm ok.1 ok.2

theorem available (hm : Theory.Models M (theory n)) {A X p v : Bits M}
    (h : Closed A) (cx : owns A X) (cp : owns A p) (cv : owns A v) (a : Program) :
    ∃ F D, owns A F ∧ owns A D ∧ Cert X p v F D (a.code M) := by
  induction a with
  | input => exact base hm h X p v
  | op g a b ih jh =>
    obtain ⟨F,D,af,ad,x⟩ := ih
    obtain ⟨G,E,ag,ae,y⟩ := jh
    exact assemble hm h cx cp cv g af ad x ag ae y

end Program

/-- Three independent set arguments and the packed number assignment. -/
structure Inputs (M : Structure.{0,0,0,0} sig) (D : Type) where
  X : D → Bits M
  p : D → Bits M
  v : D → Bits M
  q : D → Num M

namespace Inputs
variable {D : Type} {I : Inputs M D}

def bind (I : Inputs M D) : Inputs M (D × Num M) where
  X t := I.X t.1
  p t := I.p t.1
  v t := I.v t.1
  q t := pair (I.q t.1) t.2

def Computes (I : Inputs M D) (f : D → Num M) : Prop :=
  ∃ a : Program, ∀ d y, a.run (I.X d) (I.p d) (I.v d) (I.q d) y ↔ y = f d

def Decides (I : Inputs M D) (P : D → Prop) : Prop :=
  ∃ a : Program, ∀ d y, a.run (I.X d) (I.p d) (I.v d) (I.q d) y ↔ P d

def Source (I : Inputs M D) (R : D → Bits M) : Prop := R=I.X ∨ R=I.p ∨ R=I.v

variable {f g : D → Num M} {P Q : D → Prop}

theorem Computes.input (I : Inputs M D) : I.Computes I.q :=
  ⟨.input,fun _ _ => eq_comm⟩

theorem Computes.last (hm : Theory.Models M (theory n)) (I : Inputs M D) :
    I.bind.Computes Prod.snd := by
  refine ⟨.op .last .input .input,fun d y => ?_⟩
  exact ⟨fun ⟨_,e⟩ => (FragmentPairing.injective hm e).2.symm,fun e => ⟨I.q d.1,by rw [e]; rfl⟩⟩

theorem Computes.wk (hm : Theory.Models M (theory n)) (hf : I.Computes f) :
    I.bind.Computes (fun d => f d.1) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨.op .shift a .input,fun d y => ?_⟩
  change (∃ i j, pair (I.q d.1) d.2 = pair i j ∧
    a.run (I.X d.1) (I.p d.1) (I.v d.1) i y) ↔ _
  constructor
  · rintro ⟨i,_,e,u⟩
    rw [← (FragmentPairing.injective hm e).1] at u
    exact (ha d.1 y).mp u
  · exact fun e => ⟨_,_,rfl,(ha d.1 y).mpr e⟩

theorem Source.wk {R : D → Bits M} (hr : I.Source R) :
    I.bind.Source (fun d => R d.1) := by
  rcases hr with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem Computes.zero (I : Inputs M D) : I.Computes (fun _ => DiagramColumns.zero M) :=
  ⟨.op .z .input .input,fun _ _ => Iff.rfl⟩

theorem Computes.succ (a : I.Computes f) : I.Computes (fun d => DiagramColumns.succ (f d)) := by
  obtain ⟨a,h⟩ := a
  refine ⟨.op .next a .input,fun d y => ?_⟩
  simp only [Program.run,Op.eval,h,exists_eq_left]

theorem Computes.add (a : I.Computes f) (b : I.Computes g) :
    I.Computes (fun d => DiagramPairing.add (f d) (g d)) := by
  obtain ⟨a,h⟩ := a
  obtain ⟨b,k⟩ := b
  refine ⟨.op .add a b,fun d y => ?_⟩
  simp [Program.run,Op.eval,h,k]

theorem Computes.times (a : I.Computes f) (b : I.Computes g) :
    I.Computes (fun d => mul (f d) (g d)) := by
  obtain ⟨a,h⟩ := a
  obtain ⟨b,k⟩ := b
  refine ⟨.op .times a b,fun d y => ?_⟩
  simp [Program.run,Op.eval,h,k]

theorem Decides.equal (a : I.Computes f) (b : I.Computes g) :
    I.Decides (fun d => f d = g d) := by
  obtain ⟨a,h⟩ := a
  obtain ⟨b,k⟩ := b
  refine ⟨.op .eq a b,fun d y => ?_⟩
  simp [Program.run,Op.eval,h,k]

theorem Decides.mem {R} (a : I.Computes f) (hr : I.Source R) :
    I.Decides (fun d => R d (f d)) := by
  obtain ⟨a,h⟩ := a
  rcases hr with rfl | rfl | rfl
  · exact ⟨.op .oracle a .input,fun d y => by simp [Program.run,Op.eval,h]⟩
  · exact ⟨.op .param a .input,fun d y => by simp [Program.run,Op.eval,h]⟩
  · exact ⟨.op .witness a .input,fun d y => by simp [Program.run,Op.eval,h]⟩

theorem Decides.congr (a : I.Decides P) (e : ∀ d, P d ↔ Q d) : I.Decides Q := by
  obtain ⟨a,h⟩ := a
  exact ⟨a,fun d y => (h d y).trans (e d)⟩

theorem Decides.truth (I : Inputs M D) : I.Decides (fun _ => True) :=
  (Decides.equal (Computes.input I) (Computes.input I)).congr fun _ => iff_true_intro rfl

theorem Decides.and (a : I.Decides P) (b : I.Decides Q) :
    I.Decides (fun d => P d ∧ Q d) := by
  obtain ⟨a,h⟩ := a
  obtain ⟨b,k⟩ := b
  exact ⟨.op .con a b,fun d y => and_congr (h d y) (k d y)⟩

theorem Decides.neg (a : I.Decides P) : I.Decides (fun d => ¬P d) := by
  obtain ⟨a,h⟩ := a
  exact ⟨.op .neg a .input,fun d y => not_congr (h d y)⟩

theorem Decides.ex {R : D → Num M → Prop}
    (a : I.bind.Decides (fun z => R z.1 z.2)) : I.Decides (fun d => ∃ i, R d i) := by
  obtain ⟨a,h⟩ := a
  exact ⟨.op .ex a .input,fun d y => exists_congr fun i => h (d,i) y⟩

end Inputs

end BMSBounds.RelativeChains

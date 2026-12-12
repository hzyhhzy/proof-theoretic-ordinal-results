import Forest.Rules

/-! Coding a finite stack of labels by one anchor and the index of a
column in it. No canonical representative of a stack is needed. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (eligible Closed)
variable {M : Structure.{0,0,0,0} sig} {n h : Nat}

class Readable (D : Ops M) : Prop where
  valid : ∀ {C : Context M} {a b}, C.Tm a → C.Tm b →
    C.Ar (fun x => D.valid (a x) (b x))
  edge : ∀ {C : Context M} {a b c}, C.Tm a → C.Tm b → C.Tm c →
    C.Ar (fun x => D.edge (a x) (b x) (c x))
  join : ∀ {C : Context M} {a b z}, C.Tm a → C.Tm b → C.Tm z →
    C.Ar (fun x => D.join (a x) (b x) = z x)
  node : ∀ {C : Context M} {a b c z}, C.Tm a → C.Tm b → C.Tm c → C.Tm z →
    C.Ar (fun x => D.node (a x) (b x) (c x) = z x)
  emb : ∀ {C : Context M} {a b c}, C.Tm a → C.Tm b → C.Tm c →
    C.Ar (fun x => D.emb (a x) (b x) (c x))
  idx : ∀ {C : Context M} {a b z}, C.Tm a → C.Tm b → C.Tm z →
    C.Ar (fun x => D.idx (a x) (b x) = z x)
  move : ∀ {C : Context M} {a b z}, C.Tm a → C.Tm b → C.Tm z →
    C.Ar (fun x => D.move (a x) (b x) = z x)
  step : ∀ {C : Context M} {a b c}, C.Tm a → C.Tm b → C.Tm c →
    C.Ar (fun x => D.step (a x) (b x) (c x))
  hole : ∀ {C : Context M} {a b c d e}, C.Tm a → C.Tm b → C.Tm c → C.Tm d → C.Tm e →
    C.Ar (fun x => D.hole (a x) (b x) (c x) (d x) (e x))
  atTime : ∀ {C : Context M} {a b z}, C.Tm a → C.Tm b → C.Tm z →
    C.Ar (fun x => D.atTime (a x) (b x) = z x)

macro "forest_atom" : tactic => `(tactic|
  first
  | apply Readable.valid
  | apply Readable.edge
  | apply Readable.join
  | apply Readable.node
  | apply Readable.emb
  | apply Readable.idx
  | apply Readable.move
  | apply Readable.step
  | apply Readable.hole
  | apply Readable.atTime
  | col_atom)

macro "forest_arith" : tactic => `(tactic| repeat' with_reducible forest_atom)

variable {X : Bits M} {C : Context M} {D : Ops M} {L : Language X h}

/-- Position d is the anchor. A single column of it lists positions below d. -/
noncomputable def label (a : Bits M) (d p i : Num M) : Bits M := by
  classical
  exact if i = d then a else part (part a p) i

@[simp] theorem label_top (a : Bits M) (d p : Num M) : label a d p d = a := by
  classical
  simp [label]

theorem label_before (hm : Theory.Models M (theory n)) {d i : Num M}
    (l : below i d) (a : Bits M) (p : Num M) : label a d p i = part (part a p) i := by
  classical
  have ne : i ≠ d := by
    rintro rfl
    exact FragmentPairing.below_irrefl hm _ l
  simp [label,ne]

def Stack (L : Language X h) (a : Bits M) (d p : Num M) : Prop :=
  L.good a ∧ (∀ i, below i d → L.good (label a d p i)) ∧
  ∀ j, below j (succ d) → ∀ i, below i j → owns (label a d p j) (label a d p i)

/-- A code v at the label occupying position i denotes the earlier part of p. -/
def Slice (a : Bits M) (d p i v : Num M) : Prop :=
  ∀ j, below j i → part (part (label a d p i) v) j = label a d p j

def Along (D : Ops M) (a : Bits M) (d p m q t : Num M) : Prop :=
  D.emb d m t ∧ ∀ i, below i d → ∀ j, D.idx t i = j →
    label a d p i = label a m q j

def Fits (D : Ops M) (L : Language X h) (a : Bits M) (d p e : Num M) (u : Bits M) : Prop :=
  ∀ k i, D.edge e k i → below i d ∧ L.link k (label a d p (succ i)) u

theorem Fits.scoped {a b d p e} (w : Fits D L a d p e b) : Scoped D h d e :=
  fun k i t => ⟨(w k i t).2.1,(w k i t).1⟩

theorem labelAr {a d p i} (u : C.V a) (v : C.Tm d) (w : C.Tm p) (r : C.Tm i) :
    C.V (fun x => label (a x) (d x) (p x) (i x)) := by
  classical
  have b := (u.part w).part r
  have eq := Ar.eq r v
  refine ((eq.wk.and u).or (eq.wk.neg.and b)).congr ?_
  intro x
  by_cases l : i x.1 = d x.1 <;> simp [label,l]

theorem stackAr {a d p} (v : C.V (fun _ => X)) (u : C.V a) (w : C.Tm d) (r : C.Tm p) :
    C.Ar (fun x => Stack L (a x) (d x) (p x)) := by
  unfold Stack
  repeat' with_reducible (first | apply Language.goodAr | apply labelAr | col_atom)

theorem sliceAr {a d p i q} (v : C.V a) (w : C.Tm d) (b : C.Tm p) (l : C.Tm i) (g : C.Tm q) :
    C.Ar (fun x => Slice (a x) (d x) (p x) (i x) (q x)) := by
  unfold Slice
  repeat' with_reducible (first | apply labelAr | col_atom)

variable [Readable D]

theorem alongAr {a d p m q t} (u : C.V a) (v : C.Tm d) (w : C.Tm p)
    (r : C.Tm m) (s : C.Tm q) (z : C.Tm t) :
    C.Ar (fun x => Along D (a x) (d x) (p x) (m x) (q x) (t x)) := by
  unfold Along
  repeat' with_reducible (first | apply labelAr | forest_atom)

theorem fitsAr {a d p e b} (u : C.V (fun _ => X)) (v : C.V a) (w : C.Tm d)
    (r : C.Tm p) (s : C.Tm e) (z : C.V b) :
    C.Ar (fun x => Fits D L (a x) (d x) (p x) (e x) (b x)) := by
  unfold Fits
  repeat' with_reducible (first | apply Language.linkAr | apply labelAr | forest_atom)

end BMSBounds.Forest

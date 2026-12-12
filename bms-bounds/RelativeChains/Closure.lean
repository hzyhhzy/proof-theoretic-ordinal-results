import RelativeChains.Gates

/-! Finite requirements on the columns of a coded model, and their
arithmetic definitions. -/

namespace BMSBounds.RelativeChains
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

def left (i : Num M) := succ (pair (zero M) i)
def right (i : Num M) := succ (pair (succ (zero M)) i)

/-- Stack a root and two independently indexed sets of children. -/
def Stack (r a b d : Bits M) : Prop :=
  ∀ i x, part d i x ↔ (i = zero M ∧ r x) ∨
    (∃ j, i = left j ∧ part a j x) ∨ (∃ j, i = right j ∧ part b j x)

/-- A finite list of arithmetic closure requirements. Quantifiers over
columns in this definition are number quantifiers. -/
def Closed (A : Bits M) :=
  (∀ v i, owns A (part (part A v) i)) ∧
  (∀ v u i, ∃ z, (∀ j, below j i → part (part A z) j = part (part A v) j) ∧
    part (part A z) i = part A u) ∧
  (∀ c, ∃ j, ∀ i, part A j i ↔ i=c) ∧
  (∃ j, ∀ q y, graph (part (part A j) (zero M)) q y ↔ q=y) ∧
  (∀ r a b, ∃ d, Stack (part A r) (part A a) (part A b) (part A d)) ∧
  (∀ g : Op, ∀ x p v a b, ∃ d, ∀ q y,
    graph (part A d) q y ↔ g.eval (part A x) (part A p) (part A v)
      (graph (part A a)) (graph (part A b)) q y)

theorem stackAr {C : Context M} {r a b d} (u : C.V r) (v : C.V a) (w : C.V b) (z : C.V d) :
    C.Ar (fun t => Stack (r t) (a t) (b t) (d t)) := by
  unfold Stack left right part
  col_arith

theorem graphAr {C : Context M} {a q y} (u : C.V a) (v : C.Tm q) (w : C.Tm y) :
    C.Ar (fun t => graph (a t) (q t) (y t)) :=
  u.atTm (v.pair w)

theorem columnAr {C : Context M} {a q y} (u : C.V a) (v : C.Tm q) (w : C.Tm y) :
    C.Ar (fun t => part (a t) (q t) (y t)) :=
  u.atTm (v.pair w)

set_option maxHeartbeats 1800000 in
theorem closedAr {C : Context M} {A} (u : C.V A) : C.Ar (fun t => Closed (A t)) := by
  unfold Closed
  repeat' with_reducible (first
    | apply stackAr
    | apply graphAr
    | apply columnAr
    | apply Op.allAr; intro g
    | apply Op.evalAr
    | col_atom)

namespace Closed
variable {A : Bits M} (h : Closed A)

include h

theorem proj {x} (m : owns A x) (i) : owns A (part x i) := by
  obtain ⟨j,rfl⟩ := m
  exact h.1 j i

theorem append {v u} (mv : owns A v) (mu : owns A u) (i) :
    ∃ z, owns A z ∧ (∀ j, below j i → part z j = part v j) ∧ part z i = u := by
  obtain ⟨p,rfl⟩ := mv
  obtain ⟨q,rfl⟩ := mu
  obtain ⟨z,r⟩ := h.2.1 p q i
  exact ⟨_,⟨z,rfl⟩,r⟩

theorem single (i) : ∃ z, owns A z ∧ ∀ j, z j ↔ j = i := by
  obtain ⟨d,v⟩ := h.2.2.1 i
  exact ⟨_,⟨d,rfl⟩,v⟩

theorem identity : ∃ z, owns A z ∧ ∀ q y, graph (part z (zero M)) q y ↔ q=y := by
  obtain ⟨d,v⟩ := h.2.2.2.1
  exact ⟨_,⟨d,rfl⟩,v⟩

theorem stack {r a b} (cr : owns A r) (ca : owns A a) (cb : owns A b) :
    ∃ d, owns A d ∧ Stack r a b d := by
  obtain ⟨i,rfl⟩ := cr
  obtain ⟨j,rfl⟩ := ca
  obtain ⟨k,rfl⟩ := cb
  obtain ⟨d,v⟩ := h.2.2.2.2.1 i j k
  exact ⟨_,⟨d,rfl⟩,v⟩

theorem step (g : Op) {x p v a b} (cx : owns A x) (cp : owns A p) (cv : owns A v)
    (ca : owns A a) (cb : owns A b) :
    ∃ z, owns A z ∧ ∀ q y, graph z q y ↔ g.eval x p v (graph a) (graph b) q y := by
  obtain ⟨i,rfl⟩ := cx
  obtain ⟨j,rfl⟩ := cp
  obtain ⟨k,rfl⟩ := cv
  obtain ⟨l,rfl⟩ := ca
  obtain ⟨m,rfl⟩ := cb
  obtain ⟨d,w⟩ := h.2.2.2.2.2 g i j k l m
  exact ⟨_,⟨d,rfl⟩,w⟩

end Closed

end BMSBounds.RelativeChains

import ColumnDescent.Reflection
import ColumnDescent.Realization

/-! Encode the positive flags for an internally finite request by numbers.
No access to the old upper block is needed to decode these numbers. -/

namespace BMSBounds.ColumnDescent
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
variable {M : Structure.{0,0,0,0} sig}
open Context (Ar Tm V)
open OrdinalChart (Code)
open DiagramFormula (historyEntry)
open CodedLabelSequences (Level Appends)
variable {X U : Real M} {h n : Nat} {L : Language (bits X) h}
open GraphRow (Tuple EntryValue)
open FragmentTests (ReadsTable)
open Family (Mask)

def counter (X : Bits M) := part X (zero M)
def reader (X : Bits M) := part X (succ (zero M))
def entryBit (X : Bits M) (w i x : Num M) := reader X (pair w (pair i x))
def flag (X : Bits M) (w i : Num M) := entryBit X w i (succ (zero M))

theorem payload (hm : Theory.Models M (theory (n+1))) (P : Real M) :
    ∃ X R : Real M, counter (bits X) = bits P ∧ reader (bits X) = bits R ∧ ReadsTable R := by
  obtain ⟨R,r⟩ := FragmentTests.readsTable hm (FragmentPairing.facts hm).2
  obtain ⟨C,⟨v⟩,p,u,_⟩ := Context.parameters P R (zero M) (zero M) (zero M) (zero M)
  obtain ⟨X,e⟩ := Context.tab₂ (C := C) hm v (fun a b =>
    (a = zero M ∧ bits P b) ∨ (¬a = zero M ∧ bits R b)) (by col_arith)
  refine ⟨X,R,funext (fun i => propext ((e _ _).trans ?_)),
    funext (fun i => propext ((e _ _).trans ?_)),r⟩
  · simp
  · have ne : succ (zero M) ≠ zero M := hm _ .nonzero _
    simp [ne]

theorem entryBit_read {R : Real M} (er : reader (bits X) = bits R)
    (r : ReadsTable R) (w i y) : entryBit (bits X) w i y ↔ EntryValue w i y := by
  unfold entryBit
  rw [er]
  exact r w (pair i y)

theorem entryBitAr {C : Context M} {D w i y}
    (a : C.V D) (u : C.Tm w) (v : C.Tm i) (z : C.Tm y) :
    C.Ar (fun t => entryBit (D t) (w t) (i t) (y t)) :=
  (a.part (Context.Tm.zero C).succ).atTm (u.pair (v.pair z))

theorem flagAr {C : Context M} {D w i}
    (a : C.V D) (u : C.Tm w) (v : C.Tm i) :
    C.Ar (fun t => flag (D t) (w t) (i t)) :=
  entryBitAr a u v (Context.Tm.zero _).succ

/-- Every bounded part of a predicate has a numerical word of bits. -/
theorem flagWord (hm : Theory.Models M (theory (n+1))) {R : Real M}
    (er : reader (bits X) = bits R) (r : ReadsTable R) (P : Real M) (width : Num M) :
    ∃ w, ∀ i, below i width → (flag (bits X) w i ↔ member i P) := by
  obtain ⟨C,⟨v⟩,p,_⟩ := Context.parameters P P width width width width
  obtain ⟨G,g⟩ := Context.tab₂ (C := C) hm v (fun i x =>
    (bits P i ∧ x = succ (zero M)) ∨ (¬ bits P i ∧ x = zero M)) (by col_arith)
  have nz : succ (zero M) ≠ zero M := hm _ .nonzero _
  have fn : FiniteDiagramCode.Functional G width := by
    intro i _
    by_cases hi : bits P i
    · exact ⟨_,(g _ _).mpr (.inl ⟨hi,rfl⟩),fun y hy => by simpa [hi] using (g i y).mp hy⟩
    · exact ⟨_,(g _ _).mpr (.inr ⟨hi,rfl⟩),fun y hy => by simpa [hi] using (g i y).mp hy⟩
  obtain ⟨w,word⟩ := FiniteLabels.codeGraph hm (FragmentPairing.facts hm).2 G width fn
  refine ⟨w,fun i hi => (entryBit_read er r w i _).trans ((word i _).trans ?_)⟩
  rw [and_iff_right hi,g]
  simp [nz,bits]

/-- The four blocks can share one coding convention even when their
widths differ. -/
def flags (X : Bits M) (u v r s : Num M) : Mask M where
  into i j l := flag X u (pair i (pair j l))
  order i j := flag X v (pair i j)
  row i j l := flag X r (pair i (pair j l))
  up j l := flag X s (pair j l)

structure Agrees (m m' : Mask M) (w z H : Num M) : Prop where
  into : ∀ i, below i w → ∀ j, below j z → ∀ l, below l H → (m.into i j l ↔ m'.into i j l)
  order : ∀ i, below i z → ∀ j, below j z → (m.order i j ↔ m'.order i j)
  row : ∀ i, below i z → ∀ j, below j z → ∀ l, below l H → (m.row i j l ↔ m'.row i j l)
  up : ∀ j, below j z → ∀ l, below l H → (m.up j l ↔ m'.up j l)

theorem Agrees.symm {m m' : Mask M} {w z H} (a : Agrees m m' w z H) : Agrees m' m w z H :=
  ⟨fun i hi j hj l hl => (a.into i hi j hj l hl).symm,
    fun i hi j hj => (a.order i hi j hj).symm,fun i hi j hj l hl => (a.row i hi j hj l hl).symm,
    fun j hj l hl => (a.up j hj l hl).symm⟩

theorem queryOfAgrees (hm : Theory.Models M (theory n)) {A : Family M h}
    {m m' : Mask M} {k w z a p} (kh : below k (number M h))
    (matchFlags : Agrees m m' w z (number M h)) (q : A.Query m k w z a p) :
    A.Query m' k w z a p := by
  obtain ⟨v,vv,atoms,up⟩ := q
  refine ⟨v,vv,⟨atoms.total,atoms.eligible,atoms.earlier,?_,?_⟩,?_⟩
  · intro i hi x ex j hj y ey l hl b
    exact atoms.into i hi x ex j hj y ey l hl ((matchFlags.into i hi j hj l hl).mpr b)
  · intro i hi x ex j hj y ey
    have ins := atoms.inside i hi x ex j hj y ey
    exact ⟨fun b => ins.1 ((matchFlags.order i hi j hj).mpr b),
      fun l hl b => ins.2 l hl ((matchFlags.row i hi j hj l hl).mpr b)⟩
  · intro j hj y ey l lk b
    exact up j hj y ey l lk ((matchFlags.up j hj l (FragmentPairing.below_trans hm lk kh)).mpr b)

end BMSBounds.ColumnDescent

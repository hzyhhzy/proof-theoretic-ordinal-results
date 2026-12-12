import ColumnDescent.Mask

/-! Produce a numerical mask using only the ambient row table, order,
two numerical words, and the shared word reader. -/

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

private theorem ltTable (hm : Theory.Models M (theory n)) (W : Code M) :
    ∃ O : Real M, ∀ x y, bits O (pair x y) ↔ W.lt x y := by
  obtain ⟨C,⟨v⟩,f,o,_⟩ := Context.parameters W.field W.order (zero M) (zero M) (zero M) (zero M)
  exact Context.tab₂ (C := C) hm v (fun x y => bits W.field x ∧ bits W.field y ∧
    bits W.order (pair x y)) (by col_arith)

variable {R : Real M}

set_option maxHeartbeats 800000 in
private theorem pairFlags (hm : Theory.Models M (theory (n+1))) (er : reader (bits X) = bits R)
    (r : ReadsTable R) (E : Real M) (w z H f g : Num M) :
    ∃ u, ∀ i, below i w → ∀ j, below j z → ∀ l, below l H →
      (flag (bits X) u (pair i (pair j l)) ↔
        ∃ x y, EntryValue f i x ∧ EntryValue g j y ∧ historyEntry E l x y) := by
  obtain ⟨C,⟨v⟩,d,e,t,q,_⟩ := Context.parameters R E f g w z
  obtain ⟨P,s⟩ := Context.tab₃ (C := C) hm v (fun i j l =>
    ∃ x y, bits R (pair f (pair i x)) ∧ bits R (pair g (pair j y)) ∧
      bits E (pair l (pair x y))) (by col_arith)
  obtain ⟨u,p⟩ := flagWord hm er r P (pair w (pair z H))
  refine ⟨u,fun i hi j hj l hl => (p _ (FragmentPairing.pair_below hm hi
    (FragmentPairing.pair_below hm hj hl))).trans ((s i j l).trans ?_)⟩
  exact exists_congr (fun x => exists_congr (fun y =>
    and_congr (r f (pair i x)) (and_congr (r g (pair j y)) Iff.rfl)))

set_option maxHeartbeats 800000 in
private theorem orderFlags (hm : Theory.Models M (theory (n+1))) (er : reader (bits X) = bits R)
    (r : ReadsTable R) (W : Code M) (z g : Num M) :
    ∃ u, ∀ i, below i z → ∀ j, below j z → (flag (bits X) u (pair i j) ↔
      ∃ x y, EntryValue g i x ∧ EntryValue g j y ∧ W.lt x y) := by
  obtain ⟨O,o⟩ := ltTable hm W
  obtain ⟨C,⟨v⟩,d,e,t,_⟩ := Context.parameters R O g z z z
  obtain ⟨P,s⟩ := Context.tab₂ (C := C) hm v (fun i j =>
    ∃ x y, bits R (pair g (pair i x)) ∧ bits R (pair g (pair j y)) ∧
      bits O (pair x y)) (by col_arith)
  obtain ⟨u,p⟩ := flagWord hm er r P (pair z z)
  refine ⟨u,fun i hi j hj => (p _ (FragmentPairing.pair_below hm hi hj)).trans ((s i j).trans ?_)⟩
  exact exists_congr (fun x => exists_congr (fun y =>
    and_congr (r g (pair i x)) (and_congr (r g (pair j y)) (o x y))))

private theorem upFlags (hm : Theory.Models M (theory (n+1))) (er : reader (bits X) = bits R)
    (r : ReadsTable R) (E : Real M) (z H b g : Num M) :
    ∃ u, ∀ j, below j z → ∀ l, below l H → (flag (bits X) u (pair j l) ↔
      ∃ y, EntryValue g j y ∧ historyEntry E l y b) := by
  obtain ⟨C,⟨v⟩,d,e,t,q,_⟩ := Context.parameters R E g b z H
  obtain ⟨P,s⟩ := Context.tab₂ (C := C) hm v (fun j l =>
    ∃ y, bits R (pair g (pair j y)) ∧ bits E (pair l (pair y b))) (by col_arith)
  obtain ⟨u,p⟩ := flagWord hm er r P (pair z H)
  refine ⟨u,fun j hj l hl => (p _ (FragmentPairing.pair_below hm hj hl)).trans ((s j l).trans ?_)⟩
  exact exists_congr (fun y => and_congr (r g (pair j y)) Iff.rfl)

theorem encode (hm : Theory.Models M (theory (n+1))) (er : reader (bits X) = bits R)
    (r : ReadsTable R) (A : Family M h) (w z b f g : Num M) :
    ∃ u v y s, Agrees (flags (bits X) u v y s) (A.mask b f g) w z (number M h) := by
  obtain ⟨u,hu⟩ := pairFlags hm er r A.E w z (number M h) f g
  obtain ⟨v,hv⟩ := orderFlags hm er r A.W z g
  obtain ⟨y,hy⟩ := pairFlags hm er r A.E z z (number M h) g g
  obtain ⟨s,hs⟩ := upFlags hm er r A.E z (number M h) b g
  exact ⟨u,v,y,s,hu,hv,hy,hs⟩

#print axioms encode
end BMSBounds.ColumnDescent

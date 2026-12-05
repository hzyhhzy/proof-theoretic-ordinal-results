import FragmentBlocks
import PositiveTransfer

/-! An accepted numerical certificate transfers the entire bounded
representation to a strictly smaller point in the same chart. -/
namespace BMSBounds.FragmentTransfer
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real below column member zero succ)
open DiagramFormula (historyEntry)
open GraphRow (EntryValue)
open CertificateSyntax (Seen Trace Accepted Conclusion fact Beta)
open CertificateRuntime (State)
variable {M : Structure.{0,0,0,0} sig} {level : Nat}

theorem traceSound (hM : Theory.Models M (theory (level+1))) (st : State M) {n p : Num M}
    (trace : Trace st.h st.w st.bits n p) : ∀ item, Seen p n item → st.TrueItem item :=
  PositiveTransfer.traceSound hM st (FragmentBlocks.reflectsBlocks hM st) trace

theorem acceptedSound (hM : Theory.Models M (theory (level+1))) (st : State M) {w' bits' : Num M}
    (ok : Accepted st.h st.w st.bits w' bits') :
    ∃ d g, st.W.lt d st.b ∧ CertificateRank.Rep st.W st.E st.h w' bits' g d :=
  PositiveTransfer.acceptedSound hM st (FragmentBlocks.reflectsBlocks hM st) ok

/-- Local decrease without supplying an interpretation of certificate labels.
The valuation of every symbolic address is constructed in the given model. -/
theorem transfer (hM : Theory.Models M (theory (level+1))) {W : OrdinalChart.Code M} (wo : OrdinalChart.IsWellOrder W)
    {o E : Real M} {t h w bits f b w' bits' : Num M}
    (ord : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y)
    (rows : DiagramRecursion.RowsOn W t o E)
    (rep : CertificateRank.Rep W E h w bits f b) (ok : Accepted h w bits w' bits') :
    ∃ d g, W.lt d b ∧ CertificateRank.Rep W E h w' bits' g d :=
  PositiveTransfer.transfer hM wo (.ofCanonical wo ord rows)
    (fun bf edge low high starts => FragmentBlocks.reflect hM wo ord rows bf edge low high starts) rep ok

/-- One chart and one standard finite clique initialize every forward mask
of this width, while transfer handles all internally accepted descendants. -/
theorem fixedWidthChart (hM : Theory.Models M (theory (level+1))) {h t : Nat}
    {W : OrdinalChart.Code M} (wo : OrdinalChart.IsWellOrder W) {o E : Real M} {height b : Num M}
    (ord : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y) (rows : DiagramRecursion.RowsOn W height o E)
    (ys : Fin (t+1) → Num M) (bf : member b W.field) (bounded : ∀ i, W.lt (ys i) b)
    (inc : ∀ i j, i<j → W.lt (ys i) (ys j))
    (clique : ∀ k, below k (FormalEndpoint.number M h) → ∀ i j, i<j → historyEntry E k (ys i) (ys j)) :
    FixedWidthDiagramChart h t M :=
  PositiveTransfer.fixedWidthChart hM wo (.ofCanonical wo ord rows)
    (fun bf edge low high starts => FragmentBlocks.reflect hM wo ord rows bf edge low high starts) ys bf bounded inc clique

private theorem lowerRow (hM : Theory.Models M (theory level)) {W : OrdinalChart.Code M}
    (wo : OrdinalChart.IsWellOrder W) {o E : Real M} {height k l a b : Num M}
    (order : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y)
    (rows : DiagramRecursion.RowsOn W height o E) (bf : member b W.field)
    (edge : historyEntry E k a b) (lk : below l k) : historyEntry E l a b := by
  obtain ⟨ab,kh,copy⟩ := (SegmentRows.reflection wo order rows bf).mp edge
  refine (SegmentRows.reflection wo order rows bf).mpr ⟨ab,FragmentTrace.below_trans hM lk kh,?_⟩
  intro n f src
  obtain ⟨g,c⟩ := copy n f src
  exact ⟨g,c.boundary (fun _ jl => FragmentTrace.below_trans hM jl lk)
    (fun _ _ _ _ _ _ e => e) (fun _ _ _ _ e => e)⟩

/-- At positive matrix height, only the adjacent edges in the highest row
are needed. The indices of the labels form a standard finite list; each
label is an unrestricted number in the fragment model. -/
theorem fixedWidthChart_of_adjacent (hM : Theory.Models M (theory (level+1))) {h t : Nat}
    {W : OrdinalChart.Code M} (wo : OrdinalChart.IsWellOrder W) {o E : Real M} {height b : Num M}
    (ord : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y) (rows : DiagramRecursion.RowsOn W height o E)
    (ys : Fin (t+1) → Num M) (bf : member b W.field) (bounded : ∀ i, W.lt (ys i) b)
    (adj : ∀ i : Fin t, historyEntry E (FormalEndpoint.number M h) (ys i.castSucc) (ys i.succ)) :
    FixedWidthDiagramChart (h+1) t M := by
  have chain (i : Fin (t+1)) : ∀ (j : Nat) (inRange : j<t+1), i.val<j →
      historyEntry E (FormalEndpoint.number M h) (ys i) (ys ⟨j,inRange⟩) := by
    intro j
    induction j with
    | zero => intro _ impossible; omega
    | succ j ih =>
      intro limit ij
      let p : Fin t := ⟨j,by omega⟩
      have step := adj p
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ij) with lt | eq
      · exact SegmentRows.transitive wo ord rows (bounded p.castSucc).1 (bounded p.succ).1
          (ih (by omega) lt) step
      · have same : i=p.castSucc := Fin.ext eq
        exact same ▸ step
  have allEdges (i j : Fin (t+1)) (ij : i<j) := chain i j.val j.isLt ij
  apply fixedWidthChart hM wo ord rows ys bf bounded
  · exact fun i j ij => ((SegmentRows.reflection wo ord rows (bounded j).1).mp (allEdges i j ij)).1
  · intro k kh i j ij
    obtain ⟨l,rfl⟩ := (FiniteLabels.below_number hM k (h+1)).mp kh
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l.isLt) with lt | eq
    · exact lowerRow hM wo ord rows (bounded j).1 (allEdges i j ij) ((FiniteLabels.number_lt hM _ _).mpr lt)
    · rw [eq]; exact allEdges i j ij

#print axioms transfer
#print axioms fixedWidthChart_of_adjacent
end BMSBounds.FragmentTransfer

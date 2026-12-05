import Lower
import Z2BM4.Source.Foundation.BMS.FinitePatternDescent

/-! A fixed diagonal from one finite chain of labels.

The hypotheses concern the label frame and Hunter's finite copying witnesses.
The conclusion concerns the native BM4 diagonal and all its proper expansion
histories. The ordinal comparison uses the existing order on generated BM4
matrices. The accessibility assertion only uses well-foundedness of the label
order. A fragment proof supplying the frame and the chain is a further step.
-/

namespace BMSBounds.Copying

open YesMetaZFC.BMS StabilityFrame
open StabilityFrame.FinitePatternDescent

variable {L : Type} {F : StabilityFrame L} {h : Nat}

/-- Labels for a single actual array, supplied beneath a fixed bound. -/
def representedBelow (G : StabilityFrame L) (a : ValidArray) (bound : L) : Prop :=
  ∃ p : StableRepresentation G.toStabilityRelations a, p.BoundedBy bound

/-- A chain stable at every retained row labels any array of the given height
and length. Physical row bounds are obtained from the original array entries. -/
theorem representedBelow_of_chain {a : ValidArray} (height : HeightDescent.height_l a ≤ h)
    (labels : Fin a.raw.length → L) {bound : L} (top : ∀ i, F.lt (labels i) bound)
    (inc : ∀ i j, i < j → F.lt (labels i) (labels j))
    (edges : ∀ k, k < h → ∀ i j, i < j → F.stableLt k (labels i) (labels j)) :
    representedBelow (cut_l h F) a bound := by
  refine ⟨⟨labels, fun {i j} ij => inc i j ij, ?_⟩, top⟩
  intro k i j edge
  obtain ⟨_, _, entry, _, _⟩ := ancestor_entries_lt edge
  have kh := (row_lt_uniformHeight_of_entry?_eq_some (HeightDescent.uniform_l a) entry).trans_le height
  exact ⟨kh, edges k kh i j (isAncestor_lt edge)⟩

variable (copy : reflects_l (cut_l h F))
    (trans : ∀ {a b c}, F.lt a b → F.lt b c → F.lt a c)
    (rowTrans : ∀ {k a b c}, k < h → F.stableLt k a b → F.stableLt k b c → F.stableLt k a c)

include copy trans rowTrans

/-- Transport an actual representation through a nonempty finite descent.
Both the label bound and the new representation are obtained from copying. -/
theorem descend {a b : GeneratedArray} (path : GeneratedStrictDescent a b) {bound : L}
    (represented : representedBelow (cut_l h F) b.val bound) :
    ∃ lower, F.lt lower bound ∧ representedBelow (cut_l h F) a.val lower := by
  have single {x y : GeneratedArray} (step : GeneratedStep x y) {c : L}
      (labels : representedBelow (cut_l h F) y.val c) :
      ∃ d, F.lt d c ∧ representedBelow (cut_l h F) x.val d := by
    obtain ⟨p, hp⟩ := labels
    obtain ⟨⟨index, eq⟩, ne⟩ := step
    rw [eq] at ne ⊢
    exact expands_l copy trans rowTrans index p hp ne
  induction path generalizing bound with
  | single step => exact single step represented
  | tail _ step ih =>
    obtain ⟨middle, lt, hm⟩ := single step represented
    obtain ⟨lower, lt', ha⟩ := ih hm
    exact ⟨lower, trans lt' lt, ha⟩

local instance : IsWellOrder GeneratedArray GeneratedStrictDescent where
  wf := Z2BM4.bm4WellOrdered.wellFounded
  trichotomous x y f g := (Z2BM4.bm4WellOrdered.trichotomy x y).resolve_right (fun s => s.elim f g)

/-- The rank of the actual generated matrix is bounded by the position of its
label bound. This is quantitative even when both ambient relations are known
to be well-founded. -/
theorem rank_le_of_represented [IsWellOrder L F.lt] {a : GeneratedArray} {bound : L}
    (represented : representedBelow (cut_l h F) a.val bound) :
    matrixRank a ≤ Ordinal.typein F.lt bound := by
  induction bound using F.lt_wellFounded.induction generalizing a with
  | h bound ih =>
    apply le_of_not_gt
    intro small
    obtain ⟨x, eq⟩ := Ordinal.typein_surj GeneratedStrictDescent
      (lt_trans small (Ordinal.typein_lt_type GeneratedStrictDescent a))
    have below : GeneratedStrictDescent x a :=
      (Ordinal.typein_lt_typein _).mp (eq ▸ small)
    obtain ⟨lower, lt, p⟩ := descend copy trans rowTrans below represented
    have impossible := (ih lower lt p).trans_lt ((Ordinal.typein_lt_typein F.lt).mpr lt)
    exact (lt_irrefl (Ordinal.typein F.lt bound)) (eq ▸ impossible)

/-- One external chain of t+1 labels suffices for the whole diagonal of that
length. No supply of chains uniform in t is assumed. -/
theorem diagonal_accessible_and_rank_le [IsWellOrder L F.lt] (t : Nat)
    (labels : Fin (t+1) → L) {bound : L} (top : ∀ i, F.lt (labels i) bound)
    (inc : ∀ i j, i < j → F.lt (labels i) (labels j))
    (edges : ∀ k, k < h → ∀ i j, i < j → F.stableLt k (labels i) (labels j)) :
    Acc Step (diagonal h t).val ∧ matrixRank (diagonal h t) ≤ Ordinal.typein F.lt bound := by
  have shape : (diagonal h t).val = SeedExpansion.diagonal_l h t := SeedExpansion.expand_l h t
  have size : (diagonal h t).val.raw.length = t+1 := shape ▸ SeedExpansion.length_l h t
  let index := Fin.cast size
  have p := representedBelow_of_chain (F := F) (diagonal_height h t) (fun i => labels (index i))
    (fun i => top (index i)) (fun i j ij => inc (index i) (index j) ij)
    (fun k kh i j ij => edges k kh (index i) (index j) ij)
  obtain ⟨rep, bounded⟩ := p
  exact ⟨LocalDescent.acc_l (expands_l copy trans rowTrans) rep bounded,
    rank_le_of_represented copy trans rowTrans ⟨rep, bounded⟩⟩

omit copy trans rowTrans

/-- Specialization to Goucher's recursively defined rows. For a nonzero
height only the top row of the supplied clique needs to be checked. Copying
is the upstream theorem for these rows on the supplied well-order. -/
theorem diagonal_rank_le_of_row_clique (r : L → L → Prop) [IsWellOrder L r] (k t : Nat)
    (labels : Fin (t+1) → L) (bound : L) (bounded : ∀ i, r (labels i) bound)
    (clique : ∀ i j, i < j →
      Z2BM4.RowReflection.row r IsWellFounded.wf (k+1) k (labels i) (labels j)) :
    Acc Step (diagonal (k+1) t).val ∧
      matrixRank (diagonal (k+1) t) ≤ Ordinal.typein r bound := by
  let wf : WellFounded r := IsWellFounded.wf
  have rt {a b c} (ab : r a b) (bc : r b c) : r a c := _root_.trans ab bc
  let G := Z2BM4.RowReflection.frame r wf rt (k+1)
  letI : IsWellOrder L G.lt := ‹IsWellOrder L r›
  have rc : reflects_l (cut_l (k+1) G) := by
    apply reflects_cut_of_full_l (Z2BM4.RowReflection.expansionReflection r wf rt (k+1))
    exact fun _ _ => ⟨k+1, fun _ edge => ((Z2BM4.RowReflection.row_iff r wf rt _ _ _ _).mp edge).2.1⟩
  apply diagonal_accessible_and_rank_le (F := G) rc (fun ab bc => rt ab bc)
    (fun _ ab bc => Z2BM4.RowReflection.transitive r wf rt ab bc) t labels bounded
  · intro i j ij
    exact ((Z2BM4.RowReflection.row_iff r wf rt _ _ _ _).mp (clique i j ij)).1
  · intro l lh i j ij
    obtain ⟨ab, _, high⟩ := (Z2BM4.RowReflection.row_iff r wf rt _ _ _ _).mp (clique i j ij)
    apply (Z2BM4.RowReflection.row_iff r wf rt _ _ _ _).mpr
    refine ⟨ab, lh, ?_⟩
    intro size tuple fixed below pinned
    obtain ⟨g, c⟩ := high size tuple fixed below pinned
    exact ⟨g, c.below, c.fixes, c.order, c.edges,
      fun m ml => c.boundary m (Nat.lt_of_lt_of_le ml (Nat.le_of_lt_succ lh))⟩

/-- A sufficient condition expressed entirely on the label-order side.
For each standard diagonal length there may be a different recursive order
whose well-ordering is proved by the fragment. The clique is required in
Goucher's actual row relation on that order. Its final point bounds the
labels used on the diagonal. No internal proof about a BM4 cut is required. -/
theorem rowLimit_le_pto_of_label_cliques {n k : Nat}
    (supply : ∀ t : Nat, ∃ p : FragmentPresentation n, ∃ labels : Fin (t+2) → Nat,
      ∀ i j, i < j → Z2BM4.RowReflection.row p.toPresentation.lt
        p.toPresentation.wellFounded (k+1) k (labels i) (labels j)) :
    rowLimit (k+1) ≤ pto n := by
  rw [rowLimit_eq_iSup_diagonal]
  apply Ordinal.iSup_le
  intro t
  obtain ⟨p, labels, edges⟩ := supply t
  let last := Fin.last (t+1)
  have bound (i : Fin (t+1)) : p.toPresentation.lt (labels i.castSucc) (labels last) := by
    have before : i.castSucc < last := i.isLt
    exact ((Z2BM4.RowReflection.row_iff p.toPresentation.lt p.toPresentation.wellFounded
      (fun a b => p.toPresentation.transitive a b) (k+1) k _ _).mp (edges i.castSucc last before)).1
  obtain ⟨_, rank⟩ := diagonal_rank_le_of_row_clique p.toPresentation.lt k t
    (fun i => labels i.castSucc) (labels last) bound (fun i j ij => edges i.castSucc j.castSucc ij)
  exact (Order.succ_le_iff.mpr (rank.trans_lt (Ordinal.typein_lt_type _ _))).trans
    (presentation_le_pto p)

end BMSBounds.Copying

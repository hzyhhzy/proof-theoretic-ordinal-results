import FragmentPairing
import FragmentLifts

/-! A reflection input for BM4 keeps a lower prefix of labels and replaces
an upper block by a block of the same width. Both widths and every label
belong to the model. The image block is one numerical word. -/
namespace BMSBounds.FragmentBlocks
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramFormula (N S NT historyEntry)
open DiagramColumns (Num Real below column member)
open DiagramPairing (add)
open OrdinalChart (Code IsWellOrder)
open GraphRow (Tuple TupleBelow EntryValue)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}
private abbrev bv {B F : SortContext sig} {s} (x : Variable B s) : Term sig B F s := .bvar x
private abbrev fv {B F : SortContext sig} {s} (x : Variable F s) : Term sig B F s := .fvar x
private abbrev sum (i j : NT B F) : NT B F := Term.app (σ := sig) Func.add (.cons i (.cons j .nil))

private theorem leftIndex (hM : Theory.Models M (theory (n+1))) {i w : Num M} (z : Num M) (hi : below i w) :
    below i (add w z) := (FragmentPairing.split_add hM i w z).mpr (.inl hi)

private theorem rightIndex (hM : Theory.Models M (theory (n+1))) (w : Num M) {j z : Num M} (hj : below j z) :
    below (add w j) (add w z) := (FragmentPairing.below_add_left_iff hM w j z).mpr hj

private theorem truthGraph (hM : Theory.Models M (theory n)) (φ : OpenFormula sig (N::N::F))
    (arith : ArithMatrix φ) (η : Env M [] F) :
    ∃ Z : Real M, ∀ i j, column Z i j ↔ φ.satisfies ((η.pushFree i).pushFree j) := by
  have ok : ArithMatrix (DiagramColumns.graphBody φ) := ⟨rfl,rfl,rfl,HenkinGateGraphs.substitute_arith φ arith _⟩
  obtain ⟨Z,hZ⟩ := DiagramColumns.comprehension_read _ (hM _ (.comprehension _ (.matrix ok))) η
  refine ⟨Z,fun i j => ((hZ _).trans (DiagramColumns.graphBody_read φ η _)).trans ⟨?_,?_⟩⟩
  · rintro ⟨r,s,eq,h⟩
    obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hM eq
    exact h
  · exact fun h => ⟨i,j,rfl,h⟩

private abbrev entryAt (R : DiagramFormula.ST B F) (f i x : NT B F) :=
  DiagramColumns.columnAt R f (DiagramColumns.pairAt i x)

private theorem entryRead {R : Real M} (spec : FragmentTests.ReadsTable R)
    (η : Env M B F) (T : DiagramFormula.ST B F) (eq : T.eval η = R) (f i x : NT B F) :
    (entryAt T f i x).satisfies η ↔ EntryValue (f.eval η) (i.eval η) (x.eval η) := by
  rw [entryAt,DiagramColumns.column_read,eq]
  exact spec _ _

private theorem code (hM : Theory.Models M (theory (n+1))) (G : Real M) (w : Num M) (fn : FiniteDiagramCode.Functional G w) :
    ∃ f, ∀ i, below i w → ∀ x, EntryValue f i x ↔ column G i x := by
  obtain ⟨f,h⟩ := FiniteLabels.codeGraph hM (FragmentPairing.facts hM).2 G w fn
  exact ⟨f,fun i hi x => (h i x).trans (and_iff_right hi)⟩

private def joinFormula : OpenFormula sig [N,N,N,N,N,S] :=
  let i : NT [] [N,N,N,N,N,S] := fv (.there .here)
  let x : NT [] [N,N,N,N,N,S] := fv .here
  let f : NT [] [N,N,N,N,N,S] := fv (.there (.there .here))
  let g : NT [] [N,N,N,N,N,S] := fv (.there (.there (.there .here)))
  let w : NT [] [N,N,N,N,N,S] := fv (.there (.there (.there (.there .here))))
  let R : DiagramFormula.ST [] [N,N,N,N,N,S] := fv (.there (.there (.there (.there (.there .here)))))
  .disj (.conj (DiagramColumns.belowAt i w) (entryAt R f i x)) <|
    .existsE N (.conj (.equal (i.weakenBound N) (sum (w.weakenBound N) (bv .here)))
      (entryAt (R.weakenBound N) (g.weakenBound N) (bv .here) (x.weakenBound N)))

/-- The concatenation, even when either length is nonstandard, preserves
the precise entry relation of each input at its transported indices. -/
theorem join (hM : Theory.Models M (theory (n+1))) {w z f g : Num M} (wf : Tuple w f) (zg : Tuple z g) :
    ∃ p, Tuple (add w z) p ∧ (∀ i, below i w → ∀ x, EntryValue p i x ↔ EntryValue f i x) ∧
      ∀ j, below j z → ∀ x, EntryValue p (add w j) x ↔ EntryValue g j x := by
  obtain ⟨R,spec⟩ := FragmentTests.readsTable hM (FragmentPairing.facts hM).2
  let η := ((((Env.empty (M := M)).pushFree (sort := S) R).pushFree (sort := N) w).pushFree (sort := N) g).pushFree (sort := N) f
  obtain ⟨T,t⟩ := truthGraph hM joinFormula ⟨⟨⟨rfl,rfl⟩,trivial⟩,rfl,rfl,trivial⟩ η
  have graph i x : column T i x ↔ below i w ∧ EntryValue f i x ∨ ∃ j, i = add w j ∧ EntryValue g j x := by
    apply (t i x).trans
    simp only [joinFormula,Formula.satisfies,DiagramColumns.below_read,entryAt,DiagramColumns.column_read,Term.eval_weakenBound]
    change (_ ∧ column R f _ ∨ ∃ j, _ ∧ column R g _) ↔ _
    exact or_congr (and_congr Iff.rfl (spec _ _)) (exists_congr fun j => and_congr Iff.rfl (spec _ _))
  have front i (hi : below i w) x : column T i x ↔ EntryValue f i x := by
    rw [graph]
    refine ⟨?_,fun fx => .inl ⟨hi,fx⟩⟩
    rintro (old | ⟨j,rfl,_⟩)
    · exact old.2
    · exact (FragmentPairing.not_add_below hM w j hi).elim
  have back j x : column T (add w j) x ↔ EntryValue g j x := by
    rw [graph]
    refine ⟨?_,fun gx => .inr ⟨j,rfl,gx⟩⟩
    rintro (⟨hi,_⟩ | ⟨k,eq,h⟩)
    · exact (FragmentPairing.not_add_below hM w j hi).elim
    · exact (FragmentPairing.add_left_injective hM eq).symm ▸ h
  have fn : FiniteDiagramCode.Functional T (add w z) := by
    intro i hi
    rcases (FragmentPairing.split_add hM i w z).mp hi with iw | ⟨j,jz,rfl⟩
    · obtain ⟨x,fx,uniq⟩ := wf i iw
      exact ⟨x,(front i iw x).mpr fx,fun y ty => uniq y ((front i iw y).mp ty)⟩
    · obtain ⟨x,gx,uniq⟩ := zg j jz
      exact ⟨x,(back j x).mpr gx,fun y ty => uniq y ((back j y).mp ty)⟩
  obtain ⟨p,code⟩ := code hM T (add w z) fn
  refine ⟨p,?_,fun i hi x => (code i (leftIndex hM z hi) x).trans (front i hi x),
    fun j hj x => (code _ (rightIndex hM w hj) x).trans (back j x)⟩
  intro i hi
  obtain ⟨x,tx,uniq⟩ := fn i hi
  exact ⟨x,(code i hi x).mpr tx,fun y py => uniq y ((code i hi y).mp py)⟩

private def suffixAt : OpenFormula sig [N,N,N,N,S] :=
  entryAt (fv (.there (.there (.there (.there .here))))) (fv (.there (.there .here))) (sum (fv (.there (.there (.there .here)))) (fv (.there .here)))
    (fv .here)

/-- The suffix is again a word that can be used as the next block input. -/
theorem suffix (hM : Theory.Models M (theory (n+1))) (w z : Num M) {p : Num M} (total : Tuple (add w z) p) :
    ∃ q, Tuple z q ∧ ∀ j, below j z → ∀ x, EntryValue q j x ↔ EntryValue p (add w j) x := by
  obtain ⟨R,spec⟩ := FragmentTests.readsTable hM (FragmentPairing.facts hM).2
  let η := (((Env.empty (M := M)).pushFree (sort := S) R).pushFree (sort := N) w).pushFree (sort := N) p
  obtain ⟨T,t⟩ := truthGraph hM suffixAt trivial η
  have graph j x : column T j x ↔ EntryValue p (add w j) x := (t j x).trans (entryRead spec _ _ rfl _ _ _)
  have fn : FiniteDiagramCode.Functional T z := by
    intro j hj
    obtain ⟨x,px,uniq⟩ := total _ (rightIndex hM w hj)
    exact ⟨x,(graph j x).mpr px,fun y hy => uniq y ((graph j y).mp hy)⟩
  obtain ⟨q,code⟩ := code hM T z fn
  refine ⟨q,?_,fun j hj x => (code j hj x).trans (graph j x)⟩
  intro j hj
  obtain ⟨x,px,uniq⟩ := fn j hj
  exact ⟨x,(code j hj x).mpr px,fun y qy => uniq y ((code j hj y).mp qy)⟩

/-- The retained prefix and copied block may both have nonstandard widths.
One row step supplies all order and row facts for the new block at once. -/
theorem reflect (hM : Theory.Models M (theory (n+1))) {W : Code M} (wo : IsWellOrder W)
    {h k a b w z f g : Num M} {o H : Real M} (ord : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y)
    (rows : DiagramRecursion.RowsOn W h o H) (bf : member b W.field) (ab : historyEntry H k a b)
    (low : TupleBelow W.lt w f a) (high : TupleBelow W.lt z g b)
    (starts : ∀ j, below j z → ∀ y, EntryValue g j y → W.lt a y ∨ a = y) :
    ∃ image, ReflectionBlock.Witness W H k a b w z f g image := by
  obtain ⟨lt,_,copy⟩ := (SegmentRows.reflection wo ord rows bf).mp ab
  obtain ⟨p,tp,front,back⟩ := join hM low.1 high.1
  have pb : TupleBelow W.lt (add w z) p b := by
    refine ⟨tp,?_⟩
    intro i hi x px
    rcases (FragmentPairing.split_add hM i w z).mp hi with old | ⟨j,jz,rfl⟩
    · exact wo.trans (low.2 i old x ((front i old x).mp px)) lt
    · exact high.2 j jz x ((back j jz x).mp px)
  obtain ⟨q,c⟩ := copy _ p pb
  obtain ⟨image,total,decoded⟩ := suffix hM w z c.1
  have retained i (hi : below i w) x (fx : EntryValue f i x) : EntryValue q i x := by
    have index := leftIndex hM z hi
    obtain ⟨u,qu,_⟩ := c.1 i index
    have eq := (c.2 i index x ((front i hi x).mpr fx) u qu).2.1 (low.2 i hi x fx)
    exact eq ▸ qu
  have move j (hj : below j z) y (gy : EntryValue g j y) y' (vy : EntryValue image j y') :=
    c.2 _ (rightIndex hM w hj) y ((back j hj y).mpr gy) y' ((decoded j hj y').mp vy)
  refine ⟨image,⟨total,?_⟩,?_,?_,?_,?_⟩
  · intro j hj y' vy
    obtain ⟨y,gy,_⟩ := high.1 j hj
    exact (move j hj y gy y' vy).1
  · intro i hi x fx j hj y' vy
    obtain ⟨y,gy,_⟩ := high.1 j hj
    have xy := (starts j hj y gy).elim (fun ay => wo.trans (low.2 i hi x fx) ay)
      (fun ay => ay ▸ low.2 i hi x fx)
    have prefixCopy := c.2 i (leftIndex hM z hi) x ((front i hi x).mpr fx) x (retained i hi x fx)
    exact (prefixCopy.2.2.2 _ (rightIndex hM w hj) y ((back j hj y).mpr gy) y'
      ((decoded j hj y').mp vy)).1 xy
  · intro i hi x fx j hj y gy y' vy l edge
    have lh := ((SegmentRows.reflection wo ord rows (high.2 j hj y gy).1).mp edge).2.1
    have prefixCopy := c.2 i (leftIndex hM z hi) x ((front i hi x).mpr fx) x (retained i hi x fx)
    exact (prefixCopy.2.2.2 _ (rightIndex hM w hj) y ((back j hj y).mpr gy) y'
      ((decoded j hj y').mp vy)).2 l lh edge
  · intro j hj y gy y' vy i hi x gx x' vx
    have both := (move j hj y gy y' vy).2.2.2 _ (rightIndex hM w hi) x
      ((back i hi x).mpr gx) x' ((decoded i hi x').mp vx)
    exact ⟨both.1,fun l edge => both.2 l
      (((SegmentRows.reflection wo ord rows (high.2 i hi x gx).1).mp edge).2.1) edge⟩
  · intro j hj y gy y' vy l lk edge
    exact (move j hj y gy y' vy).2.2.1 l lk edge

theorem reflectsBlocks (hM : Theory.Models M (theory (n+1))) (st : CertificateRuntime.State M) :
    FragmentLifts.ReflectsBlocks (PositiveState.ofCanonical st) :=
  fun bf edge low high starts => reflect hM st.wo st.ord st.rows bf edge low high starts

#print axioms reflectsBlocks
end BMSBounds.FragmentBlocks

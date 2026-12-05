import PassGeometryTypes
import PassPhysicalReserve

namespace BM4Passive

open YesMetaZFC.BMS StabilityFrame Item1IntrinsicGeometry

theorem link_lt {a : BMSArray} {k i j : Nat} (h : link a k i j = true) : i < j := by
  cases k with
  | zero => exact of_decide_eq_true h
  | succ k => exact isAncestor_lt h

theorem preservedEdge {w v : World}
    (parents : ∀ i < w.active, ∀ k, parent k v.matrix.val.raw i = parent k w.matrix.val.raw i)
    {k i j} (before : j < w.active) (e : link w.matrix.val.raw k i j = true) :
    link v.matrix.val.raw k i j = true := by
  cases k with
  | zero => exact e
  | succ k => exact Item1IntrinsicRepresentatives.preservedEdge parents before e

private theorem copyColumn_lt {a : ValidArray} (c : ExpansionContext a) {i j} (h : i < j) :
    Item1RankedReference.copyColumn c 1 i < Item1RankedReference.copyColumn c 1 j := by
  unfold Item1RankedReference.copyColumn
  split <;> split <;> (try simp only [ExpansionContext.copyPosition,ExpansionContext.copyStart,Nat.one_mul]) <;> omega

/-- A stored callable has positive virtual rank. Incoming rank-zero data
    only need to precede the (unchanged) active column. -/
noncomputable def callFromEdge (wf : WellFounded GeneratedStrictDescent) (w : World) {r b : Nat}
    (pos : 0 < r) (e : link w.matrix.val.raw r b w.active = true) (grade : Nat) : CallEntry w r b := by
  cases r with
  | zero => omega
  | succ r =>
    let g := Item1IntrinsicExpose.callFromEdge wf w (r := r) e grade
    refine ⟨g.world,g.down,g.active,g.labels,g.parents,?_,?_⟩
    · intro k i low edge
      cases k with
      | zero => exact decide_eq_true (show i < g.world.active from g.active ▸ link_lt edge)
      | succ k => exact g.incoming (Nat.lt_of_succ_lt_succ low) edge
    · intro k i edge
      cases k with
      | zero => exact decide_eq_true (show i < g.world.active from g.active ▸ Nat.lt_trans (link_lt edge) (link_lt e))
      | succ k => exact g.captured edge

/-- Copying a token preserves the order of every pair of columns, including
    pairs whose only evidence was their chronological order. -/
noncomputable def openFromEdge (wf : WellFounded GeneratedStrictDescent) (w : World) {r b t : Nat}
    (pos : 0 < r) (live : link w.matrix.val.raw r b w.active = true)
    (reg : link w.matrix.val.raw r b t = true) (before : t < w.active) (grade : Nat) : Opened w r b t grade := by
  cases r with
  | zero => omega
  | succ r =>
    let g := Item1IntrinsicUnpackGeometry.fromEdge wf w (row := r) live reg before grade
    refine ⟨g.world,g.down,g.beyond,g.map,g.atToken,g.labels,g.parents,g.mapLabel,?_,?_,g.room,
      g.array,g.expansion,g.atMarker,g.atUse,g.relocation⟩
    · intro k i j bound edge
      cases k with
      | zero =>
        apply decide_eq_true
        rw [g.relocation]
        exact copyColumn_lt _ (link_lt edge)
      | succ k => exact g.mapEdge bound edge
    · intro k i low edge
      cases k with
      | zero => exact decide_eq_true (Nat.lt_of_lt_of_le (link_lt edge) g.beyond)
      | succ k => exact g.incoming (Nat.lt_of_succ_lt_succ low) edge

/-- Replace the missing physical row by the strictly increasing positions of
    successive allocation slots. The physical fork still strictly descends. -/
noncomputable def reserveFromEdge (wf : WellFounded GeneratedStrictDescent) (w : World) {r b : Nat}
    (pos : 0 < r) (e : link w.matrix.val.raw r b w.active = true) (grade count : Nat) : Reserves w r b grade count := by
  cases r with
  | zero => omega
  | succ r =>
    let g := BM4PassivePhysicalReserve.fromEdge wf w (r := r) e grade count
    refine ⟨g.world,g.down,g.mark,g.last,g.beyond,?_,g.room,g.labels,g.parents,?_,?_⟩
    · intro i j ord k low
      cases k with
      | zero => exact decide_eq_true (g.increasing i j ord)
      | succ k => exact g.chain i j ord k (Nat.lt_of_succ_lt_succ low)
    · intro j k i low edge
      cases k with
      | zero => exact decide_eq_true (Nat.lt_of_lt_of_le (link_lt edge) (g.beyond j))
      | succ k => exact g.incoming j (Nat.lt_of_succ_lt_succ low) edge
    · intro j k i edge
      cases k with
      | zero => exact decide_eq_true (Nat.lt_trans (link_lt edge) (Nat.lt_of_lt_of_le (link_lt e) (g.beyond j)))
      | succ k => exact g.captured j edge

end BM4Passive

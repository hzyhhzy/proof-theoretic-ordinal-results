import GateAudit

namespace BM4SharedRow

open YesMetaZFC.BMS StabilityFrame
open Item1IntrinsicGeometry (World)
open BM4UpperIntrinsicFuelAllocation (Chain)
open Item1RankedReference (copyColumn)
open BM4Passive (link link_lt)

abbrev Edge (w : World) (k i j : Nat) := link w.matrix.val.raw k i j = true

theorem lowerEdge {w : World} {H k i j : Nat} (le : k ≤ H) (edge : Edge w H i j) :
    Edge w k i j := by
  rcases le.eq_or_lt with rfl | lt
  · exact edge
  · cases k with
    | zero => exact decide_eq_true (link_lt edge)
    | succ k =>
      cases H with
      | zero => omega
      | succ h => exact isAncestor_of_lt_row (Nat.lt_of_succ_lt_succ lt) edge

theorem earlierEdge {w : World} {k i b t} (prior : i < b) (bt : Edge w k b t)
    (it : Edge w k i t) : Edge w k i b := by
  cases k with
  | zero => exact decide_eq_true prior
  | succ k => exact (isAncestor_iff_of_intermediate prior bt).mp it

/-- Only the live references at the maximum row must precede each spare
    position on that row. Lower rows are handled by the usual incoming rule. -/
def Protect {w : World} {H tip len} (c : Chain w H tip len) (high : Nat → Prop) :=
  ∀ i, high i → ∀ j, Edge w H i (c.mark j)

structure Lift (w : World) (H len floor : Nat) (high : Nat → Prop) where
  world : World
  down : GeneratedStrictDescent world.matrix w.matrix
  beyond : w.active ≤ world.active
  labels : ∀ i < w.active, world.labels i = w.labels i
  parents : ∀ i < w.active, ∀ k, parent k world.matrix.val.raw i = parent k w.matrix.val.raw i
  slots : Chain world H world.active len
  fresh : ∀ j, max floor w.active ≤ slots.mark j
  highSlots : Protect slots high
  highRun : ∀ i, high i → Edge world H i world.active
  lowSlots : ∀ {k i}, k < H → Edge w k i w.active → ∀ j, Edge world k i (slots.mark j)
  lowRun : ∀ {k i}, k < H → Edge w k i w.active → Edge world k i world.active
  room : world.active + 2 ≤ world.matrix.val.raw.length

private theorem lastBeyond {w : World} {H b g n} (pos : 0 < H)
    (move : BM4Passive.Reserves w H b g n) : n ≤ move.world.active := by
  have bound (j : Fin (n+1)) : j.val ≤ move.mark j := by
    obtain ⟨j,hj⟩ := j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      let i : Fin (n+1) := ⟨j,by omega⟩
      exact Nat.le_trans (Nat.succ_le_succ (ih i.isLt))
        (link_lt (move.chain i ⟨j+1,hj⟩ (Nat.lt_succ_self j) 0 pos))
  simpa [move.last] using bound (Fin.last n)

/-- First clear the freshness floor. Open again at the earliest spare, using
    a later spare as the offset to resume at in the same copied block. -/
noncomputable def liftInside (wf : WellFounded GeneratedStrictDescent)
    {w : World} {H len : Nat} (pos : 0 < H) (floor : Nat) (high : Nat → Prop)
    (old : Chain w H w.active (len+3)) (guard : Protect old high) :
    Lift w H len floor high := by
  let ix (i : Nat) (h : i < len+3) : Fin (len+3) := ⟨i,h⟩
  let first := ix 0 (by omega)
  let endpoint := ix (len+1) (by omega)
  let last := ix (len+2) (by omega)
  let middle (j : Fin len) := ix (j.val+1) (by have := j.isLt; omega)
  let grow := BM4Passive.reserveFromEdge wf w pos (old.endEdge last) 0 floor
  let a := grow.world
  have beyond : w.active ≤ a.active := grow.last ▸ grow.beyond (Fin.last _)
  have budget : floor ≤ a.active := lastBeyond pos grow
  have kept {k i j} (before : j < w.active) (e : Edge w k i j) : Edge a k i j :=
    BM4Passive.preservedEdge grow.parents before e
  have inA {j : Fin (len+3)} (less : j < last) : Edge a H (old.mark j) a.active :=
    grow.last ▸ grow.captured (Fin.last _) (old.ordered j last less)
  have between (i j : Fin (len+3)) (less : i < j) : Edge a H (old.mark i) (old.mark j) :=
    kept (link_lt (old.endEdge j)) (old.ordered i j less)
  have firstLive : Edge a H (old.mark first) a.active := inA (by change 0 < len+2; omega)
  have firstToEnd : Edge a H (old.mark first) (old.mark endpoint) :=
    between _ _ (by change 0 < len+1; omega)
  let advance := BM4Passive.openFromEdge wf a pos firstLive firstToEnd
    (Nat.lt_of_lt_of_le (link_lt (old.endEdge endpoint)) beyond) 0
  let nodes (j : Fin len) := advance.map (old.mark (middle j))
  have order (i j : Fin len) (lt : i < j) : Edge advance.world H (nodes i) (nodes j) :=
    advance.mapEdge (Nat.lt_of_lt_of_le (link_lt (old.endEdge (middle j))) beyond)
      (between _ _ (Nat.succ_lt_succ lt))
  have ends (j : Fin len) : Edge advance.world H (nodes j) advance.world.active :=
    advance.atToken ▸ advance.mapEdge (Nat.lt_of_lt_of_le (link_lt (old.endEdge endpoint)) beyond)
      (between (middle j) endpoint (by change j.val+1 < len+1; omega))
  have newAfter (j : Fin len) : a.active ≤ nodes j := by
    have lt : old.mark first < old.mark (middle j) :=
      link_lt (between first (middle j) (by change 0 < j.val+1; omega))
    let c := advance.expansion
    change a.active ≤ advance.map _
    rw [advance.relocation]
    have notEarly : ¬old.mark (middle j) < advance.expansion.parentColumn := by rw [advance.atMarker]; omega
    simp only [copyColumn,if_neg notEarly,ExpansionContext.copyPosition,ExpansionContext.copyStart,
      Nat.one_mul,ExpansionContext.blockLength]
    rw [advance.atUse,advance.atMarker]
    have := link_lt firstLive
    omega
  have fixed {i} (hi : high i) : advance.map i = i := by
    have lt := link_lt (guard i hi first)
    have earlier : i < advance.expansion.parentColumn := by rw [advance.atMarker]; exact lt
    rw [advance.relocation,copyColumn,if_pos earlier]
  have oldHigh {i} (hi : high i) (j : Fin (len+3)) :
      Edge advance.world H i (advance.map (old.mark j)) := by
    rw [←fixed hi]
    exact advance.mapEdge (Nat.lt_of_lt_of_le (link_lt (old.endEdge j)) beyond)
      (kept (link_lt (old.endEdge j)) (guard i hi j))
  have lowAtEnd {k i} (low : k < H) (edge : Edge w k i w.active) :
      Edge advance.world k i advance.world.active :=
    advance.incoming low (grow.last ▸ grow.incoming (Fin.last _) low edge)
  refine ⟨advance.world,advance.down.trans grow.down,Nat.le_trans beyond advance.beyond,
    fun i h => (advance.labels i (Nat.lt_of_lt_of_le h beyond)).trans (grow.labels i h),
    fun i h k => (advance.parents i (Nat.lt_of_lt_of_le h beyond) k).trans (grow.parents i h k),
    ⟨nodes,order,ends⟩,fun j => Nat.le_trans (max_le budget beyond) (newAfter j),
    fun i hi j => oldHigh hi (middle j),fun i hi => advance.atToken ▸ oldHigh hi endpoint,
    ?_,fun low e => lowAtEnd low e,advance.room⟩
  intro k i low edge j
  exact earlierEdge (Nat.lt_of_lt_of_le (link_lt edge) (Nat.le_trans beyond (newAfter j)))
    (lowerEdge low.le (ends j)) (lowAtEnd low edge)

/-- A single high allocation reserves a separate subchain for its own body
    and for the continuation that retains the new high object. -/
def space : Nat → Nat
  | 0 => 0
  | d+1 => 2 * space d + 4

structure Single (w : World) (H d floor : Nat) (high : Nat → Prop) where
  world : World
  down : GeneratedStrictDescent world.matrix w.matrix
  beyond : w.active ≤ world.active
  labels : ∀ i < w.active, world.labels i = w.labels i
  parents : ∀ i < w.active, ∀ k, parent k world.matrix.val.raw i = parent k w.matrix.val.raw i
  binder : Nat
  fresh : max floor w.active ≤ binder
  live : Edge world H binder world.active
  highSlot : ∀ i, high i → Edge world H i binder
  highRun : ∀ i, high i → Edge world H i world.active
  lowSlot : ∀ {k i}, k < H → Edge w k i w.active → Edge world k i binder
  lowRun : ∀ {k i}, k < H → Edge w k i w.active → Edge world k i world.active
  saved : Chain world H binder (space d)
  running : Chain world H world.active (space d)
  savedGuard : Protect saved high
  runGuard : Protect running (fun i => high i ∨ i = binder)
  room : world.active+2 ≤ world.matrix.val.raw.length

noncomputable def single (wf : WellFounded GeneratedStrictDescent)
    {w : World} {H d : Nat} (pos : 0 < H) (floor : Nat) (high : Nat → Prop)
    (old : Chain w H w.active (space (d+1))) (guard : Protect old high) :
    Single w H d floor high := by
  let s := space d
  let moved := liftInside (len := 2*s+1) wf pos floor high old guard
  let b : Fin (2*s+1) := ⟨s,by omega⟩
  let left (i : Fin s) : Fin (2*s+1) := ⟨i.val,by have := i.isLt; omega⟩
  let right (i : Fin s) : Fin (2*s+1) := ⟨s+1+i.val,by have := i.isLt; omega⟩
  let saved : Chain moved.world H (moved.slots.mark b) s :=
    ⟨fun i => moved.slots.mark (left i),fun i j h => moved.slots.ordered _ _ h,
      fun i => moved.slots.ordered (left i) b i.isLt⟩
  let running : Chain moved.world H moved.world.active s :=
    ⟨fun i => moved.slots.mark (right i),fun i j h => moved.slots.ordered _ _ (Nat.add_lt_add_left h _),
      fun i => moved.slots.endEdge (right i)⟩
  refine ⟨moved.world,moved.down,moved.beyond,moved.labels,moved.parents,moved.slots.mark b,moved.fresh b,
    moved.slots.endEdge b,fun i h => moved.highSlots i h b,moved.highRun,fun h e => moved.lowSlots h e b,
    fun h e => moved.lowRun h e,saved,running,fun i h j => moved.highSlots i h (left j),?_,moved.room⟩
  rintro i (h|rfl) j
  · exact moved.highSlots i h (right j)
  · exact moved.slots.ordered b (right j) (by change s < s+1+j.val; omega)

/-- Arbitrarily many low records share the same old protected prefix.  Their
    new sites may be siblings in the top row, since all their targets are low. -/
structure Many (w : World) (H d count floor : Nat) (high : Nat → Prop) where
  world : World
  down : GeneratedStrictDescent world.matrix w.matrix
  beyond : w.active ≤ world.active
  labels : ∀ i < w.active, world.labels i = w.labels i
  parents : ∀ i < w.active, ∀ k, parent k world.matrix.val.raw i = parent k w.matrix.val.raw i
  site : Fin count → Nat
  fresh : ∀ j, max floor w.active ≤ site j
  live : ∀ j k, k < H → Edge world k (site j) world.active
  ordered : ∀ j l, j < l → ∀ k < H, Edge world k (site j) (site l)
  highSlot : ∀ i, high i → ∀ j, Edge world H i (site j)
  highRun : ∀ i, high i → Edge world H i world.active
  lowSlot : ∀ {k i}, k < H → Edge w k i w.active → ∀ j, Edge world k i (site j)
  lowRun : ∀ {k i}, k < H → Edge w k i w.active → Edge world k i world.active
  saved : ∀ j, Chain world H (site j) (space d)
  running : Chain world H world.active (space d)
  savedGuard : ∀ j, Protect (saved j) high
  runGuard : Protect running high
  room : world.active+count+1 ≤ world.matrix.val.raw.length

noncomputable def many (wf : WellFounded GeneratedStrictDescent)
    {w : World} {H d : Nat} (pos : 0 < H) (count floor : Nat) (high : Nat → Prop)
    (old : Chain w H w.active (space (d+1))) (guard : Protect old high) :
    Many w H d count floor high := by
  let gap := space d
  let pivot : Fin (space (d+1)) := ⟨gap,by change gap < 2*gap+4; omega⟩
  let before (i : Fin gap) : Fin (space (d+1)) := ⟨i.val,by have := i.isLt; change _ < 2*gap+4; omega⟩
  let move := BM4Passive.reserveFromEdge wf w pos (old.endEdge pivot) count (floor+count)
  let ix (j : Fin count) : Fin (floor+count+1) := ⟨floor+j.val,by have := j.isLt; omega⟩
  let last := Fin.last (floor+count)
  have grows (j : Fin (floor+count+1)) : j.val ≤ move.mark j := by
    obtain ⟨j,hj⟩ := j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      let i : Fin (floor+count+1) := ⟨j,by omega⟩
      exact Nat.le_trans (Nat.succ_le_succ (ih i.isLt))
        (link_lt (move.chain i ⟨j+1,hj⟩ (Nat.lt_succ_self j) 0 pos))
  let chain (j : Fin (floor+count+1)) : Chain move.world H (move.mark j) gap :=
    ⟨fun i => old.mark (before i), fun i l lt => BM4Passive.preservedEdge move.parents
      (link_lt (old.endEdge (before l))) (old.ordered (before i) (before l) lt),
      fun i => move.captured j (old.ordered (before i) pivot i.isLt)⟩
  have guards (j : Fin (floor+count+1)) : Protect (chain j) high :=
    fun i hi l => BM4Passive.preservedEdge move.parents (link_lt (old.endEdge (before l))) (guard i hi (before l))
  let running : Chain move.world H move.world.active gap :=
    ⟨(chain last).mark,(chain last).ordered,fun i => move.last ▸ (chain last).endEdge i⟩
  refine ⟨move.world,move.down,move.last ▸ move.beyond last,move.labels,move.parents,
    fun j => move.mark (ix j),fun j => max_le (Nat.le_trans (Nat.le_add_right _ _) (grows (ix j))) (move.beyond _),
    fun j k h => move.last ▸ move.chain (ix j) last (by change floor+j.val < floor+count; omega) k h,
    fun j l lt k h => move.chain (ix j) (ix l) (Nat.add_lt_add_left lt _) k h,
    fun i hi j => move.captured (ix j) (guard i hi pivot),
    fun i hi => move.last ▸ move.captured last (guard i hi pivot),
    fun low edge j => move.incoming (ix j) low edge,fun low edge => move.last ▸ move.incoming last low edge,
    fun j => chain (ix j),running,fun j => guards _,guards last,?_⟩
  have := move.room; omega

#print axioms liftInside
#print axioms single
#print axioms many

end BM4SharedRow

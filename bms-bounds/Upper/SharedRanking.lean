import SharedAllocation

namespace BM4SharedRow

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1IntrinsicGeometry (World)
open Item1IntrinsicCode (Var Vars)
open BM4UpperIntrinsicDescriptor (Tag Code row)
open BM4UpperIntrinsicDescriptorHeap (NameSource Token)
open BM4UpperIntrinsicDeclarationHistory (Directory Prefix)
open BM4UpperIntrinsicStoredTransfers (State)
open BM4UpperIntrinsicSourceTree (SourcedWith Permits Comparison)
open BM4UpperIntrinsicSourceRanking (Descending)
open BM4UpperIntrinsicTokenOrigin (External)
open BM4UpperIntrinsicQuantified (N S)

variable {I : Structure sig} {V : Nat} {src : NameSource I} {P : I.Carrier S}
variable {R : Comparison I} {hist : List (I.Carrier N)}

structure Configuration (src : NameSource I) (V : Nat) (P : I.Carrier S) (R : Comparison I)
    (past : List (I.Carrier N)) where
  state : State src V
  budget : AtState V state
  permitted : SourcedWith (Permits P R) state.pc.2
  values : GoodEnv (Permits P R) P past state.env

private def enter {tab : Directory I} {w : World} {Γ d} (log : Prefix src tab)
    (env : Active src tab w V Γ) (next : Code I V Γ d) (allowed : SourcedWith (Permits P R) next)
    (budget : Running env d) (values : GoodEnv (Permits P R) P hist env) (address : Nat) :
    Configuration src V P R hist :=
  ⟨⟨w,tab,log,Γ,⟨d,next⟩,env,d,Nat.le_refl _,address⟩,budget,allowed,values⟩

private def progress (q : State src V) (future : List (I.Carrier N)) (P : I.Carrier S) (R : Comparison I) :=
  ∃ next : Configuration src V P R future, GeneratedStrictDescent next.state.world.matrix q.world.matrix

private def countSpecs {m : Nat} (_ : Fin m → BM4UpperIntrinsicDescriptor.Init I) := m

private theorem memberAt {past : List (I.Carrier N)} {Y : I.Carrier S} {x : I.Carrier N}
    {v : BM4UpperIntrinsicStoredValue.Value I V (Token x Y)} (same : Y=P)
    (h : BM4UpperIntrinsicReceiptHistory.Seen P past v) : x ∈ past := by
  subst Y
  exact h.member

private theorem oracleStep (wf : WellFounded GeneratedStrictDescent) (pos : 0 < V)
    (away : External src P) (q : State src V) {d} (f : Running q.env (d+1))
    {future} (good : GoodEnv (Permits P R) P future q.env) {Y : I.Carrier S} (same : Y=P)
    (y : I.Carrier N) (member : y ∈ future) (branch : Code I V (Token y Y::q.context) d)
    (allowed : SourcedWith (Permits P R) branch) : progress q future P R := by
  subst Y
  let m := prepare wf q.history (Nat.zero_le V) pos 0 f (fun x => (good x).paid)
  let env : Active src q.table m.world V q.context := m.toMove.env q.env m.live
  let out := BM4UpperIntrinsicStoredAllocation.receipt env away y m.slot.ready q.nextAddress
  have checked := m.slot.receipt q.nextAddress y away member (m.toMove.good m.live good)
  exact ⟨enter q.history out.env branch allowed checked.1.some checked.2 (q.nextAddress+1),out.down.trans m.down⟩

/-- For any new head of an externally supplied descending list, take an actual
    smaller BM4 step consistent with that list. A next query can use only an
    old public receipt, so the predecessor supplied to it really is smaller. -/
theorem advance (wf : WellFounded GeneratedStrictDescent) (pos : 0 < V) (away : External src P)
    {past} (entry : Configuration src V P R past) {y : I.Carrier N} (chain : Descending R (y::past))
    {d} (cmd : Code I V entry.state.context d) (issued : entry.state.pc = ⟨d,cmd⟩)
    (allowed : SourcedWith (Permits P R) cmd) : progress entry.state (y::past) P R := by
  let q := entry.state
  have sufficient : d ≤ q.fuel := BM4UpperIntrinsicFueledDispatch.paid issued
  have good : GoodEnv (Permits P R) P (y::past) q.env :=
    fun x => (entry.values x).mono (fun _ h => List.mem_cons_of_mem _ h)
  have paid : EnvPaid (H := V) q.env := fun x => (good x).paid
  cases cmd with
  | call _ f p xs =>
    let run := BM4UpperIntrinsicStoredTransfers.call wf q f p xs
    have funds := callPaid wf q f p xs paid
    have srcOK := BM4UpperIntrinsicSourceTransfer.callWith (ok := Permits P R) wf q f p xs (fun x => (good x).source)
    exact ⟨⟨run.out,funds.1.some,srcOK.1,fun x => ⟨funds.2 x,srcOK.2 x,
      BM4UpperIntrinsicReceiptHistory.call wf q f p xs (fun x => (good x).seen) x⟩⟩,run.down⟩
  | unpack cap n m tok p xs =>
    let run := BM4UpperIntrinsicStoredTransfers.openToken wf q cap m tok p xs
    have funds := unpackPaid wf q cap m tok p xs paid
    have srcOK := BM4UpperIntrinsicSourceTransfer.unpackWith wf q cap m tok p xs P away R (fun x => (good x).source)
    exact ⟨⟨run.out,funds.1.some,srcOK.1,fun x => ⟨funds.2 x,srcOK.2 x,
      BM4UpperIntrinsicReceiptHistory.unpack wf q cap m tok p xs away (fun x => (good x).seen) x⟩⟩,run.down⟩
  | alloc bound cap kind refs body next =>
    let m := prepare wf q.history cap pos 0 (entry.budget.take sufficient) paid
    let env : Active src q.table m.world V q.context := m.toMove.env q.env m.live
    let out := BM4UpperIntrinsicStoredAllocation.ordinary env kind refs body m.slot.ready q.nextAddress
    have checked := m.slot.ordinary q.nextAddress cap bound kind refs body allowed.1 (m.toMove.good m.live good)
    exact ⟨enter q.history out.env next allowed.2 checked.1.some checked.2 (q.nextAddress+1),out.down.trans m.down⟩
  | allocBatch bound spec layout body after =>
    let m := prepareMany wf q.history pos (countSpecs spec) (entry.budget.take (Nat.le_trans (Nat.succ_le_succ bound) sufficient)) paid
    let env : Active src q.table m.world V q.context := m.toMove.env q.env m.live
    let out := runBatch layout body allowed.1 env m.bank q.nextAddress (m.toMove.good m.live good)
    exact ⟨enter q.history out.env after allowed.2 out.run out.good (q.nextAddress+countSpecs spec),
      out.smaller.elim (fun eq => eq ▸ m.down) (fun step => step.trans m.down)⟩
  | pack _ n mark v next =>
    let m := prepare wf q.history (Nat.zero_le V) pos 0 (entry.budget.take sufficient) paid
    let env : Active src q.table m.world V q.context := m.toMove.env q.env m.live
    let out := BM4UpperIntrinsicStoredAllocation.pack env n mark v m.slot.ready q.nextAddress
    have checked := m.slot.pack q.nextAddress n mark v away (m.toMove.good m.live good)
    exact ⟨enter q.history out.env next allowed checked.1.some checked.2 (q.nextAddress+1),out.down.trans m.down⟩
  | fresh r D cap next =>
    obtain ⟨⟨recipe,eq⟩,branches⟩ := allowed
    let floor := BM4UpperIntrinsicStoredAllocation.sourceWidth q.history recipe.assignment []
    let m := prepare wf q.history cap pos floor (entry.budget.take sufficient) paid
    let env : Active src q.table m.world V q.context := m.toMove.env q.env m.live
    let info : BM4UpperIntrinsicStoredAllocation.SourceAt src q.table m.slot.ready.site.binder r D :=
      ⟨recipe,eq,m.slot.ready.vacant,BM4UpperIntrinsicStoredAllocation.sourceWidth_earlier q.history recipe.assignment [] m.above⟩
    let out := BM4UpperIntrinsicStoredAllocation.fresh env m.slot.ready info q.nextAddress
    have checked := m.slot.fresh q.nextAddress cap info (m.toMove.good m.live good)
    exact ⟨enter (info.extend q.history) out.env (next _) (branches _) checked.1.some checked.2 (q.nextAddress+1),
      out.down.trans m.down⟩
  | first Y branch =>
    exact oracleStep wf pos away q (entry.budget.take sufficient) good allowed.1.1 y
      List.mem_cons_self (branch y) (allowed.2 y)
  | next T x tok branch =>
    have same := allowed.1.1
    have compare : T=R := allowed.1.2 T rfl
    have seen : x ∈ past := memberAt same (entry.values tok).seen
    obtain ⟨z,listed,edge⟩ := BM4UpperIntrinsicSourceRanking.neighbor chain seen
    exact oracleStep wf pos away q (entry.budget.take sufficient) good same z listed
      (branch z (compare ▸ edge)) (allowed.2 z _)

/-- State valuations alone define the rank. When extending the external
    descent list, any configuration attaining its least matrix can be used. -/
theorem rank (wo : StrictWellOrder GeneratedArray GeneratedStrictDescent)
    (pos : 0 < V) (away : External src P) (initial : Configuration src V P R []) :
    ∃ f : I.Carrier N → GeneratedArray,
      (∀ x, GeneratedStrictDescent (f x) initial.state.world.matrix) ∧
      ∀ {x y}, R y x → GeneratedStrictDescent (f y) (f x) := by
  classical
  let atTip (x : I.Carrier N) (b : GeneratedArray) : Prop :=
    ∃ (past : List (I.Carrier N)) (st : Configuration src V P R (x::past)),
      Descending R (x::past) ∧ st.state.world.matrix=b
  have first (x : I.Carrier N) : ∃ b, atTip x b ∧ GeneratedStrictDescent b initial.state.world.matrix := by
    obtain ⟨q,down⟩ := advance wo.wellFounded pos away initial (show Descending R [x] from trivial) _ rfl initial.permitted
    exact ⟨q.state.world.matrix,⟨[],q,trivial,rfl⟩,down⟩
  have least (x : I.Carrier N) := Item1Reduction.least_label wo (atTip x)
    (let ⟨m,found,_⟩ := first x; ⟨m,found⟩)
  let f (x : I.Carrier N) := (least x).choose
  have lower {x : I.Carrier N} {a b} (found : atTip x a) (down : GeneratedStrictDescent a b) :
      GeneratedStrictDescent (f x) b := by
    rcases (least x).choose_spec.2 a found with eq | lt
    · exact (show f x=a from eq).symm ▸ down
    · exact wo.transitive lt down
  refine ⟨f,fun x => ?_,?_⟩
  · obtain ⟨_,h,down⟩ := first x
    exact lower h down
  · intro x y edge
    obtain ⟨past,q,chain,eq⟩ := (least x).choose_spec.1
    have longer : Descending R (y::x::past) := ⟨edge,chain⟩
    obtain ⟨next,down⟩ := advance wo.wellFounded pos away q longer _ rfl q.permitted
    exact (show q.state.world.matrix=f x from eq) ▸ lower (show atTip y next.state.world.matrix from
      ⟨x::past,next,longer,rfl⟩) down

def start (src : NameSource I) (V d : Nat) (cmd : Code I V [] d) (allowed : SourcedWith (Permits P R) cmd) :
    Configuration src V P R [] := by
  let w := BM4UpperIntrinsicFueledDispatch.initialWorld V (space d)
  let env : Active src (fun _ => none) w V [] := fun ⟨i,h⟩ => by cases i <;> contradiction
  have budget : Running env d := ⟨BM4UpperIntrinsicFueledDispatch.initialChain V (space d),
    by rintro _ ⟨i,h⟩; cases i <;> contradiction⟩
  exact enter .empty env cmd allowed budget (by rintro _ ⟨i,h⟩; cases i <;> contradiction) 0

open BM4FixedCap (Seq B)

local instance : IsWellOrder GeneratedArray GeneratedStrictDescent where
  wf := Z2BM4.RowReflection.matrixWellOrder.wellFounded
  trichotomous x y f g := (Z2BM4.RowReflection.matrixWellOrder.trichotomy x y).resolve_right (fun h => h.elim f g)

theorem programBound [BM4Numeric.Palette] {R : Nat → Nat → Prop} [IsWellOrder Nat R]
    {φ : BM4PassiveRules.FormulaR} {V g} (cap : 2 ≤ V) (rep : ∀ y x, R y x → φ y x = 0)
    (proof : Seq BM4Numeric.model V [B (BM4PassiveRules.nonemptySet BM4PassiveRules.P),
      B (BM4PassiveRules.noLeast φ BM4PassiveRules.P)] g) :
    Ordinal.type R < BM4PassiveRules.rowOrdinal V := by
  let cmd := BM4PassiveRules.directChallenge rep cap proof
  let initial := start BM4Numeric.supply V _ cmd.1 cmd.2
  obtain ⟨f,below,mono⟩ := rank Z2BM4.RowReflection.matrixWellOrder (by omega)
    (BM4UpperIntrinsicTokenOrigin.externalZero _) initial
  have bounds : Ordinal.type R ≤ Ordinal.typein GeneratedStrictDescent initial.state.world.matrix := by
    rw [← Ordinal.type_subrel]
    exact Ordinal.type_le_iff'.mpr ⟨RelEmbedding.ofMonotone (fun x => ⟨f x,below x⟩) (fun _ _ h => mono h)⟩
  apply bounds.trans_lt
  exact (Ordinal.typein_lt_typein GeneratedStrictDescent).mpr (BM4UpperIntrinsicFueledDispatch.initialBelow V _)

theorem fragmentBound [BM4Numeric.Palette] {R : Nat → Nat → Prop} [IsWellOrder Nat R]
    {φ : BM4PassiveRules.FormulaR} {n g} (hn : 2 ≤ n) (rep : ∀ y x, R y x → φ y x = 0)
    (proof : Seq BM4Numeric.model (n+1) [B (BM4PassiveRules.nonemptySet BM4PassiveRules.P),
      B (BM4PassiveRules.noLeast φ BM4PassiveRules.P)] g) :
    Ordinal.type R < BM4PassiveRules.rowOrdinal (n+1) :=
  programBound (by omega) rep proof

#print axioms advance
#print axioms rank
#print axioms programBound
#print axioms fragmentBound

end BM4SharedRow

import SharedRecords

namespace BM4SharedRow

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1IntrinsicGeometry (World)
open Item1IntrinsicCode (Var Vars)
open BM4UpperIntrinsicDescriptor (Tag row Code Layout Ordinary Param args)
open BM4UpperIntrinsicDescriptorHeap (NameSource Token)
open BM4UpperIntrinsicDeclarationHistory (Directory Prefix)
open BM4UpperIntrinsicStoredValue (Ref Value)
open BM4UpperIntrinsicStoredAllocation (Ready)
open BM4UpperIntrinsicFuelAllocation (Reserve Chain)
open BM4UpperIntrinsicSourceTree (Permission SourcedWith SourcedValueWith)
open BM4UpperIntrinsicReceiptHistory (Seen)
open BM4UpperIntrinsicQuantified (N S)
open BM4Passive (link_lt)

variable {I : Structure sig} {V : Nat} {src : NameSource I} {tab : Directory I}
variable {w w' : World} {Γ : List (Tag I)} {P : I.Carrier S} {hist : List (I.Carrier N)}
variable {ok : Permission I}

abbrev Active (src : NameSource I) (tab : Directory I) (w : World) (V : Nat) (Γ : List (Tag I)) :=
  BM4UpperIntrinsicStoredValue.Env (V := V) src tab w w.active Γ

abbrev Running (env : Active src tab w V Γ) (d : Nat) :=
  Funds w V w.active d Γ (fun x => (env x).col)

structure Good (w : World) (ok : Permission I) (P : I.Carrier S) (hist : List (I.Carrier N))
    {a : Tag I} (v : Value I V a) : Prop where
  paid : Paid w V v
  source : SourcedValueWith ok v
  seen : Seen P hist v

abbrev GoodEnv (ok : Permission I) (P : I.Carrier S) (hist : List (I.Carrier N))
    (env : Active src tab w V Γ) := ∀ {a} (x : Var Γ a), Good w ok P hist (env x).value

theorem Good.mono {a} {v : Value I V a} {more} (h : Good w ok P hist v)
    (inc : ∀ n ∈ hist, n ∈ more) : Good w ok P more v := ⟨h.paid,h.source,h.seen.mono inc⟩

structure Move (w : World) where
  world : World
  down : GeneratedStrictDescent world.matrix w.matrix
  beyond : w.active ≤ world.active
  labels : ∀ i < w.active, world.labels i = w.labels i
  parents : ∀ i < w.active, ∀ k, parent k world.matrix.val.raw i = parent k w.matrix.val.raw i

def Move.env (m : Move w) (env : Active src tab w V Γ)
    (live : ∀ {a} (x : Var Γ a), Edge m.world (row a) (env x).col m.world.active) :
    Active src tab m.world V Γ :=
  fun x => ⟨(env x).value,(env x).valid.prefix (link_lt (env x).edge) (fun _ h => h)
    m.labels (BM4Passive.preservedEdge m.parents),live x⟩

theorem Move.good (m : Move w) {env : Active src tab w V Γ} (live)
    (h : GoodEnv ok P hist env) : GoodEnv ok P hist (m.env env live) :=
  fun x => ⟨(h x).paid.prefix (env x).valid (link_lt (env x).edge) (BM4Passive.preservedEdge m.parents),
    (h x).source,(h x).seen⟩

structure Slot (env : Active src tab w V Γ) (r d : Nat) where
  ready : Ready env r
  saved : Funds w V ready.site.binder d Γ (fun x => (env x).col)
  run : Running env d
  nextHigh : r = V → ∀ j, Edge w V ready.site.binder (run.chain.mark j)

structure Prepared (env : Active src tab w V Γ) (r d floor : Nat) extends Move w where
  live : ∀ {a} (x : Var Γ a), Edge world (row a) (env x).col world.active
  slot : Slot (toMove.env env live) r d
  above : floor ≤ slot.ready.site.binder

private theorem useRow {env : Active src tab w V Γ} (paid : EnvPaid (H := V) env)
    (high : Nat → Prop) (owners : ∀ {a} (x : Var Γ a), row a = V → high (env x).col)
    {out : World} {tip} (lo : ∀ {k i}, k < V → Edge w k i w.active → Edge out k i tip)
    (hi : ∀ i, high i → Edge out V i tip) :
    ∀ {a} (x : Var Γ a), Edge out (row a) (env x).col tip := by
  intro a x
  rcases (paid x).fits.lt_or_eq with lt | eq
  · exact lo lt (env x).edge
  · exact eq ▸ hi _ (owners x eq)

noncomputable def prepare (wf : WellFounded GeneratedStrictDescent)
    {env : Active src tab w V Γ} (trace : Prefix src tab) {r d} (fit : r ≤ V) (pos : 0 < V)
    (floor : Nat) (budget : Running env (d+1)) (paid : EnvPaid (H := V) env) :
    Prepared env r d floor := by
  let high := highAt V Γ (fun x => (env x).col)
  let s := single wf pos (max trace.limit floor) high budget.chain budget.protect
  let m : Move w := ⟨s.world,s.down,s.beyond,s.labels,s.parents⟩
  have own {a} (x : Var Γ a) (h : row a=V) : high (env x).col := ⟨a,x,h,rfl⟩
  have live : ∀ {a} (x : Var Γ a), Edge m.world (row a) (env x).col m.world.active :=
    useRow paid high (@own) (fun h e => s.lowRun h e) s.highRun
  let next : Active src tab m.world V Γ := m.env env live
  have bound : max trace.limit floor ≤ s.binder := (Nat.le_max_left _ _).trans s.fresh
  let ready : Ready next r := ⟨⟨s.binder,lowerEdge fit s.live,s.room⟩,
    trace.vacant ((Nat.le_max_left _ _).trans bound),useRow paid high (@own) (fun h e => s.lowSlot h e) s.highSlot⟩
  exact ⟨m,live,⟨ready,⟨s.saved,fun x hr j => s.savedGuard _ (own x hr) j⟩,
    ⟨s.running,fun x hr j => s.runGuard _ (Or.inl (own x hr)) j⟩,fun _ j => s.runGuard _ (Or.inr rfl) j⟩,
    (Nat.le_max_right _ _).trans bound⟩

def Slot.body {env : Active src tab w V Γ} {r d e caps} (s : Slot env r d) (addr : Nat)
    (refs : Vars Γ caps) (le : e ≤ d) :
    Funds (s.ready.site.install addr) V s.ready.site.binder e caps (fun x => (env (refs.get x)).col) := by
  let f := s.saved.take le
  let site := s.ready.site
  have before := Nat.le_of_lt (link_lt site.reserved)
  refine ⟨f.chain.resize site addr before,?_⟩
  intro a x hr j
  exact (site.installEdges addr (Nat.le_trans (Nat.le_of_lt (link_lt (f.chain.endEdge j))) before) V).trans
    (f.guard (refs.get x) hr j)

def Slot.after {env : Active src tab w V Γ} {r d t tab'} (s : Slot env r d) (addr : Nat)
    (next : Active src tab' (s.ready.site.install addr) V (t::Γ))
    (sameRow : row t = r) (head : (next Var.newest).col = s.ready.site.binder)
    (tail : ∀ {a} (x : Var Γ a), (next x.weaken).col = (env x).col) : Running next d := by
  let site := s.ready.site
  refine ⟨s.run.chain.resize site addr (Nat.le_refl _),?_⟩
  rintro a ⟨(_|i),hit⟩ hr j
  · cases hit
    change Edge _ V (next Var.newest).col (s.run.chain.mark j)
    rw [head]
    exact (site.installEdges addr (Nat.le_of_lt (link_lt (s.run.chain.endEdge j))) V).trans (s.nextHigh (sameRow.symm.trans hr) j)
  · let old : Var Γ a := ⟨i,hit⟩
    change Edge _ V (next old.weaken).col (s.run.chain.mark j)
    rw [tail old]
    exact (site.installEdges addr (Nat.le_of_lt (link_lt (s.run.chain.endEdge j))) V).trans (s.run.guard old hr j)

theorem Slot.oldGood {env : Active src tab w V Γ} {r d} (s : Slot env r d) (addr : Nat)
    (good : GoodEnv ok P hist env) {a} (x : Var Γ a) :
    Good (s.ready.site.install addr) ok P hist (env x).value :=
  ⟨(good x).paid.prefix (env x).valid (link_lt (env x).edge)
    (fun before edge => (s.ready.site.installEdges addr (Nat.le_of_lt before) _).trans edge),
    (good x).source,(good x).seen⟩

private theorem consGood {tab' t} (next : Active src tab' w' V (t::Γ))
    (head : Good w' ok P hist (next Var.newest).value)
    (tail : ∀ {a} (x : Var Γ a), Good w' ok P hist (next x.weaken).value) : GoodEnv ok P hist next := by
  rintro a ⟨(_|i),hit⟩
  · cases hit; exact head
  · exact tail ⟨i,hit⟩

theorem Slot.ordinary {env : Active src tab w V Γ} {t d e caps} (s : Slot env (row t) d)
    (addr : Nat) (fit : row t ≤ V) (bound : e≤d) (kind : Ordinary t) (refs : Vars Γ caps)
    (body : ∀ p : Param t, Code I V (args t p ++ caps) e)
    (allowed : ∀ p, SourcedWith ok (body p)) (good : GoodEnv ok P hist env) :
    let out := BM4UpperIntrinsicStoredAllocation.ordinary env kind refs body s.ready addr
    Nonempty (Running out.env d) ∧ GoodEnv ok P hist out.env := by
  refine ⟨⟨s.after addr _ rfl rfl (fun _ => rfl)⟩,consGood _ ?_ (fun x => s.oldGood addr good x)⟩
  exact ⟨.record fit (s.body addr refs bound) (fun x => (s.oldGood addr good (refs.get x)).paid),
    .record allowed (fun x => (good (refs.get x)).source),
    .record (fun n hit => by cases hit; exact False.elim kind) (fun x => (good (refs.get x)).seen)⟩

theorem Slot.fresh {env : Active src tab w V Γ} {r d D} (s : Slot env r d) (addr : Nat) (fit : r ≤ V)
    (info : BM4UpperIntrinsicStoredAllocation.SourceAt src tab s.ready.site.binder r D) (good : GoodEnv ok P hist env) :
    let out := BM4UpperIntrinsicStoredAllocation.fresh env s.ready info addr
    Nonempty (Running out.env d) ∧ GoodEnv ok P hist out.env := by
  refine ⟨⟨s.after addr _ rfl rfl (fun _ => rfl)⟩,consGood _ ?_ (fun x => s.oldGood addr good x)⟩
  refine ⟨.record fit (Funds.zero _ _ _ _ _) ?_,.record (fun p => nomatch p) ?_,.record (fun n hit => by cases hit) ?_⟩
  all_goals rintro a ⟨i,hit⟩; cases i <;> contradiction

theorem Slot.pack {env : Active src tab w V Γ} {d Y r D} (s : Slot env 0 d) (addr : Nat) (n : I.Carrier N)
    (m : Var Γ (.marker Y r D)) (v : Var Γ (.base ⟨r,D n⟩))
    (away : BM4UpperIntrinsicTokenOrigin.External src P) (good : GoodEnv ok P hist env) :
    let out := BM4UpperIntrinsicStoredAllocation.pack env n m v s.ready addr
    Nonempty (Running out.env d) ∧ GoodEnv ok P hist out.env := by
  refine ⟨⟨s.after addr _ rfl rfl (fun _ => rfl)⟩,consGood _ ?_ (fun x => s.oldGood addr good x)⟩
  have never (x : I.Carrier N) (eq : Token n Y = Token x P) : x ∈ hist := by
    have inj {k l : I.Carrier N} {A B : I.Carrier S} (h : Token k A=Token l B) : A=B := by cases h; rfl
    exact False.elim (away _ ((inj eq).symm.trans (env m).valid.shape.1))
  refine ⟨.record (Nat.zero_le _) (Funds.zero _ _ _ _ _) ?_,.record (fun p => nomatch p) ?_,.record never ?_⟩
  all_goals
    rintro a ⟨(_|(_|i)),hit⟩
    · cases hit; first | exact (s.oldGood addr good m).paid | exact (good m).source | exact (good m).seen
    · cases hit; first | exact (s.oldGood addr good v).paid | exact (good v).source | exact (good v).seen
    · exact nomatch hit

theorem Slot.receipt {env : Active src tab w V Γ} {d} (s : Slot env 0 d) (addr : Nat) (y : I.Carrier N)
    (away : BM4UpperIntrinsicTokenOrigin.External src P) (member : y ∈ hist) (good : GoodEnv ok P hist env) :
    let out := BM4UpperIntrinsicStoredAllocation.receipt env away y s.ready addr
    Nonempty (Running out.env d) ∧ GoodEnv ok P hist out.env := by
  refine ⟨⟨s.after addr _ rfl rfl (fun _ => rfl)⟩,consGood _ ?_ (fun x => s.oldGood addr good x)⟩
  refine ⟨.record (Nat.zero_le _) (Funds.zero _ _ _ _ _) ?_,.record (fun p => nomatch p) ?_,
    .record (fun n hit => by cases hit; exact member) ?_⟩
  all_goals rintro a ⟨i,hit⟩; cases i <;> contradiction

structure Bank (env : Active src tab w V Γ) (d n : Nat) where
  raw : Reserve env V (space d) n
  saved : ∀ i {a} (x : Var Γ a), row a = V → ∀ j, Edge w V (env x).col ((raw.saved i).mark j)
  run : ∀ {a} (x : Var Γ a), row a = V → ∀ j, Edge w V (env x).col (raw.running.mark j)

structure ManyReady (env : Active src tab w V Γ) (d n : Nat) extends Move w where
  live : ∀ {a} (x : Var Γ a), Edge world (row a) (env x).col world.active
  bank : Bank (toMove.env env live) d n

noncomputable def prepareMany (wf : WellFounded GeneratedStrictDescent)
    {env : Active src tab w V Γ} (trace : Prefix src tab) {d} (pos : 0 < V)
    (n : Nat) (budget : Running env (d+1)) (paid : EnvPaid (H := V) env) :
    ManyReady env d n := by
  let high := highAt V Γ (fun x => (env x).col)
  let s := many wf pos n trace.limit high budget.chain budget.protect
  let m : Move w := ⟨s.world,s.down,s.beyond,s.labels,s.parents⟩
  have own {a} (x : Var Γ a) (h : row a=V) : high (env x).col := ⟨a,x,h,rfl⟩
  have live : ∀ {a} (x : Var Γ a), Edge m.world (row a) (env x).col m.world.active :=
    useRow paid high (@own) (fun h e => s.lowRun h e) s.highRun
  let next : Active src tab m.world V Γ := m.env env live
  let raw : Reserve next V (space d) n :=
    ⟨s.site,fun j => trace.vacant ((Nat.le_max_left _ _).trans (s.fresh j)),s.live,s.ordered,
      fun j => useRow paid high (@own) (fun h e => s.lowSlot h e j) (fun i hi => s.highSlot i hi j),
      s.saved,s.running,s.room⟩
  exact ⟨m,live,⟨raw,fun i {_} x hr j => s.savedGuard i _ (own x hr) j,
    fun x hr j => s.runGuard _ (own x hr) j⟩⟩

def Bank.head {env : Active src tab w V Γ} {d n r} (bank : Bank env d (n+1)) (low : r < V) :
    Slot env r d :=
  ⟨bank.raw.head low,⟨bank.raw.saved 0,bank.saved 0⟩,⟨bank.raw.running,bank.run⟩,
    fun eq => False.elim ((Nat.ne_of_lt low) eq)⟩

def Bank.tail {env : Active src tab w V Γ} {d n t caps e} (bank : Bank env d (n+1))
    (low : row t < V) (kind : Ordinary t) (refs : Vars Γ caps) (body : ∀ p, Code I V (args t p ++ caps) e)
    (addr : Nat) :
    Bank (BM4UpperIntrinsicStoredAllocation.ordinary env kind refs body (bank.raw.head low) addr).env d n := by
  let site := (bank.raw.head low).site
  refine ⟨bank.raw.ordinary low kind refs body addr,?_,?_⟩
  · rintro j a ⟨(_|i),hit⟩ hr l
    · cases hit; exact False.elim ((Nat.ne_of_lt low) hr)
    · let x : Var Γ a := ⟨i,hit⟩
      have prior := link_lt ((bank.raw.saved j.succ).endEdge l)
      have inside := link_lt (bank.raw.active j.succ 0 (Nat.zero_lt_of_lt low))
      exact (site.installEdges addr (Nat.le_of_lt (Nat.lt_trans prior inside)) _).trans (bank.saved j.succ x hr l)
  · rintro a ⟨(_|i),hit⟩ hr l
    · cases hit; exact False.elim ((Nat.ne_of_lt low) hr)
    · let x : Var Γ a := ⟨i,hit⟩
      exact (site.installEdges addr (Nat.le_of_lt (link_lt (bank.raw.running.endEdge l))) _).trans (bank.run x hr l)

structure Finished (src : NameSource I) (tab : Directory I) (V d : Nat)
    (ok : Permission I) (P : I.Carrier S) (hist : List (I.Carrier N)) (w : World) (Δ : List (Tag I)) where
  world : World
  smaller : world.matrix = w.matrix ∨ GeneratedStrictDescent world.matrix w.matrix
  env : Active src tab world V Δ
  run : Running env d
  good : GoodEnv ok P hist env

noncomputable def runBatch {d n spec Γ Δ} (layout : Layout I V d n spec Γ Δ)
    (body : BM4UpperIntrinsicSevenBatch.Bodies V spec)
    (source : ∀ i p, SourcedWith ok (body i p))
    {w : World} (env : Active src tab w V Γ) (bank : Bank env d n) (addr : Nat)
    (good : GoodEnv ok P hist env) : Finished src tab V d ok P hist w Δ := by
  induction layout generalizing w addr with
  | nil => exact ⟨w,Or.inl rfl,env,⟨bank.raw.running,bank.run⟩,good⟩
  | @cons n spec Γ Δ low kind fit refs tail ih =>
    let first := bank.head low
    let out := BM4UpperIntrinsicStoredAllocation.ordinary env kind refs (body 0) first.ready addr
    let next := bank.tail low kind refs (body 0) addr
    have sane : GoodEnv ok P hist out.env := (first.ordinary addr low.le fit kind refs (body 0) (source 0) good).2
    let rest := ih (fun i => body i.succ) (fun i => source i.succ) out.env next (addr+1) sane
    exact ⟨rest.world,Or.inr (rest.smaller.elim (fun eq => eq ▸ out.down) (fun h => h.trans out.down)),
      rest.env,rest.run,rest.good⟩

#print axioms prepare
#print axioms Slot.ordinary
#print axioms Slot.fresh
#print axioms Slot.pack
#print axioms Slot.receipt
#print axioms runBatch

end BM4SharedRow

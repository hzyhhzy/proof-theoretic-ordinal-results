import SharedRowAudit

namespace BM4SharedRow

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1IntrinsicGeometry (World)
open Item1IntrinsicCode (Var Vars)
open BM4UpperIntrinsicDescriptor (Tag row Param args)
open BM4UpperIntrinsicFuelAllocation (Chain)
open BM4UpperIntrinsicStoredValue (Value Valid Ref)
open BM4UpperIntrinsicDeclarationHistory (Directory)
open BM4UpperIntrinsicDescriptorHeap (NameSource Token)
open BM4UpperIntrinsicStoredTransfers (State appendEnv)
open Item1RankedReference (copyColumn)
open BM4UpperIntrinsicCopyNames (copyNames)
open BM4Passive (link_lt)

variable {I : Structure sig} {V H : Nat} {src : NameSource I} {tab : Directory I}
variable {w w' : World} {Γ : List (Tag I)}

def highAt (H : Nat) (Γ : List (Tag I)) (cols : ∀ {a}, Var Γ a → Nat) (i : Nat) : Prop :=
  ∃ (a : Tag I) (x : Var Γ a), row a = H ∧ cols x = i

structure Funds (w : World) (H tip grade : Nat) (Γ : List (Tag I))
    (cols : ∀ {a}, Var Γ a → Nat) where
  chain : Chain w H tip (space grade)
  guard : ∀ {a} (x : Var Γ a), row a = H → ∀ j, Edge w H (cols x) (chain.mark j)

theorem Funds.protect {tip grade} {cols : ∀ {a}, Var Γ a → Nat}
    (f : Funds w H tip grade Γ cols) : Protect f.chain (highAt H Γ cols) := by
  rintro i ⟨a,x,hr,rfl⟩ j
  exact f.guard x hr j

theorem space_mono : Monotone space := by
  apply monotone_nat_of_le_succ
  intro d
  simp [space]
  omega

def Funds.take {tip d e} {cols : ∀ {a}, Var Γ a → Nat}
    (f : Funds w H tip d Γ cols) (le : e ≤ d) : Funds w H tip e Γ cols :=
  ⟨f.chain.take (space_mono le),fun x h j => f.guard x h (j.castLE (space_mono le))⟩

def Funds.zero (w : World) (H tip : Nat) (Γ : List (Tag I)) (cols : ∀ {a}, Var Γ a → Nat) :
    Funds w H tip 0 Γ cols :=
  ⟨⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun _ _ j => Fin.elim0 j⟩

inductive Paid (w : World) (H : Nat) : {a : Tag I} → Value I V a → Prop where
  | record {a col addr caps} {kids : ∀ {b}, Var caps b → Value I V b} {grade body bounded}
      (fits : row a ≤ H)
      (funds : Funds w H col grade caps (fun x => (kids x).col))
      (children : ∀ {b} (x : Var caps b), Paid w H (kids x)) :
      Paid w H (.record (t := a) col addr caps kids grade body bounded)

theorem Paid.fits {a} {v : Value I V a} (h : Paid w H v) : row a ≤ H := by cases h; assumption

noncomputable def Paid.funds {a} {v : Value I V a} (h : Paid w H v) :
    Funds w H v.col v.grade v.caps (fun x => (v.child x).col) :=
  Classical.choice (by cases h with | record _ f _ => exact ⟨f⟩)

theorem Paid.child {a} {v : Value I V a} (h : Paid w H v) {b} (x : Var v.caps b) :
    Paid w H (v.child x) := by cases h with | record _ _ children => exact children x

abbrev EnvPaid {ep : Nat} (env : BM4UpperIntrinsicStoredValue.Env (V := V) src tab w ep Γ) :=
  ∀ {a} (x : Var Γ a), Paid w H (env x).value

theorem Paid.«prefix» {a} {v : Value I V a} (old : Paid w H v) (ok : Valid src tab w v)
    {endCol} (before : v.col < endCol)
    (edges : ∀ {k i j}, j < endCol → Edge w k i j → Edge w' k i j) : Paid w' H v := by
  induction old with
  | @record a col addr caps kids grade body bounded fits f children ih =>
    have inside (j) := Nat.lt_trans (link_lt (f.chain.endEdge j)) before
    apply Paid.record fits
      ⟨⟨f.chain.mark,fun i j lt => edges (inside j) (f.chain.ordered i j lt),
        fun j => edges before (f.chain.endEdge j)⟩,fun x h j => edges (inside j) (f.guard x h j)⟩
    exact fun x => ih x (ok.child x) (Nat.lt_trans (link_lt (ok.edge x)) before)

theorem Paid.copy {a} {v : Value I V a} (old : Paid w H v) (ok : Valid src tab w v)
    {array : ValidArray} (c : ExpansionContext array) (before : v.col < c.lastIndex)
    (edges : ∀ {k i j}, j < c.lastIndex → Edge w k i j →
      Edge w' k (copyColumn c 1 i) (copyColumn c 1 j)) :
    Paid w' H (v.rename (copyNames src c) (copyColumn c 1)) := by
  let σ := copyNames src c
  let shift := copyColumn c 1
  induction old with
  | @record a col addr caps kids grade body bounded fits f children ih =>
    let recd := Value.record (t := a) col addr caps kids grade body bounded
    have inside (j) := Nat.lt_trans (link_lt (f.chain.endEdge j)) before
    let ch : Chain w' H (shift col) (space grade) :=
      ⟨fun j => shift (f.chain.mark j),fun i j lt => edges (inside j) (f.chain.ordered i j lt),
        fun j => edges before (f.chain.endEdge j)⟩
    refine Paid.record (by rw [σ.rowTag]; exact fits) ⟨ch,?_⟩ ?_
    · intro b x hr j
      obtain ⟨a',z,same,idx⟩ := σ.preimage x
      subst b
      obtain rfl : σ.var z = x := BM4UpperIntrinsicCopyNames.Renaming.varEq idx
      change Edge w' H ((recd.rename σ shift).child (recd.rename_caps σ shift ▸ σ.var z)).col _
      have same := congrArg Value.col (recd.rename_child σ shift (show Var recd.caps a' from z))
      exact (same.trans (Value.rename_col σ shift _)).symm ▸
        edges (inside j) (f.guard z ((σ.rowTag _).symm.trans hr) j)
    · intro b x
      obtain ⟨a',z,same,idx⟩ := σ.preimage x
      subst b
      obtain rfl : σ.var z = x := BM4UpperIntrinsicCopyNames.Renaming.varEq idx
      change Paid w' H ((recd.rename σ shift).child (recd.rename_caps σ shift ▸ σ.var z))
      exact (recd.rename_child σ shift (show Var recd.caps a' from z)).symm ▸
        ih z (ok.child z) (Nat.lt_trans (link_lt (ok.edge z)) before)

abbrev AtState (H : Nat) (q : State src V) :=
  Funds q.world H q.world.active q.fuel q.context (fun x => (q.env x).col)

private theorem appendPaid {ep Γ Δ}
    (l : BM4UpperIntrinsicStoredValue.Env (V := V) src tab w ep Γ)
    (r : BM4UpperIntrinsicStoredValue.Env (V := V) src tab w ep Δ)
    (left : EnvPaid (H := H) l) (right : EnvPaid (H := H) r) : EnvPaid (H := H) (appendEnv (@l) (@r)) := by
  induction Γ with
  | nil => exact right
  | cons a Γ ih =>
    rintro b ⟨(_|i),tag⟩
    · cases tag; exact left .newest
    · exact ih (fun x => l x.weaken) (fun x => left x.weaken) ⟨i,tag⟩

private theorem appendTop {T : Type} {f : T → Nat} {G L : List T}
    {prop : Nat → Prop} {P : T → Type} (col : ∀ {a}, P a → Nat)
    (l : ∀ {a}, Var G a → P a) (r : ∀ {a}, Var L a → P a)
    (below : ∀ {a}, Var G a → f a < H)
    (old : ∀ {a} (v : Var L a), f a = H → prop (col (r v))) :
    ∀ {a} (v : Var (G++L) a), f a = H → prop (col (appendEnv (@l) (@r) v)) := by
  induction G with
  | nil => exact old
  | cons a G ih =>
    rintro b ⟨(_|i),tag⟩ hr
    · cases tag; exact False.elim ((Nat.ne_of_lt (below .newest)) hr)
    · exact ih (fun x => l x.weaken) (fun x => below x.weaken) ⟨i,tag⟩ hr

theorem callPaid (wf : WellFounded GeneratedStrictDescent) (q : State src V) {t}
    (f : Var q.context t) (p : Param t) (xs : Vars q.context (args t p))
    (paid : EnvPaid (H := H) q.env) :
    let out := (BM4UpperIntrinsicStoredTransfers.call wf q f p xs).out
    Nonempty (AtState H out) ∧ EnvPaid (H := H) out.env := by
  let target := q.env f
  let move := BM4Passive.callFromEdge wf q.world (target.valid.callablePositive p) target.edge target.value.grade
  let fnds := (paid f).funds
  have before := link_lt target.edge
  let chain := fnds.chain.transfer before (fun inside e => BM4Passive.preservedEdge move.parents inside e)
    (fun e => move.captured e)
  refine ⟨⟨⟨chain,?_⟩⟩,?_⟩
  · intro a v hr j
    apply appendTop (f := row) (P := fun a => Ref (V := V) src q.table move.world move.world.active a)
      (prop := fun i => Edge move.world H i (chain.mark j))
      (fun v => v.value.col) _ _ (fun x => Nat.lt_of_lt_of_le (BM4UpperIntrinsicDescriptorMachine.lower t p x) (paid f).fits)
      _ v hr
    intro b x hx
    exact BM4Passive.preservedEdge move.parents (Nat.lt_trans (link_lt (fnds.chain.endEdge j)) before) (fnds.guard x hx j)
  · apply appendPaid
    · intro a x
      let v := q.env (xs.get x)
      exact (paid (xs.get x)).prefix v.valid (link_lt v.edge) (BM4Passive.preservedEdge move.parents)
    · intro a x
      exact ((paid f).child x).prefix (target.valid.child x) (Nat.lt_trans (link_lt (target.valid.edge x)) before)
        (BM4Passive.preservedEdge move.parents)

private theorem retypePaid {i a b} (eq : a=b) (v : Ref (V := V) src tab w i a)
    (old : Paid w H v.value) : Paid w H ((eq ▸ v : Ref _ _ _ _ b).value) := by cases eq; exact old

theorem unpackPaid (wf : WellFounded GeneratedStrictDescent) (q : State src V)
    {Y r D n} (wide : r ≤ V) (m : Var q.context (.marker Y r D)) (t : Var q.context (Token n Y))
    (p : Param (.base ⟨r,D n⟩)) (xs : Vars q.context (args (.base ⟨r,D n⟩) p))
    (paid : EnvPaid (H := H) q.env) :
    let out := (BM4UpperIntrinsicStoredTransfers.openToken wf q wide m t p xs).out
    Nonempty (AtState H out) ∧ EnvPaid (H := H) out.env := by
  let token := q.env t
  let key := q.env m
  let fields := BM4UpperIntrinsicStoredLookup.read token key.valid.shape.2 key.valid.shape.1
  have registered : Edge q.world r key.col token.col := by
    change Edge _ _ key.value.col token.col
    rw [←fields.keyAt]; exact fields.key.edge
  have before := link_lt token.edge
  let move := BM4Passive.openFromEdge wf q.world (fields.payload.valid.callablePositive p) key.edge registered before 0
  let c := move.expansion
  let val := fields.payload
  have fieldPaid : Paid q.world H val.value := (paid t).child _
  have copyPaid : Paid move.world H (val.value.rename (copyNames src c) (copyColumn c 1)) := by
    apply fieldPaid.copy val.valid c (Nat.lt_of_lt_of_eq (Nat.lt_trans (link_lt val.edge) before) move.atUse.symm)
    intro k i j hj edge
    change Edge _ _ (copyColumn move.expansion 1 i) (copyColumn move.expansion 1 j)
    rw [←move.relocation]
    exact move.mapEdge (move.atUse ▸ hj) edge
  refine ⟨⟨Funds.zero _ _ _ _ _⟩,?_⟩
  rintro a ⟨(_|i),hit⟩
  · cases hit; apply retypePaid; exact copyPaid
  · let v := q.env (xs.get ⟨i,hit⟩)
    exact (paid (xs.get ⟨i,hit⟩)).prefix v.valid (link_lt v.edge) (BM4Passive.preservedEdge move.parents)

#print axioms callPaid
#print axioms unpackPaid

end BM4SharedRow

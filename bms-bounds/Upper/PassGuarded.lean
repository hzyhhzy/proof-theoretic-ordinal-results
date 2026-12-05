import PassSupport

namespace BM4PassiveRules

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1IntrinsicCode (Var Vars)
open BM4UpperIntrinsicQuantified (N S Ty RowFormula clash kont mem proc read rank)
open BM4UpperIntrinsicDescriptor (Tag)
open BM4UpperIntrinsicSevenCompiler (Cmd)
open BM4FixedCap (T B K Seq ValueProof)

section Rules
variable {I : Structure.{0,0,0,0} sig} {V : Nat}

private def save {Γ Δ t d e} (fuel : e ≤ d) (cap : BM4UpperIntrinsicDescriptor.row t ≤ V)
    (ordinary : BM4UpperIntrinsicDescriptor.Ordinary t) (refs : Vars Γ Δ)
    (body : ∀ p, Cmd I V (BM4UpperIntrinsicDescriptor.args t p ++ Δ) e)
    (next : Cmd I V (t::Γ) d) : Cmd I V Γ (d+1) :=
  ⟨.alloc fuel cap ordinary refs (fun p => (body p).1) next.1, fun p => (body p).2,next.2⟩

private def call {Γ t d} (cap : BM4UpperIntrinsicDescriptor.row t ≤ V) (f : Var Γ t)
    (p : BM4UpperIntrinsicDescriptor.Param t) (xs : Vars Γ (BM4UpperIntrinsicDescriptor.args t p)) :
    Cmd I V Γ d := ⟨.call cap f p xs,trivial⟩

def clashRight {q r s g C} {a : I.Carrier q → Ty I r} {b : I.Carrier q → Ty I s}
    (cap : max r s + 2 ≤ V) (prem : ∀ x, Seq I V (B ⟨r,a x⟩::B ⟨s,b x⟩::C) g) :
    Seq I V (K (clash a b)::C) (g+1) := by
  intro Γ d fuel env
  cases d with
  | zero => omega
  | succ d =>
    cases env with | cons k refs =>
      apply save (t := B (clash a b)) (e := g) (by omega) (by change max r s+1 ≤ V; omega) trivial refs
      · intro x; exact prem x (Nat.le_refl _) (Vars.id _)
      · exact call (t := K (clash a b)) cap k.weaken () (.cons .newest .nil)

def clashLeft {q r s g h C} {a : I.Carrier q → Ty I r} {b : I.Carrier q → Ty I s}
    (cap : max r s + 1 ≤ V) (x : I.Carrier q)
    (one : Seq I V (K ⟨r,a x⟩::C) g) (two : Seq I V (K ⟨s,b x⟩::C) h) :
    Seq I V (B (clash a b)::C) (max g (h+1)+1) := by
  intro Γ d fuel env
  cases d with
  | zero => omega
  | succ d =>
    cases env with | cons f refs =>
      apply save (t := K ⟨r,a x⟩) (e := h+1) (by omega) (by change r+1 ≤ V; omega) trivial (.cons f refs)
      · intro _
        apply save (t := K ⟨s,b x⟩) (e := 0) (by omega) (by change s+1 ≤ V; omega) trivial
          (.cons (Var.newest (A := B ⟨r,a x⟩)) (.cons (⟨1,rfl⟩ : Var _ (B (clash a b))) .nil))
        · intro _
          exact call (t := B (clash a b)) (by change max r s + 1 ≤ V; omega) ⟨2,rfl⟩ x
            (.cons ⟨1,rfl⟩ (.cons .newest .nil))
        · exact two (Nat.le_refl _) (.cons .newest (Vars.id C).weaken.weaken.weaken)
      · exact one (by omega) (.cons .newest refs.weaken)

open BM4UpperIntrinsicQuantified (five peak)

def fiveRight {q i j k l m g C} {a : I.Carrier q → Ty I i} {b : I.Carrier q → Ty I j}
    {c : I.Carrier q → Ty I k} {e : I.Carrier q → Ty I l} {f : I.Carrier q → Ty I m}
    (cap : peak i j k l m + 2 ≤ V)
    (prem : ∀ x, Seq I V (B ⟨i,a x⟩::B ⟨j,b x⟩::B ⟨k,c x⟩::B ⟨l,e x⟩::B ⟨m,f x⟩::C) g) :
    Seq I V (K (five a b c e f)::C) (g+1) := by
  intro Γ d fuel env
  cases d with
  | zero => omega
  | succ d =>
    cases env with | cons goal refs =>
      apply save (t := B (five a b c e f)) (e := g) (by omega) (by change peak i j k l m + 1 ≤ V; omega) trivial refs
      · intro x; exact prem x (Nat.le_refl _) (Vars.id _)
      · exact call (t := K (five a b c e f)) cap goal.weaken () (.cons .newest .nil)

private def useValue {C g h} (a : T I) (cap : a.1+1 ≤ V) (left : Seq I V (K a::C) g)
    (right : Seq I V (B a::C) h) : Seq I V C (max g h + 1) := by
  intro Γ d fuel refs
  cases d with
  | zero => omega
  | succ d =>
    apply save (t := K a) (e := h) (by omega) cap trivial refs
    · intro _; exact right (Nat.le_refl _) (Vars.id _)
    · exact left (by omega) (.cons .newest refs.weaken)

private inductive Offers (I : Structure.{0,0,0,0} sig) (V : Nat) (C : List (Tag I)) : List (T I) → Type where
  | nil : Offers I V C []
  | cons {a xs} (cap : a.1+1 ≤ V) (g : Nat) (head : Seq I V (K a::C) g) (tail : Offers I V C xs) :
      Offers I V C (a::xs)

private def Offers.cost {C} : {xs : List (T I)} → Offers I V C xs → Nat
  | _, .nil => 0
  | _, .cons _ g _ tail => max g tail.cost + 1

private def Offers.deliver {C} : {xs : List (T I)} → (offers : Offers I V C xs) → {D : List (Tag I)} →
    Vars D C → (∀ {Γ d}, Vars Γ D → Vars Γ (xs.map B) → Cmd I V Γ d) → Seq I V D offers.cost
  | _, .nil, _, _, next => fun _ env => next env .nil
  | _, .cons (a := a) cap g head tail, D, select, next =>
      useValue a cap (BM4FixedCap.structural (.cons .newest select.weaken) head)
        (tail.deliver (D := B a::D) select.weaken (fun direct vals => by
          cases direct with | cons first rest => exact next rest (.cons first vals)))

def fiveLeft {q i j k l m u v w y z C} {a : I.Carrier q → Ty I i} {b : I.Carrier q → Ty I j}
    {c : I.Carrier q → Ty I k} {e : I.Carrier q → Ty I l} {f : I.Carrier q → Ty I m}
    (cap : peak i j k l m + 1 ≤ V) (x : I.Carrier q)
    (pa : Seq I V (K ⟨i,a x⟩::C) u) (pb : Seq I V (K ⟨j,b x⟩::C) v) (pc : Seq I V (K ⟨k,c x⟩::C) w)
    (pe : Seq I V (K ⟨l,e x⟩::C) y) (pf : Seq I V (K ⟨m,f x⟩::C) z) :
    Seq I V (B (five a b c e f)::C) (max u (max v (max w (max y (max z 0+1)+1)+1)+1)+1) := by
  unfold peak at cap
  let parts : Offers I V C [⟨i,a x⟩,⟨j,b x⟩,⟨k,c x⟩,⟨l,e x⟩,⟨m,f x⟩] :=
    .cons (by change i+1 ≤ V; omega) u pa (.cons (by change j+1 ≤ V; omega) v pb
     (.cons (by change k+1 ≤ V; omega) w pc (.cons (by change l+1 ≤ V; omega) y pe
     (.cons (by change m+1 ≤ V; omega) z pf .nil))))
  intro Γ d fuel refs
  exact parts.deliver (Vars.id C).weaken (fun env vals =>
    call (t := B (five a b c e f)) (by change peak i j k l m + 1 ≤ V; unfold peak; omega) (env.get .newest) x vals) fuel refs

/-- Introduce one witness with its literal defining formula and parameter assignment. -/
def declare {F C g} (φ : RowFormula (N::F) []) (η : Env I [] F) (cap : φ.weight ≤ V)
    (prem : ∀ Y, Seq I V (.marker Y φ.weight (fun n => φ.value (η.pushFree n))::C) g) :
    Seq I V C (g+1) := by
  intro Γ d fuel refs
  cases d with
  | zero => omega
  | succ d =>
    let branch (Y : I.Carrier S) := prem Y (by omega : g ≤ d) (.cons .newest refs.weaken)
    exact ⟨.fresh _ _ cap (fun Y => (branch Y).1),⟨⟨F,φ,η⟩,rfl⟩,fun Y => (branch Y).2⟩

def falseNumber {C} (x y : I.Carrier N) (ne : x ≠ y) (left : Var C (B (BM4UpperIntrinsicQuantified.eqv x y))) :
    Seq I V C 1 := fun _ refs => call (t := B (BM4UpperIntrinsicQuantified.eqv x y)) (Nat.zero_le _) (refs.get left) ⟨ne⟩ .nil

def trueNumber {C} (x y : I.Carrier N) (eq : x = y) (right : Var C (K (BM4UpperIntrinsicQuantified.eqv x y)))
    (cap : 1 ≤ V) : Seq I V C 1 := by
  intro Γ d fuel refs
  cases d with
  | zero => omega
  | succ d =>
    apply save (t := B (BM4UpperIntrinsicQuantified.eqv x y)) (e := 0) (Nat.zero_le _) (Nat.zero_le _) eq .nil
    · intro bad; exact (bad.down eq).elim
    · exact call (t := K (BM4UpperIntrinsicQuantified.eqv x y)) cap (refs.get right).weaken () (.cons .newest .nil)

noncomputable def memberCongruence {x y : I.Carrier N} {X : I.Carrier S} (cap : 1 ≤ V) :
    Seq I V [B (BM4UpperIntrinsicQuantified.eqv x y),B (mem x X),K (mem y X)] 0 := by
  apply BM4FixedCap.equalLeft
  rintro rfl
  exact BM4FixedCap.identityRule cap .newest ⟨1,rfl⟩

end Rules

section Ranking
open YesMetaZFC.BMS YesMetaZFC.BMS.StabilityFrame
abbrev FormulaR := Nat → Nat → Nat
abbrev edge [BM4Numeric.Palette] (f : FormulaR) (y x : Nat) : T BM4Numeric.model :=
  BM4UpperIntrinsicQuantified.eqv (s := N) (f y x) 0
abbrev P [BM4Numeric.Palette] := BM4Numeric.supply.name 0
abbrev Out [BM4Numeric.Palette] (R : Nat → Nat → Prop) (V : Nat) (Γ : List (Tag BM4Numeric.model)) (d : Nat) :=
  {c : BM4UpperIntrinsicDescriptor.Code BM4Numeric.model V Γ d // BM4UpperIntrinsicSourceTree.SourcedWith
    (BM4UpperIntrinsicSourceTree.Permits P R) c}

variable [BM4Numeric.Palette]
local notation "M" => BM4Numeric.model
local notation "Tok" => BM4NumericInduction.Token

abbrev leastAt (φ : FormulaR) (Y : BM4Numeric.model.Carrier S) (x : Nat) : T M :=
  clash (q := N) (r := 0) (s := 0) (fun y => (edge φ y x).2) (fun y => (Tok Y y).2)
abbrev noLeast (φ : FormulaR) (Y : BM4Numeric.model.Carrier S) : T M :=
  clash (q := N) (r := 0) (s := max 0 0 + 1) (fun x => (Tok Y x).2) (fun x => (leastAt φ Y x).2)
abbrev emptySet (Y : BM4Numeric.model.Carrier S) : T M := clash (q := N) (fun x => (Tok Y x).2) (fun x => (Tok Y x).2)
abbrev nonemptySet (Y : BM4Numeric.model.Carrier S) : T M :=
  clash (q := N) (fun _ => (emptySet Y).2) (fun _ => (emptySet Y).2)
abbrev wo (φ : FormulaR) : T M :=
  clash (q := S) (r := max 0 (max 0 0 + 1) + 1) (s := 2) (fun Y => (noLeast φ Y).2) (fun Y => (nonemptySet Y).2)

private def keepOut {R V Γ Δ t d e} (fuel : e ≤ d) (cap : BM4UpperIntrinsicDescriptor.row t ≤ V)
    (ord : BM4UpperIntrinsicDescriptor.Ordinary t) (refs : Vars Γ Δ)
    (body : ∀ p, Out R V (BM4UpperIntrinsicDescriptor.args t p ++ Δ) e) (next : Out R V (t::Γ) d) :
    Out R V Γ (d+1) :=
  ⟨.alloc fuel cap ord refs (fun p => (body p).1) next.1,fun p => (body p).2,next.2⟩

private def callOut {R V Γ t d} (cap : BM4UpperIntrinsicDescriptor.row t ≤ V) (f : Var Γ t)
    (p : BM4UpperIntrinsicDescriptor.Param t) (xs : Vars Γ (BM4UpperIntrinsicDescriptor.args t p)) :
    Out R V Γ d := ⟨.call cap f p xs,trivial⟩

private def askFirst {R V Γ d} (body : ∀ y, Out R V (B (Tok P y)::Γ) d) : Out R V Γ (d+1) :=
  ⟨.first P (fun y => (body y).1),⟨rfl,fun _ h => by contradiction⟩,fun y => (body y).2⟩

local macro "rowfit" : tactic => `(tactic| (simp only [BM4FixedCap.B,BM4FixedCap.K,BM4UpperIntrinsicDescriptor.row,
    wo,noLeast,leastAt,nonemptySet,emptySet,clash,BM4NumericInduction.Token,mem,kont,edge,BM4UpperIntrinsicQuantified.read] at * <;> omega))

private noncomputable def challenge {φ : FormulaR} {R : Nat → Nat → Prop} {V : Nat}
    (rep : ∀ y x, R y x → φ y x = 0) (cap : 4 ≤ V) :
    Out R V [B (wo φ)] 8 := by
  apply keepOut (t := B (noLeast φ P)) (e := 4) (by decide) (by rowfit) trivial .nil
  · intro x
    have branch (y : Nat) (lt : R y x) :
        Out R V [B (Tok P y), B (Tok P x), B (leastAt φ P x)] 3 := by
      apply keepOut (t := K (edge φ y x)) (e := 0) (by decide) (by rowfit) trivial
        (.cons (⟨2,rfl⟩ : Var _ (B (leastAt φ P x))) (.cons (Var.newest (A := B (Tok P y))) .nil))
      · intro _
        exact callOut (t := B (leastAt φ P x)) (by rowfit) ⟨1,rfl⟩ y (.cons .newest (.cons ⟨2,rfl⟩ .nil))
      · apply keepOut (t := B (edge φ y x)) (e := 0) (by decide) (by rowfit) (rep y x lt) .nil
        · intro bad; exact (bad.down (rep y x lt)).elim
        · exact callOut (t := K (edge φ y x)) (by rowfit) ⟨1,rfl⟩ () (.cons .newest .nil)
    exact ⟨.next R x .newest (fun y lt => (branch y lt).1),⟨rfl,fun _ h => (Option.some.inj h).symm⟩,
      fun y lt => (branch y lt).2⟩
  · apply keepOut (t := B (nonemptySet P)) (e := 1) (by decide) (by rowfit) trivial .nil
    · intro _
      exact askFirst (fun y => callOut (t := B (emptySet P)) (by rowfit) ⟨1,rfl⟩ y (.cons .newest (.cons .newest .nil)))
    · exact callOut (t := B (wo φ)) (by rowfit) ⟨2,rfl⟩ P (.cons ⟨1,rfl⟩ (.cons .newest .nil))

noncomputable def directChallenge {φ : FormulaR} {R : Nat → Nat → Prop} {V : Nat}
    (rep : ∀ y x, R y x → φ y x = 0) (cap : 2 ≤ V) {g}
    (proof : Seq M V [B (nonemptySet P),B (noLeast φ P)] g) :
    Out R V [] (max 8 g + 2) := by
  apply keepOut (t := B (noLeast φ P)) (e := 4) (by omega) (by rowfit) trivial .nil
  · intro x
    have branch (y : Nat) (lt : R y x) :
        Out R V [B (Tok P y), B (Tok P x), B (leastAt φ P x)] 3 := by
      apply keepOut (t := K (edge φ y x)) (e := 0) (by decide) (by rowfit) trivial
        (.cons (⟨2,rfl⟩ : Var _ (B (leastAt φ P x))) (.cons (Var.newest (A := B (Tok P y))) .nil))
      · intro _
        exact callOut (t := B (leastAt φ P x)) (by rowfit) ⟨1,rfl⟩ y (.cons .newest (.cons ⟨2,rfl⟩ .nil))
      · apply keepOut (t := B (edge φ y x)) (e := 0) (by decide) (by rowfit) (rep y x lt) .nil
        · intro bad; exact (bad.down (rep y x lt)).elim
        · exact callOut (t := K (edge φ y x)) (by rowfit) ⟨1,rfl⟩ () (.cons .newest .nil)
    exact ⟨.next R x .newest (fun y lt => (branch y lt).1),⟨rfl,fun _ h => (Option.some.inj h).symm⟩,
      fun y lt => (branch y lt).2⟩
  · apply keepOut (t := B (nonemptySet P)) (e := 1) (by omega) (by rowfit) trivial .nil
    · intro _
      exact askFirst (fun y => callOut (t := B (emptySet P)) (by rowfit) ⟨1,rfl⟩ y (.cons .newest (.cons .newest .nil)))
    · let run := proof (Nat.le_max_right 8 g) (Vars.id _)
      exact ⟨run.1,run.2.inAny _⟩

local instance : IsWellOrder GeneratedArray GeneratedStrictDescent where
  wf := Z2BM4.RowReflection.matrixWellOrder.wellFounded
  trichotomous x y f g := (Z2BM4.RowReflection.matrixWellOrder.trichotomy x y).resolve_right (fun h => h.elim f g)

omit [BM4Numeric.Palette] in
/-- The strict segment below the next seed consists of exactly the arrays
whose current height is at most h. -/
theorem below_seed_iff_rows (h : Nat) (a : GeneratedArray) :
    GeneratedStrictDescent a (Item1Reduction.Oracle.seedMatrix (h + 1)) ↔
      HeightDescent.height_l a.val ≤ h := by
  constructor
  · intro path
    have nonincreasing {x y : GeneratedArray} (d : GeneratedStrictDescent x y) :
        HeightDescent.height_l x.val ≤ HeightDescent.height_l y.val := by
      induction d with
      | single e => exact HeightDescent.step_le_l e
      | tail _ e ih => exact ih.trans (HeightDescent.step_le_l e)
    have fromSeed {x : GeneratedArray}
        (s : GeneratedStep x (Item1Reduction.Oracle.seedMatrix (h + 1))) :
        HeightDescent.height_l x.val ≤ h := by
      obtain ⟨i, eq⟩ := s.1
      rw [eq]
      change HeightDescent.height_l ((validSeed (h + 1)).expand i) ≤ h
      rw [SeedExpansion.expand_l]
      exact HeightDescent.diagonal_le_l h i
    cases path with
    | single e => exact fromSeed e
    | tail p e => exact (nonincreasing p).trans (fromSeed e)
  · intro height
    exact Item1Reduction.below_taller_seed Z2BM4.RowReflection.matrixWellOrder a (h + 1) (Nat.lt_succ_of_le height)

/-- Order type of the h-row part, using the preceding identification. -/
noncomputable def rowOrdinal (h : Nat) : Ordinal :=
  Ordinal.typein GeneratedStrictDescent (Item1Reduction.Oracle.seedMatrix (h + 1))

omit [BM4Numeric.Palette] in
theorem rowOrdinal_eq_type (h : Nat) :
    rowOrdinal h = Ordinal.type
      (Subrel GeneratedStrictDescent (fun a => HeightDescent.height_l a.val ≤ h)) := by
  unfold rowOrdinal
  rw [← Ordinal.type_subrel]
  have same : (fun a => GeneratedStrictDescent a (Item1Reduction.Oracle.seedMatrix (h + 1))) =
      (fun a => HeightDescent.height_l a.val ≤ h) :=
    funext (fun a => propext (below_seed_iff_rows h a))
  rw [same]


theorem rankProof {R : Nat → Nat → Prop} [IsWellOrder Nat R] {φ : FormulaR} {V g : Nat}
    (rep : ∀ y x, R y x → φ y x = 0) (wide : 4 ≤ V)
    (proof : ValueProof M V (wo φ) g) : Ordinal.type R < rowOrdinal (V+1) := by
  let cmd : Out R V [] (max 8 g+1) := by
    apply keepOut (t := K (wo φ)) (e := 8) (Nat.le_max_left ..) (by rowfit) trivial .nil
    · intro _; exact challenge rep wide
    · let p := proof (Nat.le_max_right 8 g) (Var.newest (Γ := []))
      exact ⟨p.1,p.2.inAny _⟩
  let src := BM4Numeric.supply
  let start := BM4UpperIntrinsicLinkedExecution.start src V (max 8 g+1) cmd.1 cmd.2
  have empty : BM4UpperIntrinsicReceiptHistory.EnvSeen P [] start.state.env := by
    rintro _ ⟨i,h⟩; cases i <;> contradiction
  obtain ⟨f,below,mono⟩ := BM4UpperIntrinsicSourceRanking.rankFromEntry Z2BM4.RowReflection.matrixWellOrder
    (Nat.lt_succ_self V) (BM4UpperIntrinsicTokenOrigin.externalZero _) start empty
  have bounds : Ordinal.type R ≤ Ordinal.typein GeneratedStrictDescent start.state.world.matrix := by
    rw [← Ordinal.type_subrel]
    exact Ordinal.type_le_iff'.mpr ⟨RelEmbedding.ofMonotone (fun x => ⟨f x,below x⟩) (fun _ _ h => mono h)⟩
  apply bounds.trans_lt
  exact (Ordinal.typein_lt_typein GeneratedStrictDescent).mpr
    (BM4UpperIntrinsicFueledExecution.startBelow src V (max 8 g+1) cmd.1)
theorem rankSequent {R : Nat → Nat → Prop} [IsWellOrder Nat R] {φ : FormulaR} {V g : Nat}
    (rep : ∀ y x, R y x → φ y x = 0) (wide : 2 ≤ V)
    (proof : Seq M V [B (nonemptySet P),B (noLeast φ P)] g) :
    Ordinal.type R < rowOrdinal (V+1) := by
  let cmd := directChallenge rep wide proof
  let src := BM4Numeric.supply
  let start := BM4UpperIntrinsicLinkedExecution.start src V (max 8 g+2) cmd.1 cmd.2
  have empty : BM4UpperIntrinsicReceiptHistory.EnvSeen P [] start.state.env := by
    rintro _ ⟨i,h⟩; cases i <;> contradiction
  obtain ⟨f,below,mono⟩ := BM4UpperIntrinsicSourceRanking.rankFromEntry Z2BM4.RowReflection.matrixWellOrder
    (Nat.lt_succ_self V) (BM4UpperIntrinsicTokenOrigin.externalZero _) start empty
  have bounds : Ordinal.type R ≤ Ordinal.typein GeneratedStrictDescent start.state.world.matrix := by
    rw [← Ordinal.type_subrel]
    exact Ordinal.type_le_iff'.mpr ⟨RelEmbedding.ofMonotone (fun x => ⟨f x,below x⟩) (fun _ _ h => mono h)⟩
  apply bounds.trans_lt
  exact (Ordinal.typein_lt_typein GeneratedStrictDescent).mpr
    (BM4UpperIntrinsicFueledExecution.startBelow src V (max 8 g+2) cmd.1)
end Ranking

namespace Semantics

variable {N S : Type*}

structure CircuitCodes (N : Type*) where
  gate : N → N
  child : N → N → N
  externalLeaf : N → N

def Gates (p : CircuitCodes N) (h w : N → Prop) :=
  (∀ i, w (p.gate i) ↔ ∀ m, ¬w (p.child i m)) ∧ (∀ i, w (p.externalLeaf i) ↔ h i)

def four (p : CircuitCodes N) (h w : N → Prop) : Prop :=
  (∀ i m, ¬(w (p.gate i) ∧ w (p.child i m))) ∧
  (∀ i, ¬(¬w (p.gate i) ∧ ∀ m, ¬w (p.child i m))) ∧
  (∀ i, ¬(w (p.externalLeaf i) ∧ ¬h i)) ∧
  (∀ i, ¬(h i ∧ ¬w (p.externalLeaf i)))

theorem four_correct (p : CircuitCodes N) (h w : N → Prop) : four p h w ↔ Gates p h w := by
  classical
  constructor
  · rintro ⟨c₁,c₂,c₃,c₄⟩
    refine ⟨fun i => ⟨fun v m child => c₁ i m ⟨v,child⟩,
      fun all => Classical.byContradiction fun nv => c₂ i ⟨nv,all⟩⟩,?_⟩
    exact fun i => ⟨fun v => Classical.byContradiction fun nh => c₃ i ⟨v,nh⟩,
      fun hi => Classical.byContradiction fun nv => c₄ i ⟨hi,nv⟩⟩
  · rintro ⟨gate,leaf⟩
    exact ⟨fun i m h => ((gate i).mp h.1) m h.2,fun i h => h.1 ((gate i).mpr h.2),
      fun i h => h.2 ((leaf i).mp h.1),fun i h => h.2 ((leaf i).mpr h.1)⟩

/-- The last universally chosen real supplies both the freely chosen input
    bits and the gate table. Correct tables can have unused bits. -/
theorem last_move (input : S → S) (valid root payoff : S → Prop)
    (covers : ∀ x, ∃ j, input j = x ∧ valid j)
    (reads : ∀ j, valid j → (root j ↔ payoff (input j))) :
    (∀ j, ¬(valid j ∧ root j)) ↔ ∀ x, ¬payoff x := by
  constructor
  · intro all x truth
    obtain ⟨j,eq,hj⟩ := covers x
    exact all j ⟨hj,(reads j hj).mpr (eq ▸ truth)⟩
  · rintro all j ⟨hj,r⟩
    exact all (input j) ((reads j hj).mp r)

theorem stage (join : S → S → S) (legal : S → S → Prop) (sub : S → Prop)
    (sections : ∀ h j, legal h j ↔ ∃ x, j = join h x) (h : S) :
    (∀ j, ¬(sub j ∧ legal h j)) ↔ ∀ x, ¬sub (join h x) := by
  constructor
  · exact fun all x bad => all _ ⟨bad,(sections _ _).mpr ⟨x,rfl⟩⟩
  · rintro all j ⟨bad,ok⟩
    obtain ⟨x,rfl⟩ := (sections _ _).mp ok
    exact all x bad

/-- A finite arithmetic circuit. Only the NOR over all numerical choices is
    infinitary. A pure numerical choice selects a wire as a numerical term. -/
inductive Circuit (N : Type*) where
  | history (address : N → N)
  | freshBit (address : N → N)
  | select (which : N → Bool) (a b : Circuit N)
  | nor (a b : Circuit N)
  | allNor (assign : N → N → N) (a : Circuit N)

namespace Circuit
abbrev Table (N : Type*) := List Bool → N → Prop

def eval (h x : N → Prop) : Circuit N → N → Prop
  | .history address, s => h (address s)
  | .freshBit address, s => x (address s)
  | .select which a b, s => if which s then a.eval h x s else b.eval h x s
  | .nor a b, s => ¬(a.eval h x s ∨ b.eval h x s)
  | .allNor assign a, s => ∀ m, ¬a.eval h x (assign s m)

def agreesWith (h x : N → Prop) : Circuit N → Table N → Prop
  | .history address, w => ∀ s, w [] s ↔ h (address s)
  | .freshBit address, w => ∀ s, w [] s ↔ x (address s)
  | .select which a b, w => (∀ s, w [] s ↔ if which s then w [false] s else w [true] s) ∧
      a.agreesWith h x (fun p => w (false::p)) ∧ b.agreesWith h x (fun p => w (true::p))
  | .nor a b, w => (∀ s, w [] s ↔ ¬(w [false] s ∨ w [true] s)) ∧
      a.agreesWith h x (fun p => w (false::p)) ∧ b.agreesWith h x (fun p => w (true::p))
  | .allNor assign a, w => (∀ s, w [] s ↔ ∀ m, ¬w [false] (assign s m)) ∧
      a.agreesWith h x (fun p => w (false::p))

theorem correct (h x : N → Prop) (c : Circuit N) (w : Table N) (ok : c.agreesWith h x w) (s : N) :
    w [] s ↔ c.eval h x s := by
  induction c generalizing w s with
  | history | freshBit => exact ok s
  | select which a b ia ib =>
    apply (ok.1 s).trans
    cases t : which s <;> simp only [eval,t,if_true,if_false,Bool.false_eq_true] <;>
      first | exact ia _ ok.2.1 s | exact ib _ ok.2.2 s
  | nor a b ia ib =>
    exact (ok.1 s).trans (not_congr (or_congr (ia _ ok.2.1 s) (ib _ ok.2.2 s)))
  | allNor assign a ih =>
    exact (ok.1 s).trans (forall_congr' fun m => not_congr (ih _ ok.2 (assign s m)))
end Circuit

end Semantics

namespace Budget

open BM4UpperIntrinsicQuantified (peak)

abbrev Address (F B : SortContext sig) := Term sig B F N × Term sig B F S

def bit {F B} (p : Address F B) : RowFormula F B := .raw (.rel () (.cons p.1 (.cons p.2 .nil)))

def rejects {F B} (a : Address F (N::B)) : RowFormula F B := .clash N (bit a) (bit a)

/-- The numerical terms specialize to the gate, its input and the two oracle
    addresses. The negated single-bit tests bind an unused numerical parameter. -/
def lastBody {F B} (gate child leaf₁ leaf₂ : Address F (N::S::B))
    (falseGate children old₁ old₂ : Address F (N::N::S::B)) (root : Address F (S::B)) : RowFormula F B :=
  .five S (.clash N (bit gate) (bit child)) (.clash N (rejects falseGate) (rejects children))
    (.clash N (bit leaf₁) (rejects old₁)) (.clash N (bit leaf₂) (rejects old₂)) (bit root)

theorem lastBody_rank {F B} (a b c d : Address F (N::S::B)) (e f g h : Address F (N::N::S::B)) (u : Address F (S::B)) :
    (lastBody a b c d e f g h u).weight = 3 := rfl

def terminal {F B} (noConflict total agrees disagrees root : RowFormula F (S::B)) : RowFormula F B :=
  .five S noConflict total agrees disagrees root

theorem terminal_rank {F B} (a b c d e : RowFormula F (S::B)) (ha : a.weight = 1) (hb : b.weight = 2)
    (hc : c.weight = 2) (hd : d.weight = 2) (he : e.weight = 0) :
    (terminal a b c d e).weight = 3 := by simp [terminal,RowFormula.weight,peak,ha,hb,hc,hd,he]

def stageFormula {F B} (sub forward back : RowFormula F (S::B)) : RowFormula F B :=
  .five S sub forward back forward back

theorem stage_rank {F B} (sub forward back : RowFormula F (S::B)) (large : 2 ≤ sub.weight)
    (p : forward.weight = 2) (q : back.weight = 2) :
    (stageFormula sub forward back).weight = sub.weight+1 := by
  simp only [stageFormula,RowFormula.weight,peak,p,q]; omega

def level : Nat → Nat
  | 0 => 3
  | k+1 => peak (level k) 2 2 2 2 + 1

theorem level_eq (k : Nat) : level k = k+3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [level,peak,ih]; omega

theorem rows (n : Nat) (h : 2 ≤ n) :
    level (n-1)+2 = n+4 ∧ 6 ≤ n+4 ∧ (n+4)+2 = n+6 := by rw [level_eq]; omega

end Budget

end BM4PassiveRules

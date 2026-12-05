import Fragment
import Z2BM4.Equality

/-!
Finite-row BM4 in the actual generated-matrix order. The cofinality
calculation uses the first native expansion of the taller seed.
-/
namespace BMSBounds
open YesMetaZFC.BMS StabilityFrame
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4

local instance : IsWellOrder GeneratedArray GeneratedStrictDescent where
  wf := bm4WellOrdered.wellFounded
  trichotomous x y f g := (bm4WellOrdered.trichotomy x y).resolve_right (fun s => s.elim f g)

noncomputable def matrixRank (a : GeneratedArray) : Ordinal.{0} :=
  Ordinal.typein GeneratedStrictDescent a

/-- The strict order on the generated arrays with at most h physical rows. -/
abbrev Rows (h : Nat) := {a : GeneratedArray // HeightDescent.height_l a.val ≤ h}

abbrev RowLT (h : Nat) (a b : Rows h) := GeneratedStrictDescent a.val b.val

local instance (h : Nat) : IsWellOrder (Rows h) (RowLT h) :=
  inferInstanceAs (IsWellOrder _ (Subrel GeneratedStrictDescent _))

noncomputable def rowLimit (h : Nat) : Ordinal.{0} := Ordinal.type (RowLT h)

def diagonal (h t : Nat) : GeneratedArray :=
  ⟨(validSeed (h+1)).expand t, .expand (.seed _) _⟩

theorem diagonal_height (h t : Nat) : HeightDescent.height_l (diagonal h t).val ≤ h := by
  simpa only [diagonal,SeedExpansion.expand_l] using HeightDescent.diagonal_le_l h t

private theorem descent_height {a b : GeneratedArray} (e : GeneratedStrictDescent a b) :
    HeightDescent.height_l a.val ≤ HeightDescent.height_l b.val := by
  induction e with
  | single s => exact HeightDescent.step_le_l s
  | tail _ s ih => exact ih.trans (HeightDescent.step_le_l s)

/-- A nonempty descent from the taller seed starts at one of its actual diagonals. -/
theorem below_seed_iff_diagonal (a : GeneratedArray) (h : Nat) :
    GeneratedStrictDescent a (Item1Reduction.Oracle.seedMatrix (h+1)) ↔
      ∃ t, a = diagonal h t ∨ GeneratedStrictDescent a (diagonal h t) := by
  have child {x : GeneratedArray} (s : GeneratedStep x (Item1Reduction.Oracle.seedMatrix (h+1))) :
      ∃ t, x = diagonal h t := by
    obtain ⟨t,eq⟩ := s.1
    exact ⟨t,Subtype.ext eq⟩
  have less (t : Nat) : GeneratedStrictDescent (diagonal h t) (Item1Reduction.Oracle.seedMatrix (h+1)) :=
    Item1Reduction.below_taller_seed bm4WellOrdered _ _ (Nat.lt_succ_of_le (diagonal_height h t))
  constructor
  · intro p
    cases p with
    | single e =>
      obtain ⟨t,eq⟩ := child e
      exact ⟨t,.inl eq⟩
    | tail prior e =>
      obtain ⟨t,eq⟩ := child e
      exact ⟨t,.inr (eq ▸ prior)⟩
  · rintro ⟨t,rfl|p⟩
    · exact less t
    · exact p.trans (less t)

theorem rows_iff_below_seed (h : Nat) (a : GeneratedArray) :
    HeightDescent.height_l a.val ≤ h ↔
      GeneratedStrictDescent a (Item1Reduction.Oracle.seedMatrix (h+1)) := by
  constructor
  · intro bound
    exact Item1Reduction.below_taller_seed bm4WellOrdered a _ (Nat.lt_succ_of_le bound)
  · intro below
    obtain ⟨t,rfl|e⟩ := (below_seed_iff_diagonal a h).mp below
    · exact diagonal_height h t
    · exact (descent_height e).trans (diagonal_height h t)

theorem rowLimit_eq_seedRank (h : Nat) :
    rowLimit h = matrixRank (Item1Reduction.Oracle.seedMatrix (h+1)) := by
  unfold rowLimit matrixRank
  rw [← Ordinal.type_subrel]
  apply le_antisymm <;> apply Ordinal.type_le_iff'.2
  · exact ⟨RelEmbedding.ofMonotone (fun a => ⟨a.val,(rows_iff_below_seed h _).mp a.property⟩)
      (fun _ _ p => p)⟩
  · exact ⟨RelEmbedding.ofMonotone (fun a => ⟨a.val,(rows_iff_below_seed h _).mpr a.property⟩)
      (fun _ _ p => p)⟩

theorem rowLimit_eq_iSup_diagonal (h : Nat) :
    rowLimit h = ⨆ t, Order.succ (matrixRank (diagonal h t)) := by
  rw [rowLimit_eq_seedRank]
  apply le_antisymm
  · by_contra! small
    obtain ⟨a,ha⟩ := Ordinal.typein_surj GeneratedStrictDescent
      (small.trans_le (Ordinal.typein_lt_type _ _).le)
    have below : GeneratedStrictDescent a (Item1Reduction.Oracle.seedMatrix (h+1)) :=
      (Ordinal.typein_lt_typein _).mp (ha ▸ small)
    obtain ⟨t,rfl|p⟩ := (below_seed_iff_diagonal a h).mp below
    · exact (not_lt_of_ge (Ordinal.le_iSup (fun t => Order.succ (matrixRank (diagonal h t))) t))
        (ha ▸ Order.lt_succ _)
    · have through := ((Ordinal.typein_lt_typein _).mpr p).trans (Order.lt_succ _)
      exact (not_lt_of_ge (Ordinal.le_iSup (fun t => Order.succ (matrixRank (diagonal h t))) t))
        (ha ▸ through)
  · apply Ordinal.iSup_le
    intro t
    exact Order.succ_le_iff.mpr ((Ordinal.typein_lt_typein _).mpr
      ((rows_iff_below_seed h _).mp (diagonal_height h t)))

theorem rowLimit_strictMono : StrictMono rowLimit := by
  apply strictMono_nat_of_lt_succ
  intro h
  rw [rowLimit_eq_seedRank, rowLimit_eq_seedRank]
  apply (Ordinal.typein_lt_typein _).mpr
  apply Item1Reduction.below_taller_seed bm4WellOrdered
  simp [Item1Reduction.Oracle.seedMatrix,HeightDescent.height_l,raw_validSeed,seed,trimHeight,
    supportHeight_replicate_zero,supportHeight_replicate_one]

theorem rowLimit_le_fixedPresentation (h : Nat) :
    rowLimit h ≤ Ordinal.type (fixedHeightPresentation h).lt := by
  apply Ordinal.type_le_iff'.mpr
  let code (a : Rows h) := ConstructibleBridge.ArithmeticPresentation.code_l a.val
  have active (a : Rows h) : Comparison.Active h (code a) := by
    refine ⟨ConstructibleBridge.ArithmeticPresentation.norm_code_l _,?_⟩
    simpa only [code,ConstructibleBridge.ArithmeticPresentation.decode_code_l] using a.property
  refine ⟨RelEmbedding.ofMonotone code (fun a b ab => ?_)⟩
  apply (CertifiedPresentation.Raw.standard h (code a) (code b)).mpr
  exact .inr (.inr ⟨active a,active b,by
    simpa only [code,ConstructibleBridge.ArithmeticPresentation.decode_code_l] using ab⟩)

theorem rowLimit_lt_z2Ordinal (h : Nat) : rowLimit h < z2Ordinal :=
  (rowLimit_strictMono (Nat.lt_succ_self h)).trans_le
    ((rowLimit_le_fixedPresentation (h+1)).trans (Ordinal.le_iSup _ (fixedHeightPresentation (h+1))))

open DiagramFormula (N NT)
open CertifiedPresentation (Binary at₂ at₂_read)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open Item1IntrinsicSevenChallenger (sentence)

private def cutNumeral {B F : SortContext sig} : Nat → NT B F
  | 0 => .app Func.zero .nil
  | i+1 => .app Func.succ (.cons (cutNumeral i) .nil)

private theorem cutNumeral_eval (η : Env fullModel B F) (i : Nat) :
    (cutNumeral i).eval η = i := by
  induction i with | zero => rfl | succ i ih => exact congrArg Nat.succ ih

/-- Pad the strict segment below c with the numerical order on its complement.
The endpoint c belongs to that complement. -/
def CutLT (r : Nat → Nat → Prop) (c y x : Nat) :=
  (r y c ∧ r x c ∧ r y x) ∨ (r y c ∧ ¬r x c) ∨ (¬r y c ∧ ¬r x c ∧ y < x)

def cutFormula (r : Binary) (c : Nat) : Binary :=
  let y : NT [] [N,N] := .fvar .here
  let x : NT [] [N,N] := .fvar (.there .here)
  let keep (v : NT [] [N,N]) := at₂ r v (cutNumeral c)
  .disj (.conj (keep y) (.conj (keep x) r))
    (.disj (.conj (keep y) (.neg (keep x)))
      (.conj (.neg (keep y)) (.conj (.neg (keep x)) (DiagramColumns.belowAt y x))))

theorem cutFormula_read (r : Binary) (c y x : Nat) :
    interprets (cutFormula r c) y x ↔ CutLT (interprets r) c y x := by
  simp only [interprets,cutFormula,Formula.satisfies,at₂_read,cutNumeral_eval,
    DiagramColumns.below_read,StandardCertificateTrace.below_iff]
  rfl

private theorem arithmetic_subst {B F B' F' : SortContext sig}
    (a : Formula sig B F) (s : Substitution sig B F B' F') (ha : Arithmetic a) :
    Arithmetic (a.substitute s) := by
  cases s with
  | id => exact ha
  | map b f =>
    change Arithmetic (Formula.substituteMapped b f a)
    induction a generalizing B' F' with
    | truth | falsum | rel | equal => exact ha
    | neg _ ih => apply ih; exact ha
    | imp _ _ il ir | iff _ _ il ir | disj _ _ il ir | conj _ _ il ir =>
      constructor
      · apply il; exact ha.1
      · apply ir; exact ha.2
    | forallE _ _ ih | existsE _ _ ih =>
      refine ⟨ha.1,?_⟩
      apply ih
      exact ha.2

theorem cutFormula_arithmetic (r : Binary) (c : Nat) (ar : Arithmetic r) :
    Arithmetic (cutFormula r c) := by
  have keep (v : NT [] [N,N]) : Arithmetic (at₂ r v (cutNumeral c)) := arithmetic_subst _ _ ar
  exact ⟨⟨keep _,keep _,ar⟩,⟨keep _,keep _⟩,keep _,keep _,rfl,rfl⟩

theorem cutLT_computable (r : Nat → Nat → Prop)
    (rec : ComputablePred (fun z : Nat × Nat => r z.1 z.2)) (c : Nat) :
    ComputablePred (fun z : Nat × Nat => CutLT r c z.1 z.2) := by
  classical
  have base : Computable (fun z : Nat × Nat => decide (r z.1 z.2)) := rec.decide
  have keepsFirst : Computable (fun z : Nat × Nat => decide (r z.1 c)) :=
    base.comp (Computable.fst.pair (Computable.const c))
  have keepsSecond : Computable (fun z : Nat × Nat => decide (r z.2 c)) :=
    base.comp (Computable.snd.pair (Computable.const c))
  have natural : Computable (fun z : Nat × Nat => decide (z.1 < z.2)) :=
    (Primrec.nat_lt.comp Primrec.fst Primrec.snd).decide.to_comp
  apply Computable.computablePred
  apply (keepsFirst.cond (keepsSecond.cond base (Computable.const true))
    (keepsSecond.cond (Computable.const false) natural)).of_eq
  intro z
  by_cases l : r z.1 c <;> by_cases v : r z.2 c <;> simp [CutLT,l,v]

private theorem cut_trans (p : Presentation) (c : Nat) {x y z : Nat} :
    CutLT p.lt c x y → CutLT p.lt c y z → CutLT p.lt c x z := by
  intro xy yz
  by_cases hx : p.lt x c <;> by_cases hy : p.lt y c <;> by_cases hz : p.lt z c <;>
    simp [CutLT,hx,hy,hz] at xy yz ⊢
  · exact p.transitive xy yz
  · exact xy.trans yz

private theorem cut_total (p : Presentation) (c x y : Nat) :
    x=y ∨ CutLT p.lt c x y ∨ CutLT p.lt c y x := by
  by_cases hx : p.lt x c <;> by_cases hy : p.lt y c <;> simp [CutLT,hx,hy]
  · exact p.comparable x y
  · omega

/-- The only proof input is the object's Hilbert derivation of the cut's
minimum principle. Standard correctness, computability and linearity are
established here. -/
noncomputable def cutPresentation {n} (p : Presentation) (c : Nat)
    (d : HilbertDerivation (theory n) [] (sentence (cutFormula p.formula c))) :
    FragmentPresentation n where
  formula := cutFormula p.formula c
  arithmetic := cutFormula_arithmetic _ _ p.arithmetic
  recursive := (cutLT_computable _ p.recursive c).of_eq (fun _ => (cutFormula_read _ _ _ _).symm)
  transitive := fun ab bc => (cutFormula_read _ _ _ _).mpr
    (cut_trans p c ((cutFormula_read _ _ _ _).mp ab) ((cutFormula_read _ _ _ _).mp bc))
  comparable := fun x y => (cut_total p c x y).imp_right
    (Or.imp (cutFormula_read _ _ _ _).mpr (cutFormula_read _ _ _ _).mpr)
  derivation := mapDerivation (theory_sub_z2 n) d
  proof := d

def diagonalCode (h t : Nat) : Nat := ConstructibleBridge.ArithmeticPresentation.code_l (diagonal h t)

/-- Exact formula whose minimum principle is required separately for each
standard diagonal. Its parameters h and t occur at the metalevel. -/
noncomputable def diagonalFormula (h t : Nat) : Binary :=
  cutFormula (fixedHeightPresentation h).formula (diagonalCode h t)

private theorem coded_below {h : Nat} {a b : GeneratedArray}
    (ha : HeightDescent.height_l a.val ≤ h) (hb : HeightDescent.height_l b.val ≤ h)
    (ab : GeneratedStrictDescent a b) :
    (fixedHeightPresentation h).lt (ConstructibleBridge.ArithmeticPresentation.code_l a)
      (ConstructibleBridge.ArithmeticPresentation.code_l b) := by
  apply (CertifiedPresentation.Raw.standard _ _ _).mpr
  apply Or.inr; apply Or.inr
  simpa only [Comparison.Active,ConstructibleBridge.ArithmeticPresentation.decode_code_l,
    ConstructibleBridge.ArithmeticPresentation.norm_code_l,true_and,eq_self] using And.intro ha (And.intro hb ab)

theorem diagonalRank_lt_cutType {n h t : Nat}
    (d : HilbertDerivation (theory n) [] (sentence (diagonalFormula h t))) :
    matrixRank (diagonal h t) <
      Ordinal.type (cutPresentation (fixedHeightPresentation h) (diagonalCode h t) d).toPresentation.lt := by
  let p := fixedHeightPresentation h
  let c := diagonalCode h t
  let cut := (cutPresentation p c d).toPresentation
  have notc : ¬p.lt c c := p.wellFounded.irrefl.irrefl _
  have bounded : matrixRank (diagonal h t) ≤ Ordinal.typein cut.lt c := by
    unfold matrixRank
    rw [← Ordinal.type_subrel,← Ordinal.type_subrel]
    apply Ordinal.type_le_iff'.mpr
    let A := {a : GeneratedArray // GeneratedStrictDescent a (diagonal h t)}
    let code (a : A) := ConstructibleBridge.ArithmeticPresentation.code_l a.val
    have height (a : A) := (descent_height a.property).trans (diagonal_height h t)
    have mem (a : A) : p.lt (code a) c := coded_below (height a) (diagonal_height h t) a.property
    let f (a : A) : {i : Nat // cut.lt i c} :=
      ⟨code a,(cutFormula_read _ _ _ _).mpr (.inr (.inl ⟨mem a,notc⟩))⟩
    refine ⟨RelEmbedding.ofMonotone f (fun a b ab => ?_)⟩
    exact (cutFormula_read _ _ _ _).mpr (.inl ⟨mem a,mem b,coded_below (height a) (height b) ab⟩)
  exact bounded.trans_lt (Ordinal.typein_lt_type _ _)

/-- Separate Hilbert derivations for every diagonal suffice for the row
bound. This statement requires no joint proof quantified over all widths. -/
theorem rowLimit_le_pto_of_diagonal_proofs {n h : Nat}
    (proofs : ∀ t, HilbertDerivation (theory n) [] (sentence (diagonalFormula h t))) :
    rowLimit h ≤ pto n := by
  rw [rowLimit_eq_iSup_diagonal]
  apply Ordinal.iSup_le
  intro t
  exact (Order.succ_le_iff.mpr (diagonalRank_lt_cutType (proofs t))).trans (presentation_le_pto _)

open DiagramColumns (Num Real member below belowAt zero succ)
open DiagramFormula (S)
open YesMetaZFC.Automation.SyntaxNatCoding

private def signatureCoding : SymbolCoding sig where
  sort := ⟨fun s => match s with | .num => 0 | .set => 1, by intro a b h; cases a <;> cases b <;> simp_all⟩
  function := ⟨fun f => match f with | .zero => 0 | .succ => 1 | .add => 2 | .mul => 3,
    by intro a b h; cases a <;> cases b <;> simp_all⟩
  relation := ⟨fun _ => 0,by intro a b _; cases a; cases b; rfl⟩

private noncomputable def fragmentDerive {n : Nat} {s : Sentence sig}
    (entails : ∀ M : Structure.{0,0,0,0} sig, Theory.Models M (theory n) → s.TrueIn M) :
    HilbertDerivation (theory n) [] s :=
  Classical.choice (Completeness.strong_completeness (schedule signatureCoding) entails)

private def noEarlier : OpenFormula sig [N,S] :=
  let j : NT [N] [N,S] := .bvar .here
  .forallE N (.imp (belowAt j (.fvar .here)) (.neg (.rel () (.cons j (.cons (.fvar (.there .here)) .nil)))))

/-- The numerical minimum principle follows already from the basic arithmetic
axioms, one arithmetical comprehension instance with a set parameter, and the
single induction axiom. This works in nonstandard Henkin models. -/
theorem fragmentLeastNumber {n : Nat} {M : Structure.{0,0,0,0} sig}
    (hM : Theory.Models M (theory n)) (P : Real M) (inh : ∃ i, member i P) :
    ∃ i, member i P ∧ ∀ j, below j i → ¬member j P := by
  let add (x y : Num M) : Num M := M.funcInterp .add (.cons x (.cons y .nil))
  have nonzero : ∀ x : Num M, succ x ≠ zero M := hM _ .nonzero
  have addZero : ∀ x : Num M, add x (zero M) = x := hM _ .addZero
  have addSucc : ∀ x y : Num M, add x (succ y) = succ (add x y) := hM _ .addSucc
  have cancel : ∀ x y : Num M, succ x = succ y → x = y := hM _ .injective
  have pred : ∀ x : Num M, x = zero M ∨ ∃ y, x = succ y := hM _ .predecessor
  have belowZero (i : Num M) : ¬below i (zero M) := by
    rintro ⟨d,hd⟩
    exact nonzero _ ((addSucc i d).symm.trans hd)
  have belowSucc (j i : Num M) (h : below j (succ i)) : below j i ∨ j=i := by
    obtain ⟨d,hd⟩ := h
    have eq := cancel _ _ ((addSucc j d).symm.trans hd)
    rcases pred d with rfl|⟨v,rfl⟩
    · exact .inr ((addZero j).symm.trans eq)
    · exact .inl ⟨v,eq⟩
  let η := (Env.empty (M := M)).pushFree (sort := S) P
  have ar : ArithMatrix noEarlier := ⟨rfl,⟨rfl,rfl⟩,trivial⟩
  obtain ⟨X,hX⟩ := DiagramColumns.comprehension_read noEarlier
    (hM _ (.comprehension _ (.matrix ar))) η
  have spec i : member i X ↔ ∀ j, below j i → ¬member j P := by
    apply (hX i).trans
    simp only [noEarlier,Formula.satisfies,DiagramColumns.below_read]
    rfl
  have inductionSet : ∀ Q : Real M, (member (zero M) Q ∧ (∀ j, member j Q → member (succ j) Q)) →
      ∀ j, member j Q := hM _ .induction
  by_contra empty
  have all : ∀ i, member i X := inductionSet X ⟨(spec _).mpr (fun j hj => (belowZero j hj).elim),by
    intro i ih
    apply (spec _).mpr
    intro j hj hjP
    rcases belowSucc j i hj with earlier|rfl
    · exact (spec i).mp ih j earlier hjP
    · exact empty ⟨_,hjP,(spec _).mp ih⟩⟩
  obtain ⟨i,hi⟩ := inh
  exact empty ⟨i,hi,(spec i).mp (all i)⟩

def naturalFormula : Binary := belowAt (.fvar .here) (.fvar (.there .here))

private theorem naturalFormula_read (i j : Nat) : interprets naturalFormula i j ↔ i < j :=
  (DiagramColumns.below_read ..).trans (StandardCertificateTrace.below_iff _ _)

noncomputable def naturalDerivation (n : Nat) :
    HilbertDerivation (theory n) [] (sentence naturalFormula) := fragmentDerive (by
  intro M hM
  apply (Item1CounterexampleSource.satisfies_iff_minimumSentence language.toMembership _ M).mp
  apply (Item1CounterexampleSource.satisfies_iff_minimal language.toMembership _ M).mpr
  intro P hP
  obtain ⟨i,hi,least⟩ := fragmentLeastNumber hM P hP
  exact ⟨i,hi,fun j hj => least j ((DiagramColumns.below_read ..).mp hj)⟩)

noncomputable def naturalPresentation (n : Nat) : FragmentPresentation n where
  formula := naturalFormula
  arithmetic := ⟨rfl,rfl⟩
  recursive := (Primrec.nat_lt.comp Primrec.fst Primrec.snd).computablePred.of_eq
    (fun _ => (naturalFormula_read _ _).symm)
  transitive := fun ab bc => (naturalFormula_read _ _).mpr
    (((naturalFormula_read _ _).mp ab).trans ((naturalFormula_read _ _).mp bc))
  comparable := fun x y => by
    rcases lt_trichotomy x y with lt|eq|gt
    · exact .inr (.inl ((naturalFormula_read _ _).mpr lt))
    · exact .inl eq
    · exact .inr (.inr ((naturalFormula_read _ _).mpr gt))
  derivation := mapDerivation (theory_sub_z2 n) (naturalDerivation n)
  proof := naturalDerivation n

theorem omega_le_pto (n : Nat) : Ordinal.omega0 ≤ pto n := by
  refine le_trans ?_ (presentation_le_pto (naturalPresentation n))
  rw [← Ordinal.type_nat_lt]
  apply Ordinal.type_le_iff'.mpr
  exact ⟨RelEmbedding.ofMonotone id (fun i j hij => (naturalFormula_read i j).mpr hij)⟩

private theorem zeroHeight_raw {a : ValidArray} (hz : HeightDescent.height_l a ≤ 0) :
    a.raw = List.replicate a.raw.length [] := by
  apply List.eq_replicate_of_mem
  exact fun c hc => List.length_eq_zero_iff.mp ((HeightDescent.uniform_l a c hc).trans (by omega))

private theorem zeroHeight_expandLength {a : ValidArray} (hz : HeightDescent.height_l a ≤ 0) (i : Nat) :
    (a.expand i).raw.length = a.raw.length - 1 := by
  have base (w : Nat) :
      (expandRaw (List.replicate w ([] : List Nat)) i).length = w-1 := by
    cases w with
    | zero => rfl
    | succ w =>
      have noParent : maximalParentRow (List.replicate (w+1) ([] : List Nat)) = none := by
        simp [maximalParentRow,greatestBelow?]
      simp [expandRaw,noParent]
  rw [ValidArray.raw_expand,expand,length_trimZeroRows]
  calc
    _ = (expandRaw (List.replicate a.raw.length []) i).length := by rw [← zeroHeight_raw hz]
    _ = _ := base _

private theorem zeroHeight_width {a b : GeneratedArray} (ab : GeneratedStrictDescent a b)
    (hz : HeightDescent.height_l b.val ≤ 0) : a.val.raw.length < b.val.raw.length := by
  have step {x y : GeneratedArray} (s : GeneratedStep x y) (zero : HeightDescent.height_l y.val ≤ 0) :
      x.val.raw.length < y.val.raw.length := by
    obtain ⟨i,eq⟩ := s.1
    have size : x.val.raw.length = y.val.raw.length - 1 := eq ▸ zeroHeight_expandLength zero i
    have pos : y.val.raw.length ≠ 0 := by
      intro empty
      have both : x.val.raw = y.val.raw := (List.length_eq_zero_iff.mp (by omega)).trans
        (List.length_eq_zero_iff.mp empty).symm
      exact s.2 (ValidArray.ext both)
    omega
  induction ab with
  | single s => exact step s hz
  | tail _ s ih => exact (ih ((HeightDescent.step_le_l s).trans hz)).trans (step s hz)

/-- Zero physical rows allow arbitrarily many empty columns. The width
strictly decreases under every strict expansion at height zero. -/
theorem rowLimit_zero : rowLimit 0 = Ordinal.omega0 := by
  rw [← Ordinal.type_nat_lt]
  apply le_antisymm <;> apply Ordinal.type_le_iff'.mpr
  · exact ⟨RelEmbedding.ofMonotone (fun (a : Rows 0) => a.val.val.raw.length)
      (fun _ b ab => zeroHeight_width ab b.property)⟩
  · let f (i : Nat) : Rows 0 := ⟨diagonal 0 i,diagonal_height _ _⟩
    have widths (i : Nat) : (f i).val.val.raw.length = i+1 := by
      simpa only [f,diagonal,SeedExpansion.expand_l] using SeedExpansion.length_l 0 i
    refine ⟨RelEmbedding.ofMonotone f (fun i j ij => ?_)⟩
    rcases bm4WellOrdered.trichotomy (f i).val (f j).val with eq|lt|gt
    · have size := congrArg (fun a : GeneratedArray => a.val.raw.length) eq
      change (f i).val.val.raw.length = (f j).val.val.raw.length at size
      rw [widths,widths] at size
      omega
    · exact lt
    · have sizes := zeroHeight_width gt (f i).property
      rw [widths,widths] at sizes
      omega

theorem rowLimit_zero_le_pto (n : Nat) : rowLimit 0 ≤ pto n :=
  (rowLimit_zero).trans_le (omega_le_pto n)

private theorem arithmeticWithParameters {B F} (a : Formula sig B F) (ar : Arithmetic a) :
    ArithMatrix a := by
  induction a with
  | truth | falsum | equal => exact ar
  | rel => trivial
  | neg _ ih => exact ih ar
  | imp _ _ l r | iff _ _ l r | disj _ _ l r | conj _ _ l r => exact ⟨l ar.1,r ar.2⟩
  | forallE _ _ ih | existsE _ _ ih => exact ⟨ar.1,ih ar.2⟩

private theorem cutNumeral_model {M : Structure.{0,0,0,0} sig} (η : Env M B F) (c : Nat) :
    (cutNumeral c).eval η = FormalEndpoint.number M c := by
  induction c with | zero => rfl | succ i ih => exact congrArg (succ (M := M)) ih

private def keepMembers (r : Binary) (c : Nat) : OpenFormula sig [N,S] :=
  let i : NT [] [N,S] := .fvar .here
  .conj (.rel () (.cons i (.cons (.fvar (.there .here)) .nil))) (at₂ r i (cutNumeral c))

/-- Each fragment is closed under cutting any one of its own presentations
at any standard natural endpoint. The proof works in every Henkin model:
comprehension forms the portion of a given set below the endpoint, and the
two possible minima come from the original proof and numerical induction. -/
noncomputable def deriveCut {n : Nat} (p : FragmentPresentation n) (c : Nat) :
    HilbertDerivation (theory n) [] (sentence (cutFormula p.formula c)) := fragmentDerive (by
  intro M hM
  let r := CertifiedPresentation.Rel (M := M) p.formula
  let cap := FormalEndpoint.number M c
  have read (i j : Num M) :
      CertifiedPresentation.Rel (M := M) (cutFormula p.formula c) i j ↔
        (r i cap ∧ r j cap ∧ r i j) ∨ (r i cap ∧ ¬r j cap) ∨ (¬r i cap ∧ ¬r j cap ∧ below i j) := by
    change (cutFormula p.formula c).satisfies _ ↔ _
    simp only [cutFormula,Formula.satisfies,at₂_read,cutNumeral_model,DiagramColumns.below_read]
    rfl
  have original := (Item1CounterexampleSource.satisfies_iff_minimal language.toMembership _ M).mp
    ((Item1CounterexampleSource.satisfies_iff_minimumSentence language.toMembership _ M).mpr
      (p.proof.sound hM Env.empty))
  apply (Item1CounterexampleSource.satisfies_iff_minimumSentence language.toMembership _ M).mp
  apply (Item1CounterexampleSource.satisfies_iff_minimal language.toMembership _ M).mpr
  intro P inhabited
  have ar : ArithMatrix (keepMembers p.formula c) :=
    ⟨trivial,arithmeticWithParameters _ (arithmetic_subst _ _ p.arithmetic)⟩
  obtain ⟨Q,hQ⟩ := DiagramColumns.comprehension_read (keepMembers p.formula c)
    (hM _ (.comprehension _ (.matrix ar))) ((Env.empty (M := M)).pushFree (sort := S) P)
  have spec (i : Num M) : member i Q ↔ member i P ∧ r i cap := by
    apply (hQ i).trans
    simp only [keepMembers,Formula.satisfies,at₂_read,cutNumeral_model]
    rfl
  by_cases hits : ∃ i, member i Q
  · obtain ⟨i,hi,minimal⟩ := original Q hits
    obtain ⟨hiP,hiR⟩ := (spec i).mp hi
    refine ⟨i,hiP,?_⟩
    intro j ji hjP
    rcases (read j i).mp ji with ⟨jR,_,ji⟩|⟨_,ni⟩|⟨_,ni,_⟩
    · exact minimal j ji ((spec j).mpr ⟨hjP,jR⟩)
    · exact ni hiR
    · exact ni hiR
  · obtain ⟨i,hi,least⟩ := fragmentLeastNumber hM P inhabited
    refine ⟨i,hi,?_⟩
    intro j ji hjP
    rcases (read j i).mp ji with ⟨jR,_,_⟩|⟨jR,_⟩|⟨_,_,ji⟩
    · exact hits ⟨j,(spec j).mpr ⟨hjP,jR⟩⟩
    · exact hits ⟨j,(spec j).mpr ⟨hjP,jR⟩⟩
    · exact least j ji hjP)

end BMSBounds

import Lower

/-! Finite support for genuine full-comprehension proofs in the prenex
hierarchy. The number domain of a Henkin model can be nonstandard. -/
namespace BMSBounds.Hierarchy

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramFormula (N S NT)
open Z2BM4.DiagramColumns (Num Real member)
open Item1StructuralExample (SortName)

private abbrev Form (B F : SortContext sig) := Formula sig B F
private abbrev Model := Structure.{0,0,0,0} sig
private abbrev renameB (r : VariableRenaming B C) (a : Form B F) :=
  a.rename (Renaming.bound r)
private abbrev pull {M : Model} (e : Env M C F) (r : VariableRenaming B C) :=
  e.pullbackRenaming (Renaming.bound r)

private theorem arith_rename (a : Form B F) (ha : ArithMatrix a) (r : VariableRenaming B C) :
    ArithMatrix (renameB r a) := by
  induction a generalizing C with
  | truth | falsum | rel | equal => exact ha
  | neg a ih => exact ih ha r
  | conj a b ia ib | disj a b ia ib | imp a b ia ib | iff a b ia ib =>
    exact ⟨ia ha.1 r, ib ha.2 r⟩
  | forallE s a ih | existsE s a ih => exact ⟨ha.1, ih ha.2 (VariableRenaming.lift r)⟩

private theorem pull_lift {M : Model} (e : Env M C F) (r : VariableRenaming B C)
    {s : SortName} (x : M.Carrier s) :
    pull (e.pushBound x) (VariableRenaming.lift r) = (pull e r).pushBound x := by
  apply Env.ext
  · intro _ v; cases v <;> rfl
  · intro _ v; rfl

private theorem pull_weaken {M : Model} (e : Env M B F) {s : SortName} (x : M.Carrier s) :
    pull (e.pushBound x) (VariableRenaming.weaken s) = e := rfl

private inductive PN (F : SortContext sig) : SortContext sig → Type where
  | matrix {B} (body : Form B F) (arith : ArithMatrix body) : PN F B
  | every {B} (p : PN F (S::B)) : PN F B
  | someSet {B} (p : PN F (S::B)) : PN F B

private def PN.form : PN F B → Form B F
  | .matrix a _ => a
  | .every p => .forallE S p.form
  | .someSet p => .existsE S p.form

private theorem PN.level (p : PN F B) (pol : Bool) : ∃ k, Prefix pol k p.form := by
  induction p generalizing pol with
  | matrix a h => exact ⟨0,.matrix h⟩
  | every p ih =>
    obtain ⟨k,h⟩ := ih true
    have q : Prefix true (k+1) (.forallE S p.form) := .all (.weaken h)
    cases pol
    · exact ⟨_,.next q⟩
    · exact ⟨_,q⟩
  | someSet p ih =>
    obtain ⟨k,h⟩ := ih false
    have q : Prefix false (k+1) (.existsE S p.form) := .ex (.weaken h)
    cases pol
    · exact ⟨_,q⟩
    · exact ⟨_,.next q⟩

private def PN.ren (p : PN F B) (r : VariableRenaming B C) : PN F C :=
  match p with
  | .matrix a h => .matrix (renameB r a) (arith_rename a h r)
  | .every q => .every (q.ren (VariableRenaming.lift r))
  | .someSet q => .someSet (q.ren (VariableRenaming.lift r))

private theorem PN.ren_read (p : PN F B) (r : VariableRenaming B C) {M : Model} (e : Env M C F) :
    (p.ren r).form.satisfies e ↔ p.form.satisfies (pull e r) := by
  induction p generalizing C with
  | matrix a _ => exact Formula.satisfies_rename e (Renaming.bound r) a
  | every p ih => exact forall_congr' fun x => (ih _ _).trans (by rw [pull_lift])
  | someSet p ih => exact exists_congr fun x => (ih _ _).trans (by rw [pull_lift])

private def PN.negated : PN F B → PN F B
  | .matrix a h => .matrix (.neg a) h
  | .every q => .someSet q.negated
  | .someSet q => .every q.negated

private theorem PN.negated_read (p : PN F B) {M : Model} (e : Env M B F) :
    p.negated.form.satisfies e ↔ ¬p.form.satisfies e := by
  classical
  induction p with
  | matrix => rfl
  | every p ih => exact (exists_congr fun x => ih _).trans Classical.not_forall.symm
  | someSet p ih => exact (forall_congr' fun x => ih _).trans not_exists.symm

private def PN.withMatrix (p : PN F B) (a : Form B F) (ha : ArithMatrix a) : PN F B :=
  match p with
  | .matrix b hb => .matrix (.conj a b) ⟨ha,hb⟩
  | .every q => .every (q.withMatrix (renameB (VariableRenaming.weaken S) a) (arith_rename a ha _))
  | .someSet q => .someSet (q.withMatrix (renameB (VariableRenaming.weaken S) a) (arith_rename a ha _))

private theorem PN.withMatrix_read (p : PN F B) (a : Form B F) (ha : ArithMatrix a)
    {M : Model} (e : Env M B F) :
    (p.withMatrix a ha).form.satisfies e ↔ a.satisfies e ∧ p.form.satisfies e := by
  letI := M.nonempty S
  induction p with
  | matrix => rfl
  | every p ih =>
    change (∀ x, (p.withMatrix _ _).form.satisfies (e.pushBound x)) ↔ _
    simp only [ih,Formula.satisfies_rename,pull_weaken,PN.form,Formula.satisfies]
    exact forall_and_left _ _
  | someSet p ih =>
    change (∃ x, (p.withMatrix _ _).form.satisfies (e.pushBound x)) ↔ _
    simp only [ih,Formula.satisfies_rename,pull_weaken,PN.form,Formula.satisfies]
    exact exists_and_left

private def PN.both (p q : PN F B) : PN F B :=
  match p with
  | .matrix a h => q.withMatrix a h
  | .every a => .every (a.both (q.ren (VariableRenaming.weaken S)))
  | .someSet a => .someSet (a.both (q.ren (VariableRenaming.weaken S)))

private theorem PN.both_read (p q : PN F B) {M : Model} (e : Env M B F) :
    (p.both q).form.satisfies e ↔ p.form.satisfies e ∧ q.form.satisfies e := by
  letI := M.nonempty S
  induction p with
  | matrix a h => exact q.withMatrix_read a h e
  | every p ih =>
    change (∀ x, (p.both _).form.satisfies (e.pushBound x)) ↔ _
    simp only [ih,PN.ren_read,pull_weaken,PN.form,Formula.satisfies]
    exact forall_and_right _ _
  | someSet p ih =>
    change (∃ x, (p.both _).form.satisfies (e.pushBound x)) ↔ _
    simp only [ih,PN.ren_read,pull_weaken,PN.form,Formula.satisfies]
    exact exists_and_right

private abbrev insertSet {C : SortContext sig} : VariableRenaming (N::C) (N::S::C) :=
  VariableRenaming.lift (VariableRenaming.weaken S)

private def underSet (r : VariableRenaming B (N::C)) : VariableRenaming (S::B) (N::S::C) :=
  VariableRenaming.cons (.there .here) (VariableRenaming.comp insertSet r)

/-- Move the read of the unique number described by an arithmetic condition
under a set prefix. Only the arithmetic matrix acquires a number quantifier. -/
private def PN.readNumber (p : PN F B) (r : VariableRenaming B (N::C))
    (d : Form (N::C) F) (hd : ArithMatrix d) : PN F C :=
  match p with
  | .matrix a h => .matrix (.existsE N (.conj d (renameB r a))) ⟨rfl,hd,arith_rename a h r⟩
  | .every q => .every (q.readNumber (underSet r) (renameB insertSet d) (arith_rename d hd _))
  | .someSet q => .someSet (q.readNumber (underSet r) (renameB insertSet d) (arith_rename d hd _))

private theorem pull_insert {M : Model} (e : Env M C F) (X : Real M) (m : Num M) :
    pull ((e.pushBound X).pushBound m) insertSet = e.pushBound m := by
  apply Env.ext
  · intro _ v; cases v <;> rfl
  · intro _ v; rfl

private theorem pull_under {M : Model} (e : Env M C F) (X : Real M) (m : Num M)
    (r : VariableRenaming B (N::C)) :
    pull ((e.pushBound X).pushBound m) (underSet r) = (pull (e.pushBound m) r).pushBound X := by
  apply Env.ext
  · intro _ v
    cases v with
    | here => rfl
    | there v =>
      change ((e.pushBound X).pushBound m).boundVal (insertSet (r v)) = (e.pushBound m).boundVal (r v)
      cases r v <;> rfl
  · intro _ v; rfl

private theorem PN.readNumber_correct (p : PN F B) (r : VariableRenaming B (N::C))
    (d : Form (N::C) F) (hd : ArithMatrix d) {M : Model} (e : Env M C F) (m : Num M)
    (spec : ∀ x : Num M, d.satisfies (e.pushBound x) ↔ x=m) :
    (p.readNumber r d hd).form.satisfies e ↔ p.form.satisfies (pull (e.pushBound m) r) := by
  induction p generalizing C with
  | matrix a _ =>
    change (∃ x : Num M, d.satisfies (e.pushBound x) ∧ (renameB r a).satisfies (e.pushBound x)) ↔ _
    simp only [spec,Formula.satisfies_rename]
    constructor
    · rintro ⟨_,rfl,h⟩; exact h
    · exact fun h => ⟨m,rfl,h⟩
  | every q ih | someSet q ih =>
    first | apply forall_congr' | apply exists_congr
    intro X
    apply (ih (underSet r) (renameB insertSet d) _ (e.pushBound X) ?_).trans
    · rw [pull_under]
    · intro x
      rw [Formula.satisfies_rename]
      change d.satisfies (pull ((e.pushBound X).pushBound x) insertSet) ↔ _
      rw [pull_insert]; exact spec x

private abbrev singletonTest {B F : SortContext sig} : Form (N::S::B) F :=
  .forallE N (.iff (.rel () (.cons (.bvar .here) (.cons (.bvar (.there (.there .here))) .nil)))
    (.equal (.bvar .here) (.bvar (.there .here))))

private theorem singleton_arith {B F : SortContext sig} : ArithMatrix (singletonTest (B := B) (F := F)) :=
  ⟨rfl,trivial,rfl⟩

private def PN.someNumber (p : PN F (N::B)) : PN F B :=
  .someSet ((p.readNumber insertSet singletonTest singleton_arith).withMatrix
    (.existsE N singletonTest) ⟨rfl,singleton_arith⟩)

private def IsSingle {M : Model} (X : Real M) (m : Num M) := ∀ x, member x X ↔ x=m

private theorem singleton_exists {n} {M : Model} (hM : Theory.Models M (theory n)) (x : Num M) :
    ∃ X : Real M, IsSingle X x := by
  let eq : OpenFormula sig [N,N] := .equal (.fvar .here) (.fvar (.there .here))
  exact Z2BM4.DiagramColumns.comprehension_read eq (hM _ (.comprehension eq (.matrix rfl))) (Env.empty.pushFree x)

private theorem PN.someNumber_read (p : PN F (N::B)) {M : Model} {n} (hM : Theory.Models M (theory n))
    (e : Env M B F) :
    p.someNumber.form.satisfies e ↔ ∃ m : Num M, p.form.satisfies (e.pushBound m) := by
  have atSingle (X : Real M) (m : Num M) (single : IsSingle X m) :
      (p.readNumber insertSet singletonTest singleton_arith).form.satisfies (e.pushBound X) ↔
        p.form.satisfies (e.pushBound m) := by
    rw [p.readNumber_correct _ _ _ _ m, pull_insert]
    intro z
    change IsSingle X z ↔ z=m
    constructor
    · intro hz; exact (single z).mp ((hz z).mpr rfl)
    · rintro rfl; exact single
  change (∃ X : Real M, (PN.withMatrix _ _ _).form.satisfies (e.pushBound X)) ↔ _
  constructor
  · rintro ⟨X,hX⟩
    obtain ⟨⟨m,hm⟩,run⟩ := (PN.withMatrix_read _ _ _ _).mp hX
    exact ⟨m,(atSingle X m hm).mp run⟩
  · rintro ⟨m,run⟩
    obtain ⟨X,hm⟩ := singleton_exists hM m
    exact ⟨X,(PN.withMatrix_read _ _ _ _).mpr ⟨⟨m,hm⟩,(atSingle X m hm).mpr run⟩⟩

private def PN.implies (p q : PN F B) : PN F B := (p.both q.negated).negated

private theorem PN.implies_read (p q : PN F B) {M : Model} (e : Env M B F) :
    (p.implies q).form.satisfies e ↔ (p.form.satisfies e → q.form.satisfies e) := by
  classical
  rw [PN.implies,PN.negated_read,PN.both_read,PN.negated_read]
  apply (show ∀ P Q : Prop, (¬(P ∧ ¬Q)) ↔ (P → Q) by tauto)

private def sameSet (x y : Term sig B F S) : Form B F :=
  .forallE N (.iff (.rel () (.cons (.bvar .here) (.cons (x.weakenBound N) .nil)))
    (.rel () (.cons (.bvar .here) (.cons (y.weakenBound N) .nil))))

private theorem sameSet_read (x y : Term sig B F S) {M : Model} {n} (hM : Theory.Models M (theory n))
    (e : Env M B F) : (sameSet x y).satisfies e ↔ x.eval e = y.eval e := by
  have ext : ∀ X Y : Real M, (∀ i : Num M, member i X ↔ member i Y) → X=Y := hM _ .extensionality
  change (∀ i : Num M, member i ((x.weakenBound N).eval (e.pushBound i)) ↔
    member i ((y.weakenBound N).eval (e.pushBound i))) ↔ _
  simp only [Term.eval_weakenBound]
  exact ⟨fun h => ext _ _ h,fun h _ => h ▸ Iff.rfl⟩

private def normalize : (a : Form B F) → PN F B
  | .truth => .matrix .truth trivial
  | .falsum => .matrix .falsum trivial
  | .rel r ts => .matrix (.rel r ts) trivial
  | .equal (sort := .num) x y => .matrix (.equal x y) rfl
  | .equal (sort := .set) x y => .matrix (sameSet x y) ⟨rfl,trivial,trivial⟩
  | .neg a => (normalize a).negated
  | .conj a b => (normalize a).both (normalize b)
  | .disj a b => ((normalize a).negated.both (normalize b).negated).negated
  | .imp a b => (normalize a).implies (normalize b)
  | .iff a b => ((normalize a).implies (normalize b)).both ((normalize b).implies (normalize a))
  | .existsE .set a => .someSet (normalize a)
  | .forallE .set a => .every (normalize a)
  | .existsE .num a => (normalize a).someNumber
  | .forallE .num a => ((normalize a).negated.someNumber).negated

private theorem normalize_read (a : Form B F) {M : Model} {n} (hM : Theory.Models M (theory n))
    (e : Env M B F) : (normalize a).form.satisfies e ↔ a.satisfies e := by
  classical
  induction a with
  | truth | falsum | rel => rfl
  | @equal _ _ s x y => cases s with
    | num => rfl
    | set => exact sameSet_read x y hM e
  | neg p ih => exact (PN.negated_read ..).trans (not_congr (ih e))
  | conj p q ih jh => exact (PN.both_read ..).trans (and_congr (ih e) (jh e))
  | disj p q ih jh =>
    simp only [normalize,PN.negated_read,PN.both_read,ih,jh,Formula.satisfies]
    apply (show ∀ P Q : Prop, (¬(¬P ∧ ¬Q)) ↔ P ∨ Q by tauto)
  | imp p q ih jh => exact (PN.implies_read ..).trans (imp_congr (ih e) (jh e))
  | iff p q ih jh =>
    simp only [normalize,PN.both_read,PN.implies_read,ih,jh,Formula.satisfies,iff_def]
  | forallE s a ih =>
    cases s with
    | set => exact forall_congr' fun _ => ih _
    | num =>
      simp only [normalize,PN.negated_read,PN.someNumber_read _ hM,ih,Formula.satisfies,not_exists,not_not]
  | existsE s a ih =>
    cases s with
    | set => exact exists_congr fun _ => ih _
    | num => exact (PN.someNumber_read _ hM e).trans (exists_congr fun _ => ih _)

/-- Every two-sorted formula has a finite analytical prenex representative.
The representation works in every fragment model, including nonstandard ones.
Quantified numbers can be named by singleton sets without a choice principle. -/
theorem exists_prenex (a : Form B F) :
    ∃ (k : Nat) (b : Form B F), Prefix true k b ∧
      ∀ {M : Model} {n}, Theory.Models M (theory n) →
        ∀ e : Env M B F, b.satisfies e ↔ a.satisfies e := by
  obtain ⟨k,h⟩ := (normalize a).level true
  exact ⟨k,_,h,fun hm e => normalize_read a hm e⟩

private theorem close_true {M : Model} (a : OpenFormula sig F) (h : ∀ e : Env M [] F, a.satisfies e) :
    (Metatheory.Formula.forall_close a).TrueIn M := by
  induction F with
  | nil => exact h Env.empty
  | cons s F ih =>
    rw [Metatheory.Formula.forall_close_cons]
    exact ih _ fun e => (Formula.satisfies_forallFreeTop e a).mpr (fun x => h (e.pushFree x))

theorem comprehension_true {M : Model} (a : OpenFormula sig (N::F))
    (sets : ∀ e : Env M [] F, ∃ X : Real M, ∀ i : Num M, member i X ↔ a.satisfies (e.pushFree i)) :
    (Metatheory.Formula.forall_close (Item1Comprehension.comprehension language.toMembership a)).TrueIn M := by
  apply close_true
  intro e
  obtain ⟨X,reads⟩ := sets e
  refine ⟨X,fun i => ?_⟩
  apply (reads i).trans
  rw [Formula.satisfies_substitute]
  apply Iff.of_eq
  apply congrArg (fun v : Env M [] (N::F) => a.satisfies v)
  apply Env.ext
  · intro _ v; cases v
  · intro _ v; cases v <;> rfl

theorem axiom_supported {a : Sentence sig} (ax : Z2 a) :
    ∃ n, ∀ {M : Model}, Theory.Models M (theory n) → a.TrueIn M := by
  cases ax with
  | comprehension b =>
    obtain ⟨k,c,hc,same⟩ := exists_prenex b
    refine ⟨k,fun hM => comprehension_true b fun e => ?_⟩
    obtain ⟨X,h⟩ := Z2BM4.DiagramColumns.comprehension_read c (hM _ (.comprehension _ hc)) e
    exact ⟨X,fun x => (h x).trans (same hM _)⟩
  | _ => exact ⟨0,fun hM => hM _ (by constructor)⟩

theorem theory_le {i j : Nat} (h : i ≤ j) {a} (ax : theory i a) : theory j a := by
  induction h with
  | refl => exact ax
  | step _ ih => exact theory_step _ ih

/-- Only finitely many comprehension instances occur in a finite Hilbert tree.
At modus ponens take the larger of the two finite fragment levels. -/
theorem finite_support_semantics {F a} (d : HilbertDerivation Z2 F a) :
    ∃ k, ∀ {M : Model}, Theory.Models M (theory k) → ∀ e : Env M [] F, a.satisfies e := by
  induction d with
  | logical_axiom h => exact ⟨0,fun hm e => (HilbertDerivation.logical_axiom h).sound hm e⟩
  | theory_axiom h =>
    obtain ⟨k,s⟩ := axiom_supported h
    exact ⟨k,fun hm e => (Formula.satisfies_fromSentence e _).mpr (s hm)⟩
  | modus_ponens _ _ left right =>
    obtain ⟨i,hi⟩ := left
    obtain ⟨j,hj⟩ := right
    exact ⟨max i j,fun hm e =>
      hj (fun s h => hm s (theory_le (Nat.le_max_right i j) h)) e
        (hi (fun s h => hm s (theory_le (Nat.le_max_left i j) h)) e)⟩
  | forall_generalization _ ih =>
    obtain ⟨k,s⟩ := ih
    exact ⟨k,fun hm e => (Formula.satisfies_forallFreeTop e _).mpr (fun x => s hm (e.pushFree x))⟩
  | @free_strengthening _ sort a _ ih =>
    obtain ⟨k,s⟩ := ih
    refine ⟨k,fun {M} hm e => ?_⟩
    obtain ⟨x⟩ := M.nonempty sort
    exact (Formula.satisfies_weakenFree e x a).mp (s hm (e.pushFree x))
  | free_substitution sub _ ih =>
    obtain ⟨k,s⟩ := ih
    exact ⟨k,fun hm e => (Formula.satisfies_substituteFree e sub _).mpr (s hm _)⟩

theorem finite_support {s : Sentence sig} (d : HilbertDerivation Z2 [] s) :
    ∃ k, Nonempty (HilbertDerivation (theory k) [] s) := by
  obtain ⟨k,entails⟩ := finite_support_semantics d
  exact ⟨k,⟨fragmentDerive fun _ hm => entails hm Env.empty⟩⟩

theorem iSup_pto_eq_bms : (⨆ n, pto n) = Z2BM4.bm4Ordinal := by
  rw [← Z2BM4.z2_eq_bm4]
  apply le_antisymm
  · exact Ordinal.iSup_le pto_le_z2
  · apply Ordinal.iSup_le
    intro p
    obtain ⟨k,⟨d⟩⟩ := finite_support p.derivation
    exact (presentation_le_pto (FragmentPresentation.ofProof p d)).trans (Ordinal.le_iSup pto k)

/-- The same fragment works for all widths at height h. Its level comes
from the upstream proof for the entire height, not the individual diagonal. -/
theorem exists_fragment_for_height (h : Nat) :
    ∃ n, rowLimit h < pto n ∧
      ∀ t, Nonempty (HilbertDerivation (theory n) [] (Item1IntrinsicSevenChallenger.sentence (diagonalFormula h t))) := by
  let p := Z2BM4.fixedHeightPresentation h
  let q := Z2BM4.fixedHeightPresentation (h+1)
  obtain ⟨i,⟨di⟩⟩ := finite_support p.derivation
  obtain ⟨j,⟨dj⟩⟩ := finite_support q.derivation
  let n := max i j
  let pi : FragmentPresentation n := .ofProof p (mapDerivation (theory_le (Nat.le_max_left i j)) di)
  let qj : FragmentPresentation n := .ofProof q (mapDerivation (theory_le (Nat.le_max_right i j)) dj)
  exact ⟨n, (rowLimit_strictMono (Nat.lt_succ_self h)).trans_le
    ((rowLimit_le_fixedPresentation (h+1)).trans (presentation_le_pto qj)),
    fun t => ⟨deriveCut pi (diagonalCode h t)⟩⟩

end BMSBounds.Hierarchy

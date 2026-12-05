import ChartAbsoluteness
import HenkinGateGraphs
import Hierarchy
import PackedPrefix
import FiniteLabels
import FragmentPairing

/-! Coded β-models inherit arithmetic comprehension and the basic axioms.
    A third projective block permits a separate numerical query for each
    counterexample without choosing an infinite list of witnesses. -/
namespace BMSBounds.BetaComprehension
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open Item1StructuralExample (SortName)
open DiagramFormula (N S NT)
open DiagramColumns (Num Real member column columnAt)
open CodedModel (Model model)
open ChartAbsoluteness (BetaOne liftEnv liftValue)
variable {M : Model} {c : Real M}

private theorem witness (hm : Theory.Models M (theory n)) (beta : BetaOne hm c) (a : Formula sig (S::B) F)
    (ha : ArithMatrix a) (e : Env (model c) B F)
    (outer : ∃ X : Real M, a.satisfies ((liftEnv hm e).pushBound X)) :
    ∃ X : Real (model c), a.satisfies (e.pushBound X) := by
  classical
  by_contra no
  have inner : (.forallE S (.neg a) : Formula sig B F).satisfies e :=
    fun x yes => no ⟨x,yes⟩
  obtain ⟨x,yes⟩ := outer
  exact (beta (.forallE S (.neg a)) (.all (.matrix ha)) e inner) x yes

private def useInput (F : SortContext sig) : Substitution sig [] (N::F) [N,S] F :=
  .map (fun i => nomatch i) (fun i => match i with | .here => .bvar .here | .there j => .fvar j)

private def setFor (a : OpenFormula sig (N::F)) : Formula sig [S] F :=
  .forallE N (.iff (.rel () (.cons (.bvar .here) (.cons (.bvar (.there .here)) .nil))) (a.substitute (useInput F)))

private theorem setFor_read {J : Model} (a : OpenFormula sig (N::F)) (e : Env J [] F) (X : Real J) :
    (setFor a).satisfies (e.pushBound X) ↔ ∀ i : Num J, member i X ↔ a.satisfies (e.pushFree i) := by
  apply forall_congr'
  intro i
  apply iff_congr Iff.rfl
  rw [Formula.satisfies_substitute]
  apply Iff.of_eq; apply congrArg a.satisfies; apply Env.ext
  · intro _ v; cases v
  · intro _ v; cases v <;> rfl

theorem arithmeticSets (hm : Theory.Models M (theory n)) (beta : BetaOne hm c)
    (a : OpenFormula sig (N::F)) (ha : ArithMatrix a) (e : Env (model c) [] F) :
    ∃ X : Real (model c), ∀ i : Num (model c), member i X ↔ a.satisfies (e.pushFree i) := by
  obtain ⟨z,hz⟩ := DiagramColumns.comprehension_read a (hm _ (.comprehension a (.matrix ha))) (liftEnv hm e)
  obtain ⟨X,inner⟩ := witness hm beta (setFor a) ⟨rfl,trivial,HenkinGateGraphs.substitute_arith a ha _⟩ e
    ⟨z,(setFor_read ..).mpr hz⟩
  exact ⟨X,(setFor_read ..).mp inner⟩

theorem base_of_comprehension (hm : Theory.Models M (theory n)) (c : Real M)
    (sets : ∀ {F} (a : OpenFormula sig (N::F)), Prefix true k a → ∀ e : Env (model c) [] F,
      ∃ X : Real (model c), ∀ i : Num (model c), member i X ↔ a.satisfies (e.pushFree i)) :
    Theory.Models (model c) (theory k) := by
  intro s law
  cases law with
  | nonzero => exact hm _ .nonzero
  | injective => exact hm _ .injective
  | predecessor => exact hm _ .predecessor
  | addZero => exact hm _ .addZero
  | addSucc => exact hm _ .addSucc
  | mulZero => exact hm _ .mulZero
  | mulSucc => exact hm _ .mulSucc
  | extensionality => exact fun P Q h => Subtype.ext (funext fun x => propext (h x))
  | induction =>
    intro X hx i
    have law : ∀ Y : Real M, (member (DiagramColumns.zero M) Y ∧
      (∀ j, member j Y → member (DiagramColumns.succ j) Y)) → ∀ j, member j Y := hm _ .induction
    have agree := ChartAbsoluteness.liftSet_read hm X
    exact (agree i).mp (law _ ⟨(agree _).mpr hx.1,fun j input => (agree _).mpr (hx.2 j ((agree j).mp input))⟩ i)
  | comprehension a level => exact Hierarchy.comprehension_true a (sets a level)

theorem aca (hm : Theory.Models M (theory n)) (beta : BetaOne hm c) : Theory.Models (model c) (theory 0) := by
  apply base_of_comprehension hm
  intro F a pref
  cases pref with | matrix ha => exact arithmeticSets hm beta a ha

def DownSigmaThree (hm : Theory.Models M (theory n)) (c : Real M) : Prop :=
  ∀ {F} (a : OpenFormula sig F), Prefix false 3 a → ∀ e : Env (model c) [] F,
    a.satisfies (liftEnv hm e) → a.satisfies e

private abbrev qv {s B F} (v : Variable B s) : Term sig B F s := .bvar v
private abbrev has (x : NT B F) (Y : DiagramFormula.ST B F) : Formula sig B F := .rel () (.cons x (.cons Y .nil))
private def chooseWires (F : SortContext sig) (slot : Variable [N,S,S,S,S] S) :
    Substitution sig [S] (N::F) [N,S,S,S,S] F :=
  .map (fun v => match v with | .here => qv slot | .there u => nomatch u)
    (fun v => match v with | .here => qv .here | .there j => .fvar j)

private def query (a : Formula sig [S] (N::F)) : Formula sig [] F :=
  let i : NT [N,S,S,S,S] F := qv .here
  let X : DiagramFormula.ST [N,S,S,S,S] F := qv (.there (.there (.there (.there .here))))
  let Q : DiagramFormula.ST [N,S,S,S,S] F := qv (.there (.there (.there .here)))
  let single := Formula.forallE N (.iff (has (qv .here) (Q.weakenBound N)) (.equal (qv .here) (i.weakenBound N)))
  .existsE S <| .forallE S <| .forallE S <| .existsE S <| .forallE N <|
    .conj (.imp (has i X) (a.substitute (chooseWires F (.there (.there .here)))))
      (.imp (.conj single (.neg (has i X))) (.neg (a.substitute (chooseWires F (.there .here)))))

private theorem query_prefix (a : Formula sig [S] (N::F)) (ha : ArithMatrix a) : Prefix false 3 (query a) :=
  .ex (.next (.all (.all (.next (.ex (.matrix ⟨rfl,
    ⟨trivial, HenkinGateGraphs.substitute_arith a ha _⟩,
    ⟨⟨rfl,trivial,rfl⟩,trivial⟩,HenkinGateGraphs.substitute_arith a ha _⟩))))))

private def value {J : Model} (a : Formula sig [S] (N::F)) (e : Env J [] F) (i : Num J) (Z : Real J) :=
  a.satisfies ((e.pushFree (sort := N) i).pushBound (sort := S) Z)

private def Single {J : Model} (Q : Real J) (i : Num J) := ∀ j, member j Q ↔ j=i

private theorem query_read {J : Model} (a : Formula sig [S] (N::F)) (e : Env J [] F) :
    (query a).satisfies e ↔ ∃ X : Real J, ∀ Q Z : Real J, ∃ Y : Real J, ∀ i : Num J,
      (member i X → value a e i Z) ∧ (Single Q i ∧ ¬member i X → ¬value a e i Y) := by
  apply exists_congr; intro X
  apply forall_congr'; intro Q
  apply forall_congr'; intro Z
  apply exists_congr; intro Y
  apply forall_congr'; intro i
  change (_ → _) ∧ ((∀ j : Num J, member j Q ↔ j=i) ∧ _ → ¬_) ↔ _
  simp only [Formula.satisfies_substitute]
  have good (slot : Variable [N,S,S,S,S] S) (z : Real J)
      (which : (((((e.pushBound X).pushBound Q).pushBound Z).pushBound Y).pushBound i).boundVal slot = z) :
      (((((e.pushBound X).pushBound Q).pushBound Z).pushBound Y).pushBound i).pullback (chooseWires F slot) =
        (e.pushFree i).pushBound z := by
    apply Env.ext
    · intro _ v; cases v with | here => exact which | there w => cases w
    · intro _ v; cases v <;> rfl
  rw [good _ Z rfl,good _ Y rfl]
  rfl

private theorem singleton {J : Model} (hm : Theory.Models J (theory n)) (i : Num J) : ∃ Q : Real J, Single Q i :=
  DiagramColumns.comprehension_read (.equal (.fvar .here) (.fvar (.there .here)) : OpenFormula sig [N,N])
    (hm _ (.comprehension _ (.matrix rfl))) ((Env.empty (M := J)).pushFree i)

theorem oneBinder (hm : Theory.Models M (theory (n+1))) (beta : BetaOne hm c) (down : DownSigmaThree hm c)
    (a : Formula sig [S] (N::F)) (ha : ArithMatrix a) (e : Env (model c) [] F) :
    ∃ X : Real (model c), ∀ i : Num (model c), member i X ↔ ∀ Z, value a e i Z := by
  let v := liftEnv hm e
  obtain ⟨X,hX⟩ := DiagramColumns.comprehension_read (.forallE S a) (hm _ (.comprehension _ (.all (.matrix ha)))) v
  change ∀ i, member i X ↔ ∀ Z, value a v i Z at hX
  have yes : (query a).satisfies v := by
    apply (query_read ..).mpr
    refine ⟨X,fun Q Z => ?_⟩
    by_cases bad : ∃ i, Single Q i ∧ ¬member i X
    · obtain ⟨i,si,no⟩ := bad
      obtain ⟨Y,hy⟩ := Classical.not_forall.mp (fun h => no ((hX i).mpr h))
      refine ⟨Y,fun j => ⟨fun hj => (hX j).mp hj Z,fun ⟨sj,_⟩ => ?_⟩⟩
      exact (show j=i from (si j).mp ((sj j).mpr rfl)).symm ▸ hy
    · exact ⟨Z,fun i => ⟨fun hi => (hX i).mp hi Z,fun hi => (bad ⟨i,hi⟩).elim⟩⟩
  obtain ⟨U,ok⟩ := (query_read ..).mp (down _ (query_prefix a ha) e yes)
  refine ⟨U,fun i => ?_⟩
  obtain ⟨Q,si⟩ := singleton (aca hm beta) i
  constructor
  · intro ui Z
    obtain ⟨_,all⟩ := ok Q Z
    exact (all i).1 ui
  · intro all
    by_contra no
    obtain ⟨Y,holds⟩ := ok Q Q
    exact (holds i).2 ⟨si,no⟩ (all Y)

private noncomputable def columns {J : Model} (hm : Theory.Models J (theory n)) : HenkinColumns.Columns J :=
  HenkinColumns.columns (HenkinGateGraphs.comprehension_of_model hm)
    (fun _ _ _ _ collision => ⟨FiniteLabels.number_injective hm (FragmentPairing.injective hm collision).1,
      (FragmentPairing.injective hm collision).2⟩) (hm _ .extensionality)

/-- β₃ correctness suffices to inherit every Π¹₁ comprehension instance,
    even when its universal set block contains several variables. -/
theorem pi11 (hm : Theory.Models M (theory (n+1))) (beta : BetaOne hm c) (down : DownSigmaThree hm c) :
    Theory.Models (model c) (theory 1) := by
  apply base_of_comprehension hm
  intro F a pref e
  obtain ⟨d,hd⟩ := PackedPrefix.normalize_prefix pref
  cases d with
  | last b hb =>
    obtain ⟨X,hX⟩ := oneBinder hm beta down (.neg b) hb e
    refine ⟨X,fun i => (hX i).trans ?_⟩
    have eq (η : Env (model c) [] (N::F)) : (⟨Assignment.empty,@η.freeVal⟩ : Env _ [] _) = η :=
      Env.ext (fun v => nomatch v) (fun _ => rfl)
    let η := e.pushFree (sort := N) i
    let η' : Env (model c) [] (N::F) := ⟨Assignment.empty,@η.freeVal⟩
    have read := hd (columns (aca hm beta)) η.freeVal
    change (∀ Z : Real (model c), ¬b.satisfies (η'.pushBound Z)) ↔ a.satisfies η' at read
    rw [show η'=η from eq η] at read
    exact read
  | more d => cases d

#print axioms aca
#print axioms pi11
end BMSBounds.BetaComprehension

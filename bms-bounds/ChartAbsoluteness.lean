import CodedModel
import FragmentLower

/-! A chart proved inside a coded β-model yields a chart in the ambient
    structure. One block of universal set quantifiers suffices for the
    required correctness, even though the chart sentence is Σ¹₂. -/
namespace BMSBounds.ChartAbsoluteness
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open Item1StructuralExample (SortName)
open DiagramFormula (N S)
open DiagramColumns (Num Real member column columnAt)
open CodedModel (Columns Model model)
variable {M : Model} {c : Real M}

private theorem represents (hM : Theory.Models M (theory n)) (X : Columns c) :
    ∃ Y : Real M, ∀ x, member x Y ↔ X.val x := by
  obtain ⟨i,hi⟩ := X.property
  let q : OpenFormula sig [N,N,S] := columnAt (.fvar (.there (.there .here))) (.fvar (.there .here)) (.fvar .here)
  obtain ⟨Y,hY⟩ := DiagramColumns.comprehension_read q (hM _ (.comprehension q (.matrix trivial)))
    (((Env.empty (M := M)).pushFree (sort := S) c).pushFree (sort := N) i)
  exact ⟨Y,fun x => (hY x).trans (Iff.of_eq (congrFun hi x))⟩

noncomputable def liftSet (hM : Theory.Models M (theory n)) (X : Columns c) : Real M := (represents hM X).choose

theorem liftSet_read (hM : Theory.Models M (theory n)) (X : Columns c) (x : Num M) :
    member x (liftSet hM X) ↔ X.val x := (represents hM X).choose_spec x

noncomputable def liftValue (hM : Theory.Models M (theory n)) (c : Real M) :
    (s : SortName) → (model c).Carrier s → M.Carrier s
  | .num => id
  | .set => liftSet hM

noncomputable def liftEnv (hM : Theory.Models M (theory n)) (e : Env (model c) B F) : Env M B F where
  boundVal {s} i := liftValue hM c s (e.boundVal i)
  freeVal {s} i := liftValue hM c s (e.freeVal i)

private theorem push (hM : Theory.Models M (theory n)) (e : Env (model c) B F) {s} (x : (model c).Carrier s) :
    liftEnv hM (e.pushBound x) = (liftEnv hM e).pushBound (liftValue hM c s x) := by
  apply Env.ext
  · intro _ i; cases i <;> rfl
  · intro _ _; rfl

private theorem terms (hM : Theory.Models M (theory n)) (e : Env (model c) B F) :
    {s : SortName} → (a : Term sig B F s) → a.eval (liftEnv hM e) = liftValue hM c s (a.eval e)
  | _, .bvar _ => rfl
  | _, .fvar _ => rfl
  | _, .app Func.zero .nil => rfl
  | _, .app Func.succ (.cons x .nil) => congrArg DiagramColumns.succ (terms hM e x)
  | _, .app Func.add (.cons x (.cons y .nil)) =>
    congrArg₂ (fun l r => M.funcInterp .add (.cons l (.cons r .nil))) (terms hM e x) (terms hM e y)
  | _, .app Func.mul (.cons x (.cons y .nil)) =>
    congrArg₂ (fun l r => M.funcInterp .mul (.cons l (.cons r .nil))) (terms hM e x) (terms hM e y)

theorem arith (hM : Theory.Models M (theory n)) (a : Formula sig B F) (ha : ArithMatrix a)
    (e : Env (model c) B F) : a.satisfies (liftEnv hM e) ↔ a.satisfies e := by
  induction a with
  | truth | falsum => rfl
  | rel r xs =>
    cases r
    have read : (ts : Arguments sig _ _ [N,S]) →
        (Formula.rel () ts).satisfies (liftEnv hM e) ↔ (Formula.rel () ts).satisfies e
      | .cons x (.cons X .nil) => by
        change member (x.eval _) (X.eval _) ↔ _
        rw [terms hM e x,terms hM e X]
        exact liftSet_read hM _ _
    exact read xs
  | @equal _ _ s x y =>
    cases s with
    | num => exact Iff.of_eq (congrArg₂ Eq (terms hM e x) (terms hM e y))
    | set => cases ha
  | neg _ ih => exact not_congr (ih ha e)
  | conj _ _ ih jh => exact and_congr (ih ha.1 e) (jh ha.2 e)
  | disj _ _ ih jh => exact or_congr (ih ha.1 e) (jh ha.2 e)
  | imp _ _ ih jh => exact imp_congr (ih ha.1 e) (jh ha.2 e)
  | iff _ _ ih jh => exact iff_congr (ih ha.1 e) (jh ha.2 e)
  | forallE s a ih | existsE s a ih =>
    cases s with
    | set => cases ha.1
    | num =>
      have per (x : (model c).Carrier N) := ih ha.2 (e.pushBound (sort := N) x)
      simp only [push] at per
      first | exact forall_congr' per | exact exists_congr per

/-- An arithmetic counterexample with any finite list of set witnesses
    can be found among the represented columns. Equivalently every
    universal one-block test with represented parameters is upward absolute. -/
def BetaOne (hM : Theory.Models M (theory n)) (c : Real M) : Prop :=
  ∀ {B F} (a : Formula sig B F), Prefix true 1 a → ∀ e : Env (model c) B F,
    a.satisfies e → a.satisfies (liftEnv hM e)

/-- A chart only needs the one universal real that tests the minimum
    principle after its field, order and ranking witnesses have been fixed. -/
theorem chart (hM : Theory.Models M (theory n)) (beta : BetaOne hM c)
    (inner : FixedWidthDiagramChart h t (model c)) : FixedWidthDiagramChart h t M := by
  obtain ⟨field,order,ranking,good⟩ := (finiteChartWitnesses h t _).mp ((finiteChartSentence_read h t _).mpr inner)
  apply (finiteChartSentence_read h t _).mp
  apply (finiteChartWitnesses h t _).mpr
  refine ⟨liftValue hM c S field,liftValue hM c S order,liftValue hM c S ranking,?_⟩
  let e := (((Env.empty (M := model c)).pushBound (sort := S) field).pushBound (sort := S) order).pushBound (sort := S) ranking
  have up := beta _ (finiteChartTail_pi11 h t) e good
  have base : liftEnv hM (Env.empty (M := model c)) = Env.empty := Env.ext (fun i => nomatch i) (fun i => nomatch i)
  simpa only [e,push,base] using up

theorem rowLimit_of_coded_models {n h : Nat} (supply : ∀ t (M : Model) (hm : Theory.Models M (theory n)),
    ∃ c : Real M, BetaOne hm c ∧ FixedWidthDiagramChart h t (model c)) : rowLimit h ≤ pto n := by
  apply rowLimit_le_pto_of_fixedWidthDiagramCharts
  intro t M hm
  obtain ⟨c,ok,w⟩ := supply t M hm
  exact chart hm ok w

#print axioms rowLimit_of_coded_models
end BMSBounds.ChartAbsoluteness

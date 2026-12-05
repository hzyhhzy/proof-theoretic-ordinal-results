import ChartAbsoluteness
import CodedUniverseRoot

/-! The universe code associated to an actual coded β-model. The two
columns indexed by i,j give the field and membership graph of an inner
presentation. β₁ correctness is used at the one well-foundedness formula. -/
namespace BMSBounds.BetaCodedUniverse
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramFormula (N S)
open DiagramColumns (Num Real member column pair zero)
open CertificateInterpretation (Test Values Terms V)
open CodedTreeQuotient (Graph)
open CodedModel (model atIndex)
variable {M : CodedModel.Model} {n : Nat}

def component (A : Real M) (i j : Num M) : Graph (model A) := ⟨atIndex A i,atIndex A j⟩

private def minimum : Test :=
  let used := Test.ex .x (.and (.mem .field V.x) (.mem .extra V.x))
  let least := Test.ex .x <| .and (.mem .field V.x) <| .and (.mem .extra V.x) <| .all .y <|
    .imp (.mem .field V.y) <| .imp (.col .hist V.y V.x) (.neg (.mem .extra V.y))
  .imp used least

private def slots : Terms [S] [S,S] where
  n _ := Term.app (σ := sig) Func.zero .nil
  p | .field => .fvar .here | .hist => .fvar (.there .here) | _ => .bvar .here

def wfFormula : OpenFormula sig [S,S] := .forallE S (minimum.form slots)

theorem wfFormula_pi11 : Prefix true 1 wfFormula := by
  apply Prefix.all; apply Prefix.matrix; repeat' first | exact rfl | constructor

private theorem formula_read (e : Env M [] [S,S]) :
    wfFormula.satisfies e ↔ (Graph.mk (e.freeVal .here) (e.freeVal (.there .here))).WF := by
  apply forall_congr'; intro P
  exact minimum.read slots (e.pushBound (sort := S) P)

theorem transfer (hM : Theory.Models M (theory (n+1))) (A : Real M)
    (correct : ChartAbsoluteness.BetaOne hM A) (i j : Num M)
    (inner : (component A i j).WF) :
    (Graph.mk (ChartAbsoluteness.liftSet hM (atIndex A i)) (ChartAbsoluteness.liftSet hM (atIndex A j))).WF := by
  let e : Env (model A) [] [S,S] := ((Env.empty (M := model A)).pushFree (sort := S)
    (show (model A).Carrier S from atIndex A j)).pushFree (sort := S) (show (model A).Carrier S from atIndex A i)
  exact (formula_read (ChartAbsoluteness.liftEnv hM e)).mp (correct wfFormula wfFormula_pi11 e ((formula_read e).mpr inner))

def Enumerates (T : WellFoundedForest.Family M) (A : Real M) :=
  (∀ i j x : Num M, T.node (pair i j) x ↔ column A i x) ∧
  ∀ i j x y : Num M, T.child (pair i j) x y ↔ column A j (pair x y)

theorem enumerate_all (hM : Theory.Models M (theory (n+1))) (A : Real M) : ∃ T, Enumerates T A ∧
    ∀ p x : Num M, T.node p x → ∃ i j, p=pair i j := by
  let e : Values M := ⟨fun _ => zero M,fun _ => A⟩
  let part (slot : V) : Test := .ex .ix <| .ex .j <| .and (.eq V.a (.pair V.ix V.j)) (.col .table slot V.x)
  obtain ⟨D,dom⟩ := FragmentTests.graphOf hM (FragmentPairing.facts hM).2 (part .ix) e .a .x
  obtain ⟨R,rel⟩ := FragmentTests.graphOf hM (FragmentPairing.facts hM).2 (part .j) e .a .x
  refine ⟨⟨D,R⟩,⟨?_,?_⟩,?_⟩
  · intro i j x
    apply (dom (pair i j) x).trans
    change (∃ u v, pair i j=pair u v ∧ column A u x) ↔ _
    exact ⟨fun ⟨u,v,same,yes⟩ => (FragmentPairing.injective hM same).1.symm ▸ yes,fun yes => ⟨i,j,rfl,yes⟩⟩
  · intro i j x y
    apply (rel (pair i j) (pair x y)).trans
    change (∃ u v, pair i j=pair u v ∧ column A v (pair x y)) ↔ _
    exact ⟨fun ⟨u,v,same,yes⟩ => (FragmentPairing.injective hM same).2.symm ▸ yes,fun yes => ⟨i,j,rfl,yes⟩⟩
  · intro p x defined
    obtain ⟨u,v,eq,_⟩ := (dom p x).mp defined
    exact ⟨u,v,eq⟩

theorem enumerate (hM : Theory.Models M (theory (n+1))) (A : Real M) : ∃ T, Enumerates T A := by
  obtain ⟨T,yes,_⟩ := enumerate_all hM A
  exact ⟨T,yes⟩

theorem agreement (hM : Theory.Models M (theory (n+1))) {A : Real M}
    (correct : ChartAbsoluteness.BetaOne hM A) {T : WellFoundedForest.Family M} (spec : Enumerates T A) (i j : Num M) :
    T.Founded (pair i j) ↔ (component A i j).WF := by
  have d (x : Num M) := (ChartAbsoluteness.liftSet_read hM (atIndex A i) x).trans (spec.1 i j x).symm
  have r (x y : Num M) := (ChartAbsoluteness.liftSet_read hM (atIndex A j) (pair x y)).trans (spec.2 i j x y).symm
  constructor
  · intro outer P inh
    let lifted := ChartAbsoluteness.liftSet hM P
    have bit (x : Num M) : member x lifted ↔ P.val x := ChartAbsoluteness.liftSet_read hM P x
    obtain ⟨x,hx,hp⟩ := inh
    obtain ⟨a,da,pa,min⟩ := outer lifted ⟨x,(spec.1 i j x).mpr hx,(bit x).mpr hp⟩
    refine ⟨a,(spec.1 i j a).mp da,(bit a).mp pa,?_⟩
    intro v hv va pv
    exact min v ((spec.1 i j v).mpr hv) ((spec.2 i j v a).mpr va) ((bit v).mpr pv)
  · intro inner P inh
    have ext := transfer hM A correct i j inner
    obtain ⟨x,hx,hp⟩ := inh
    obtain ⟨a,da,pa,min⟩ := ext P ⟨x,(d x).mpr hx,hp⟩
    exact ⟨a,(d a).mp da,pa,fun v hv va => min v ((d v).mpr hv) ((r v a).mpr va)⟩

/-- One pointed extensional well-founded object in the ambient model
contains a representative of every node of every graph that the β-model
itself judges well-founded. The common number domain can be nonstandard. -/
theorem collect (hM : Theory.Models M (theory (n+1))) (A : Real M) (correct : ChartAbsoluteness.BetaOne hM A) :
    ∃ (T : WellFoundedForest.Family M) (C : Real M) (G : Graph M) (E : Real M) (Q U : Graph M),
      Enumerates T A ∧ (∀ i j, member (pair i j) C ↔ (component A i j).WF) ∧
      WellFoundedForest.UnionCode T C G ∧ CodedTreeQuotient.Represents G E ∧ CodedTreeQuotient.QuotientCode G E Q ∧
      CodedUniverseRoot.Code Q U ∧ U.WF ∧ U.Extensional ∧ member (CodedUniverseRoot.root M) U.domain ∧
      ∀ i j x, (component A i j).WF → column A i x → ∃ q, column E (pair (pair i j) x) q ∧
        column U.relation (CodedUniverseRoot.old q) (CodedUniverseRoot.root M) := by
  obtain ⟨T,spec⟩ := enumerate hM A
  obtain ⟨C,G,E,Q,U,ok,disj,eq,quot,code,_,_,wf,ext,root,all⟩ := CodedUniverseRoot.collect hM T
  have agree i j := agreement hM correct spec i j
  exact ⟨T,C,G,E,Q,U,spec,fun i j => (ok _).trans (agree i j),disj,eq,quot,code,wf,ext,root,
    fun i j x inner hx => all _ x ((agree i j).mpr inner) ((spec.1 i j x).mpr hx)⟩

#print axioms collect
end BMSBounds.BetaCodedUniverse

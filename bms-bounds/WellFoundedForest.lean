import CodedBisimulation

/-! Collect every well-founded component of a countable coded family.
The component test, disjoint union, and extensional quotient all live in
the same ambient Henkin model. No uniform choice of component rankings is
required. -/
namespace BMSBounds.WellFoundedForest

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramFormula (N S)
open DiagramColumns (Num Real member column pair zero)
open CertificateInterpretation (Test Values Terms V)
open CodedTreeQuotient (Graph QuotientCode Represents)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

structure Family (M : Structure.{0,0,0,0} sig) where
  domains : Real M
  edges : Real M

def Family.node (T : Family M) (i x : Num M) := column T.domains i x
def Family.child (T : Family M) (i x y : Num M) := column T.edges i (pair x y)
def Family.Founded (T : Family M) (i : Num M) := ∀ P : Real M,
  (∃ x, T.node i x ∧ member x P) → ∃ x, T.node i x ∧ member x P ∧ ∀ y, T.node i y → T.child i y x → ¬member y P

private def cutTest : Test :=
  let meets := Test.ex .x (.and (.col .field V.ix V.x) (.mem .extra V.x))
  let minimum := Test.ex .x (.and (.col .field V.ix V.x) (.and (.mem .extra V.x) (.all .y <|
    .imp (.col .field V.ix V.y) <| .imp (.col .hist V.ix (.pair V.y V.x)) (.neg (.mem .extra V.y)))))
  .and meets (.neg minimum)

private def slots : Terms [S] [N,S,S] where
  n _ := .fvar .here
  p | .field => .fvar (.there .here) | .hist => .fvar (.there (.there .here)) | _ => .bvar .here

private theorem arith : ArithMatrix (cutTest.form slots) := by repeat' first | exact rfl | constructor

theorem classify (hM : Theory.Models M (theory (n+1))) (T : Family M) :
    ∃ C : Real M, ∀ i, member i C ↔ T.Founded i := by
  let η := ((Env.empty (M := M)).pushFree (sort := S) T.edges).pushFree (sort := S) T.domains
  obtain ⟨B,hB⟩ := AnalyticGraphs.unary hM (cutTest.form slots) arith η
  let complement : Test := .neg (.mem .table V.ix)
  let e : Values M := ⟨fun _ => zero M,fun _ => B⟩
  obtain ⟨C,hC⟩ := FragmentTests.realOf hM (FragmentPairing.facts hM).2 complement e .ix
  refine ⟨C,?_⟩
  intro i
  have bad : member i B ↔ ∃ P : Real M, (∃ x, T.node i x ∧ member x P) ∧
      ¬∃ x, T.node i x ∧ member x P ∧ ∀ y, T.node i y → T.child i y x → ¬member y P := by
    apply (hB i).trans; apply exists_congr; intro P; exact cutTest.read slots _
  apply (hC i).trans
  change ¬member i B ↔ _
  rw [bad]
  classical
  unfold Family.Founded
  push Not; rfl

structure UnionCode (T : Family M) (C : Real M) (G : Graph M) : Prop where
  node : ∀ z, member z G.domain ↔ ∃ i x, z=pair i x ∧ member i C ∧ T.node i x
  edge : ∀ u v, column G.relation u v ↔ ∃ i x y, u=pair i x ∧ v=pair i y ∧ T.child i x y

theorem forest (hM : Theory.Models M (theory (n+1))) (T : Family M) (C : Real M)
    (chosen : ∀ i, member i C → T.Founded i) : ∃ G : Graph M, UnionCode T C G ∧ G.WF := by
  let e : Values M := ⟨fun _ => zero M,fun s => match s with | .field => T.domains | .hist => T.edges | _ => C⟩
  let node : Test := .ex .ix <| .ex .x <| .and (.eq V.addr (.pair V.ix V.x)) <| .and (.mem .table V.ix) (.col .field V.ix V.x)
  let edge : Test := .ex .ix <| .ex .x <| .ex .y <| .and (.eq V.a (.pair V.ix V.x)) <|
    .and (.eq V.b (.pair V.ix V.y)) (.col .hist V.ix (.pair V.x V.y))
  obtain ⟨D,dom⟩ := FragmentTests.realOf hM (FragmentPairing.facts hM).2 node e .addr
  obtain ⟨R,rel⟩ := FragmentTests.graphOf hM (FragmentPairing.facts hM).2 edge e .a .b
  let G : Graph M := ⟨D,R⟩
  have help : UnionCode T C G := ⟨dom,rel⟩
  refine ⟨G,help,?_⟩
  intro P inh
  obtain ⟨p,dp,pp⟩ := inh
  obtain ⟨i,x,rfl,ci,dx⟩ := (help.node p).mp dp
  let env : Values M := ⟨fun _ => i,fun _ => P⟩
  obtain ⟨U,slice⟩ := FragmentTests.realOf hM (FragmentPairing.facts hM).2 (.mem .table (.pair V.ix V.x)) env .x
  have inSlice y : member y U ↔ member (pair i y) P := slice y
  obtain ⟨a,da,ua,min⟩ := chosen i ci U ⟨x,dx,(inSlice x).mpr pp⟩
  refine ⟨pair i a,(help.node _).mpr ⟨i,a,rfl,ci,da⟩,(inSlice a).mp ua,?_⟩
  intro q dq qa inside
  obtain ⟨j,y,z,rfl,eq,child⟩ := (help.edge q _).mp qa
  obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hM eq
  obtain ⟨l,v,eq,_,dv⟩ := (help.node _).mp dq
  obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hM eq
  exact min y dv child ((inSlice y).mpr inside)

/-- A single extensional code contains representatives of every node of
every well-founded component, even for an unbounded family of tree codes. -/
theorem collapse (hM : Theory.Models M (theory (n+1))) (T : Family M) :
    ∃ (C : Real M) (G : Graph M) (E : Real M) (Q : Graph M), (∀ i, member i C ↔ T.Founded i) ∧
      UnionCode T C G ∧ G.WF ∧ Represents G E ∧ QuotientCode G E Q ∧ Q.WF ∧ Q.Extensional ∧
      ∀ i x, T.Founded i → T.node i x → ∃ q, member q Q.domain ∧ column E (pair i x) q := by
  obtain ⟨C,found⟩ := classify hM T
  obtain ⟨G,desc,wf⟩ := forest hM T C (fun i => (found i).mp)
  obtain ⟨E,Q,eq,quot,good,ext,reps⟩ := CodedTreeQuotient.collapse hM G wf
  refine ⟨C,G,E,Q,found,desc,wf,eq,quot,good,ext,?_⟩
  exact fun i x fi hx => reps _ ((desc.node _).mpr ⟨i,x,rfl,(found i).mpr fi,hx⟩)

#print axioms classify
#print axioms collapse
end BMSBounds.WellFoundedForest

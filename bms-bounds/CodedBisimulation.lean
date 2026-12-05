import CodedTreeQuotient
import AnalyticGraphs

/-! Equality of sets presented by rooted trees is the existence of a
represented bisimulation. Its full table, transitive closure properties,
and extensional collapse are constructed inside every fragment of positive
projective level. -/
namespace BMSBounds.CodedTreeQuotient

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramFormula (N S NT ST)
open DiagramColumns (Num Real member column zero)
open CertificateInterpretation (Test Values Terms V)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

private def Forth (G : Graph M) (R : Real M) (a b : Num M) := ∀ v, member v G.domain → column G.relation v a →
  ∃ w, member w G.domain ∧ column G.relation w b ∧ column R v w

private def Back (G : Graph M) (R : Real M) (a b : Num M) := ∀ w, member w G.domain → column G.relation w b →
  ∃ v, member v G.domain ∧ column G.relation v a ∧ column R v w

def Bisimulation (G : Graph M) (R : Real M) := ∀ a b : Num M, column R a b →
  member a G.domain ∧ member b G.domain ∧ Forth G R a b ∧ Back G R a b

private def eqTest : Test :=
  let forward := Test.all .v <| .imp (.mem .field V.v) <| .imp (.col .hist V.v V.a) <| .ex .j <| .and (.mem .field V.j) <|
    .and (.col .hist V.j V.b) (.col .table V.v V.j)
  let back := Test.all .j <| .imp (.mem .field V.j) <| .imp (.col .hist V.j V.b) <| .ex .v <| .and (.mem .field V.v) <|
    .and (.col .hist V.v V.a) (.col .table V.v V.j)
  .and (.col .table V.x V.y) <| .all .a <| .all .b <| .imp (.col .table V.a V.b) <|
    .and (.mem .field V.a) <| .and (.mem .field V.b) (.and forward back)

private def term : Terms [S] [N,N,S,S] where
  n | .x => .fvar (.there .here) | .y => .fvar .here | _ => Term.app (σ := sig) Func.zero .nil
  p | .field => .fvar (.there (.there .here)) | .hist => .fvar (.there (.there (.there .here))) | _ => .bvar .here

private theorem formulaArith : ArithMatrix (eqTest.form term) := by
  repeat' first | exact rfl | constructor

def Represents (G : Graph M) (E : Real M) := ∀ x y : Num M,
  column E x y ↔ ∃ R : Real M, column R x y ∧ Bisimulation G R

theorem table (hM : Theory.Models M (theory (n+1))) (G : Graph M) : ∃ E, Represents G E := by
  let η := ((Env.empty (M := M)).pushFree (sort := S) G.relation).pushFree (sort := S) G.domain
  obtain ⟨E,yes⟩ := AnalyticGraphs.binary hM (eqTest.form term) formulaArith η
  refine ⟨E,fun x y => (yes x y).trans ?_⟩
  apply exists_congr; intro R; apply (eqTest.read term _).trans; rfl

theorem table_bisim {G : Graph M} {E : Real M} (all : Represents G E) : Bisimulation G E := by
  intro a b ab
  obtain ⟨R,pair,bi⟩ := (all a b).mp ab
  obtain ⟨ha,hb,forth,back⟩ := bi a b pair
  refine ⟨ha,hb,?_,?_⟩
  · intro v hv va
    obtain ⟨w,hw,wb,vw⟩ := forth v hv va
    exact ⟨w,hw,wb,(all _ _).mpr ⟨R,vw,bi⟩⟩
  · intro w hw wb
    obtain ⟨v,hv,va,vw⟩ := back w hw wb
    exact ⟨v,hv,va,(all _ _).mpr ⟨R,vw,bi⟩⟩

private theorem reflexive (hM : Theory.Models M (theory (n+1))) {G : Graph M} {E : Real M}
    (all : Represents G E) (x : Num M) (dom : member x G.domain) : column E x x := by
  let t : Test := .and (.mem .field V.x) (.eq V.x V.y)
  let e : Values M := ⟨fun _ => zero M,fun _ => G.domain⟩
  obtain ⟨I,g⟩ := FragmentTests.graphOf hM (FragmentPairing.facts hM).2 t e .x .y
  have ident u v : column I u v ↔ member u G.domain ∧ u=v := g u v
  apply (all _ _).mpr
  refine ⟨I,(ident _ _).mpr ⟨dom,rfl⟩,?_⟩
  intro u v edge
  obtain ⟨hu,rfl⟩ := (ident u v).mp edge
  exact ⟨hu,hu,fun w hw h => ⟨w,hw,h,(ident w w).mpr ⟨hw,rfl⟩⟩,
    fun w hw h => ⟨w,hw,h,(ident w w).mpr ⟨hw,rfl⟩⟩⟩

private theorem symmetric (hM : Theory.Models M (theory (n+1))) {G : Graph M} {E : Real M} (all : Represents G E)
    {a b : Num M} (pair : column E a b) : column E b a := by
  obtain ⟨R,ab,bi⟩ := (all a b).mp pair
  let t : Test := .col .table V.y V.x
  let e : Values M := ⟨fun _ => zero M,fun _ => R⟩
  obtain ⟨T,g⟩ := FragmentTests.graphOf hM (FragmentPairing.facts hM).2 t e .x .y
  have inv u v : column T u v ↔ column R v u := g u v
  refine (all b a).mpr ⟨T,(inv b a).mpr ab,?_⟩
  intro u v uv
  obtain ⟨hv,hu,forth,back⟩ := bi v u ((inv u v).mp uv)
  refine ⟨hu,hv,?_,?_⟩
  · intro x hx xu
    obtain ⟨y,hy,yv,yx⟩ := back x hx xu
    exact ⟨y,hy,yv,(inv x y).mpr yx⟩
  · intro y hy yv
    obtain ⟨x,hx,xu,yx⟩ := forth y hy yv
    exact ⟨x,hx,xu,(inv x y).mpr yx⟩

private theorem transitive (hM : Theory.Models M (theory (n+1))) {G : Graph M} {E : Real M}
    (all : Represents G E) {x y z : Num M} (xy : column E x y) (yz : column E y z) : column E x z := by
  let t : Test := .ex .v (.and (.col .table V.x V.v) (.col .table V.v V.y))
  let e : Values M := ⟨fun _ => zero M,fun _ => E⟩
  obtain ⟨T,g⟩ := FragmentTests.graphOf hM (FragmentPairing.facts hM).2 t e .x .y
  have cmp u v : column T u v ↔ ∃ w, column E u w ∧ column E w v := g u v
  have bi := table_bisim all
  refine (all x z).mpr ⟨T,(cmp x z).mpr ⟨y,xy,yz⟩,?_⟩
  intro u v uv
  obtain ⟨w,uw,wv⟩ := (cmp _ _).mp uv
  obtain ⟨hu,_,l,r⟩ := bi _ _ uw
  obtain ⟨_,hv,l',r'⟩ := bi _ _ wv
  refine ⟨hu,hv,?_,?_⟩
  · intro i hi il
    obtain ⟨j,hj,jm,ij⟩ := l i hi il
    obtain ⟨k,hk,kr,jk⟩ := l' j hj jm
    exact ⟨k,hk,kr,(cmp _ _).mpr ⟨j,ij,jk⟩⟩
  · intro k hk kr
    obtain ⟨j,hj,jm,jk⟩ := r' k hk kr
    obtain ⟨i,hi,il,ij⟩ := r j hj jm
    exact ⟨i,hi,il,(cmp _ _).mpr ⟨j,ij,jk⟩⟩

theorem equality (hM : Theory.Models M (theory (n+1))) {G : Graph M} {E : Real M} (all : Represents G E) : Equality G E := by
  have bi := table_bisim all
  refine ⟨reflexive hM all,symmetric hM all,transitive hM all,fun xy => (bi _ _ xy).2.2.1,?_⟩
  intro x y hx hy forth back
  let test : Test := .or (.col .table V.a V.b) (.and (.eq V.a V.x) (.eq V.b V.y))
  let e : Values M := ⟨fun slot => match slot with | .x => x | _ => y,fun _ => E⟩
  obtain ⟨U,g⟩ := FragmentTests.graphOf hM (FragmentPairing.facts hM).2 test e .a .b
  have union u v : column U u v ↔ column E u v ∨ (u=x ∧ v=y) := g u v
  apply (all _ _).mpr
  refine ⟨U,(union _ _).mpr (.inr ⟨rfl,rfl⟩),?_⟩
  intro u v uv
  have valid : member u G.domain ∧ member v G.domain ∧ Forth G E u v ∧ Back G E u v := by
    rcases (union _ _).mp uv with old | ⟨rfl,rfl⟩
    · exact bi _ _ old
    · refine ⟨hx,hy,forth,?_⟩
      intro j hj jy
      obtain ⟨i,hi,ix,ji⟩ := back j hj jy
      exact ⟨i,hi,ix,symmetric hM all ji⟩
  refine ⟨valid.1,valid.2.1,?_,?_⟩
  · intro i hi iu
    obtain ⟨j,hj,jv,ij⟩ := valid.2.2.1 i hi iu
    exact ⟨j,hj,jv,(union i j).mpr (.inl ij)⟩
  · intro j hj jv
    obtain ⟨i,hi,iu,ij⟩ := valid.2.2.2 j hj jv
    exact ⟨i,hi,iu,(union i j).mpr (.inl ij)⟩

/-- No equality table is supplied as an extra premise. The result covers
every represented internally well-founded relation, including a disjoint
union of tree codes in the ambient model. -/
theorem collapse (hM : Theory.Models M (theory (n+1))) (G : Graph M) (wf : G.WF) :
    ∃ (E : Real M) (Q : Graph M), Represents G E ∧ QuotientCode G E Q ∧ Q.WF ∧ Q.Extensional ∧
      ∀ x, member x G.domain → ∃ q, member q Q.domain ∧ column E x q := by
  obtain ⟨E,hE⟩ := table hM G
  obtain ⟨Q,desc,good,ext,reps⟩ := quotient hM wf (equality hM hE)
  exact ⟨E,Q,hE,desc,good,ext,reps⟩

#print axioms table
#print axioms collapse
end BMSBounds.CodedTreeQuotient

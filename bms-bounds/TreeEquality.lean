import CodedBisimulation

/-! On an internally well-founded forest the back-and-forth equation has
    a unique solution on the entire numerical domain. Thus a table for
    comparing nodes may be guessed and verified using only arithmetic. -/
namespace BMSBounds.TreeEquality
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramFormula (N S NT)
open DiagramColumns (Num Real column member)
open CertificateInterpretation (Test Values Terms V)
open CodedTreeQuotient (Graph Represents Bisimulation)
variable {M : Structure.{0,0,0,0} sig}

def Matches (G : Graph M) (E : Real M) (a b : Num M) :=
  member a G.domain ∧ member b G.domain ∧
  (∀ v, member v G.domain → column G.relation v a → ∃ w, member w G.domain ∧ column G.relation w b ∧ column E v w) ∧
  (∀ w, member w G.domain → column G.relation w b → ∃ v, member v G.domain ∧ column G.relation v a ∧ column E v w)

def Solves (G : Graph M) (E : Real M) := ∀ a b : Num M, column E a b ↔ Matches G E a b

theorem solves {G : Graph M} {E : Real M} (hM : Theory.Models M (theory (n+1))) (rep : Represents G E) : Solves G E := by
  have eq := CodedTreeQuotient.equality hM rep
  intro a b
  refine ⟨fun hab => CodedTreeQuotient.table_bisim rep a b hab,?_⟩
  rintro ⟨ha,hb,forth,back⟩
  apply eq.complete a b ha hb forth
  intro w hw wb
  obtain ⟨v,hv,va,vw⟩ := back w hw wb
  exact ⟨v,hv,va,eq.symm vw⟩

private theorem congruence {G : Graph M} {E K : Real M} {a b}
    (same : ∀ v, member v G.domain → column G.relation v a → ∀ w, column E v w ↔ column K v w) :
    Matches G E a b ↔ Matches G K a b := by
  unfold Matches
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr
  · apply forall_congr'; intro v
    apply imp_congr_right; intro hv
    apply imp_congr_right; intro va
    exact exists_congr fun w => and_congr_right fun _ => and_congr_right fun _ => same v hv va w
  · apply forall_congr'; intro w
    apply imp_congr_right; intro _
    apply imp_congr_right; intro _
    exact exists_congr fun v => and_congr_right fun hv => and_congr_right fun va => same v hv va w

theorem unique (hM : Theory.Models M (theory (n+1))) {G : Graph M} (wf : G.WF)
    {E K : Real M} (e : Solves G E) (k : Solves G K) (x y : Num M) : column E x y ↔ column K x y := by
  let bad : Test := .ex .y (.neg (.iff (.col .hist V.x V.y) (.col .table V.x V.y)))
  let vals : Values M := ⟨fun _ => x,fun s => match s with | .hist => E | _ => K⟩
  obtain ⟨P,read⟩ := FragmentTests.realOf hM (FragmentPairing.facts hM).2 bad vals .x
  change ∀ v : Num M, member v P ↔ ∃ w, ¬(column E v w ↔ column K v w) at read
  by_contra no
  have dx : member x G.domain := by
    by_contra outside
    exact no ((e x y).trans (Iff.trans (by simp [Matches,outside]) (k x y).symm))
  obtain ⟨a,_,pa,least⟩ := wf P ⟨x,dx,(read x).mpr ⟨y,no⟩⟩
  obtain ⟨b,diff⟩ := (read a).mp pa
  apply diff ((e ..).trans ((congruence ?_).trans (k ..).symm))
  exact fun v hv va w => Classical.byContradiction fun d => least v hv va ((read v).mpr ⟨w,d⟩)

private def condition : Test :=
  let fld (slot : V) := Test.mem .field slot
  let edge (left right : V) := Test.col .order left right
  let eqn (left right : V) := Test.col .table left right
  let matchChild (parent child target : V) := Test.and (fld child) (Test.and (edge child parent) (eqn child target))
  let forth := Test.all .v (.imp (fld .v) (.imp (edge .v .a) (.ex .j (.and (fld .j) (.and (edge .j .b) (eqn .v .j))))))
  let back := Test.all .j (.imp (fld .j) (.imp (edge .j .b) (.ex .v (matchChild .a .v .j))))
  .all .a (.all .b (.iff (eqn .a .b) (.and (fld .a) (.and (fld .b) (.and forth back)))))

private def args (D R E : DiagramFormula.ST B F) : Terms B F :=
  ⟨fun _ => .app Func.zero .nil,fun s => match s with | .field => D | .order => R | _ => E⟩

def test (D R E : DiagramFormula.ST B F) : Formula sig B F := condition.form (args D R E)

theorem test_arith (D R E : DiagramFormula.ST B F) : ArithMatrix (test D R E) := by
  repeat' first | exact rfl | constructor

theorem test_read (D R E : DiagramFormula.ST B F) (η : Env M B F) :
    (test D R E).satisfies η ↔ Solves ⟨D.eval η,R.eval η⟩ (E.eval η) :=
  (condition.read _ _).trans Iff.rfl

#print axioms unique
end BMSBounds.TreeEquality

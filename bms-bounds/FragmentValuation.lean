import FragmentRecursion
import FragmentTests

/-! Internal recursion for the symbolic addresses in a copy certificate.
    Every value at a given address may use the full graph at earlier
    addresses. The recursion takes place in the given fragment model. -/
namespace BMSBounds.FragmentValuation

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramFormula (N S)
open DiagramColumns (Num Real member column pair below)
open CertificateInterpretation (Test V Values Terms)
open OrdinalChart (Code)
variable {M : Structure.{0,0,0,0} sig}

private theorem irreflexive (hM : Theory.Models M (theory n)) (x : Num M) : ¬below x x := by
  let φ : OpenFormula sig [N,N] := .equal (.fvar .here) (.fvar (.there .here))
  obtain ⟨P,p⟩ := DiagramColumns.comprehension_read φ (hM _ (.comprehension _ (.matrix rfl)))
    ((Env.empty (M := M)).pushFree (sort := N) x)
  change ∀ a, member a P ↔ a=x at p
  obtain ⟨y,hy,least⟩ := fragmentLeastNumber hM P ⟨x,(p _).mpr rfl⟩
  obtain rfl := (p _).mp hy
  exact fun bad => least _ bad hy

private def switchTable (F : SortContext sig) : Substitution sig [] (S::N::S::F) [] (N::S::S::F) :=
  .map (fun v => nomatch v) (fun slot => match slot with
    | .here => .fvar (.there (.there .here))
    | .there .here => .fvar .here
    | .there (.there .here) => .fvar (.there .here)
    | .there (.there (.there j)) => .fvar (.there (.there (.there j))))

private theorem switch_read (q : OpenFormula sig (S::N::S::F)) (η : Env M [] F)
    (table hist : Real M) (z : Num M) :
    DiagramRecursion.evalRule (q.substitute (switchTable F)) (η.pushFree table) z hist ↔
      q.satisfies (((η.pushFree hist).pushFree z).pushFree table) := by
  unfold DiagramRecursion.evalRule
  rw [Formula.satisfies_substitute]
  apply Iff.of_eq; apply congrArg q.satisfies
  apply Env.ext
  · intro _ i; cases i
  · intro s i
    cases i with
    | here => rfl
    | there i =>
      cases i with
      | here => rfl
      | there i => cases i with | here => rfl | there v => cases s <;> rfl

theorem graphRecursion (hM : Theory.Models M (theory (n+1))) (inj : FragmentTests.PairInjective M)
    (e : Values M) (p : Test) (Q : Num M → Num M → Real M → Prop)
    (read : ∀ x y H, p.holds ((e.atSet .table H).atVar .addr (pair x y)) ↔ Q x y H)
    (locality : ∀ x y H K, (∀ s, below s x → ∀ v, column H s v ↔ column K s v) → (Q x y H ↔ Q x y K)) :
    ∃ U : Real M, ∀ x y, column U x y ↔ Q x y U := by
  let dom : Test := .ex .x (.ex .y (.eq V.addr (.pair V.x V.y)))
  let edge : Test := .ex .x <| .ex .y <| .ex .X <| .ex .Y <| .and (.eq V.addr (.pair V.x V.y))
    (.and (.eq V.value (.pair V.X V.Y)) (.small V.x V.X))
  obtain ⟨R,table⟩ := FragmentTests.readsTable hM inj
  obtain ⟨f,hf⟩ := FragmentTests.realOf_withTable hM table dom e .addr
  obtain ⟨o,ho⟩ := FragmentTests.graphOf_withTable hM inj table edge e .addr .value
  let A : Code M := ⟨f,o⟩
  change ∀ z, member z f ↔ ∃ x y, z=pair x y at hf
  change ∀ z t, column o z t ↔ ∃ x y a b, z=pair x y ∧ t=pair a b ∧ below x a at ho
  have field (x y : Num M) : member (pair x y) A.field := (hf _).mpr ⟨x,y,rfl⟩
  have order (x y a b : Num M) : A.lt (pair x y) (pair a b) ↔ below x a := by
    constructor
    · intro h
      obtain ⟨_,_,_,_,eq,eq',sm⟩ := (ho ..).mp h.2.2
      exact (inj _ _ _ _ eq).1 ▸ (inj _ _ _ _ eq').1 ▸ sm
    · exact fun h => ⟨field ..,field ..,(ho ..).mpr ⟨x,y,a,b,rfl,rfl,h⟩⟩
  have minimum : OrdinalChart.Minimum A := by
    rintro P ⟨v,vf,vP⟩
    obtain ⟨x,y,rfl⟩ := (hf _).mp vf
    obtain ⟨D,d⟩ := FragmentTests.realOf_withTable hM table (.ex .y (.mem .extra (.pair V.x V.y)))
      (e.atSet .extra P) .x
    change ∀ i, member i D ↔ ∃ j, member (pair i j) P at d
    obtain ⟨i,hi,least⟩ := fragmentLeastNumber hM D ⟨x,(d _).mpr ⟨y,vP⟩⟩
    obtain ⟨j,hj⟩ := (d _).mp hi
    refine ⟨pair i j,field ..,hj,?_⟩
    intro r ri rP
    obtain ⟨s,t,rfl⟩ := (hf _).mp ri.1
    exact least s ((order ..).mp ri) ((d _).mpr ⟨t,rP⟩)
  have trans {r s t} (rs : A.lt r s) (st : A.lt s t) : A.lt r t := by
    obtain ⟨_,_,rfl⟩ := (hf _).mp rs.1
    obtain ⟨_,_,rfl⟩ := (hf _).mp st.1
    obtain ⟨_,_,rfl⟩ := (hf _).mp st.2.1
    exact (order ..).mpr (FragmentTrace.below_trans hM ((order ..).mp rs) ((order ..).mp st))
  obtain ⟨F,t,η,he⟩ := CertificateInterpretation.quote e
  obtain ⟨q,hq,hcopy⟩ := FragmentTests.form_copy table p ((t.freeS .table).freeN .addr)
  let φ := q.substitute (switchTable F)
  let ξ := η.pushFree (sort := S) R
  have correct (x y : Num M) (H : Real M) : DiagramRecursion.evalRule φ ξ (pair x y) H ↔ Q x y H := by
    apply (switch_read q η R H _).trans
    apply (hcopy _).trans
    apply (p.read _ _).trans
    rw [CertificateInterpretation.freeN_read,CertificateInterpretation.freeS_read,he]
    exact read x y H
  obtain ⟨U,hu⟩ := FragmentRecursion.history hM A minimum trans (fun v loop => by
    obtain ⟨i,j,rfl⟩ := (hf _).mp loop.1
    exact irreflexive hM i ((order ..).mp loop)) φ (HenkinGateGraphs.substitute_arith q hq _) ξ (by
      intro z hz H K same
      obtain ⟨i,j,rfl⟩ := (hf _).mp hz
      exact (correct ..).trans ((locality i j H K (fun s si v => same (pair s v) ((order ..).mpr si))).trans
        (correct ..).symm))
  exact ⟨U,fun x y => (hu _ (field x y)).trans (correct x y U)⟩

open CertificateInterpretation (T)
open CertificateValuation (Raw Safe Lift Candidate Chosen withRequest chosenTest safeTest)
open CertificateSyntax (Req Beta)

private def valueTest : Test :=
  .ex .x <| .ex .y <| .and (.eq V.addr (.pair V.x V.y)) <|
    .or (.and (.eq V.x .zero) (.eq V.y V.base)) <|
    .or (.ex .ix <| .and (.eq V.x (T.col V.ix)) (.and (.small V.ix V.width) (.entry V.word V.ix V.y))) <|
    withRequest <| .ex .j <| .and (.eq V.x (T.image T.request V.j)) <| .and (.small V.j V.m) <|
    .and (safeTest V.x) (.ex .out (.and chosenTest (.entry V.out V.j V.y)))

private theorem value_read (inj : FragmentTests.PairInjective M) (e : Values M) (x y : Num M) (D : Real M) :
    valueTest.holds ((e.atSet .table D).atVar .addr (pair x y)) ↔
      Raw (CertificateValuation.chartOf e) (e.p .hist) (e.n .width) (e.n .word) (e.n .base) x y D := by
  simp only [valueTest,Test.holds,CertificateValuation.bind_read,CertificateValuation.safe_read,
    CertificateValuation.chosen_read,T.val]
  constructor
  · rintro ⟨i,j,eq,v⟩
    obtain ⟨rfl,rfl⟩ := inj _ _ _ _ (show pair x y = pair i j from eq)
    exact v
  · exact fun v => ⟨x,y,rfl,v⟩

private theorem candidate_local {W : Code M} {E H K : Real M} {r : Req (M := M)} {x : Num M}
    (safe : Safe r x) (same : ∀ z, below z x → ∀ y, column H z y ↔ column K z y) (v : Num M) :
    Candidate W E H r v ↔ Candidate W E K r v := by
  have words {w xs ys : Num M} (sm : ∀ i z, below i w ∧ Beta xs i z → below z x) :
      Lift H w xs ys ↔ Lift K w xs ys := by
    apply and_congr Iff.rfl
    exact forall_congr' fun i => forall_congr' fun z => imp_congr_right fun hi => imp_congr_right fun bit =>
      forall_congr' fun y => iff_congr Iff.rfl (same z (sm i z ⟨hi,bit⟩) y)
  apply exists_congr; intro a
  apply exists_congr; intro b
  apply exists_congr; intro l
  apply exists_congr; intro u
  exact and_congr (same _ safe.1 _) (and_congr (same _ safe.2.1 _)
    (and_congr (words safe.2.2.1) (and_congr (words safe.2.2.2) Iff.rfl)))

/-- A single graph inside the fragment interprets every address of the
    certificate, including requests whose parameters are nonstandard. -/
theorem valuation (hM : Theory.Models M (theory (n+1))) (inj : FragmentTests.PairInjective M)
    (W : Code M) (E : Real M) (w f b : Num M) :
    ∃ D : Real M, ∀ x y, column D x y ↔ Raw W E w f b x y D := by
  let e : Values M := ⟨fun slot => match slot with | .width => w | .word => f | _ => b,
    fun slot => match slot with | .field => W.field | .order => W.order | _ => E⟩
  apply graphRecursion hM inj e valueTest _ (value_read inj e)
  intro x y H K same
  apply or_congr Iff.rfl (or_congr Iff.rfl _)
  apply exists_congr; intro r
  apply exists_congr; intro j
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro safe
  apply exists_congr; intro v
  apply and_congr _ Iff.rfl
  exact and_congr (candidate_local safe same v)
    (forall_congr' fun u => imp_congr_right fun _ => not_congr (candidate_local safe same u))

#print axioms graphRecursion
#print axioms valuation
end BMSBounds.FragmentValuation

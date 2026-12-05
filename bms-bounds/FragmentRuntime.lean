import PositiveState
import FragmentTests

/-! The interpretation of certificate facts and requests in a fragment model.
The runtime predicates are the ones consumed by the upstream certificate checker.
The proofs follow CertificateValuation and CertificateRuntime with the fragment's
reader table and least-number theorem. -/
namespace BMSBounds.FragmentRuntime

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real zero succ below pair member column)
open DiagramFormula (historyEntry)
open OrdinalChart (Code IsWellOrder)
open CertificateSyntax (Req Seen fact ready col image Smaller Beta Tuple)
open CertificateInterpretation (V T Test Values)
open CertificateValuation (Raw Lift Candidate Chosen)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}
set_option linter.constructorNameAsVariable false

private theorem pair_inj (facts : Facts M) {a b c d : Num M} (eq : pair a b = pair c d) :
    a=c ∧ b=d := facts.2 _ _ _ _ eq

theorem key_injective (facts : Facts M) : Function.Injective (ReflectionChoice.Request.key (M := M)) := by
  rintro ⟨k,a,b,w,z,f,g⟩ ⟨l,c,d,u,v,p,q⟩ eq
  obtain ⟨rfl,eq⟩ := pair_inj facts eq
  obtain ⟨rfl,eq⟩ := pair_inj facts eq
  obtain ⟨rfl,eq⟩ := pair_inj facts eq
  obtain ⟨lo,hi⟩ := pair_inj facts eq
  obtain ⟨rfl,rfl⟩ := pair_inj facts lo
  obtain ⟨rfl,rfl⟩ := pair_inj facts hi
  rfl

theorem choiceUnique {W : Code M} {E D : Real M} {r : Req (M := M)} {v u : Num M} (facts : Facts M)
    (a : Chosen W E D r v) (b : Chosen W E D r u) : v=u :=
  (facts.1 v u).elim (fun lt => (b.2 v lt a.1).elim)
    (fun p => p.elim id (fun lt => (a.2 u lt b.1).elim))

open CertificateValuation (liftTest allInputs candTest chartOf reqOf env)

private theorem lift_read (e : Values M) (n vec word : V)
    (hn : n ≠ .ix ∧ n ≠ .sym) (hv : vec ≠ .ix ∧ vec ≠ .sym)
    (hw : word ≠ .ix ∧ word ≠ .sym ∧ word ≠ .actual) :
    (liftTest n vec word).holds e ↔ Lift (e.p .table) (e.n n) (e.n vec) (e.n word) := by
  simp only [liftTest,allInputs,Test.holds,T.val,Values.atVar,if_pos,reduceCtorEq,if_false,hn.1,hn.2,hv.1,hv.2,hw.1,hw.2.1,hw.2.2,Lift,and_imp]

private theorem cand_read (e : Values M) (out : V)
    (fresh : out ≠ .A ∧ out ≠ .B ∧ out ≠ .lower ∧ out ≠ .upper) :
    (candTest out).holds e ↔ Candidate (chartOf e) (e.p .hist) (e.p .table) (reqOf e) (e.n out) := by
  simp only [candTest,Test.holds,lift_read _ .n .lo .lower (by decide) (by decide) (by decide),
    lift_read _ .m .hi .upper (by decide) (by decide) (by decide),
    T.val,Values.atVar,if_pos,reduceCtorEq,if_false,fresh.1,fresh.2.1,fresh.2.2.1,fresh.2.2.2]
  rfl

theorem least (hM : Theory.Models M (theory (n+1))) (facts : Facts M) {W : Code M} {E D : Real M} {r : Req (M := M)}
    (some : ∃ v, Candidate W E D r v) : ∃ v, Chosen W E D r v := by
  obtain ⟨G,g⟩ := FragmentTests.realOf hM facts.2 (candTest V.out) (env W E D r) .out
  have read v : member v G ↔ Candidate W E D r v := (g v).trans (cand_read _ _ (by decide))
  obtain ⟨v,vc⟩ := some
  obtain ⟨l,lh,lmin⟩ := fragmentLeastNumber hM G ⟨v,(read v).mpr vc⟩
  exact ⟨l,(read l).mp lh,fun t small tc => lmin t small ((read t).mpr tc)⟩

variable (st : PositiveState M)

private theorem different (hM : Theory.Models M (theory n)) : zero M ≠ succ (zero M) :=
  (show succ (zero M) ≠ zero M from hM _ .nonzero _).symm
private theorem fact_injective (facts : Facts M) {s x y t u v : Num M}
    (eq : fact s x y=fact t u v) : s=t ∧ x=u ∧ y=v := by
  obtain ⟨_,eq⟩ := pair_inj facts eq
  obtain ⟨a,eq⟩ := pair_inj facts eq
  exact ⟨a,pair_inj facts eq⟩

theorem fact_iff (hM : Theory.Models M (theory n)) (facts : Facts M) (s x y : Num M) : st.TrueItem (fact s x y) ↔ st.GoodFact s x y := by
  refine ⟨?_,fun g => .inl ⟨_,_,_,rfl,g⟩⟩
  rintro (⟨t,u,v,eq,g⟩ | ⟨r,eq,_⟩)
  · obtain ⟨rfl,rfl,rfl⟩ := fact_injective facts eq; exact g
  · exact (different hM (pair_inj facts eq).1).elim

theorem ready_iff (hM : Theory.Models M (theory n)) (facts : Facts M) (r : Req (M := M)) : st.TrueItem (ready r) ↔ st.GoodReady r := by
  refine ⟨?_,fun g => .inr ⟨_,rfl,g⟩⟩
  rintro (⟨_,_,_,eq,_⟩ | ⟨r',eq,g⟩)
  · exact (different hM (pair_inj facts eq.symm).1).elim
  · exact (key_injective facts (pair_inj facts eq).2) ▸ g

theorem baseVal : column st.D (zero M) st.b :=
  (st.fixed ..).mpr (.inl ⟨rfl,rfl⟩)
theorem colVal {i X : Num M} (hi : below i st.w) (fx : GraphRow.EntryValue st.f i X) :
    column st.D (col i) X := (st.fixed ..).mpr (.inr (.inl ⟨i,rfl,hi,fx⟩))
theorem imageVal {r : Req (M := M)} {j v Y : Num M}
    (sm : Smaller r) (hj : below j r.upperWidth) (ch : Chosen st.W st.E st.D r v)
    (vy : GraphRow.EntryValue v j Y) : column st.D (image r j) Y :=
  (st.fixed ..).mpr (.inr (.inr ⟨r,j,rfl,hj,sm j hj,v,ch,vy⟩))

private theorem distinguish (hM : Theory.Models M (theory n)) (facts : Facts M) {i j : Num M} {r : Req (M := M)} :
    col i ≠ image r j := by
  intro eq
  exact different hM (pair_inj facts (show pair (zero M) i = _ from hM _ .injective _ _ eq)).1

private theorem image_inj (hM : Theory.Models M (theory n)) (facts : Facts M) {r q : Req (M := M)} {i j : Num M}
    (eq : image r i=image q j) : r=q ∧ i=j := by
  have inner := pair_inj facts (show pair (CertificateSyntax.one M) (pair r.key i)=_ from hM _ .injective _ _ eq)
  have keys := pair_inj facts inner.2
  exact ⟨key_injective facts keys.1,keys.2⟩

theorem unique (hM : Theory.Models M (theory n)) (facts : Facts M) {x X Y : Num M} (hx : column st.D x X) (hy : column st.D x Y) : X=Y := by
  have nz (q : Num M) : succ q ≠ zero M := hM _ .nonzero q
  rcases (st.fixed ..).mp hx with ⟨rfl,rfl⟩ | ⟨i,rfl,hi,fx⟩ | ⟨r,j,rfl,hj,_,v,ch,vx⟩
  · rcases (st.fixed ..).mp hy with ⟨_,rfl⟩ | ⟨i,eq,_⟩ | ⟨r,j,eq,_⟩
    · rfl
    · exact (nz _ eq.symm).elim
    · exact (nz _ eq.symm).elim
  · rcases (st.fixed ..).mp hy with ⟨eq,_⟩ | ⟨j,eq,_,fy⟩ | ⟨r,j,eq,_⟩
    · exact (nz _ eq).elim
    · obtain rfl := (pair_inj facts (show pair (zero M) i = _ from hM _ .injective _ _ eq)).2
      obtain ⟨v,_,fn⟩ := st.rep.total i hi
      exact (fn _ fx).trans (fn _ fy).symm
    · exact (distinguish hM facts eq).elim
  · rcases (st.fixed ..).mp hy with ⟨eq,_⟩ | ⟨i,eq,_⟩ | ⟨q,l,eq,_,_,u,ch',uy⟩
    · exact (nz _ eq).elim
    · exact (distinguish hM facts eq.symm).elim
    · obtain ⟨rfl,rfl⟩ := image_inj hM facts eq
      obtain rfl := choiceUnique facts ch ch'
      obtain ⟨_,_,_,_,_,_,_,_,wit⟩ := ch.1
      obtain ⟨s,_,fn⟩ := wit.bounded.1 j hj
      exact (fn _ vx).trans (fn _ uy).symm

private def meaningTest : Test :=
  .and (CertificateRank.chartLt V.X V.Y) <|
  .or (.eq V.s .zero) <| .ex .k <| .and (.eq V.s (.succ V.k)) (.col .hist V.k (.pair V.X V.Y))
private def factTest : Test :=
  .ex .X <| .ex .Y <| .and (.col .table V.x V.X) (.and (.col .table V.y V.Y) meaningTest)
private def readyTest : Test :=
  .and (.all .j <| .imp (.small V.j V.m) <| CertificateValuation.safeTest (T.image T.request V.j))
    (.ex .out CertificateValuation.chosenTest)
private def trueTest : Test :=
  .or (.ex .s <| .ex .x <| .ex .y <| .and (.eq V.item (T.fact V.s V.x V.y)) factTest)
    (CertificateValuation.withRequest (.and (.eq V.item (T.ready T.request)) readyTest))

private theorem readyTest_read (e : Values M) : readyTest.holds e ↔
    Smaller (CertificateValuation.reqOf e) ∧ ∃ v,
      Chosen (CertificateValuation.chartOf e) (e.p .hist) (e.p .table) (CertificateValuation.reqOf e) v := by
  simp only [readyTest,Test.holds,CertificateValuation.chosen_read]
  rfl

theorem truthSet (hM : Theory.Models M (theory (n+1))) (inj : FragmentTests.PairInjective M) : ∃ G : Real M, ∀ i, member i G ↔ st.TrueItem i := by
  let e : Values M := ⟨fun _ => st.b, fun p => match p with | .order => st.W.order | .field => st.W.field | .hist => st.E | _ => st.D⟩
  obtain ⟨G,g⟩ := FragmentTests.realOf hM inj trueTest e .item
  refine ⟨G,fun i => (g i).trans ?_⟩
  simp only [trueTest,Test.holds,CertificateValuation.bind_read,readyTest_read]
  rfl

end BMSBounds.FragmentRuntime

#print axioms BMSBounds.FragmentRuntime.truthSet
#print axioms BMSBounds.FragmentRuntime.unique
#print axioms BMSBounds.FragmentRuntime.least

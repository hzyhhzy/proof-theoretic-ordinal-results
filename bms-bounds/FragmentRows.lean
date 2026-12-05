import FragmentValuation
import FragmentPairing

/-! Construct the canonical BM4 row relations on a given internal
    well-order in a positive comprehension fragment. -/
namespace BMSBounds.FragmentRows

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramFormula (N S NT historyEntry)
open DiagramColumns (Num Real member pair column below)
open OrdinalChart (Code IsWellOrder)
open CertificateInterpretation (V T Test Values)
open DiagramRecursion (key)
variable {M : Structure.{0,0,0,0} sig}

private def keyTerm (k x b : T) := T.pair k (.pair x b)

private theorem key_inj (inj : FragmentTests.PairInjective M) {k x b l y c : Num M}
    (h : key k x b = key l y c) : k=l ∧ x=y ∧ b=c := by
  obtain ⟨kl,rest⟩ := inj _ _ _ _ h
  exact ⟨kl,inj _ _ _ _ rest⟩

structure Keys (W A : Code M) : Prop where
  field : ∀ t, member t A.field ↔ ∃ k x b, t=key k x b ∧ member b W.field
  step : ∀ k x b l y c, A.lt (key k x b) (key l y c) ↔
    member b W.field ∧ member c W.field ∧ (W.lt b c ∨ (b=c ∧ below k l))

private def fieldTest : Test := .ex .k <| .ex .x <| .ex .b <|
  .and (.eq V.addr (keyTerm V.k V.x V.b)) (.mem .field V.b)

private def orderTest : Test := .ex .k <| .ex .x <| .ex .b <| .ex .n <| .ex .y <| .ex .a <|
  .and (.eq V.addr (keyTerm V.k V.x V.b)) <| .and (.eq V.value (keyTerm V.n V.y V.a)) <|
    .or (.col .order V.b V.a) (.and (.eq V.b V.a) (.small V.k V.n))

theorem keys (hM : Theory.Models M (theory (n+1))) (inj : FragmentTests.PairInjective M) (W : Code M) :
    ∃ A, Keys W A := by
  let e : Values M := ⟨fun _ => DiagramColumns.zero M,fun i => match i with | .order => W.order | _ => W.field⟩
  obtain ⟨F,hF⟩ := FragmentTests.realOf hM inj fieldTest e .addr
  obtain ⟨D,hD⟩ := FragmentTests.graphOf hM inj orderTest e .addr .value
  change ∀ z, member z F ↔ ∃ k x b, z=key k x b ∧ member b W.field at hF
  change ∀ z t, column D z t ↔ ∃ k x b l y c, z=key k x b ∧ t=key l y c ∧
    (column W.order b c ∨ (b=c ∧ below k l)) at hD
  have field k x b : member (key k x b) F ↔ member b W.field := by
    apply (hF _).trans
    refine ⟨?_,fun bf => ⟨k,x,b,rfl,bf⟩⟩
    rintro ⟨_,_,_,eq,h⟩
    exact (key_inj inj eq).2.2.symm ▸ h
  refine ⟨⟨F,D⟩,hF,fun k x b l y c => ?_⟩
  change (member _ F ∧ member _ F ∧ column D _ _) ↔ _
  rw [field,field,hD]
  apply and_congr_right; intro bf
  apply and_congr_right; intro cf
  constructor
  · rintro ⟨_,_,_,_,_,_,left,right,old⟩
    obtain ⟨rfl,rfl,rfl⟩ := key_inj inj left
    obtain ⟨rfl,rfl,rfl⟩ := key_inj inj right
    exact old.imp_left (fun hc => ⟨bf,cf,hc⟩)
  · exact fun h => ⟨_,_,_,_,_,_,rfl,rfl,h.imp_left (fun hc => hc.2.2)⟩

private theorem minimum (hM : Theory.Models M (theory (n+1))) (inj : FragmentTests.PairInjective M)
    {W A : Code M} (wo : IsWellOrder W) (ka : Keys W A) : OrdinalChart.Minimum A := by
  rintro P ⟨z,zf,zp⟩
  obtain ⟨k₀,x₀,b₀,rfl,bf⟩ := (ka.field _).mp zf
  let e : Values M := ⟨fun _ => b₀,fun _ => P⟩
  obtain ⟨B,hB⟩ := FragmentTests.realOf hM inj (.ex .k (.ex .x (.mem .extra (keyTerm V.k V.x V.b)))) e .b
  change ∀ b, member b B ↔ ∃ k x, member (key k x b) P at hB
  obtain ⟨b,bf,bB,leastB⟩ := wo.minimum B ⟨b₀,bf,(hB _).mpr ⟨k₀,x₀,zp⟩⟩
  obtain ⟨i,z,iz⟩ := (hB _).mp bB
  obtain ⟨K,hK⟩ := FragmentTests.realOf hM inj (.ex .x (.mem .extra (keyTerm V.k V.x V.b))) (e.atVar .b b) .k
  change ∀ k, member k K ↔ ∃ x, member (key k x b) P at hK
  obtain ⟨k,kK,leastK⟩ := fragmentLeastNumber hM K ⟨i,(hK _).mpr ⟨z,iz⟩⟩
  obtain ⟨x,hx⟩ := (hK _).mp kK
  refine ⟨key k x b,(ka.field _).mpr ⟨k,x,b,rfl,bf⟩,hx,?_⟩
  intro w lt hw
  obtain ⟨l,y,c,rfl,_⟩ := (ka.field _).mp lt.1
  rcases ((ka.step ..).mp lt).2.2 with cb | ⟨rfl,lk⟩
  · exact leastB c cb ((hB _).mpr ⟨l,y,hw⟩)
  · exact leastK l lk ((hK _).mpr ⟨y,hw⟩)

private theorem trans (hM : Theory.Models M (theory n)) {W A : Code M} (wo : IsWellOrder W)
    (ka : Keys W A) {a b c} (ab : A.lt a b) (bc : A.lt b c) : A.lt a c := by
  obtain ⟨_,_,i,rfl,hi⟩ := (ka.field _).mp ab.1
  obtain ⟨_,_,j,rfl,_⟩ := (ka.field _).mp bc.1
  obtain ⟨_,_,k,rfl,hk⟩ := (ka.field _).mp bc.2.1
  apply (ka.step ..).mpr ⟨hi,hk,?_⟩
  rcases ((ka.step ..).mp ab).2.2 with ij | ⟨rfl,ij⟩ <;>
    rcases ((ka.step ..).mp bc).2.2 with jk | ⟨rfl,jk⟩
  · exact .inl (wo.trans ij jk)
  · exact .inl ij
  · exact .inl jk
  · exact .inr ⟨rfl,FragmentTrace.below_trans hM ij jk⟩

open FragmentTests

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem row_copy {R : Real M} (table : ReadsTable R) : Copy R GraphRow.rowStep := by
  repeat' first
    | apply readCopy table | exact ofArith _ ⟨rfl,rfl⟩ | exact ofArith _ trivial | exact ofArith _ rfl
    | apply andC | apply orC | apply impC | apply allC | apply exC

private abbrev par := [S,S,N]
private abbrev v0 {s B F} : Term sig (s::B) F s := .bvar .here
private abbrev v1 {s u B F} : Term sig (u::s::B) F s := .bvar (.there .here)
private abbrev v2 {s u v B F} : Term sig (v::u::s::B) F s := .bvar (.there (.there .here))
private abbrev fv {s B F} (i : Variable F s) : Term sig B F s := .fvar i

-- On decoding a key the bound variables are endpoint, lower point, row.
private def wires : Substitution sig [] (S::N::DiagramFormula.Parameters) [N,N,N] (N::S::par) :=
  .map (fun i => nomatch i) (fun i => match i with
    | .here => fv (.there (.there .here))
    | .there .here => v1
    | .there (.there .here) => v0
    | .there (.there (.there .here)) => v2
    | .there (.there (.there (.there .here))) => fv (.there (.there (.there (.there .here))))
    | .there (.there (.there (.there (.there .here)))) => fv (.there (.there (.there .here)))
    | .there (.there (.there (.there (.there (.there .here))))) => fv (.there .here))

private def query (q : OpenFormula sig (S::N::DiagramFormula.Parameters)) : OpenFormula sig (N::S::par) :=
  .existsE N <| .existsE N <| .existsE N <| .conj
    (.equal (fv .here) (DiagramColumns.pairAt v2 (DiagramColumns.pairAt v1 v0))) (q.substitute wires)

private def args (r o : Real M) (h : Num M) : Env M [] par :=
  (((Env.empty (M := M)).pushFree (sort := N) h).pushFree (sort := S) o).pushFree (sort := S) r

private theorem eval_query (inj : PairInjective M) (r o : Real M) (h : Num M)
    (q : OpenFormula sig (S::N::DiagramFormula.Parameters))
    (reads : ∀ η : Env M [] (N::DiagramFormula.Parameters),
      q.satisfies (η.pushFree (sort := S) r) ↔ GraphRow.rowStep.satisfies η)
    (H : Real M) (k x b : Num M) :
    DiagramRecursion.evalRule (query q) (args r o h) (key k x b) H ↔
      GraphRow.rowStep.satisfies (DiagramFormula.assignment x b k h o H) := by
  let η := ((args r o h).pushFree (sort := S) H).pushFree (sort := N) (key k x b)
  have specialized : (q.substitute wires).satisfies (((η.pushBound k).pushBound x).pushBound b) ↔
      GraphRow.rowStep.satisfies (DiagramFormula.assignment x b k h o H) := by
    rw [Formula.satisfies_substitute]
    apply Iff.trans _ (reads (DiagramFormula.assignment x b k h o H))
    apply Iff.of_eq; apply congrArg q.satisfies; apply Env.ext
    · intro _ i; cases i
    · intro s i
      repeat' first | rfl | cases ‹Variable _ _›
  change (∃ a y c : Num M, key k x b = key a y c ∧
    (q.substitute wires).satisfies (((η.pushBound a).pushBound y).pushBound c)) ↔ _
  constructor
  · rintro ⟨a,y,c,eq,good⟩
    obtain ⟨rfl,rfl,rfl⟩ := key_inj inj eq
    exact specialized.mp good
  · exact fun good => ⟨k,x,b,rfl,specialized.mpr good⟩

/-- Once the field is an internal well-order, its canonical row history
    exists already with one projective comprehension block. -/
theorem rows (hM : Theory.Models M (theory (n+1))) (inj : PairInjective M)
    (W : Code M) (wo : IsWellOrder W) (h : Num M) :
    ∃ o H : Real M, (∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y) ∧ DiagramRecursion.RowsOn W h o H := by
  let e : Values M := ⟨fun _ => h,fun slot => match slot with | .order => W.order | _ => W.field⟩
  let prec : Test := .and (.mem .field V.x) (.and (.mem .field V.y) (.col .order V.x V.y))
  obtain ⟨o,ord⟩ := FragmentTests.graphOf hM inj prec e .x .y
  change ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y at ord
  obtain ⟨A,ka⟩ := keys hM inj W
  obtain ⟨r,table⟩ := readsTable hM inj
  obtain ⟨q,ar,reads⟩ := row_copy table
  have matchesQuery := eval_query inj r o h q reads
  have irr (v : Num M) : ¬A.lt v v := by
    intro loop
    obtain ⟨k,x,b,rfl,_⟩ := (ka.field _).mp loop.1
    rcases ((ka.step ..).mp loop).2.2 with bb | ⟨_,kk⟩
    · exact wo.irrefl _ bb
    · exact FragmentPairing.below_irrefl hM _ kk
  obtain ⟨H,hh⟩ := FragmentRecursion.history hM A (minimum hM inj wo ka) (trans hM wo ka) irr
    (query q) ⟨rfl,rfl,rfl,rfl,HenkinGateGraphs.substitute_arith q ar _⟩ (args r o h) (by
      intro v vf H K agree
      obtain ⟨k,x,b,rfl,bf⟩ := (ka.field _).mp vf
      apply (matchesQuery H k x b).trans
      apply Iff.trans _ (matchesQuery K k x b).symm
      apply GraphRow.rowStep_local
      intro l y c earlier
      rcases earlier with cb | ⟨rfl,lk⟩
      · have lt := (ord ..).mp cb
        exact agree _ ((ka.step ..).mpr ⟨lt.1,bf,.inl lt⟩)
      · exact agree _ ((ka.step ..).mpr ⟨bf,bf,.inr ⟨rfl,lk⟩⟩))
  exact ⟨o,H,ord,fun b bf k x => (hh _ ((ka.field _).mpr ⟨k,x,b,rfl,bf⟩)).trans (matchesQuery ..)⟩

#print axioms rows
end BMSBounds.FragmentRows

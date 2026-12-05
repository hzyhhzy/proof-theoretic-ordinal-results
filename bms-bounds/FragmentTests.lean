import FragmentLower
import HenkinGateGraphs

/-! Internal certificate tests with a table of numerical word reads. The
literal upstream reader has an existential set quantifier for its trace.
One instance of projective comprehension represents the whole reader. -/
namespace BMSBounds.FragmentTests

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramFormula (N S NT ST)
open DiagramColumns (Num Real member column pair pairAt columnAt)
open CertificateInterpretation (Test Terms Values V P)
set_option linter.constructorNameAsVariable false
variable {M : Structure.{0,0,0,0} sig} {B F : SortContext sig}

def PairInjective (M : Structure.{0,0,0,0} sig) : Prop :=
  ∀ a b c d : Num M, pair a b = pair c d → a=c ∧ b=d

def ReadsTable (R : Real M) : Prop :=
  ∀ w k : Num M, column R w k ↔ FiniteDiagramCode.Reads w k

theorem entry_not_arith (f i x : NT B F) : ¬ ArithMatrix (GraphRow.entry f i x) := fun h => by cases h.1

private def trace (w k : NT B F) : Formula sig (S::B) F :=
  match FiniteDiagramCode.readAt w k with
  | .existsE .set body => body
  | _ => .falsum

private theorem trace_arith (w k : NT B F) : ArithMatrix (trace w k) := by
  repeat' first | exact rfl | constructor

private def replaceSet (T : ST B F) : Substitution sig (S::B) F B F :=
  .map (fun i => match i with | .here => T | .there v => .bvar v) (fun i => .fvar i)

private def traceAt (T : ST B F) (w k : NT B F) := (trace w k).substitute (replaceSet T)

private theorem trace_read (T : ST B F) (w k : NT B F) (η : Env M B F) :
    (traceAt T w k).satisfies η ↔ (trace w k).satisfies (η.pushBound (sort := S) (T.eval η)) := by
  rw [traceAt,Formula.satisfies_substitute]
  apply Iff.of_eq; apply congrArg (trace w k).satisfies
  apply Env.ext
  · intro _ v; cases v <;> rfl
  · intros; rfl

private abbrev v0 {s B F} : Term sig (s::B) F s := .bvar .here
private abbrev v1 {s u B F} : Term sig (u::s::B) F s := .bvar (.there .here)
private abbrev v2 {s u v B F} : Term sig (v::u::s::B) F s := .bvar (.there (.there .here))

private def reading : Formula sig [S] [N] :=
  .existsE N <| .existsE N <| .conj (.equal (pairAt v1 v0) (.fvar .here)) (traceAt v2 v1 v0)

private theorem negReading (z : Num M) (η : Env M [] [N]) (hz : η.freeVal .here = z) :
      (Formula.forallE S (.neg reading)).satisfies η ↔
      ¬∃ w k : Num M, pair w k = z ∧ FiniteDiagramCode.Reads w k := by
  change (∀ T : Real M, ¬∃ w k : Num M, pair w k = η.freeVal .here ∧ _) ↔ _
  rw [hz]
  simp only [trace_read]
  constructor
  · rintro none ⟨w,k,eq,T,level,root,valid⟩
    exact none T ⟨w,k,eq,level,root,valid⟩
  · rintro none T ⟨w,k,eq,level,root,valid⟩
    exact none ⟨w,k,eq,T,level,root,valid⟩

theorem readsTable (hM : Theory.Models M (theory (n+1))) (inj : PairInjective M) :
    ∃ R : Real M, ReadsTable R := by
  classical
  let g : OpenFormula sig [N] := .forallE S (.neg reading)
  have ar : ArithMatrix reading := ⟨rfl,rfl,rfl,HenkinGateGraphs.substitute_arith _ (trace_arith _ _) _⟩
  obtain ⟨C,hC⟩ := DiagramColumns.comprehension_read g
    (hM _ (.comprehension g (.all (.matrix ar)))) Env.empty
  let complement : OpenFormula sig [N,S] := .neg (.rel () (.cons (.fvar .here) (.cons (.fvar (.there .here)) .nil)))
  obtain ⟨R,hR⟩ := DiagramColumns.comprehension_read complement (hM _ (.comprehension _ (.matrix trivial)))
    ((Env.empty (M := M)).pushFree (sort := S) C)
  refine ⟨R,fun w k => ?_⟩
  have no := (hC (pair w k)).trans (negReading (pair w k) _ rfl)
  change member (pair w k) R ↔ _
  apply (hR _).trans
  change ¬member (pair w k) C ↔ _
  rw [no,not_not]
  constructor
  · rintro ⟨a,b,eq,reads⟩
    obtain ⟨rfl,rfl⟩ := inj _ _ _ _ eq
    exact reads
  · exact fun reads => ⟨w,k,rfl,reads⟩

def Copy (R : Real M) (p : Formula sig B F) : Prop := ∃ q : Formula sig B (S::F), ArithMatrix q ∧
  ∀ η : Env M B F, q.satisfies (η.pushFree (sort := S) R) ↔ p.satisfies η

theorem ofArith {R : Real M} (p : Formula sig B F) (h : ArithMatrix p) : Copy R p := by
  let ren : Substitution sig B F B (S::F) := .map (fun i => .bvar i) (fun i => .fvar (.there i))
  refine ⟨p.substitute ren,HenkinGateGraphs.substitute_arith _ h _,fun η => ?_⟩
  rw [Formula.satisfies_substitute]
  apply Iff.of_eq; apply congrArg p.satisfies; apply Env.ext <;> intros <;> rfl

theorem readCopy {R : Real M} (h : ReadsTable R) (w k : NT B F) : Copy R (FiniteDiagramCode.readAt w k) := by
  let c : Formula sig B (S::F) := columnAt (.fvar .here) (w.weakenFree S) (k.weakenFree S)
  refine ⟨c,show ArithMatrix c from trivial,fun η => ?_⟩
  unfold c
  rw [DiagramColumns.column_read,Term.eval_weakenFree,Term.eval_weakenFree,FiniteDiagramCode.readAt_iff]
  exact h _ _

theorem andC {R : Real M} {p q : Formula sig B F} (hp : Copy R p) (hq : Copy R q) : Copy R (.conj p q) := by
  obtain ⟨a,ha,sa⟩ := hp; obtain ⟨b,hb,sb⟩ := hq
  exact ⟨.conj a b,⟨ha,hb⟩,fun η => and_congr (sa η) (sb η)⟩
theorem orC {R : Real M} {p q : Formula sig B F} (hp : Copy R p) (hq : Copy R q) : Copy R (.disj p q) := by
  obtain ⟨a,ha,sa⟩ := hp; obtain ⟨b,hb,sb⟩ := hq
  exact ⟨.disj a b,⟨ha,hb⟩,fun η => or_congr (sa η) (sb η)⟩
theorem impC {R : Real M} {p q : Formula sig B F} (hp : Copy R p) (hq : Copy R q) : Copy R (.imp p q) := by
  obtain ⟨a,ha,sa⟩ := hp; obtain ⟨b,hb,sb⟩ := hq
  exact ⟨.imp a b,⟨ha,hb⟩,fun η => imp_congr (sa η) (sb η)⟩
theorem iffC {R : Real M} {p q : Formula sig B F} (hp : Copy R p) (hq : Copy R q) : Copy R (.iff p q) := by
  obtain ⟨a,ha,sa⟩ := hp; obtain ⟨b,hb,sb⟩ := hq
  exact ⟨.iff a b,⟨ha,hb⟩,fun η => iff_congr (sa η) (sb η)⟩
theorem negC {R : Real M} {p : Formula sig B F} (hp : Copy R p) : Copy R (.neg p) := by
  obtain ⟨a,ha,sa⟩ := hp
  exact ⟨.neg a,ha,fun η => not_congr (sa η)⟩
theorem allC {R : Real M} {p : Formula sig (N::B) F} (h : Copy R p) : Copy R (.forallE N p) := by
  obtain ⟨a,ha,sa⟩ := h
  exact ⟨.forallE N a,⟨rfl,ha⟩,fun η => forall_congr' (fun v => sa (η.pushBound v))⟩
theorem exC {R : Real M} {p : Formula sig (N::B) F} (h : Copy R p) : Copy R (.existsE N p) := by
  obtain ⟨a,ha,sa⟩ := h
  exact ⟨.existsE N a,⟨rfl,ha⟩,fun η => exists_congr (fun v => sa (η.pushBound v))⟩

theorem tupleC {R : Real M} (h : ReadsTable R) (w f : NT B F) : Copy R (GraphRow.tupleAt w f) := by
  exact allC (impC (ofArith _ ⟨rfl,rfl⟩) (exC (andC (readCopy h ..) (allC (impC (readCopy h ..) (ofArith _ rfl))))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem witnessC {R : Real M} (h : ReadsTable R) (field order hist : ST B F) (k a b w z f g v : NT B F) :
    Copy R (BlockIteration.witnessAt field order hist k a b w z f g v) := by
  repeat' first
    | apply tupleC h | apply readCopy h | exact ofArith _ ⟨rfl,rfl⟩ | exact ofArith _ trivial
    | apply andC | apply allC | apply impC

theorem form_copy {R : Real M} (h : ReadsTable R) (p : Test) (e : Terms B F) : Copy R (p.form e) := by
  induction p generalizing B with
  | eq => exact ofArith _ rfl
  | small => exact ofArith _ ⟨rfl,rfl⟩
  | beta => exact ofArith _ (arithmeticWithParameters _ (CertificateSyntax.beta_arithmetic ..))
  | entry => exact readCopy h ..
  | col | mem => exact ofArith _ trivial
  | tuple => exact tupleC h ..
  | witness => exact witnessC h ..
  | and _ _ ih jh => exact andC (ih e) (jh e)
  | or _ _ ih jh => exact orC (ih e) (jh e)
  | iff _ _ ih jh => exact iffC (ih e) (jh e)
  | imp _ _ ih jh => exact impC (ih e) (jh e)
  | neg _ ih => exact negC (ih e)
  | all i _ ih => exact allC (ih (e.bind i))
  | ex i _ ih => exact exC (ih (e.bind i))

theorem pairInjective_of_guard (guard : numericalDiagramFacts.TrueIn M) : PairInjective M :=
  ((facts_read M).mp guard).2

theorem realOf_withTable (hM : Theory.Models M (theory n)) {R : Real M} (table : ReadsTable R)
    (p : Test) (e : Values M) (i : V) : ∃ G : Real M, ∀ x, member x G ↔ p.holds (e.atVar i x) := by
  obtain ⟨_,t,η,rfl⟩ := CertificateInterpretation.quote e
  obtain ⟨q,ar,eq⟩ := form_copy table p (t.bind i)
  obtain ⟨G,h⟩ := HenkinGateGraphs.comprehension_of_model hM q ar (η.pushFree (sort := S) R)
  refine ⟨G,fun x => (h x).trans ?_⟩
  let θ := η.pushBound (sort := N) x
  apply (eq θ).trans
  apply (p.read _ _).trans
  simp only [θ,CertificateInterpretation.bind_read]

private def lift (t : Terms B F) : Terms (N::B) F :=
  ⟨fun i => (t.n i).weakenBound N,fun s => (t.p s).weakenBound N⟩

private theorem lift_read (t : Terms B F) (η : Env M B F) (x : Num M) :
    (lift t).eval (η.pushBound x) = t.eval η := by
  unfold Terms.eval lift; congr 1 <;> funext i <;> exact Term.eval_weakenBound ..

theorem graphOf_withTable (hM : Theory.Models M (theory n)) (inj : PairInjective M) {R : Real M}
    (table : ReadsTable R) (p : Test) (e : Values M) (i j : V) :
    ∃ G : Real M, ∀ x y, column G x y ↔ p.holds ((e.atVar j y).atVar i x) := by
  obtain ⟨F,t,η,rfl⟩ := CertificateInterpretation.quote e
  let ts := (((lift t).bind j).bind i)
  obtain ⟨q,ar,eq⟩ := form_copy table p ts
  let graph : Formula sig [N] (S::F) := .existsE N <| .existsE N <| .conj (.equal (pairAt v0 v1) v2) q
  have agraph : ArithMatrix graph := ⟨rfl,rfl,rfl,ar⟩
  obtain ⟨G,h⟩ := HenkinGateGraphs.comprehension_of_model hM graph agraph (η.pushFree (sort := S) R)
  have reads (z y x : Num M) :
      q.satisfies ((((η.pushFree (sort := S) R).pushBound (sort := N) z).pushBound (sort := N) y).pushBound (sort := N) x) ↔
        p.holds (((t.eval η).atVar j y).atVar i x) := by
    let θ := ((η.pushBound (sort := N) z).pushBound (sort := N) y).pushBound (sort := N) x
    apply (eq θ).trans
    apply (p.read _ _).trans
    simp only [ts,θ,CertificateInterpretation.bind_read,lift_read]
  refine ⟨G,fun x y => (h (pair x y)).trans ?_⟩
  change (∃ b a : Num M, pair a b = pair x y ∧ _) ↔ _
  constructor
  · rintro ⟨b,a,same,bit⟩
    obtain ⟨rfl,rfl⟩ := inj _ _ _ _ same
    exact (reads _ _ _).mp bit
  · exact fun bit => ⟨y,x,rfl,(reads _ _ _).mpr bit⟩

theorem realOf (hM : Theory.Models M (theory (n+1))) (inj : PairInjective M) (p : Test) (e : Values M) (i : V) :
    ∃ G : Real M, ∀ x, member x G ↔ p.holds (e.atVar i x) := by
  obtain ⟨R,hR⟩ := readsTable hM inj
  exact realOf_withTable hM hR p e i

theorem graphOf (hM : Theory.Models M (theory (n+1))) (inj : PairInjective M) (p : Test) (e : Values M) (i j : V) :
    ∃ G : Real M, ∀ x y, column G x y ↔ p.holds ((e.atVar j y).atVar i x) := by
  obtain ⟨R,hR⟩ := readsTable hM inj
  exact graphOf_withTable hM inj hR p e i j

theorem induction (hM : Theory.Models M (theory (n+1))) (inj : PairInjective M) (p : Test) (e : Values M) (i : V)
    (Q : Num M → Prop) (read : ∀ v, p.holds (e.atVar i v) ↔ Q v) (base : Q (DiagramColumns.zero M))
    (next : ∀ v, Q v → Q (DiagramColumns.succ v)) : ∀ v, Q v := by
  obtain ⟨G,bit⟩ := realOf hM inj p e i
  have spec v := (bit v).trans (read v)
  have ind : ∀ P : Real M, (member (DiagramColumns.zero M) P ∧ (∀ i, member i P → member (DiagramColumns.succ i) P)) →
      ∀ i, member i P := hM _ .induction
  exact fun v => (spec v).mp (ind G ⟨(spec _).mpr base,fun i hi => (spec _).mpr (next i ((spec _).mp hi))⟩ v)

private def entries (index value : V) (body : Test) : Test :=
  .all index <| .imp (.small index V.width) <| .all value <| .imp (.entry V.word index value) body

/-- The representation test from `CertificateRank.rankGraph`, here used
with the word-reading table in the fragment. -/
private def representation : Test :=
  .and (.mem .field V.base) <| .and (.tuple V.width V.word) <| .and
    (entries .ix .x (CertificateRank.chartLt V.x V.base)) <| entries .ix .x <| entries .j .y <|
      .and (.imp (.small V.ix V.j) (CertificateRank.chartLt V.x V.y)) <| .all .k <| .imp (.small V.k V.height) <|
        .imp (.beta V.bits (.pair V.k (.pair V.ix V.j)) (.succ .zero)) (.col .hist V.k (.pair V.x V.y))

theorem rankGraph (hM : Theory.Models M (theory (n+1))) (inj : PairInjective M)
    (W : OrdinalChart.Code M) (E : Real M) (h : Num M) :
    ∃ G : Real M, ∀ x b, column G x b ↔ ∃ w bits f, x = pair w bits ∧ CertificateRank.Rep W E h w bits f b := by
  let e : Values M := ⟨fun _ => h,fun p => match p with | .field => W.field | .order => W.order | _ => E⟩
  let test : Test := .ex .width <| .ex .bits <| .ex .word <| .and (.eq V.addr (.pair V.width V.bits)) representation
  obtain ⟨G,g⟩ := graphOf hM inj test e .addr .base
  refine ⟨G,fun x b => (g x b).trans ?_⟩
  change (∃ w bits f, x=pair w bits ∧ member b W.field ∧ GraphRow.Tuple w f ∧ _ ∧ _) ↔ _
  exact ⟨fun ⟨w,bits,f,eq,bf,tot,bd,ps⟩ => ⟨w,bits,f,eq,bf,tot,bd,ps⟩,
    fun ⟨w,bits,f,eq,r⟩ => ⟨w,bits,f,eq,r.inField,r.total,r.bounded,r.pairs⟩⟩

#print axioms rankGraph
#print axioms form_copy
end BMSBounds.FragmentTests

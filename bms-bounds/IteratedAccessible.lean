import FiniteLabels
import FragmentPairing
import FragmentTests

/-! Iterated least fixed points for an arithmetical stage operator. At level
i the operator may read every column of the accumulated history below i, and
the current candidate set. This is the shape of the W_u construction in the
two-row PSS proof. -/
namespace BMSBounds.IteratedAccessible
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramFormula (N S NT ST)
open DiagramColumns (Num Real member column pair pairAt columnAt below belowAt)
variable {M : Structure.{0,0,0,0} sig}
abbrev Operator := OpenFormula sig [N,S,S,N,S]

abbrev eval (a : Operator) (P : Real M) (i : Num M) (H X : Real M) (x : Num M) : Prop :=
  a.satisfies (((((Env.empty (M:=M)).pushFree P).pushFree i).pushFree H).pushFree X |>.pushFree x)

def MonotoneAt (a : Operator) (P : Real M) := ∀ i H X Y, (∀ x, member x X → member x Y) →
  ∀ x, eval a P i H X x → eval a P i H Y x

def Earlier (a : Operator) (P : Real M) := ∀ i H K,
  (∀ j, below j i → ∀ x, column H j x ↔ column K j x) → ∀ X x, eval a P i H X x ↔ eval a P i K X x

def Closed (a : Operator) (P : Real M) (i : Num M) (H X : Real M) := ∀ x, eval a P i H X x → member x X

private abbrev fv {B F : SortContext sig} {s} (v : Variable F s) : Term sig B F s := .fvar v
private abbrev v0 {s B F} : Term sig (s::B) F s := .bvar .here
private abbrev v1 {s t B F} : Term sig (t::s::B) F s := .bvar (.there .here)
private abbrev v2 {s t u B F} : Term sig (u::t::s::B) F s := .bvar (.there (.there .here))
private abbrev v3 {s t u v B F} : Term sig (v::u::t::s::B) F s := .bvar (.there (.there (.there .here)))
private abbrev v4 {s t u v w B F} : Term sig (w::v::u::t::s::B) F s := .bvar (.there (.there (.there (.there .here))))
private abbrev wk {B F s} (a : Term sig B F s) := a.weakenBound N
private abbrev mem (x : NT B F) (X : DiagramFormula.ST B F) : Formula sig B F := .rel () (.cons x (.cons X .nil))
private def plug (x : NT B F) (X H : DiagramFormula.ST B F) (i : NT B F) (P : DiagramFormula.ST B F) : Substitution sig [] [N,S,S,N,S] B F :=
  .map (fun v => nomatch v) (fun v => match v with
    | .here => x | .there .here => X | .there (.there .here) => H
    | .there (.there (.there .here)) => i | .there (.there (.there (.there .here))) => P)

private theorem at_read (a : Operator) (x : NT B F) (X H : DiagramFormula.ST B F) (i : NT B F) (P : DiagramFormula.ST B F) (η : Env M B F) :
    (a.substitute (plug x X H i P)).satisfies η ↔ eval a (P.eval η) (i.eval η) (H.eval η) (X.eval η) (x.eval η) := by
  rw [Formula.satisfies_substitute]
  apply Iff.of_eq; apply congrArg a.satisfies; apply Env.ext
  · intro _ v; cases v
  · intro s v
    rcases v with _|v
    · rfl
    rcases v with _|v
    · rfl
    rcases v with _|v
    · rfl
    rcases v with _|v
    · rfl
    rcases v with _|v
    · rfl
    cases v

private def closedAt (a : Operator) (P : DiagramFormula.ST B F) (i : NT B F) (H X : DiagramFormula.ST B F) : Formula sig B F :=
  .forallE N <| .imp (a.substitute (plug v0 (wk X) (wk H) (wk i) (wk P))) (mem v0 (wk X))

private theorem closed_ar (a : Operator) (ar : ArithMatrix a) (P : DiagramFormula.ST B F) (i : NT B F) (H X : DiagramFormula.ST B F) :
    ArithMatrix (closedAt a P i H X) := ⟨rfl,HenkinGateGraphs.substitute_arith a ar _,trivial⟩

private theorem closed_read (a : Operator) (P : DiagramFormula.ST B F) (i : NT B F) (H X : DiagramFormula.ST B F) (η : Env M B F) :
    (closedAt a P i H X).satisfies η ↔ Closed a (P.eval η) (i.eval η) (H.eval η) (X.eval η) := by
  simp only [closedAt,Formula.satisfies,Arguments.eval,at_read,wk,Term.eval_weakenBound]
  rfl

private def leastBody (a : Operator) : Formula sig [S] [N,S,N,S] :=
  .imp (closedAt a (fv (.there (.there (.there .here)))) (fv (.there (.there .here))) (fv (.there .here)) v0)
    (mem (fv .here) v0)

theorem least (hM : Theory.Models M (theory (n+1))) (a : Operator) (ar : ArithMatrix a) (P : Real M)
    (mono : MonotoneAt a P) (i : Num M) (H : Real M) :
    ∃ L : Real M, Closed a P i H L ∧ ∀ X, Closed a P i H X → ∀ x, member x L → member x X := by
  let η := (((Env.empty (M:=M)).pushFree P).pushFree i).pushFree H
  obtain ⟨L,read⟩ := DiagramColumns.comprehension_read (.forallE S (leastBody a))
    (hM _ (.comprehension _ (.all (.matrix ⟨closed_ar _ ar ..,trivial⟩)))) η
  have spec x : member x L ↔ ∀ X, Closed a P i H X → member x X := by
    apply (read x).trans
    simp only [leastBody,Formula.satisfies,closed_read]
    rfl
  have minimal X (ok : Closed a P i H X) x (yes : member x L) := (spec x).mp yes X ok
  exact ⟨L,fun x ax => (spec x).mpr (fun X ok => ok x (mono i H L X (minimal X ok) x ax)),minimal⟩

def Stage (a : Operator) (P : Real M) (i : Num M) (H X : Real M) : Prop :=
  ((∀ x, member x X ↔ column H i x) → Closed a P i H X) ∧
  (Closed a P i H X → ∀ x, column H i x → member x X)

private def stageAt (a : Operator) (P : DiagramFormula.ST B F) (i : NT B F) (H X : DiagramFormula.ST B F) : Formula sig B F :=
  .conj (.imp (.forallE N (.iff (mem v0 (wk X)) (columnAt (wk H) (wk i) v0))) (closedAt a P i H X))
    (.imp (closedAt a P i H X) (.forallE N (.imp (columnAt (wk H) (wk i) v0) (mem v0 (wk X)))))

private theorem stage_ar (a : Operator) (ar : ArithMatrix a) (P : DiagramFormula.ST B F) (i : NT B F) (H X : DiagramFormula.ST B F) :
    ArithMatrix (stageAt a P i H X) :=
  ⟨⟨⟨rfl,trivial,trivial⟩,closed_ar _ ar ..⟩,closed_ar _ ar ..,rfl,trivial,trivial⟩

private theorem stage_read (a : Operator) (P : DiagramFormula.ST B F) (i : NT B F) (H X : DiagramFormula.ST B F) (η : Env M B F) :
    (stageAt a P i H X).satisfies η ↔ Stage a (P.eval η) (i.eval η) (H.eval η) (X.eval η) := by
  simp only [stageAt,Formula.satisfies,Arguments.eval,closed_read,DiagramColumns.column_read,wk,Term.eval_weakenBound]
  rfl

private def pieceAt (a : Operator) (P : DiagramFormula.ST B F) (t : NT B F) (H X : DiagramFormula.ST B F) : Formula sig B F :=
  .forallE N <| .imp (.disj (.equal v0 (wk t)) (belowAt v0 (wk t))) (stageAt a (wk P) v0 (wk H) (wk X))

private theorem piece_ar (a : Operator) (ar : ArithMatrix a) (P : DiagramFormula.ST B F) (t : NT B F) (H X : DiagramFormula.ST B F) :
    ArithMatrix (pieceAt a P t H X) := ⟨rfl,⟨rfl,rfl,rfl⟩,stage_ar _ ar ..⟩

private theorem piece_read (a : Operator) (P : DiagramFormula.ST B F) (t : NT B F) (H X : DiagramFormula.ST B F) (η : Env M B F) :
    (pieceAt a P t H X).satisfies η ↔ ∀ i : Num M, i=t.eval η ∨ below i (t.eval η) →
      Stage a (P.eval η) i (H.eval η) (X.eval η) := by
  simp only [pieceAt,Formula.satisfies,stage_read,DiagramColumns.below_read,wk,Term.eval_weakenBound]
  rfl

def Piece (a : Operator) (P : Real M) (t : Num M) (H : Real M) : Prop :=
  ∀ X i, i=t ∨ below i t → Stage a P i H X


private theorem sigmaTwo (hM : Theory.Models M (theory (n+2))) (a : Formula sig [S,S] (N::F))
    (ar : ArithMatrix a) (η : Env M [] F) :
    ∃ U : Real M, ∀ x : Num M, member x U ↔ ∃ H : Real M, ∀ X : Real M,
      a.satisfies (((η.pushFree x).pushBound H).pushBound X) := by
  obtain ⟨C,hC⟩ := DiagramColumns.comprehension_read (.forallE S (.existsE S (.neg a)))
    (hM _ (.comprehension _ (.all (.next (.ex (.matrix ar)))))) η
  let flip : OpenFormula sig [N,S] := .neg (mem (fv .here) (fv (.there .here)))
  obtain ⟨U,hU⟩ := DiagramColumns.comprehension_read flip (hM _ (.comprehension _ (.matrix trivial)))
    ((Env.empty (M:=M)).pushFree (sort:=S) C)
  refine ⟨U,fun x => (hU x).trans ?_⟩
  change ¬member x C ↔ _
  rw [hC]
  change (¬∀ H : Real M, ∃ X : Real M, ¬_) ↔ _
  push Not
  rfl

theorem slice (hM : Theory.Models M (theory n)) (H : Real M) (i : Num M) :
    ∃ X : Real M, ∀ x : Num M, member x X ↔ column H i x := by
  let ψ : OpenFormula sig [N,N,S] := columnAt (fv (.there (.there .here))) (fv (.there .here)) (fv .here)
  exact DiagramColumns.comprehension_read ψ (hM _ (.comprehension _ (.matrix trivial)))
    (((Env.empty (M:=M)).pushFree H).pushFree i)

private theorem closed_congr {a : Operator} {P : Real M} (earlier : Earlier a P) {i : Num M} {H K : Real M}
    (same : ∀ j, below j i → ∀ x, column H j x ↔ column K j x) (X : Real M) :
    Closed a P i H X ↔ Closed a P i K X :=
  forall_congr' fun x => imp_congr (earlier i H K same X x) Iff.rfl

private theorem moveStage {a : Operator} {P : Real M} (earlier : Earlier a P)
    {i : Num M} {H K : Real M} (before : ∀ j, below j i → ∀ x, column H j x ↔ column K j x)
    (now : ∀ x, column H i x ↔ column K i x) (X : Real M) :
    Stage a P i H X ↔ Stage a P i K X := by
  unfold Stage
  have closed := closed_congr earlier before X
  exact and_congr (imp_congr (forall_congr' fun x => iff_congr Iff.rfl (now x)) closed)
    (imp_congr closed (forall_congr' fun x => imp_congr (now x) Iff.rfl))

private def replaceAt : OpenFormula sig [N,N,S,S] :=
  let t : NT [N,N] [N,N,S,S] := fv (.there .here)
  let H := fv (.there (.there (.there .here)) : Variable [N,N,S,S] S)
  let L := fv (.there (.there .here) : Variable [N,N,S,S] S)
  .existsE N <| .existsE N <| .conj (.equal (pairAt v1 v0) (fv .here))
    <| .disj (.conj (.equal v1 t) (mem v0 L)) (.conj (.neg (.equal v1 t)) (columnAt H v1 v0))

private theorem install (hM : Theory.Models M (theory (n+1))) (a : Operator) (ar : ArithMatrix a) (P : Real M)
    (mono : MonotoneAt a P) (earlier : Earlier a P) (t : Num M) (H : Real M) :
    ∃ K : Real M, (∀ i, below i t → ∀ x, column H i x ↔ column K i x) ∧ ∀ X, Stage a P t K X := by
  obtain ⟨L,closed,leastL⟩ := least hM a ar P mono t H
  obtain ⟨K,read⟩ := DiagramColumns.comprehension_read replaceAt
    (hM _ (.comprehension _ (.matrix ⟨rfl,rfl,rfl,⟨rfl,trivial⟩,rfl,trivial⟩)))
    ((((Env.empty (M:=M)).pushFree H).pushFree L).pushFree t)
  have atK i x : column K i x ↔ (i=t ∧ member x L) ∨ (i≠t ∧ column H i x) := by
    apply (read (pair i x)).trans
    change (∃ j y : Num M, pair j y=pair i x ∧ _) ↔ _
    exact ⟨fun ⟨j,y,eq,bit⟩ => by obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hM eq; exact bit,
      fun bit => ⟨i,x,rfl,bit⟩⟩
  have keep i (lt : below i t) x : column H i x ↔ column K i x := by
    have ne : i≠t := fun eq => FragmentPairing.below_irrefl hM t (eq ▸ lt)
    simpa [ne] using (atK i x).symm
  have now x : column K t x ↔ member x L := by simp [atK]
  refine ⟨K,keep,fun X => ⟨?_,?_⟩⟩
  · intro eq
    have ext : ∀ A B : Real M, (∀ x, member x A ↔ member x B) → A=B := hM _ .extensionality
    obtain rfl := ext X L (fun x => (eq x).trans (now x))
    exact (closed_congr earlier keep _).mp closed
  · intro closedX x hx
    exact leastL X ((closed_congr earlier keep _).mpr closedX) x ((now x).mp hx)

private theorem zeroPiece (hM : Theory.Models M (theory (n+1))) (a : Operator) (ar : ArithMatrix a) (P : Real M)
    (mono : MonotoneAt a P) (earlier : Earlier a P) : ∃ H, Piece a P (DiagramColumns.zero M) H := by
  obtain ⟨K,_,stage⟩ := install hM a ar P mono earlier (DiagramColumns.zero M) P
  exact ⟨K,fun X i hi => hi.elim (fun eq => eq ▸ stage X) (fun lt => (FiniteLabels.below_zero hM i lt).elim)⟩

private theorem nextPiece (hM : Theory.Models M (theory (n+1))) (a : Operator) (ar : ArithMatrix a) (P : Real M)
    (mono : MonotoneAt a P) (earlier : Earlier a P) (t : Num M) (ph : ∃ H, Piece a P t H) :
    ∃ H, Piece a P (DiagramColumns.succ t) H := by
  obtain ⟨H,sol⟩ := ph
  obtain ⟨K,keep,stage⟩ := install hM a ar P mono earlier (DiagramColumns.succ t) H
  refine ⟨K,fun X i hi => ?_⟩
  rcases hi with rfl|lt
  · exact stage X
  · exact (moveStage earlier (fun j ji => keep j (FragmentPairing.below_trans hM ji lt)) (keep i lt) X).mp
      (sol X i ((FiniteLabels.below_succ hM i t).mp lt |>.symm))

/-- All levels up to any fixed externally given numeral are available already
one fragment lower. The witness may depend on the numeral. -/
theorem standard_pieces (hM : Theory.Models M (theory (n+1))) (a : Operator) (ar : ArithMatrix a) (P : Real M)
    (mono : MonotoneAt a P) (earlier : Earlier a P) (k : Nat) : ∃ H, Piece a P (FormalEndpoint.number M k) H := by
  induction k with
  | zero => exact zeroPiece hM a ar P mono earlier
  | succ k ih => exact nextPiece hM a ar P mono earlier _ ih

private def historyCheck (a : Operator) : Formula sig [S,S] [N,S] :=
  pieceAt a (fv (.there .here)) (fv .here) v1 v0

theorem pieces (hM : Theory.Models M (theory (n+2))) (a : Operator) (ar : ArithMatrix a) (P : Real M)
    (mono : MonotoneAt a P) (earlier : Earlier a P) : ∀ t : Num M, ∃ H : Real M, Piece a P t H := by
  obtain ⟨good,r⟩ := sigmaTwo hM (historyCheck a) (piece_ar _ ar ..) ((Env.empty (M:=M)).pushFree P)
  have ck t : member t good ↔ ∃ H, Piece a P t H := by
    apply (r t).trans
    exact exists_congr fun H => forall_congr' fun X => piece_read ..
  have inductionSet : ∀ G : Real M, (member (DiagramColumns.zero M) G ∧
      (∀ t, member t G → member (DiagramColumns.succ t) G)) → ∀ t, member t G := hM _ .induction
  have all := inductionSet good ⟨(ck _).mpr (zeroPiece hM a ar P mono earlier),
    fun t ht => (ck _).mpr (nextPiece hM a ar P mono earlier t ((ck _).mp ht))⟩
  exact fun t => (ck _).mp (all t)


private def differs : OpenFormula sig [N,N,S,S] :=
  let i : NT [] [N,N,S,S] := fv .here
  let t := fv (.there .here : Variable [N,N,S,S] N)
  let H := fv (.there (.there .here) : Variable [N,N,S,S] S)
  let K := fv (.there (.there (.there .here)) : Variable [N,N,S,S] S)
  .conj (.disj (.equal i t) (belowAt i t))
    (.existsE N (.neg (.iff (columnAt (wk H) (wk i) v0) (columnAt (wk K) (wk i) v0))))

private theorem restrictPiece {a : Operator} {P H : Real M} (hM : Theory.Models M (theory n))
    {i t : Num M} (ht : i=t ∨ below i t) (ph : Piece a P t H) : Piece a P i H := by
  rcases ht with rfl|lt
  · exact ph
  · intro X j hj
    rcases hj with rfl|small
    · exact ph X _ (.inr lt)
    · exact ph X _ (.inr (FragmentPairing.below_trans hM small lt))

theorem agree (hM : Theory.Models M (theory n)) {a : Operator} {P : Real M} (earlier : Earlier a P)
    {t : Num M} {H K : Real M} (ph : Piece a P t H) (pk : Piece a P t K) :
    ∀ i, i=t ∨ below i t → ∀ x, column H i x ↔ column K i x := by
  obtain ⟨D,read⟩ := DiagramColumns.comprehension_read differs
    (hM _ (.comprehension _ (.matrix ⟨⟨rfl,rfl,rfl⟩,rfl,trivial,trivial⟩)))
    ((((Env.empty (M:=M)).pushFree K).pushFree H).pushFree t)
  have diff i : member i D ↔ (i=t ∨ below i t) ∧ ∃x, ¬(column H i x ↔ column K i x) := by
    exact read i
  intro i hi x
  by_contra bad
  obtain ⟨j,hj,minj⟩ := fragmentLeastNumber hM D ⟨i,(diff i).mpr ⟨hi,x,bad⟩⟩
  obtain ⟨jt,⟨y,hy⟩⟩ := (diff j).mp hj
  have before s (sj : below s j) v : column H s v ↔ column K s v := by
    by_contra e
    have st : below s t := jt.elim (fun eq => eq ▸ sj) (FragmentPairing.below_trans hM sj)
    exact minj s sj ((diff s).mpr ⟨.inr st,v,e⟩)
  obtain ⟨L,l⟩ := slice hM H j
  obtain ⟨Q,q⟩ := slice hM K j
  apply hy
  constructor
  · intro e
    apply (q y).mp
    apply (ph Q j jt).2 _ y e
    exact (closed_congr earlier before Q).mpr ((pk Q j jt).1 q)
  · intro e
    apply (l y).mp
    apply (pk L j jt).2 _ y e
    exact (closed_congr earlier before L).mp ((ph L j jt).1 l)

private def witnessAt (a : Operator) : Formula sig [S,S] [N,S] :=
  .existsE N <| .existsE N <| .conj (.equal (pairAt v1 v0) (fv .here))
    (.conj (columnAt v3 v1 v0) (pieceAt a (fv (.there .here)) v1 v3 v2))

theorem hierarchy (hM : Theory.Models M (theory (n+2))) (a : Operator) (ar : ArithMatrix a) (P : Real M)
    (mono : MonotoneAt a P) (earlier : Earlier a P) : ∃ U : Real M, ∀ i X, Stage a P i U X := by
  obtain ⟨U,read⟩ := sigmaTwo hM (witnessAt a) ⟨rfl,rfl,rfl,trivial,piece_ar _ ar ..⟩
    ((Env.empty (M:=M)).pushFree P)
  have atPair (i x : Num M) : column U i x ↔ ∃ H, Piece a P i H ∧ column H i x := by
    apply (read (pair i x)).trans
    have one (H X : Real M) :
        (witnessAt a).satisfies (((((Env.empty (M:=M)).pushFree P).pushFree (pair i x)).pushBound H).pushBound X)
        ↔ column H i x ∧ ∀ j, j=i ∨ below j i → Stage a P j H X := by
      simp only [witnessAt,Formula.satisfies,DiagramColumns.column_read,piece_read]
      change (∃j y : Num M, pair j y=pair i x ∧ column H j y ∧ ∀ k, k=j ∨ below k j → Stage a P k H X) ↔ _
      exact ⟨fun ⟨j,y,eq,h⟩ => by obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hM eq; exact h,
        fun h => ⟨i,x,rfl,h⟩⟩
    refine exists_congr fun H => ?_
    exact ⟨fun h => ⟨fun X => ((one H X).mp (h X)).2,((one H P).mp (h P)).1⟩,
      fun ⟨h,b⟩ X => (one H X).mpr ⟨b,h X⟩⟩
  refine ⟨U,fun t X => ?_⟩
  obtain ⟨K,ks⟩ := pieces hM a ar P mono earlier t
  have same i (hi : i=t ∨ below i t) v : column K i v ↔ column U i v := by
    rw [atPair]
    refine ⟨fun bit => ⟨K,restrictPiece hM hi ks,bit⟩,?_⟩
    rintro ⟨H,ph,bit⟩
    exact (agree hM earlier ph (restrictPiece hM hi ks) i (.inl rfl) v).mp bit
  exact (moveStage earlier (fun j hj => same j (.inr hj)) (same _ (.inl rfl)) X).mp (ks X t (.inl rfl))

/-- A single real in each Henkin model supplies the least fixed point at *every*
internal level, including nonstandard ones. No such family is an input. -/
theorem iterated_least_fixed_points (hM : Theory.Models M (theory (n+2))) (a : Operator)
    (ar : ArithMatrix a) (P : Real M) (mono : MonotoneAt a P) (earlier : Earlier a P) :
    ∃ U : Real M, ∀ i : Num M, ∃ X : Real M, (∀x, member x X ↔ column U i x) ∧
      (∀x, member x X ↔ eval a P i U X x) ∧
      ∀ Y, Closed a P i U Y → ∀x, member x X → member x Y := by
  obtain ⟨U,st⟩ := hierarchy hM a ar P mono earlier
  refine ⟨U,fun i => ?_⟩
  obtain ⟨X,sx⟩ := slice hM U i
  have closed := (st i X).1 sx
  have minimal Y (ok : Closed a P i U Y) x (yes : member x X) := (st i Y).2 ok x ((sx x).mp yes)
  obtain ⟨Y,read⟩ := DiagramColumns.comprehension_read a (hM _ (.comprehension _ (.matrix ar)))
    (((((Env.empty (M:=M)).pushFree P).pushFree i).pushFree U).pushFree X)
  have sy x : member x Y ↔ eval a P i U X x := read x
  have sub x (y : member x Y) := closed x ((sy x).mp y)
  have yc : Closed a P i U Y := fun x ax => (sy x).mpr (mono i U Y X sub x ax)
  exact ⟨X,sx,fun x => ⟨fun bit => (sy x).mp (minimal Y yc x bit),closed x⟩,minimal⟩


namespace Wset

private def tagTerm {B F : SortContext sig} : Nat → NT B F
  | 0 => Term.app (σ := sig) Func.zero .nil
  | n+1 => Term.app (σ := sig) Func.succ (.cons (tagTerm n) .nil)

private abbrev tag (M : Structure.{0,0,0,0} sig) (n : Nat) : Num M :=
  (tagTerm (B:=[]) (F:=[]) n).eval (Env.empty (M:=M))

private theorem tag_read (η : Env M B F) (n : Nat) : (tagTerm n).eval η = tag M n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (DiagramColumns.succ (M:=M)) ih

/-- Four numerical relation tables in P: base, orphan level, ordinary children
(for positive expansion indices), and graft with a based block. -/
def Base (P : Real M) (x : Num M) := column P (tag M 0) x
def Dom (P : Real M) (x m : Num M) := column P (tag M 1) (pair x m)
def Child (P : Real M) (x y : Num M) := column P (tag M 2) (pair x y)
def Graft (P : Real M) (x z y : Num M) := column P (tag M 3) (pair x (pair z y))

def ordinaryDomain (tagged : Bool) (P : Real M) (x : Num M) :=
  if tagged then column P (tag M 4) x else ∀m, ¬Dom P x m

def ruleFor (tagged : Bool) (P : Real M) (i : Num M) (H X : Real M) (x : Num M) : Prop :=
  Base P x ∨ (ordinaryDomain tagged P x ∧ ∀y, Child P x y → member y X) ∨
    ∃m, below m i ∧ Dom P x m ∧ ∀z y, column H m z → Graft P x z y → member y X

abbrev Rule (P : Real M) := ruleFor false P

private abbrev reg {B : SortContext sig} : DiagramFormula.ST B [N,S,S,N,S] :=
  fv (.there (.there (.there (.there .here))))
private abbrev arg {B : SortContext sig} : NT B [N,S,S,N,S] := fv .here
private abbrev curr {B : SortContext sig} : DiagramFormula.ST B [N,S,S,N,S] := fv (.there .here)
private abbrev hist {B : SortContext sig} : DiagramFormula.ST B [N,S,S,N,S] := fv (.there (.there .here))
private abbrev level {B : SortContext sig} : NT B [N,S,S,N,S] := fv (.there (.there (.there .here)))

private def ordinaryAt (tagged : Bool) : Operator :=
  if tagged then columnAt reg (tagTerm 4) arg
  else .forallE N (.neg (columnAt reg (tagTerm 1) (pairAt arg v0)))

def operatorFor (tagged : Bool) : Operator := .disj (columnAt reg (tagTerm 0) arg) <| .disj
  (.conj (ordinaryAt tagged)
    (.forallE N (.imp (columnAt reg (tagTerm 2) (pairAt arg v0)) (mem v0 curr))))
  (.existsE N <| .conj (belowAt v0 level) <| .conj (columnAt reg (tagTerm 1) (pairAt arg v0)) <|
    .forallE N <| .forallE N <| .imp (columnAt hist v2 v1) <|
      .imp (columnAt reg (tagTerm 3) (pairAt arg (pairAt v1 v0))) (mem v0 curr))

abbrev operator := operatorFor false

theorem operator_ar' (tagged : Bool) : ArithMatrix (operatorFor tagged) := by
  have ar : ArithMatrix (ordinaryAt tagged) := by
    cases tagged
    · exact ⟨rfl,trivial⟩
    · exact trivial
  exact
  ⟨trivial,⟨ar,rfl,trivial,trivial⟩,rfl,⟨rfl,rfl⟩,trivial,rfl,rfl,trivial,trivial,trivial⟩

theorem operator_read' (tagged : Bool) (P : Real M) (i : Num M) (H X : Real M) (x : Num M) :
    eval (operatorFor tagged) P i H X x ↔ ruleFor tagged P i H X x := by
  cases tagged <;>
  simp only [eval,operatorFor,ordinaryAt,Formula.satisfies,DiagramColumns.column_read,DiagramColumns.below_read,tag_read]
  all_goals rfl

private theorem mono' (tagged : Bool) (P : Real M) : MonotoneAt (operatorFor tagged) P := by
  intro i H X Y sub x yes
  apply (operator_read' ..).mpr
  rcases (operator_read' ..).mp yes with base|⟨nat,all⟩|⟨m,mi,dom,all⟩
  · exact .inl base
  · exact .inr (.inl ⟨nat,fun y cy => sub y (all y cy)⟩)
  · exact .inr (.inr ⟨m,mi,dom,fun z y hz gr => sub y (all z y hz gr)⟩)

private theorem earlier' (tagged : Bool) (P : Real M) : Earlier (operatorFor tagged) P := by
  intro i H K same X x
  rw [operator_read',operator_read']
  apply or_congr_right
  apply or_congr_right
  refine exists_congr fun m => and_congr_right fun mi => and_congr_right fun _ => ?_
  exact forall_congr' fun z => forall_congr' fun _ => imp_congr (same m mi z) Iff.rfl

theorem operator_ar : ArithMatrix operator := operator_ar' false
theorem operator_read (P : Real M) (i : Num M) (H X : Real M) (x : Num M) :
    eval operator P i H X x ↔ Rule P i H X x := operator_read' false ..
private theorem mono (P : Real M) : MonotoneAt operator P := mono' false P
private theorem earlier (P : Real M) : Earlier operator P := earlier' false P

/-- Uniform internal realization of the numerical operator of Wset.Aop. The
ordinary-child table stores precisely the positive-index descendants and the
graft table stores triples with a based graft argument. -/
theorem family (hM : Theory.Models M (theory (n+2))) (P : Real M) :
    ∃ U : Real M, ∀ i : Num M, ∃ X : Real M, (∀x, member x X ↔ column U i x) ∧
      (∀x, member x X ↔ Rule P i U X x) ∧
      ∀ Y, (∀x, Rule P i U Y x → member x Y) → ∀x, member x X → member x Y := by
  obtain ⟨U,has⟩ := iterated_least_fixed_points hM operator operator_ar P (mono P) (earlier P)
  refine ⟨U,fun i => ?_⟩
  obtain ⟨X,sl,fix,leastX⟩ := has i
  exact ⟨X,sl,fun x => (fix x).trans (operator_read ..),fun Y closed =>
    leastX Y (fun x ax => closed x ((operator_read ..).mp ax))⟩


/-- Comparison-graph orientation: predecessors of c occupy column c. -/
abbrev edge (R : Real M) (b c : Num M) := column R c b

/-- Domination of strict predecessor sets handles equal comparison images even
if their matrix codes differ. -/
def dominates (R : Real M) (b d : Num M) := ∀ a, edge R a b → edge R a d

structure Cofinality (P R : Real M) (nil : Num M) : Prop where
  base_nil : Base P nil
  base : ∀ c, Base P c → ∀ b, ¬edge R b c
  ordinary : ∀ c, (∀m, ¬Dom P c m) → ∀ b, edge R b c → ∃ d, Child P c d ∧ dominates R b d
  orphan : ∀ c m, Dom P c m → ∀ b, edge R b c → ∃ d, Graft P c nil d ∧ dominates R b d

private def goodAt : OpenFormula sig [N,S,S] :=
  .forallE N <| .imp (columnAt (fv (.there (.there .here))) (fv .here) v0)
    (.neg (mem v0 (fv (.there .here))))

/-- Cofinal fundamental-sequence parameters can depend on both terms. This is the term-side case of the Buchholz rule. -/
theorem avoids_of_parameters (tagged : Bool) (hM : Theory.Models M (theory n)) (P R U B : Real M)
    (base_min : ∀ c, Base P c → ∀ b, ¬edge R b c)
    (ordinary : ∀ c, ordinaryDomain tagged P c → ∀ b, edge R b c → ∃ d, Child P c d ∧ dominates R b d)
    (parameter : ∀ c m, Dom P c m → ∀ b, edge R b c → ∃ z d, column U m z ∧ Graft P c z d ∧ dominates R b d)
    (st : ∀ i X, Stage (operatorFor tagged) P i U X)
    (bad : ∀ b, member b B → ∃ a, edge R a b ∧ member a B) :
    ∀ i c, column U i c → ∀ b, edge R b c → ¬member b B := by
  obtain ⟨Q,read⟩ := DiagramColumns.comprehension_read goodAt
    (hM _ (.comprehension _ (.matrix ⟨rfl,trivial,trivial⟩))) (((Env.empty (M:=M)).pushFree R).pushFree B)
  have good c : member c Q ↔ ∀ b, edge R b c → ¬member b B := read c
  have forbid {b d : Num M} (dom : dominates R b d) (ok : member d Q) : ¬member b B := by
    intro bb
    obtain ⟨a,ab,ba⟩ := bad b bb
    exact (good d).mp ok a (dom a ab) ba
  have closed i : Closed (operatorFor tagged) P i U Q := by
    intro c hc
    apply (good c).mpr
    intro b bc
    rcases (operator_read' ..).mp hc with base|⟨nat,all⟩|⟨m,_,dom,hyp⟩
    · exact (base_min c base b bc).elim
    · obtain ⟨d,child,yes⟩ := ordinary c nat b bc
      exact forbid yes (all d child)
    · obtain ⟨z,d,zu,graft,yes⟩ := parameter c m dom b bc
      exact forbid yes (hyp z d zu graft)
  exact fun i c hc => (good c).mp ((st i Q).2 (closed i) c hc)

/-- A set without a minimal point has no element below any member of a
W-column. The argument uses a single arithmetically defined comparison set
and the W-column's leastness; accessibility of the represented graph is
not an input. -/
theorem avoids_predecessors (hM : Theory.Models M (theory n)) (P R U B : Real M) (nil : Num M)
    (cof : Cofinality P R nil) (st : ∀ i X, Stage operator P i U X)
    (bad : ∀ b, member b B → ∃ a, edge R a b ∧ member a B) :
    ∀ i c, column U i c → ∀ b, edge R b c → ¬member b B := by
  apply avoids_of_parameters false hM P R U B cof.base cof.ordinary _ st bad
  intro c m dom b bc
  obtain ⟨X,sl⟩ := slice hM U m
  have contains := (sl nil).mp ((st m X).1 sl nil ((operator_read ..).mpr (.inl cof.base_nil)))
  obtain ⟨d,gr,yes⟩ := cof.orphan c m dom b bc
  exact ⟨nil,d,contains,gr,yes⟩

/-- The only set-theoretic coverage left for this route is that every entry
with a predecessor lies in some W-column. Cofinality is entirely numerical. -/
theorem minimum_of_coverage (hM : Theory.Models M (theory n)) (P R U B : Real M) (nil : Num M)
    (cof : Cofinality P R nil) (st : ∀ i X, Stage operator P i U X)
    (covers : ∀ c, (∃ d, edge R d c) → ∃ i, column U i c) (occupied : ∃ x, member x B) :
    ∃ b, member b B ∧ ∀ a, edge R a b → ¬member a B := by
  by_contra false
  push Not at false
  have bad : ∀ x, member x B → ∃ y, edge R y x ∧ member y B := false
  obtain ⟨c,bc⟩ := occupied
  obtain ⟨b,lt,bb⟩ := bad c bc
  obtain ⟨i,hc⟩ := covers c ⟨b,lt⟩
  exact avoids_predecessors hM P R U B nil cof st bad i c hc b lt bb

/-- At a fixed standard cutoff a closed instance has a proof already in T1. -/
def finiteScheme (k : Nat) : Sentence sig := .forallE S <| .existsE S <| .forallE S <|
  pieceAt operator v2 (tagTerm k) v1 v0

noncomputable def finiteProof (k : Nat) : HilbertDerivation (theory 1) [] (finiteScheme k) := fragmentDerive (by
  intro M hM
  change ∀ P : Real M, ∃ H : Real M, ∀ X : Real M, _
  intro P
  obtain ⟨H,ph⟩ := standard_pieces (n:=0) hM operator operator_ar P (mono P) (earlier P) k
  refine ⟨H,fun X => (piece_read ..).mpr ?_⟩
  rw [tag_read]
  have nr : tag M k = FormalEndpoint.number M k := by
    clear ph
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (DiagramColumns.succ (M:=M)) ih
  rw [nr]
  exact ph X)

/-- A single closed sentence asserts closure and minimality of every row in a
single solution. Source terms, the family and a comparison subset are
quantified in the original two-sorted signature. -/
def scheme : Sentence sig := .forallE S <| .existsE S <| .forallE N <| .forallE S <|
  stageAt operator v3 v1 v2 v0

noncomputable def proof : HilbertDerivation (theory 2) [] scheme := fragmentDerive (by
  intro M hM
  change ∀ P : Real M, ∃ U : Real M, ∀ i : Num M, ∀ X : Real M, _
  intro P
  obtain ⟨U,realizes⟩ := hierarchy (n:=0) hM operator operator_ar P (mono P) (earlier P)
  exact ⟨U,fun i X => (stage_read ..).mpr (realizes i X)⟩)


namespace BuchholzTerm

/-- A finite-level, D_ω-free term is permitted in T_m. The remaining numerical
tables name a principal term at a level and a sum of two term codes. -/
def Field (P : Real M) (m c : Num M) := column P (tag M 5) (pair m c)
def Principal (P : Real M) (m c : Num M) := column P (tag M 6) (pair m c)
def Add (P : Real M) (a b c : Num M) := column P (tag M 7) (pair a (pair b c))

/-- Constructor and Bachmann-cofinality requirements. They quantify over
numbers only when the two numerical tables P,R are held fixed. -/
structure ArithmeticData (P R : Real M) : Prop where
  parse : ∀ m c, Field P m c → Base P c ∨ (∃ j, (j=m ∨ below j m) ∧ Principal P j c) ∨
    ∃ x y, below x c ∧ below y c ∧ Field P m x ∧ Field P m y ∧ Add P x y c
  bounded : ∀ c b, edge R b c → ∃ m, Field P m c
  base : ∀ c, Base P c → ∀ b, ¬edge R b c
  ordinary : ∀ c, ordinaryDomain true P c → ∀ b, edge R b c →
    ∃ d, Child P c d ∧ dominates R b d
  parameter : ∀ c m, Dom P c m → ∀ b, edge R b c →
    ∃ z d, Field P m z ∧ Graft P c z d ∧ dominates R b d

theorem levels (hM : Theory.Models M (theory n)) {P U : Real M}
    (st : ∀i X, Stage (operatorFor true) P i U X) {j m : Num M} (jm : j=m ∨ below j m) :
    ∀ c, column U j c → column U m c := by
  rcases jm with rfl|lt
  · exact fun _ yes => yes
  obtain ⟨X,sx⟩ := slice hM U m
  have liftR x (h : ruleFor true P j U X x) : ruleFor true P m U X x := by
    rcases h with base|num|⟨k,kj,dom,all⟩
    · exact .inl base
    · exact .inr (.inl num)
    · exact .inr (.inr ⟨k,FragmentPairing.below_trans hM kj lt,dom,all⟩)
  have cls : Closed (operatorFor true) P j U X := fun x h =>
    (st m X).1 sx x ((operator_read' ..).mpr (liftR x ((operator_read' ..).mp h)))
  exact fun c wc => (sx c).mp ((st j X).2 cls c wc)

private def missing : OpenFormula sig [N,S,S] :=
  .existsE N <| .conj (columnAt (fv (.there (.there .here))) (tagTerm 5) (pairAt v0 (fv .here)))
    (.neg (columnAt (fv (.there .here)) v0 (fv .here)))

/-- Syntactic coverage follows from the principal constructor at its own level
(Buchholz 1987, 2.8) and closure under addition (2.4b). -/
theorem coverage (hM : Theory.Models M (theory n)) {P R U : Real M}
    (ar : ArithmeticData P R) (st : ∀i X, Stage (operatorFor true) P i U X)
    (principal : ∀j c, Principal P j c → column U j c)
    (add : ∀m x y c, Add P x y c → column U m x → column U m y → column U m c) :
    ∀m c, Field P m c → column U m c := by
  obtain ⟨D,read⟩ := DiagramColumns.comprehension_read missing
    (hM _ (.comprehension _ (.matrix ⟨rfl,trivial,trivial⟩))) (((Env.empty (M:=M)).pushFree P).pushFree U)
  have diff c : member c D ↔ ∃m, Field P m c ∧ ¬column U m c := by
    apply (read c).trans
    simp only [missing,Formula.satisfies,DiagramColumns.column_read,tag_read]
    rfl
  intro m c field
  by_contra no
  obtain ⟨b,there,min⟩ := fragmentLeastNumber hM D ⟨c,(diff _).mpr ⟨m,field,no⟩⟩
  obtain ⟨k,fb,nb⟩ := (diff b).mp there
  apply nb
  rcases ar.parse k b fb with base|⟨j,low,pr⟩|⟨x,y,xb,yb,fx,fy,sum⟩
  · obtain ⟨X,sx⟩ := slice hM U k
    exact (sx b).mp ((st k X).1 sx b ((operator_read' ..).mpr (.inl base)))
  · exact levels hM st low b (principal j b pr)
  · have sub z (zb : below z b) (fz : Field P k z) : column U k z := by
      by_contra absent
      exact min z zb ((diff z).mpr ⟨k,fz,absent⟩)
    exact add k x y b sum (sub x xb fx) (sub y yb fy)

/-- The genuine higher-type obligations left by this term-side reduction
are precisely the indicated principal and sum closure implications for U.
There is no assumption that the comparison graph is a well-order. -/
theorem minimum (hM : Theory.Models M (theory (n+2))) (P R : Real M)
    (ar : ArithmeticData P R)
    (algebra : ∀U, (∀ i X, Stage (operatorFor true) P i U X) →
      (∀ j c, Principal P j c → column U j c) ∧
      (∀ m x y c, Add P x y c → column U m x → column U m y → column U m c))
    (B : Real M) (occupied : ∃ x, member x B) :
    ∃ b, member b B ∧ ∀ a, edge R a b → ¬member a B := by
  obtain ⟨U,st⟩ := hierarchy hM (operatorFor true) (operator_ar' true) P (mono' true P) (earlier' true P)
  obtain ⟨pr,add⟩ := algebra U st
  have contains := coverage hM ar st pr add
  by_contra no
  push Not at no
  obtain ⟨c,cb⟩ := occupied
  obtain ⟨b,bc,bb⟩ := no c cb
  obtain ⟨i,fi⟩ := ar.bounded c b bc
  have parameter c m (dom : Dom P c m) b (lt : edge R b c) : ∃z d, column U m z ∧ Graft P c z d ∧ dominates R b d := by
    obtain ⟨z,d,fz,gr,dm⟩ := ar.parameter c m dom b lt
    exact Exists.intro z (Exists.intro d (And.intro (contains m z fz) (And.intro gr dm)))
  exact avoids_of_parameters true hM P R U B ar.base ar.ordinary parameter st no i c (contains i c fi) b bc bb

end BuchholzTerm

end Wset
end BMSBounds.IteratedAccessible

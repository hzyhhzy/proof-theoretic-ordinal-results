import FragmentLower
import CodedModel

/-! Inner models obtained by restricting the class of reals. The original
    number domain, including its nonstandard elements, is preserved literally;
    no enumerating real for the inner domain is required. -/
namespace BMSBounds.RealSubmodel

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open Item1StructuralExample (SortName)
open DiagramFormula (N S NT)
private abbrev SetTerm := DiagramFormula.ST
open DiagramColumns (Num Real member)

abbrev Model := Structure.{0,0,0,0} sig
variable {M : Model}

structure Family (M : Model) where
  belongs : Real M → Prop
  inhabited : ∃ P, belongs P

def model (C : Family M) : Model where
  Carrier
    | .num => Num M
    | .set => {P : Real M // C.belongs P}
  nonempty
    | .num => M.nonempty N
    | .set => C.inhabited.elim (fun x h => ⟨⟨x,h⟩⟩)
  funcInterp
    | .zero, .nil => DiagramColumns.zero M
    | .succ, .cons x .nil => DiagramColumns.succ x
    | .add, .cons x (.cons y .nil) => M.funcInterp .add (.cons x (.cons y .nil))
    | .mul, .cons x (.cons y .nil) => M.funcInterp .mul (.cons x (.cons y .nil))
  relInterp | (), .cons x (.cons P .nil) => member x P.val

def incl (C : Family M) : (s : SortName) → (model C).Carrier s → M.Carrier s
  | .num => id
  | .set => Subtype.val

def liftEnv (C : Family M) (e : Env (model C) B F) : Env M B F where
  boundVal {s} i := incl C s (e.boundVal i)
  freeVal {s} i := incl C s (e.freeVal i)

theorem lift_push (C : Family M) (e : Env (model C) B F) {s} (x : (model C).Carrier s) :
    liftEnv C (e.pushBound x) = (liftEnv C e).pushBound (incl C s x) := by
  apply Env.ext
  · intro _ i; cases i <;> rfl
  · intro _ _; rfl

private theorem terms (C : Family M) (e : Env (model C) B F) :
    {s : SortName} → (a : Term sig B F s) → a.eval (liftEnv C e) = incl C s (a.eval e)
  | _, .bvar _ => rfl
  | _, .fvar _ => rfl
  | _, .app Func.zero .nil => rfl
  | _, .app Func.succ (.cons x .nil) => congrArg DiagramColumns.succ (terms C e x)
  | _, .app Func.add (.cons x (.cons y .nil)) =>
    congrArg₂ (fun l r => M.funcInterp .add (.cons l (.cons r .nil))) (terms C e x) (terms C e y)
  | _, .app Func.mul (.cons x (.cons y .nil)) =>
    congrArg₂ (fun l r => M.funcInterp .mul (.cons l (.cons r .nil))) (terms C e x) (terms C e y)

private theorem atomic_rel (C : Family M) (e : Env (model C) B F) :
    (ts : Arguments sig B F [N,S]) →
      (Formula.rel () ts).satisfies (liftEnv C e) ↔ (Formula.rel () ts).satisfies e
  | .cons x (.cons P .nil) => by
    change member (x.eval _) (P.eval _) ↔ _
    rw [terms C e x,terms C e P]; rfl

private theorem atomic_eq (C : Family M) (e : Env (model C) B F) {s} (x y : Term sig B F s) :
    (Formula.equal x y).satisfies (liftEnv C e) ↔ (Formula.equal x y).satisfies e := by
  change x.eval _=y.eval _ ↔ _
  rw [terms C e x,terms C e y]
  cases s with
  | num => rfl
  | set => exact Subtype.val_injective.eq_iff

theorem arithmetic (C : Family M) (a : Formula sig B F) (ok : ArithMatrix a) (e : Env (model C) B F) :
    a.satisfies (liftEnv C e) ↔ a.satisfies e := by
  induction a with
  | truth | falsum => rfl
  | rel r ts => cases r; exact atomic_rel C e ts
  | equal => exact atomic_eq ..
  | neg _ ih => exact not_congr (ih ok e)
  | conj _ _ h k => exact and_congr (h ok.1 e) (k ok.2 e)
  | disj _ _ h k => exact or_congr (h ok.1 e) (k ok.2 e)
  | imp _ _ h k => exact imp_congr (h ok.1 e) (k ok.2 e)
  | iff _ _ h k => exact iff_congr (h ok.1 e) (k ok.2 e)
  | forallE s a ih | existsE s a ih =>
    cases s with
    | set => cases ok.1
    | num =>
      have per (x : (model C).Carrier N) := ih ok.2 (e.pushBound (sort:=N) x)
      simp only [lift_push] at per
      first | exact forall_congr' per | exact exists_congr per

/-- Plug in the real under test and the fixed real generating the inner class. -/
private def classAt (classDef : OpenFormula sig [S,S]) (X A : SetTerm B F) : Formula sig B F :=
  classDef.substitute (show Substitution sig [] [S,S] B F from .map (fun i => nomatch i)
    (fun i => match i with | .here => X | .there .here => A))

private theorem class_read (q : OpenFormula sig [S,S]) (X A : SetTerm B F) (η : Env M B F) :
    (classAt q X A).satisfies η ↔ q.satisfies ((Env.empty (M:=M)).pushFree (sort:=S) (A.eval η) |>.pushFree (sort:=S) (X.eval η)) := by
  rw [classAt,Formula.satisfies_substitute]
  apply Iff.of_eq; apply congrArg q.satisfies
  apply Env.ext
  · intro s i; cases i
  · intro s i; cases i with
    | here => rfl
    | there i => cases i with | here => rfl | there j => cases j

/-- Relativize every second-order quantifier to a class definable from a real.
    Both the class predicate and the relativized formula may be projective. -/
def relativize (q : OpenFormula sig [S,S]) : (a : Formula sig B F) → SetTerm B F → Formula sig B F
  | .truth, _ => .truth
  | .falsum, _ => .falsum
  | .rel r t, _ => .rel r t
  | .equal x y, _ => .equal x y
  | .neg a, A => .neg (relativize q a A)
  | .conj a b, A => .conj (relativize q a A) (relativize q b A)
  | .disj a b, A => .disj (relativize q a A) (relativize q b A)
  | .imp a b, A => .imp (relativize q a A) (relativize q b A)
  | .iff a b, A => .iff (relativize q a A) (relativize q b A)
  | .forallE .num a, A => .forallE N (relativize q a (A.weakenBound N))
  | .existsE .num a, A => .existsE N (relativize q a (A.weakenBound N))
  | .forallE .set a, A => .forallE S (.imp (classAt q (.bvar .here) (A.weakenBound S)) (relativize q a (A.weakenBound S)))
  | .existsE .set a, A => .existsE S (.conj (classAt q (.bvar .here) (A.weakenBound S)) (relativize q a (A.weakenBound S)))

theorem relativize_correct (C : Family M) (q : OpenFormula sig [S,S]) (a : Formula sig B F)
    (e : Env (model C) B F) (A : SetTerm B F)
    (defines : ∀ P : Real M, q.satisfies ((Env.empty (M:=M)).pushFree (sort:=S) (A.eval (liftEnv C e)) |>.pushFree (sort:=S) P) ↔ C.belongs P) :
    (relativize q a A).satisfies (liftEnv C e) ↔ a.satisfies e := by
  induction a with
  | truth | falsum => rfl
  | rel r ts => cases r; exact atomic_rel C e ts
  | equal => exact atomic_eq ..
  | neg _ ih => exact not_congr (ih _ _ defines)
  | conj _ _ h k => exact and_congr (h _ _ defines) (k _ _ defines)
  | disj _ _ h k => exact or_congr (h _ _ defines) (k _ _ defines)
  | imp _ _ h k => exact imp_congr (h _ _ defines) (k _ _ defines)
  | iff _ _ h k => exact iff_congr (h _ _ defines) (k _ _ defines)
  | forallE s a ih | existsE s a ih =>
    have per (x : (model C).Carrier s) := ih (e.pushBound x) (A.weakenBound s) (by simpa only [lift_push,Term.eval_weakenBound] using defines)
    simp only [lift_push] at per
    cases s with
    | num => first | exact forall_congr' per | exact exists_congr per
    | set =>
      have clas (x : Real M) : (classAt q (.bvar .here) (A.weakenBound S)).satisfies ((liftEnv C e).pushBound x) ↔ C.belongs x := by
        rw [class_read,Term.eval_weakenBound]
        change q.satisfies ((Env.empty (M:=M)).pushFree (sort:=S) (A.eval (liftEnv C e)) |>.pushFree (sort:=S) x) ↔ _
        exact defines x
      first
      | exact ⟨fun h (x : {X // C.belongs X}) => (per x).mp (h x.1 ((clas _).mpr x.2)),
          fun h x hx => (per ⟨x,(clas _).mp hx⟩).mpr (h _)⟩
      | exact ⟨fun ⟨x,hx,body⟩ => ⟨⟨x,(clas _).mp hx⟩,(per _).mp body⟩,
          fun ⟨x,hx⟩ => ⟨x.1,(clas _).mpr x.2,(per x).mpr hx⟩⟩

def BetaOne (C : Family M) : Prop := ∀ {B F} (a : Formula sig B F), Prefix true 1 a →
  ∀ e : Env (model C) B F, a.satisfies e → a.satisfies (liftEnv C e)

theorem chart (C : Family M) (abs : BetaOne C) (inner : FixedWidthDiagramChart h t (model C)) :
    FixedWidthDiagramChart h t M := by
  obtain ⟨field,order,ranking,good⟩ := (finiteChartWitnesses h t _).mp ((finiteChartSentence_read h t _).mpr inner)
  apply (finiteChartSentence_read h t _).mp
  apply (finiteChartWitnesses h t _).mpr
  refine ⟨field.val,order.val,ranking.val,?_⟩
  let e := (((Env.empty (M:=model C)).pushBound (sort:=S) field).pushBound (sort:=S) order).pushBound (sort:=S) ranking
  have up := abs _ (finiteChartTail_pi11 h t) e good
  have base : liftEnv C Env.empty = Env.empty := Env.ext (fun i => nomatch i) (fun i => nomatch i)
  simpa only [e,lift_push,base,incl] using up


theorem chart_of_full_inner (C : Family M) (abs : BetaOne C) (full : Theory.Models (model C) Z2) (h t : Nat) :
    FixedWidthDiagramChart h t M := chart C abs (fixedWidthDiagramChart_z2 h t _ full)

open CertifiedPresentation (Binary Rel)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open Item1IntrinsicSevenChallenger (sentence)

private theorem rel_read (C : Family M) (w : Binary) (ar : Arithmetic w) (x y : Num M) :
    Rel (M:=M) w x y ↔ Rel (M:=model C) w x y := by
  let e := ((Env.empty (M:=model C)).pushFree (sort:=N) (show (model C).Carrier N from y)).pushFree (sort:=N) (show (model C).Carrier N from x)
  have a := arithmetic C w (arithmeticWithParameters _ ar) e
  have env : liftEnv C e = ((Env.empty (M:=M)).pushFree (sort:=N) y).pushFree (sort:=N) x := by
    apply Env.ext
    · intro s i; cases i
    · intro s i; cases i with
      | here => rfl
      | there i => cases i with | here => rfl | there j => cases j
  rw [env] at a; exact a

/-- To transfer a well-order proof it suffices to keep the proposed
    counterexample real. A different inner domain may be used for each real. -/
theorem minimum_of_local_domains (w : Binary) (ar : Arithmetic w)
    (localDomains : ∀ P : Real M, ∃ C : Family M, C.belongs P ∧ (sentence w).TrueIn (model C)) :
    (sentence w).TrueIn M := by
  apply (Item1CounterexampleSource.satisfies_iff_minimumSentence language.toMembership _ M).mp
  apply (Item1CounterexampleSource.satisfies_iff_minimal language.toMembership _ M).mpr
  intro P nonempty
  obtain ⟨C,contains,inner⟩ := localDomains P
  have min := (Item1CounterexampleSource.satisfies_iff_minimal language.toMembership _ (model C)).mp
    ((Item1CounterexampleSource.satisfies_iff_minimumSentence language.toMembership _ (model C)).mpr inner)
  obtain ⟨x,xp,small⟩ := min (⟨P,contains⟩ : Real (model C)) nonempty
  exact ⟨x,xp,fun y yx => small y ((rel_read C w ar y x).mp yx)⟩

noncomputable def transfer_derivation {n : Nat} (w : Binary) (ar : Arithmetic w)
    (localDomains : ∀ M : Model, Theory.Models M (theory n) → ∀ P : Real M,
      ∃ C : Family M, C.belongs P ∧ (sentence w).TrueIn (model C)) :
    HilbertDerivation (theory n) [] (sentence w) :=
  fragmentDerive (fun M hM => minimum_of_local_domains w ar (localDomains M hM))



/-- For each tested real, even an arithmetical-comprehension inner model
    suffices if it contains that real and a chart for this diagonal.
    No agreement on external set quantifiers is assumed. -/
theorem rowLimit_of_local_charts {n h : Nat}
    (localCharts : ∀ t (M : Model), Theory.Models M (theory n) → ∀ P : Real M,
      ∃ C : Family M, C.belongs P ∧ Theory.Models (model C) (theory 0) ∧ FixedWidthDiagramChart h t (model C)) :
    rowLimit h ≤ pto n := by
  rw [rowLimit_eq_iSup_diagonal]
  apply Ordinal.iSup_le
  intro t
  apply Order.succ_le_iff.mpr
  let g : Sentence sig := .conj numericalDiagramFacts (widthGuard h t)
  have ga : Arithmetic g := ⟨facts_arith,widthGuard_arithmetic ..⟩
  apply diagonalRank_lt_of_guard g ga ⟨facts_std,widthGuard_standard ..⟩
  intro M hM hg
  apply minimum_of_local_domains _ (cutFormula_arithmetic _ _ (CertifiedPresentation.Raw.arithmetic h))
  intro P
  obtain ⟨C,belongs,hN,inner⟩ := localCharts t M hM P
  refine ⟨C,belongs,?_⟩
  have env : liftEnv C Env.empty = Env.empty := Env.ext (fun i => nomatch i) (fun i => nomatch i)
  change g.satisfies (Env.empty (M:=M)) at hg
  have guardN := (arithmetic C g (arithmeticWithParameters _ ga) Env.empty).mp (by simpa only [env] using hg)
  exact cutMinimumFromRoot hN (rowActive h)
    (rowStep h) (diagonalCode h t) (CertifiedPresentation.Raw.arithmetic h)
    (fixedDiagramToRoot hN ((facts_read _).mp guardN.1) guardN.2 inner)


/-- Relativizing the ambient real sort leaves *all* truth in any fixed
    represented code unchanged, regardless of the strength of its formula. -/
theorem coded_truth (C : Family M) (b : Real (model C)) (q : Sentence sig) :
    q.TrueIn (CodedModel.model (M:=model C) b) ↔ q.TrueIn (CodedModel.model (M:=M) b.val) := by
  rw [← CodedModel.sentence_read,← CodedModel.sentence_read]
  let e := (Env.empty (M:=model C)).pushFree (sort:=S) b
  have ar : ArithMatrix (CodedModel.sentence q) := CodedModel.arithmetic ..
  have same := arithmetic C (CodedModel.sentence q) ar e
  have fix : liftEnv C e = (Env.empty (M:=M)).pushFree (sort:=S) b.val := by
    apply Env.ext
    · intro s i; cases i
    · intro s i; cases i with | here => rfl | there j => cases j
  rw [fix] at same
  exact same.symm

#print axioms coded_truth
#print axioms rowLimit_of_local_charts
#print axioms transfer_derivation
#print axioms relativize_correct
#print axioms chart
end BMSBounds.RealSubmodel

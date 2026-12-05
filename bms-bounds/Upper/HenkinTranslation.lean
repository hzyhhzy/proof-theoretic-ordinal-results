import HenkinColumns

/-! Correctness of `ColumnMatrix.translate` with a Henkin set domain.
Only the membership law for the supplied column projections is used. -/
namespace BMSBounds.HenkinTranslation

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Item1StructuralExample (SortName)
open BM4UpperIntrinsicQuantified (N S)
open HenkinGates (D Sets mem)
open ColumnMatrix (SetMap Value Translation)

variable {I : Structure.{0,0,0,0} sig}

def setValue (cols : HenkinColumns.Columns I) (η : Env I C G) (s : SetMap C G) : Sets I :=
  match s.column with
  | none => s.name.eval η
  | some j => cols.slice (s.name.eval η) j

def value (cols : HenkinColumns.Columns I) (η : Env I C G) : {s : SortName} → Value C G s → I.Carrier s
  | .num, v => v.eval η
  | .set, v => setValue cols η v

def readEnv (cols : HenkinColumns.Columns I) (σ : Translation B F C G) (η : Env I C G) : Env I B F where
  boundVal v := value cols η (σ.bound v)
  freeVal v := value cols η (σ.free v)

theorem value_weakenBound (cols : HenkinColumns.Columns I) (η : Env I C G) {i : SortName} (x : I.Carrier i)
    {s : SortName} (v : Value C G s) :
    value cols (η.pushBound x) (Value.weakenBound i v) = value cols η v := by
  cases s with
  | num => exact Term.eval_weakenBound η x v
  | set =>
    obtain ⟨a,c⟩ := v
    cases c <;> simp only [value,Value.weakenBound,setValue,Term.eval_weakenBound]

theorem value_weakenFree (cols : HenkinColumns.Columns I) (η : Env I C G) {i : SortName} (x : I.Carrier i)
    {s : SortName} (v : Value C G s) :
    value cols (η.pushFree x) (Value.weakenFree i v) = value cols η v := by
  cases s with
  | num => exact Term.eval_weakenFree η x v
  | set =>
    obtain ⟨a,c⟩ := v
    cases c <;> simp only [value,Value.weakenFree,setValue,Term.eval_weakenFree]

theorem readEnv_liftNum (cols : HenkinColumns.Columns I) (σ : Translation B F C G) (η : Env I C G) (x : D I) :
    readEnv cols (ColumnMatrix.liftNum σ) (η.pushBound x) = (readEnv cols σ η).pushBound x := by
  apply Env.ext
  · intro s v
    cases v with
    | here => rfl
    | there w => exact value_weakenBound cols η (i := N) x _
  · intro s v
    exact value_weakenBound cols η (i := N) x _

theorem term_read (cols : HenkinColumns.Columns I) (σ : Translation B F C G) (η : Env I C G) :
    {s : SortName} → (a : Term sig B F s) → value cols η (ColumnMatrix.term σ a) = a.eval (readEnv cols σ η)
  | _, .bvar _ => rfl
  | _, .fvar _ => rfl
  | _, .app Func.zero .nil => rfl
  | _, .app Func.succ (.cons a .nil) =>
    congrArg (fun x => I.funcInterp .succ (.cons x .nil)) (term_read cols σ η a)
  | _, .app Func.add (.cons a (.cons b .nil)) =>
    congrArg₂ (fun x y => I.funcInterp .add (.cons x (.cons y .nil))) (term_read cols σ η a) (term_read cols σ η b)
  | _, .app Func.mul (.cons a (.cons b .nil)) =>
    congrArg₂ (fun x y => I.funcInterp .mul (.cons x (.cons y .nil))) (term_read cols σ η a) (term_read cols σ η b)

theorem member_read (cols : HenkinColumns.Columns I) (t : Term sig C G N) (s : SetMap C G) (η : Env I C G) :
    (ColumnMatrix.member t s).satisfies η ↔ mem I (setValue cols η s) (t.eval η) := by
  obtain ⟨a,c⟩ := s
  cases c with
  | none => rfl
  | some j =>
    change mem I (a.eval η) ((ColumnMatrix.codeTerm j t).eval η) ↔ mem I (cols.slice (a.eval η) j) (t.eval η)
    rw [HenkinColumns.code_read]
    exact (cols.reads _ _ _).symm

private theorem rel_read (cols : HenkinColumns.Columns I) (σ : Translation B F C G) (η : Env I C G) :
    (ts : Arguments sig B F [N,S]) → (ColumnMatrix.translate σ (.rel () ts)).satisfies η ↔
      (Formula.rel (σ := sig) () ts).satisfies (readEnv cols σ η)
  | .cons n (.cons a .nil) => by
    apply (member_read cols _ _ _).trans
    change mem I (value cols η (ColumnMatrix.term σ a)) (value cols η (ColumnMatrix.term σ n)) ↔ _
    rw [term_read,term_read]; rfl

/-- Evaluation of the original syntax after reading its column parameters. -/
theorem translate_read (cols : HenkinColumns.Columns I) (σ : Translation B F C G)
    (a : Formula sig B F) (h : ArithMatrix a) (η : Env I C G) :
    (ColumnMatrix.translate σ a).satisfies η ↔ a.satisfies (readEnv cols σ η) := by
  induction a generalizing C with
  | truth | falsum => rfl
  | rel r ts => cases r; exact rel_read cols σ η ts
  | @equal _ _ s l r =>
    cases s with
    | set => cases h
    | num =>
      change value cols η (ColumnMatrix.term σ l) = value cols η (ColumnMatrix.term σ r) ↔ _
      rw [term_read,term_read]; rfl
  | neg a ih => exact not_congr (ih _ h _)
  | conj a b ih jh => exact and_congr (ih _ h.1 _) (jh _ h.2 _)
  | disj a b ih jh => exact or_congr (ih _ h.1 _) (jh _ h.2 _)
  | imp a b ih jh => exact imp_congr (ih _ h.1 _) (jh _ h.2 _)
  | iff a b ih jh => exact iff_congr (ih _ h.1 _) (jh _ h.2 _)
  | forallE s a ih | existsE s a ih =>
    cases s with
    | set => cases h.1
    | num => simp only [ColumnMatrix.translate,Formula.satisfies,ih _ h.2 _,readEnv_liftNum]

end BMSBounds.HenkinTranslation

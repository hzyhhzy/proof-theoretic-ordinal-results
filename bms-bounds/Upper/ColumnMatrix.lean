import ProjectiveBlocks

/-! Replace each free or bound set parameter of an arithmetic matrix with
    a target set or one of its disjoint columns. The column address is a
    term of the original arithmetic language, without new function symbols. -/
namespace BMSBounds.ColumnMatrix

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Item1StructuralExample (SortName)
private abbrev N := SortName.num
private abbrev S := SortName.set

def code (j x : Nat) : Nat := (j + x) * (j + x) + j

private theorem code_lt {i x j y : Nat} (h : i+x < j+y) : code i x < code j y := by
  have lower : (i+x+1)*(i+x+1) ≤ (j+y)*(j+y) := Nat.mul_le_mul (by omega) (by omega)
  unfold code
  have first : (i+x)*(i+x)+i < (i+x+1)*(i+x+1) := by
    rw [Nat.mul_succ, Nat.succ_mul]
    omega
  omega

theorem code_inj {i x j y : Nat} (h : code i x = code j y) : i=j ∧ x=y := by
  have same : i+x = j+y := by
    rcases lt_trichotomy (i+x) (j+y) with lt | eq | gt
    · exact False.elim ((code_lt lt).ne h)
    · exact eq
    · exact False.elim ((code_lt gt).ne h.symm)
  unfold code at h
  rw [same] at h
  omega

def slice (X : Nat → Prop) (j : Nat) (x : Nat) : Prop := X (code j x)

def pack {k : Nat} (cols : Fin k → Nat → Prop) (z : Nat) : Prop :=
  ∃ (j : Fin k) (x : Nat), code j.val x = z ∧ cols j x

@[simp] theorem slice_pack {k : Nat} (cols : Fin k → Nat → Prop) (j : Fin k) :
    slice (pack cols) j.val = cols j := by
  funext x
  apply propext
  constructor
  · rintro ⟨i,y,eq,found⟩
    obtain ⟨ij,rfl⟩ := code_inj eq
    exact (Fin.ext ij) ▸ found
  · exact fun h => ⟨j,x,rfl,h⟩

structure SetMap (C G : SortContext sig) where
  name : Term sig C G S
  column : Option Nat

def SetMap.read (a : SetMap C G) (η : Env fullModel C G) : Nat → Prop :=
  match a.column with
  | none => a.name.eval η
  | some j => slice (a.name.eval η) j

def Value (C G : SortContext sig) : SortName → Type
  | .num => Term sig C G N
  | .set => SetMap C G

structure Translation (B F C G : SortContext sig) where
  bound : {s : SortName} → Variable B s → Value C G s
  free : {s : SortName} → Variable F s → Value C G s

def Value.read (η : Env fullModel C G) : {s : SortName} → Value C G s → fullModel.Carrier s
  | .num, a => a.eval η
  | .set, a => SetMap.read a η

def readEnv (σ : Translation B F C G) (η : Env fullModel C G) : Env fullModel B F where
  boundVal v := Value.read η (σ.bound v)
  freeVal v := Value.read η (σ.free v)

def Value.weakenBound (i : SortName) : {s : SortName} → Value C G s → Value (i :: C) G s
  | .num, a => Term.weakenBound (σ := sig) i (show Term sig C G N from a)
  | .set, a => ⟨a.name.weakenBound i, a.column⟩

def Value.weakenFree (i : SortName) : {s : SortName} → Value C G s → Value C (i :: G) s
  | .num, a => Term.weakenFree (σ := sig) i (show Term sig C G N from a)
  | .set, a => ⟨a.name.weakenFree i, a.column⟩

theorem Value.read_weakenBound (η : Env fullModel C G) {i : SortName} (x : fullModel.Carrier i)
    {s : SortName} (v : Value C G s) :
    Value.read (η.pushBound x) (Value.weakenBound i v) = Value.read η v := by
  cases s with
  | num => exact Term.eval_weakenBound η x v
  | set =>
    obtain ⟨a,c⟩ := v
    cases c <;> simp only [Value.read, Value.weakenBound, SetMap.read, Term.eval_weakenBound]

theorem Value.read_weakenFree (η : Env fullModel C G) {i : SortName} (x : fullModel.Carrier i)
    {s : SortName} (v : Value C G s) :
    Value.read (η.pushFree x) (Value.weakenFree i v) = Value.read η v := by
  cases s with
  | num => exact Term.eval_weakenFree η x v
  | set =>
    obtain ⟨a,c⟩ := v
    cases c <;> simp only [Value.read, Value.weakenFree, SetMap.read, Term.eval_weakenFree]

def liftNum (σ : Translation B F C G) : Translation (N :: B) F (N :: C) G where
  bound := fun {_} v => match v with
    | .here => Term.bvar .here
    | .there w => Value.weakenBound N (σ.bound w)
  free v := Value.weakenBound N (σ.free v)

theorem readEnv_liftNum (σ : Translation B F C G) (η : Env fullModel C G) (n : Nat) :
    readEnv (liftNum σ) (η.pushBound n) = (readEnv σ η).pushBound n := by
  apply Env.ext
  · intro s v
    cases v with
    | here => rfl
    | there w => exact Value.read_weakenBound η (i := N) n _
  · intro s v
    exact Value.read_weakenBound η (i := N) n _

private abbrev Num (C G : SortContext sig) := Term sig C G N
def numeral : Nat → Num C G
  | 0 => Term.app (σ := sig) .zero .nil
  | n+1 => Term.app (σ := sig) .succ (.cons (numeral n) .nil)
private def add (a b : Num C G) : Num C G := Term.app (σ := sig) .add (.cons a (.cons b .nil))
private def mul (a b : Num C G) : Num C G := Term.app (σ := sig) .mul (.cons a (.cons b .nil))

def codeTerm (j : Nat) (x : Num C G) : Num C G :=
  let sum := add (numeral j) x
  add (mul sum sum) (numeral j)

private theorem eval_numeral (η : Env fullModel C G) (n : Nat) : (numeral n).eval η = n := by
  induction n with
  | zero => rfl
  | succ n ih => change (numeral n).eval η + 1 = n+1; rw [ih]

@[simp] theorem eval_codeTerm (η : Env fullModel C G) (j : Nat) (x : Num C G) :
    (codeTerm j x).eval η = code j (x.eval η) := by
  change ((numeral j).eval η + x.eval η) * ((numeral j).eval η + x.eval η) + (numeral j).eval η = _
  rw [eval_numeral]; rfl

def term (σ : Translation B F C G) : {s : SortName} → Term sig B F s → Value C G s
  | _, .bvar v => σ.bound v
  | _, .fvar v => σ.free v
  | _, .app Func.zero .nil => Term.app (σ := sig) .zero .nil
  | _, .app Func.succ (.cons a .nil) => Term.app (σ := sig) .succ (.cons (term σ a) .nil)
  | _, .app Func.add (.cons a (.cons b .nil)) => add (term σ a) (term σ b)
  | _, .app Func.mul (.cons a (.cons b .nil)) => mul (term σ a) (term σ b)

theorem read_term (σ : Translation B F C G) (η : Env fullModel C G) :
    {s : SortName} → (a : Term sig B F s) → Value.read η (term σ a) = a.eval (readEnv σ η)
  | _, .bvar _ => rfl
  | _, .fvar _ => rfl
  | _, .app Func.zero .nil => rfl
  | _, .app Func.succ (.cons a .nil) => congrArg Nat.succ (read_term σ η a)
  | _, .app Func.add (.cons a (.cons b .nil)) => congrArg₂ Nat.add (read_term σ η a) (read_term σ η b)
  | _, .app Func.mul (.cons a (.cons b .nil)) => congrArg₂ Nat.mul (read_term σ η a) (read_term σ η b)

def member (t : Num C G) (a : SetMap C G) : Formula sig C G :=
  Formula.rel () (.cons (a.column.elim t (fun j => codeTerm j t)) (.cons a.name .nil))

private theorem member_correct (t : Num C G) (a : SetMap C G) (η : Env fullModel C G) :
    (member t a).satisfies η ↔ a.read η (t.eval η) := by
  obtain ⟨set, col⟩ := a
  cases col with
  | none => rfl
  | some j =>
    change set.eval η ((codeTerm j t).eval η) ↔ _
    rw [eval_codeTerm]; rfl

def translate (σ : Translation B F C G) : Formula sig B F → Formula sig C G
  | .falsum => .falsum
  | .truth => .truth
  | .rel () (.cons n (.cons a .nil)) => member (term σ n) (term σ a)
  | .equal (sort := .num) a b => .equal (term σ a) (term σ b)
  | .equal (sort := .set) _ _ => .falsum
  | .neg a => .neg (translate σ a)
  | .conj a b => .conj (translate σ a) (translate σ b)
  | .disj a b => .disj (translate σ a) (translate σ b)
  | .imp a b => .imp (translate σ a) (translate σ b)
  | .iff a b => .iff (translate σ a) (translate σ b)
  | .forallE .num a => .forallE .num (translate (liftNum σ) a)
  | .existsE .num a => .existsE .num (translate (liftNum σ) a)
  | .forallE .set _ | .existsE .set _ => .falsum

private theorem rel_arith (σ : Translation B F C G) :
    (ts : Arguments sig B F [N,S]) → ArithMatrix (translate σ (.rel () ts))
  | .cons _ (.cons _ .nil) => trivial

theorem preserves_arith (σ : Translation B F C G) (a : Formula sig B F) (h : ArithMatrix a) :
    ArithMatrix (translate σ a) := by
  induction a generalizing C with
  | truth | falsum => trivial
  | rel r ts => cases r; exact rel_arith σ ts
  | @equal _ _ s l r => cases s with | num => rfl | set => cases h
  | neg a ih => exact ih _ h
  | conj a b ih jh | disj a b ih jh | imp a b ih jh | iff a b ih jh =>
    exact ⟨ih _ h.1,jh _ h.2⟩
  | forallE s a ih | existsE s a ih =>
    cases s with
    | num => exact ⟨rfl, ih _ h.2⟩
    | set => cases h.1

private theorem rel_correct (σ : Translation B F C G) (η : Env fullModel C G) :
    (ts : Arguments sig B F [N,S]) →
      (translate σ (.rel () ts)).satisfies η ↔ (Formula.rel (σ := sig) () ts).satisfies (readEnv σ η)
  | .cons n (.cons a .nil) => by
    apply (member_correct _ _ _).trans
    change Value.read η (term σ a) (Value.read η (term σ n)) ↔ _
    rw [read_term,read_term]; rfl

theorem satisfies_translate (σ : Translation B F C G) (a : Formula sig B F) (h : ArithMatrix a)
    (η : Env fullModel C G) : (translate σ a).satisfies η ↔ a.satisfies (readEnv σ η) := by
  induction a generalizing C with
  | truth | falsum => rfl
  | rel r ts => cases r; exact rel_correct σ η ts
  | @equal _ _ s l r =>
    cases s with
    | set => cases h
    | num =>
      change Value.read η (term σ l) = Value.read η (term σ r) ↔ _
      rw [read_term,read_term]; rfl
  | neg a ih => exact not_congr (ih _ h _)
  | conj a b ih jh => exact and_congr (ih _ h.1 _) (jh _ h.2 _)
  | disj a b ih jh => exact or_congr (ih _ h.1 _) (jh _ h.2 _)
  | imp a b ih jh => exact imp_congr (ih _ h.1 _) (jh _ h.2 _)
  | iff a b ih jh => exact iff_congr (ih _ h.1 _) (jh _ h.2 _)
  | forallE s a ih | existsE s a ih =>
    cases s with
    | set => cases h.1
    | num =>
      simp only [translate,Formula.satisfies,ih _ h.2 _,readEnv_liftNum]

#print axioms satisfies_translate

/-- Feed the column-substituted matrix directly to the innermost literal
    projective block. The one target bound set is the newly chosen block. -/
def lastBlock (σ : Translation B F [S] G) (a : Formula sig B F) (h : ArithMatrix a) :
    ProjectiveBlocks.Blocks G 1 :=
  .last (translate σ a) (preserves_arith σ a h)

theorem lastBlock_read [BM4Numeric.Palette] (σ : Translation B F [S] G)
    (a : Formula sig B F) (h : ArithMatrix a) (v : Assignment BM4Numeric.model G) :
    (lastBlock σ a h).read v ↔
      ∀ x : Nat → Prop, ¬ a.satisfies (readEnv σ (GateCompiler.sourceEnv v x)) := by
  apply forall_congr'
  intro x
  exact not_congr (satisfies_translate σ a h _)

section Machine
variable [BM4Numeric.Palette]
local notation "M" => BM4Numeric.model

/-- Direct machine call for the terminal block of a column-packed prefix. -/
def specializeLastBlock (σ : Translation B F [S] G) (a : Formula sig B F) (h : ArithMatrix a)
    (v : VariableSubstitution sig G D E) (η : Env M D E) (chosen : Nat → Prop) (wide : 2 ≤ V)
    (binder : Item1IntrinsicCode.Var Γ (BM4FixedCap.B ⟨2,((lastBlock σ a h).compile v).value η⟩))
    (next : ProjectiveBlocks.LeafContinuation (ProjectiveBlocks.leafSpec (translate σ a) v) η Γ chosen V d) :
    BM4FixedCap.Seq M V Γ (d+1+ProjectiveBlocks.leafSize (translate σ a)) :=
  ProjectiveBlocks.specializeLast _ (preserves_arith σ a h) v η chosen wide binder next

def introduceLastBlock (σ : Translation B F [S] G) (a : Formula sig B F) (h : ArithMatrix a)
    (v : VariableSubstitution sig G D E) (η : Env M D E) (wide : 3 ≤ V)
    (entries : ∀ p, BM4FixedCap.Seq M V
      (BM4UpperIntrinsicDescriptor.args (BM4FixedCap.B ⟨2,((lastBlock σ a h).compile v).value η⟩) p ++ Γ) d) :
    BM4FixedCap.Seq M V (BM4FixedCap.K ⟨2,((lastBlock σ a h).compile v).value η⟩ :: Γ) (d+1) :=
  ProjectiveBlocks.introduceLast _ (preserves_arith σ a h) v η wide entries

#print axioms specializeLastBlock
#print axioms introduceLastBlock
end Machine
end BMSBounds.ColumnMatrix

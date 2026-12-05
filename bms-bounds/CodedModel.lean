import Fragment

/-! A real enumerates the sets of a coded two-sorted structure. Its
    number domain is that of the ambient structure, even when nonstandard.
    Each fixed formula about the coded structure has an arithmetic
    translation with the enumeration as its only additional parameter. -/
namespace BMSBounds.CodedModel
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open Item1StructuralExample (SortName)
open DiagramFormula (N S NT)
open DiagramColumns (Num Real column columnAt)
abbrev Model := Structure.{0,0,0,0} sig
variable {M : Model}

def Columns (c : Real M) := { f : Num M → Prop // ∃ i, column c i = f }

def atIndex (c : Real M) (i : Num M) : Columns c := ⟨column c i,i,rfl⟩

def model (c : Real M) : Model where
  Carrier
    | .num => Num M
    | .set => Columns c
  nonempty
    | .num => M.nonempty N
    | .set => ⟨atIndex c (DiagramColumns.zero M)⟩
  funcInterp
    | .zero, .nil => DiagramColumns.zero M
    | .succ, .cons x .nil => DiagramColumns.succ x
    | .add, .cons x (.cons y .nil) => M.funcInterp .add (.cons x (.cons y .nil))
    | .mul, .cons x (.cons y .nil) => M.funcInterp .mul (.cons x (.cons y .nil))
  relInterp
    | (), .cons x (.cons f .nil) => f.val x

def decode (c : Real M) : (s : SortName) → Num M → (model c).Carrier s
  | .num => id
  | .set => atIndex c

theorem onto (c : Real M) (s : SortName) : Function.Surjective (decode c s) := by
  cases s with
  | num => exact fun i => ⟨i,rfl⟩
  | set =>
    rintro ⟨f,i,rfl⟩
    exact ⟨i,rfl⟩

structure Names (B F C G : SortContext sig) where
  bound : {s : SortName} → Variable B s → NT C G
  free : {s : SortName} → Variable F s → NT C G

def Names.enter (p : Names B F C G) (s : SortName) : Names (s::B) F (N::C) G where
  bound := fun {_} i => match i with
    | .here => .bvar .here
    | .there j => (p.bound j).weakenBound N
  free i := (p.free i).weakenBound N

def env (c : Real M) (p : Names B F C G) (e : Env M C G) : Env (model c) B F where
  boundVal {s} i := decode c s ((p.bound i).eval e)
  freeVal {s} i := decode c s ((p.free i).eval e)

private theorem enter_env (p : Names B F C G) (e : Env M C G) (c : Real M) (s : SortName) (x : Num M) :
    env c (p.enter s) (e.pushBound x) = (env c p e).pushBound (decode c s x) := by
  apply Env.ext
  · intro _ i; cases i with
    | here => rfl
    | there i => exact congrArg (decode c _) (Term.eval_weakenBound e x (p.bound i))
  · intro _ i; exact congrArg (decode c _) (Term.eval_weakenBound e x (p.free i))

def term (p : Names B F C G) : {s : SortName} → Term sig B F s → NT C G
  | _, .bvar i => p.bound i
  | _, .fvar i => p.free i
  | _, .app Func.zero .nil => Term.app (σ := sig) Func.zero .nil
  | _, .app Func.succ (.cons x .nil) => Term.app (σ := sig) Func.succ (.cons (term p x) .nil)
  | _, .app Func.add (.cons x (.cons y .nil)) => Term.app (σ := sig) Func.add (.cons (term p x) (.cons (term p y) .nil))
  | _, .app Func.mul (.cons x (.cons y .nil)) => Term.app (σ := sig) Func.mul (.cons (term p x) (.cons (term p y) .nil))

private theorem term_read (c : Real M) (p : Names B F C G) (e : Env M C G) :
    {s : SortName} → (x : Term sig B F s) → decode c s ((term p x).eval e) = x.eval (env c p e)
  | _, .bvar _ => rfl
  | _, .fvar _ => rfl
  | _, .app Func.zero .nil => rfl
  | _, .app Func.succ (.cons x .nil) => congrArg DiagramColumns.succ (term_read c p e x)
  | _, .app Func.add (.cons x (.cons y .nil)) =>
    congrArg₂ (fun l r => M.funcInterp .add (.cons l (.cons r .nil))) (term_read c p e x) (term_read c p e y)
  | _, .app Func.mul (.cons x (.cons y .nil)) =>
    congrArg₂ (fun l r => M.funcInterp .mul (.cons l (.cons r .nil))) (term_read c p e x) (term_read c p e y)

private def setEq (c : DiagramFormula.ST C G) (i j : NT C G) : Formula sig C G :=
  .forallE N (.iff (columnAt (c.weakenBound N) (i.weakenBound N) (.bvar .here))
    (columnAt (c.weakenBound N) (j.weakenBound N) (.bvar .here)))

private theorem setEq_read (c : DiagramFormula.ST C G) (i j : NT C G) (e : Env M C G) :
    (setEq c i j).satisfies e ↔ atIndex (c.eval e) (i.eval e) = atIndex (c.eval e) (j.eval e) := by
  simp only [setEq,Formula.satisfies,DiagramColumns.column_read,Term.eval_weakenBound]
  exact ⟨fun h => Subtype.ext (funext fun x => propext (h x)),fun h x =>
    Iff.of_eq (congrFun (congrArg Subtype.val h) x)⟩

def formula : (a : Formula sig B F) → Names B F C G → DiagramFormula.ST C G → Formula sig C G
  | .truth, _, _ => .truth
  | .falsum, _, _ => .falsum
  | .rel () (.cons x (.cons X .nil)), p, c => columnAt c (term p X) (term p x)
  | .equal (sort := .num) x y, p, _ => .equal (term p x) (term p y)
  | .equal (sort := .set) x y, p, c => setEq c (term p x) (term p y)
  | .neg a, p, c => .neg (formula a p c)
  | .conj a b, p, c => .conj (formula a p c) (formula b p c)
  | .disj a b, p, c => .disj (formula a p c) (formula b p c)
  | .imp a b, p, c => .imp (formula a p c) (formula b p c)
  | .iff a b, p, c => .iff (formula a p c) (formula b p c)
  | .forallE s a, p, c => .forallE N (formula a (p.enter s) (c.weakenBound N))
  | .existsE s a, p, c => .existsE N (formula a (p.enter s) (c.weakenBound N))

theorem arithmetic (a : Formula sig B F) (p : Names B F C G) (c : DiagramFormula.ST C G) : ArithMatrix (formula a p c) := by
  induction a generalizing C G with
  | truth | falsum => trivial
  | rel r ts =>
    cases r
    have check : (xs : Arguments sig _ _ [N,S]) → ArithMatrix (formula (.rel () xs) p c)
      | .cons _ (.cons _ .nil) => trivial
    exact check ts
  | @equal _ _ s l r => cases s with | num => rfl | set => exact ⟨rfl,trivial,trivial⟩
  | neg _ ih => exact ih ..
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh => exact ⟨ih ..,jh ..⟩
  | forallE _ _ ih | existsE _ _ ih => exact ⟨rfl,ih ..⟩

private theorem correctAt (A : Real M) (a : Formula sig B F) (p : Names B F C G) (c : DiagramFormula.ST C G)
    (e : Env M C G) (code : c.eval e = A) : (formula a p c).satisfies e ↔ a.satisfies (env A p e) := by
  induction a generalizing C G with
  | truth | falsum => rfl
  | rel r ts =>
    cases r
    have atMem (x : NT _ _) (X : DiagramFormula.ST _ _) :
        (formula (.rel () (.cons x (.cons X .nil))) p c).satisfies e ↔
        (Formula.rel () (.cons x (.cons X .nil))).satisfies (env A p e) := by
      change column (c.eval e) ((term p X).eval e) ((term p x).eval e) ↔ (X.eval (env A p e)).val (x.eval (env A p e))
      rw [code,← term_read A p e x,← term_read A p e X]
      rfl
    have check : (xs : Arguments sig _ _ [N,S]) → (formula (.rel () xs) p c).satisfies e ↔
        (Formula.rel () xs).satisfies (env A p e)
      | .cons x (.cons X .nil) => atMem x X
    exact check ts
  | @equal _ _ s x y =>
    cases s with
    | num => exact Iff.of_eq (congrArg₂ Eq (term_read A p e x) (term_read A p e y))
    | set =>
      subst A
      exact (setEq_read ..).trans (Iff.of_eq (congrArg₂ Eq (term_read _ p e x) (term_read _ p e y)))
  | neg _ ih => exact not_congr (ih p c e code)
  | conj _ _ ih jh => exact and_congr (ih p c e code) (jh p c e code)
  | disj _ _ ih jh => exact or_congr (ih p c e code) (jh p c e code)
  | imp _ _ ih jh => exact imp_congr (ih p c e code) (jh p c e code)
  | iff _ _ ih jh => exact iff_congr (ih p c e code) (jh p c e code)
  | forallE s a ih | existsE s a ih =>
    have atNum (x : Num M) := ih (p.enter s) (c.weakenBound N) (e.pushBound x) ((Term.eval_weakenBound e x c).trans code)
    simp only [enter_env] at atNum
    first
    | exact (forall_congr' atNum).trans ((onto A s).forall (p := fun z => a.satisfies ((env A p e).pushBound z))).symm
    | exact (exists_congr atNum).trans ((onto A s).exists (p := fun z => a.satisfies ((env A p e).pushBound z))).symm

theorem correct (a : Formula sig B F) (p : Names B F C G) (c : DiagramFormula.ST C G) (e : Env M C G) :
    (formula a p c).satisfies e ↔ a.satisfies (env (c.eval e) p e) := correctAt _ a p c e rfl

def sentence (a : Sentence sig) : OpenFormula sig [S] :=
  formula a ⟨(fun i => nomatch i), (fun i => nomatch i)⟩ (.fvar .here)

theorem sentence_read (a : Sentence sig) (c : Real M) :
    (sentence a).satisfies ((Env.empty (M := M)).pushFree (sort := S) c) ↔ a.TrueIn (model c) :=
  (correct ..).trans (by apply Iff.of_eq; apply congrArg a.satisfies; exact Env.ext (fun v => nomatch v) (fun v => nomatch v))

#print axioms sentence_read
end BMSBounds.CodedModel

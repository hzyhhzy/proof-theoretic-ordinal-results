import FiniteExtraction
import ACA.Calculus

/-! Names expand to infinitary formulas. Each fixed name has uniformly
bounded finite depth and depends on finitely many numerical variables. -/

namespace BMSBounds.ACA
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open ProofSearch
open ArithmeticSearch (Address Atom numParam setParam)
open DeclarationSearch (Params)
open GateSaturation (Spec)
open Form
abbrev Val := ℕ → ℕ
def Agree (n : ℕ) (v w : Val) := ∀ i < n, v i = w i
def Local {A : Type} (p : Val → A) := ∃ n, ∀ v w, Agree n v w → p v = p w

theorem Agree.weaken {v w : Val} {n m : ℕ} (h : Agree n v w) (l : m ≤ n) : Agree m v w :=
  fun _ lt => h _ (lt.trans_le l)

theorem Local.const {A : Type} (a : A) : Local (fun _ => a) :=
  ⟨0,fun _ _ _ => rfl⟩

theorem Local.map {A B : Type} {f : Val → A} (p : Local f) (g : A → B) :
    Local (fun v => g (f v)) := by
  obtain ⟨n,h⟩ := p
  exact ⟨n,fun v w a => congrArg g (h v w a)⟩

theorem Local.both {A B C : Type} {f : Val → A} {g : Val → B}
    (p : Local f) (q : Local g) (h : A → B → C) :
    Local (fun v => h (f v) (g v)) := by
  obtain ⟨n,p⟩ := p
  obtain ⟨m,q⟩ := q
  exact ⟨max n m,fun v w a => congrArg₂ h (p v w (a.weaken (le_max_left ..)))
    (q v w (a.weaken (le_max_right ..)))⟩

theorem Local.fresh {A : Type} {f : Val → A} (p : Local f) :
    ∃ i, ∀ v x, f (Function.update v i x)=f v := by
  obtain ⟨i,h⟩ := p
  exact ⟨i,fun v x => h _ _ (fun j l => Function.update_of_ne l.ne ..)⟩

variable [ops : BM4Numeric.Palette]

theorem termLocal (a : NumericTerm) : Local (fun v => a.eval v) := by
  induction a with
  | var i => exact ⟨i+1,fun _ _ h => h _ (Nat.lt_succ_self _)⟩
  | numeral n => exact Local.const n
  | pair _ _ u v => exact u.both v ops.pairCode
  | apply k _ ih => exact ih.map (ops.applyIndex k)

variable {F : SortContext sig}

def value (p : Params F) (a : Address F) (v : Val) (x y : ℕ) :=
  (a.symbol p (.numeral x) (.numeral y)).eval v

theorem addressLocal (p : Params F) (a : Address F) : Local (value p a) := by
  induction a with
  | atNumber => exact Local.const (fun x _ => x)
  | witness => exact Local.const (fun _ y => y)
  | literal n => exact Local.const (fun _ _ => n)
  | param i => exact (termLocal (numParam p i)).map (fun n (_ _ : ℕ) => n)
  | pair _ _ l r => exact l.both r (fun f g x y => ops.pairCode (f x y) (g x y))
  | index k _ ih => exact ih.map (fun f x y => ops.applyIndex k (f x y))

theorem value_symbol (p : Params F) (a : Address F) (v : Val) (t u : NumericTerm) :
    (a.symbol p t u).eval v = value p a v (t.eval v) (u.eval v) := by
  induction a with
  | atNumber | witness | literal | param => rfl
  | pair _ _ l r => exact congrArg₂ ops.pairCode l r
  | index k _ ih => exact congrArg (ops.applyIndex k) ih

@[ext] structure Name where
  read : Val → ℕ → Form
  support : Local read
  depth : ∃ k, ∀ v x, Small k (read v x)

abbrev Names := ℕ → Name
def root : Name where
  read _ x := lit x true
  support := Local.const _
  depth := ⟨1,fun _ _ => trivial⟩

def atom (G : Names) (p : Params F) : Atom F → Val → ℕ → ℕ → Form
  | .equals l r, v, x, y => test (decide (value p l v x y = value p r v x y))
  | .bit i t, v, x, y => (G (setParam p i)).read v (value p t v x y)

theorem atomLocal (G : Names) (p : Params F) (a : Atom F) : Local (atom G p a) := by
  cases a with
  | equals l r =>
    exact (addressLocal p l).both (addressLocal p r)
      (fun f g x y => test (decide (f x y = g x y)))
  | bit i t =>
    exact (G (setParam p i)).support.both (addressLocal p t)
      (fun f g x y => f (g x y))

theorem atomDepth (G : Names) (p : Params F) (a : Atom F) :
    ∃ k, ∀ v x y, Small k (atom G p a v x y) := by
  cases a with
  | equals => exact ⟨1,fun _ _ _ => trivial⟩
  | bit i t =>
    obtain ⟨k,h⟩ := (G (setParam p i)).depth
    exact ⟨k,fun v x y => h v _⟩

def branch (l r : Form) (i : ℕ) : Form := if i=0 then l.dual else r.dual
def gateForm (l r : ℕ → Form) := all fun y => any (branch (l y) (r y))

def gate (G : Names) (s : Spec) : Name where
  read v x := gateForm (atom G s.params s.left v x) (atom G s.params s.right v x)
  support := (atomLocal G s.params s.left).both (atomLocal G s.params s.right)
    (fun f g x => gateForm (f x) (g x))
  depth := by
    obtain ⟨k,l⟩ := atomDepth G s.params s.left
    obtain ⟨m,r⟩ := atomDepth G s.params s.right
    refine ⟨max k m+2,fun v x => ?_⟩
    intro y i
    unfold branch
    split
    · exact (l v x y).dual.up (le_max_left ..)
    · exact (r v x y).dual.up (le_max_right ..)

end BMSBounds.ACA

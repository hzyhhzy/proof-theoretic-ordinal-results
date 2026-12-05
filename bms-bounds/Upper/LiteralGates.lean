import GateAudit

/-! Compile finite arithmetic circuits to the literal, rank-two machine
    binder. A rank-zero input can read the selected set or a free set
    parameter, and its addresses are actual numerical terms. -/
namespace BMSBounds.LiteralGates

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open BM4UpperIntrinsicQuantified (N S GateAtom GateSpec GateNames gateEnvironment RowFormula)
open BM4GateProof.Arithmetic

private def mapWire (f : Fin i → Fin j) : Wire A i → Wire A j
  | .input a => .input a
  | .reg k => .reg (f k)

private def mapGate (f : Fin i → Fin j) : Gate A i → Gate A j
  | .nand a b => .nand (mapWire f a) (mapWire f b)
  | .allNeg a => .allNeg (mapWire f a)

private theorem readMapWire (w : Wire A i) (f : Fin i → Fin j)
    (read : A → D → Prop) (r : Fin j → D → Prop) :
    (mapWire f w).readAt read r = w.readAt read (fun i => r (f i)) := by
  cases w <;> rfl

private theorem readMapGate (g : Gate A i) (f : Fin i → Fin j)
    (read : A → D → Prop) (push : D → D → D) (r : Fin j → D → Prop) :
    (mapGate f g).readAt read push r = g.readAt read push (fun i => r (f i)) := by
  funext t
  cases g <;> simp only [mapGate, Gate.readAt, readMapWire]

/-- The static definition of each register, indexed in the final context. -/
def layout : {i j : Nat} → Program A i j → (Fin i → Gate A i) → Fin j → Gate A j
  | _, _, .skip, defs => defs
  | _, _, .step g, defs => Fin.cases (mapGate Fin.succ g) (fun i => mapGate Fin.succ (defs i))
  | _, _, .seq p q, defs => layout q (layout p defs)

def Equations (read : A → D → Prop) (push : D → D → D)
    (defs : Fin i → Gate A i) (r : Fin i → D → Prop) : Prop :=
  ∀ k, r k = (defs k).readAt read push r

/-- A solution of the final equations comes from exactly the circuit
    execution on its restriction to the original registers. -/
theorem layout_iff (p : Program A i j) (read : A → D → Prop) (push : D → D → D)
    (defs : Fin i → Gate A i) (r : Fin j → D → Prop) :
    Equations read push (layout p defs) r ↔
      ∃ q, Equations read push defs q ∧ p.run read push q = r := by
  induction p with
  | skip => exact ⟨fun h => ⟨r,h,rfl⟩, by rintro ⟨q,h,rfl⟩; exact h⟩
  | step g =>
    constructor
    · intro h
      refine ⟨fun i => r i.succ, fun i => ?_, funext (Fin.cases ?_ (fun _ => rfl))⟩
      · simpa only [layout, Fin.cases_succ, readMapGate] using h i.succ
      · simpa only [layout, Fin.cases_zero, readMapGate, Program.run] using (h 0).symm
    · rintro ⟨q,h,rfl⟩
      intro k
      refine Fin.cases ?_ (fun i => ?_) k
      · simp only [layout, Program.run, Fin.cases_zero, readMapGate, Fin.cases_succ]
      · simpa only [layout, Program.run, Fin.cases_succ, readMapGate] using h i
  | seq p q hp hq =>
    rw [layout, hq]
    constructor
    · rintro ⟨m,good,out⟩
      obtain ⟨input,hin,rfl⟩ := (hp _ _).mp good
      exact ⟨input,hin,out⟩
    · rintro ⟨input,hin,rfl⟩
      exact ⟨_,(hp _ _).mpr ⟨input,hin,rfl⟩,rfl⟩

abbrev Number (B F : SortContext sig) := Term sig B F N
abbrev SetTerm (B F : SortContext sig) := Term sig B F S

def numeral : Nat → Number B F
  | 0 => Term.app (σ := sig) .zero .nil
  | n+1 => Term.app (σ := sig) .succ (.cons (numeral n) .nil)

def pairTerm (x y : Number B F) : Number B F := Term.app (σ := sig) .add (.cons x (.cons y .nil))
def indexTerm (i : Nat) (x : Number B F) : Number B F :=
  Term.app (σ := sig) .mul (.cons (numeral i) (.cons x .nil))

inductive Address (F : SortContext sig) where
  | arg
  | var (v : Variable F N)
  | lit (n : Nat)
  | pair (a b : Address F)
  | index (i : Nat) (a : Address F)

def Address.term (t : Number B F) : Address F → Number B F
  | .arg => t
  | .var v => .fvar v
  | .lit n => numeral n
  | .pair a b => pairTerm (a.term t) (b.term t)
  | .index i a => indexTerm i (a.term t)

inductive Atom (F : SortContext sig) where
  | falsum
  | equal (a b : Address F)
  | member (a : Address F) (set : Option (Variable F S))

def Atom.literal (x : SetTerm B F) (t : Number B F) : Atom F → GateAtom F B
  | .falsum => ⟨.falsum,rfl⟩
  | .equal a b => ⟨.equal (a.term t) (b.term t),rfl⟩
  | .member a set =>
    ⟨.rel () (.cons (a.term t) (.cons (set.elim x Term.fvar) .nil)),rfl⟩

def wireLiteral (x : SetTerm C F) (regs : Fin k → SetTerm C F) (t : Number C F) :
    Wire (Atom F) k → GateAtom F C
  | .input a => a.literal x t
  | .reg i => ⟨.rel () (.cons t (.cons (regs i) .nil)),rfl⟩

def setVar (B : SortContext sig) : (k : Nat) → Fin k → Variable (List.replicate k S ++ B) S
  | 0, i => Fin.elim0 i
  | k+1, i => Fin.cases .here (fun j => .there (setVar B k j)) i

private abbrev sets (k : Nat) (B : SortContext sig) := List.replicate (k+1) S ++ B
private abbrev args (k : Nat) (B : SortContext sig) := N :: N :: sets k B

def operand (a : Wire (Atom F) k) (extended : Bool) : GateAtom F (args k B) :=
  let variableAt := fun i : Fin (k+1) => Term.bvar (.there (.there (setVar B (k+1) i)))
  let t : Number (args k B) F := .bvar (.there .here)
  let v : Number (args k B) F := .bvar .here
  wireLiteral (variableAt 0) (fun i => variableAt i.succ) (if extended then pairTerm t v else t) a

def leftOperand : Gate (Atom F) k → GateAtom F (args k B)
  | .nand a _ => operand a false
  | .allNeg a => operand a true

def rightOperand : Gate (Atom F) k → GateAtom F (args k B)
  | .nand _ b => operand b false
  | .allNeg a => operand a true

/-- Compile a source expression whose arguments are arithmetic literals.
    Register i uses the set at position i+1. Position zero is the set
    selected by the innermost set quantifier. -/
def spec (start : Nat) (e : Expr (Atom F)) : GateSpec F B (compile e 0).size :=
  let result := compile e 0
  let defs := layout result.program Fin.elim0
  { left := fun i => leftOperand (defs i)
    right := fun i => rightOperand (defs i)
    output := wireLiteral (.bvar (setVar B _ 0)) (fun i => .bvar (setVar B _ i.succ))
      (numeral start) result.output }

theorem machine_width (start : Nat) (e : Expr (Atom F)) :
    (RowFormula.gates (B := B) (spec start e)).weight = 2 := rfl

section Correctness
variable [ops : BM4Numeric.Palette]
local notation "M" => BM4Numeric.model

def Address.read (params : Assignment M F) (t : Nat) : Address F → Nat
  | .arg => t
  | .var v => params v
  | .lit n => n
  | .pair a b => ops.pairCode (a.read params t) (b.read params t)
  | .index i a => ops.applyIndex i (a.read params t)

def Atom.read (params : Assignment M F) (x : Nat → Prop) (a : Atom F) (t : Nat) : Prop :=
  match a with
  | .falsum => False
  | .equal l r => l.read params t = r.read params t
  | .member address set => (set.elim x (fun p => params p)) (address.read params t)

@[simp] theorem eval_numeral (η : Env M B F) (n : Nat) : (numeral n).eval η = n := by
  induction n with
  | zero => rfl
  | succ n ih => change (numeral n).eval η + 1 = n + 1; rw [ih]

private theorem eval_address (a : Address F) (η : Env M B F) (t : Number B F) :
    (a.term t).eval η = a.read η.freeVal (t.eval η) := by
  induction a with
  | arg | var => rfl
  | lit n => exact eval_numeral η n
  | pair l r hl hr =>
    change ops.pairCode _ _ = ops.pairCode _ _
    rw [hl,hr]
  | index i a ha =>
    change ops.applyIndex ((numeral i).eval η) _ = ops.applyIndex i _
    rw [eval_numeral,ha]

private theorem atom_correct (a : Atom F) (η : Env M B F) (x : SetTerm B F) (t : Number B F) :
    (a.literal x t).formula.satisfies η ↔ a.read η.freeVal (x.eval η) (t.eval η) := by
  cases a with
  | falsum => rfl
  | equal l r =>
    change (l.term t).eval η = (r.term t).eval η ↔ _
    rw [eval_address,eval_address]; rfl
  | member a set =>
    cases set with
    | none =>
      change x.eval η ((a.term t).eval η) ↔ _
      rw [eval_address]; rfl
    | some v =>
      change η.freeVal v ((a.term t).eval η) ↔ _
      rw [eval_address]; rfl

private theorem wire_correct (a : Wire (Atom F) k) (η : Env M C F) (x : SetTerm C F)
    (regs : Fin k → SetTerm C F) (t : Number C F) :
    (wireLiteral x regs t a).formula.satisfies η ↔
      a.readAt (Atom.read η.freeVal (x.eval η)) (fun i => (regs i).eval η) (t.eval η) := by
  cases a with
  | input a => exact atom_correct a η x t
  | reg i => rfl

theorem set_lookup (η : Env M B F) (k : Nat) (p : Fin k → Nat → Prop) (i : Fin k) :
    (gateEnvironment η k p).boundVal (setVar B k i) = p i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih _ _

theorem free_lookup (η : Env M B F) (k : Nat) (p : Fin k → Nat → Prop) :
    @(gateEnvironment η k p).freeVal = @η.freeVal := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih _

/-- The equations read the literal formulas in the two bound number slots
    of the actual machine declaration. -/
def Valid (g : GateSpec F B k) (η : Env M B F) (p : GateNames M k) : Prop :=
  ∀ i t, p i.succ t ↔ ∀ v : Nat,
    let env := ((gateEnvironment η (k+1) p).pushBound t).pushBound v
    ¬ ((g.left i).formula.satisfies env ∧ (g.right i).formula.satisfies env)

private theorem operand_correct (w : Wire (Atom F) k) (ext : Bool) (η : Env M B F)
    (p : GateNames M k) (t v : Nat) :
    (operand (B := B) w ext).formula.satisfies
      (((gateEnvironment η (k+1) p).pushBound t).pushBound v) ↔
    w.readAt (Atom.read η.freeVal (p 0)) (fun i => p i.succ)
      (if ext then ops.pairCode t v else t) := by
  rw [operand, wire_correct]
  unfold Env.pushBound
  change w.readAt (Atom.read (gateEnvironment η (k+1) p).freeVal
    ((gateEnvironment η (k+1) p).boundVal (setVar B (k+1) 0)))
    (fun i => (gateEnvironment η (k+1) p).boundVal (setVar B (k+1) i.succ)) _ ↔ _
  rw [free_lookup,set_lookup]
  simp only [set_lookup]
  cases ext <;> rfl

private theorem equation_correct (g : Gate (Atom F) k) (η : Env M B F) (p : GateNames M k) (t : Nat) :
    (∀ v : Nat,
      let env := ((gateEnvironment η (k+1) p).pushBound t).pushBound v
      ¬ ((leftOperand g).formula.satisfies env ∧ (rightOperand g).formula.satisfies env)) ↔
      g.readAt (Atom.read η.freeVal (p 0)) ops.pairCode (fun i => p i.succ) t := by
  cases g <;> simp only [leftOperand, rightOperand, operand_correct, Gate.readAt, Bool.false_eq_true,
    if_false, if_true]

theorem valid_iff_run (start : Nat) (e : Expr (Atom F)) (η : Env M B F)
    (p : GateNames M (compile e 0).size) :
    Valid (spec start e) η p ↔
      (compile e 0).program.run (Atom.read η.freeVal (p 0)) ops.pairCode Fin.elim0 =
        (fun i => p i.succ) := by
  let program := (compile e 0).program
  have eqs : Valid (spec start e) η p ↔
    Equations (Atom.read η.freeVal (p 0)) ops.pairCode (layout program Fin.elim0) (fun i => p i.succ) := by
    constructor
    · intro h i
      funext t
      exact propext ((h i t).trans (equation_correct _ η p t))
    · intro h i t
      exact (iff_of_eq (congrFun (h i) t)).trans (equation_correct _ η p t).symm
  rw [eqs, layout_iff]
  constructor
  · rintro ⟨q,_,out⟩
    have same : q = Fin.elim0 := funext fun i => Fin.elim0 i
    exact same ▸ out
  · intro h
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,h⟩

theorem root_correct (start : Nat) (e : Expr (Atom F)) (η : Env M B F)
    (p : GateNames M (compile e 0).size) (valid : Valid (spec start e) η p) :
    (spec start e).output.formula.satisfies (gateEnvironment η _ p) ↔
      e.holds (Atom.read η.freeVal (p 0)) ops.pairCode start := by
  have run := (valid_iff_run start e η p).mp valid
  change (wireLiteral _ _ _ _).formula.satisfies _ ↔ _
  rw [wire_correct, eval_numeral, free_lookup]
  change (compile e 0).output.readAt (Atom.read η.freeVal
    ((gateEnvironment η _ p).boundVal (setVar B _ 0)))
    (fun i => (gateEnvironment η _ p).boundVal (setVar B _ i.succ)) start ↔ _
  simp only [set_lookup]
  rw [← run]
  exact compile_correct _ 0 _ _ _ _

theorem total (start : Nat) (e : Expr (Atom F)) (η : Env M B F) (x : Nat → Prop) :
    ∃ p : GateNames M (compile e 0).size, p 0 = x ∧ Valid (spec start e) η p := by
  let regs := (compile e 0).program.run (Atom.read η.freeVal x) ops.pairCode Fin.elim0
  let p : GateNames M (compile e 0).size := Fin.cases x regs
  exact ⟨p,rfl,(valid_iff_run _ _ _ _).mpr (by rfl)⟩

/-- Classical truth interpretation of the machine's finite-rank types.
    A gate marker equates each proposed gate set with its declared body. -/
def holds : {r : Nat} → BM4UpperIntrinsicQuantified.Ty M r → Prop
  | _, .bot => False
  | _, .mem n x => x n
  | _, .eqv a b => a = b
  | _, .kont a => ¬ holds a
  | _, .proc a b => holds a → holds b
  | _, .all _ a => ∀ x, holds (a x)
  | _, .clash _ a b => ∀ x, ¬ (holds (a x) ∧ holds (b x))
  | _, .five _ a b c d e => ∀ x, ¬ (holds (a x) ∧ holds (b x) ∧ holds (c x) ∧ holds (d x) ∧ holds (e x))
  | _, .gates _ g a => ∀ p, (∀ i t, p i.succ t ↔ holds (g p i t)) → ¬ holds (a p)

private theorem holds_mem (η : Env M B F) :
    (ts : Arguments sig B F [N,S]) →
    holds ((⟨Formula.rel (σ := sig) () ts,rfl⟩ : GateAtom F B).value η) ↔
      (Formula.rel (σ := sig) () ts).satisfies η
  | .cons _ (.cons _ .nil) => Iff.rfl

theorem holds_atom (a : GateAtom F B) (η : Env M B F) :
    holds (a.value η) ↔ a.formula.satisfies η := by
  obtain ⟨a, h⟩ := a
  cases a with
  | falsum | equal => rfl
  | rel r ts => cases r; exact holds_mem η ts
  | _ => simp [BM4UpperIntrinsicQuantified.rank, BM4UpperIntrinsicQuantified.arrowRow] at h

theorem holds_body (g : GateSpec F B k) (η : Env M B F) (p : GateNames M k) (i : Fin k) (t : Nat) :
    holds (g.body η p i t) ↔ ∀ v : Nat,
      let env := ((gateEnvironment η (k+1) p).pushBound t).pushBound v
      ¬ ((g.left i).formula.satisfies env ∧ (g.right i).formula.satisfies env) := by
  change (∀ v : Nat, ¬ (holds ((g.left i).value _) ∧ holds ((g.right i).value _))) ↔ _
  simp only [holds_atom]

theorem binder_iff (start : Nat) (e : Expr (Atom F)) (η : Env M B F) :
    holds ((RowFormula.gates (spec start e)).value η) ↔
      ∀ x : Nat → Prop, ¬ e.holds (Atom.read η.freeVal x) ops.pairCode start := by
  let g := spec (B := B) start e
  have correct (p) : (∀ i t, p i.succ t ↔ holds (g.body η p i t)) ↔ Valid g η p := by
    simp only [holds_body, Valid]
  change (∀ p, (∀ i t, p i.succ t ↔ holds (g.body η p i t)) → ¬ holds (g.root η p)) ↔ _
  constructor
  · intro h x truth
    obtain ⟨p, same, valid⟩ := total start e η x
    apply h p ((correct p).mpr valid)
    apply (holds_atom g.output _).mpr
    exact (root_correct _ _ _ _ valid).mpr (same ▸ truth)
  · intro h p marks root
    have valid := (correct p).mp marks
    exact h (p 0) ((root_correct _ _ _ _ valid).mp ((holds_atom g.output _).mp root))

section Recipes
open BM4UpperIntrinsicQuantified (Ty rank readTy read_substitute)
open BM4UpperIntrinsicDeclarationHistory (Recipe)

private def leftSlot (F : SortContext sig) : {D : SortContext sig} → Variable D s → Variable (D++F) s
  | _, .here => .here
  | _, .there v => .there (leftSlot F v)

private def rightSlot (D : SortContext sig) (v : Variable F s) : Variable (D++F) s :=
  match D with
  | [] => v
  | _ :: tail => .there (rightSlot tail v)

private def joinAssign : (D : SortContext sig) → Assignment M D → Assignment M F → Assignment M (D++F)
  | [], _, b => fun v => b v
  | _ :: tail, a, b => Assignment.push (a .here) (joinAssign tail (fun v => a (.there v)) b)

private theorem left_join (a : Assignment M D) (b : Assignment M F) (v : Variable D s) :
    joinAssign D a b (leftSlot F v) = a v := by
  induction v with
  | here => rfl
  | there v ih => exact ih _

private theorem right_join (a : Assignment M D) (b : Assignment M F) (v : Variable F s) :
    joinAssign D a b (rightSlot D v) = b v := by
  induction D with
  | nil => rfl
  | cons _ _ ih => exact ih _

private def flattenEnv (η : Env M D F) : Env M [] (D++F) :=
  ⟨Assignment.empty, joinAssign D η.boundVal η.freeVal⟩

private def earlierSlot (D F : SortContext sig) :
    {s : sig.SortSymbol} → Variable (N::D) s → Term sig [N] (N::(D++F)) s
  | _, .here => .fvar .here
  | _, .there w => .fvar (.there (leftSlot F w))

private def recipeSubst (D F : SortContext sig) :
    Substitution sig (N :: N :: D) F [N] (N :: (D++F)) :=
  .map (fun v => match v with
    | .here => .bvar .here
    | .there w => earlierSlot D F w)
    (fun v => .fvar (.there (rightSlot D v)))

private theorem recoverEnv (η : Env M D F) (t v : Nat) :
    (((flattenEnv η).pushFree t).pushBound v).pullback (recipeSubst D F) =
      (η.pushBound t).pushBound v := by
  apply Env.ext
  · intro _ w
    cases w with
    | here => rfl
    | there w =>
      cases w with
      | here => rfl
      | there z => exact left_join η.boundVal η.freeVal z
  · intro _ w
    exact right_join η.boundVal η.freeVal w

private noncomputable def dummy (B F : SortContext sig) : Env fullModel B F where
  boundVal {_} _ := Classical.choice (fullModel.nonempty _)
  freeVal {_} _ := Classical.choice (fullModel.nonempty _)

private def substituteAtom (a : GateAtom F B) (τ : Substitution sig B F D E) : GateAtom E D :=
  ⟨a.formula.substitute τ, (congrArg Sigma.fst (read_substitute a.formula (dummy D E) τ)).trans a.atomic⟩

private theorem castType {r s : Nat} (h : r=s) (x : Ty M r) : HEq (h ▸ x : Ty M s) x := by
  cases h; rfl

private theorem substituteValue (a : GateAtom F B) (τ : Substitution sig B F D E) (η : Env M D E) :
    (substituteAtom a τ).value η = a.value (η.pullback τ) := by
  apply eq_of_heq
  exact (castType (substituteAtom a τ).atomic _).trans
    ((Sigma.mk.inj (read_substitute a.formula η τ)).2.trans (castType a.atomic _).symm)

private abbrev BinaryFamily := Σ r : Nat, Nat → Nat → Ty M r
private def assemble (l r : BinaryFamily) : BM4UpperIntrinsicDescriptorHeap.Family M :=
  ⟨max l.1 r.1+1, fun t => .clash N (l.2 t) (r.2 t)⟩

private theorem castFamily {r s : Nat} (h : r=s) (f : Nat → Nat → Ty M r) :
    (⟨r,f⟩ : BinaryFamily) = ⟨s, fun t v => h ▸ f t v⟩ := by cases h; rfl

private theorem substituteFamily (a : GateAtom F (N::N::D)) (η : Env M D F) :
    let a' := substituteAtom a (recipeSubst D F)
    (⟨rank a'.formula, fun t v => readTy a'.formula (((flattenEnv η).pushFree t).pushBound v)⟩ : BinaryFamily) =
      ⟨0, fun t v => a.value ((η.pushBound t).pushBound v)⟩ := by
  let a' := substituteAtom a (recipeSubst D F)
  apply (castFamily a'.atomic _).trans
  apply congrArg (Sigma.mk 0)
  funext t v
  exact (substituteValue a (recipeSubst D F) _).trans (by rw [recoverEnv])

/-- With the current set names supplied, either operand is moved from the
    binder's two numerical slots to the literal Fresh declaration. -/
def gateRecipe (g : GateSpec F B k) (η : Env M B F) (p : GateNames M k) (i : Fin k) : Recipe M :=
  let σ := recipeSubst (sets k B) F
  ⟨sets k B ++ F,
    .clash N (.raw (substituteAtom (g.left i) σ).formula) (.raw (substituteAtom (g.right i) σ).formula),
    flattenEnv (gateEnvironment η _ p)⟩

theorem gateRecipe_family (g : GateSpec F B k) (η : Env M B F) (p : GateNames M k) (i : Fin k) :
    (gateRecipe g η p i).family = ⟨1,g.body η p i⟩ :=
  congrArg₂ assemble (substituteFamily (g.left i) (gateEnvironment η _ p))
    (substituteFamily (g.right i) (gateEnvironment η _ p))

open BM4UpperIntrinsicDescriptor (Tag)
open BM4FixedCap (Seq K)
open Item1IntrinsicCode (Var Vars)

def introduceGate (g : GateSpec F C k) (η : Env M C F) (p : GateNames M k) (i : Fin k)
    (wide : 1 ≤ V) (branch : ∀ Y, Seq M V (.marker Y 1 (g.body η p i) :: Γ) d) :
    Seq M V Γ (d+1) := by
  let recipe := gateRecipe g η p i
  have eq := gateRecipe_family g η p i
  have wide' : recipe.family.1 ≤ V := by rw [show recipe.family = _ from eq]; exact wide
  have branch' (Y) : Seq M V (.marker Y recipe.family.1 recipe.family.2 :: Γ) d := by
    rw [show recipe.family = _ from eq]
    exact branch Y
  intro _ _ budget refs
  exact BM4PassiveRules.declare recipe.body recipe.assignment wide' branch' budget refs

/-- Allocating from the last register down to zero is legal when a gate
    reads only its strictly earlier registers, which have larger indices. -/
def Causal (g : GateSpec F C k) (η : Env M C F) : Prop :=
  ∀ (i : Fin k) (p q : GateNames M k), p 0 = q 0 →
    (∀ j : Fin k, i < j → p j.succ = q j.succ) → g.body η p i = g.body η q i

private def references {T : Type} {Γ : List T} : (k : Nat) → (a : Fin k → T) →
    ((i : Fin k) → Var Γ (a i)) → Vars Γ (List.ofFn a)
  | 0, _, _ => .nil
  | k+1, a, refs => by
    rw [List.ofFn_succ]
    exact .cons (refs 0) (references k (fun i => a i.succ) (fun i => refs i.succ))

/-- Build all the actual Fresh instructions. The continuation receives the
    original context and real references to the marker for each final gate. -/
def introduceAll (g : GateSpec F C k) (η : Env M C F) (causal : Causal g η)
    (chosen : Nat → Prop) (wide : 1 ≤ V) {Γ : List (Tag M)}
    (finish : ∀ {Δ} (p : GateNames M k), p 0 = chosen → Vars Δ Γ →
      Vars Δ (List.ofFn fun i : Fin k => Tag.marker (p i.succ) 1 (g.body η p i)) →
      Seq M V Δ d) : Seq M V Γ (d+k) := by
  let rec allocate (remaining : Nat) (bound : remaining ≤ k) {Δ : List (Tag M)}
      (p : GateNames M k) (picked : p 0 = chosen) (keep : Vars Δ Γ)
      (known : ∀ j : Fin k, remaining ≤ j.val → Var Δ (.marker (p j.succ) 1 (g.body η p j))) :
      Seq M V Δ (d+remaining) := by
    cases remaining with
    | zero => exact finish p picked keep (references k _ (fun i => known i (Nat.zero_le _)))
    | succ m =>
      let i : Fin k := ⟨m,bound⟩
      apply introduceGate g η p i wide
      intro Y
      let q := Function.update p i.succ Y
      have chosen' : q 0 = p 0 := Function.update_of_ne (Fin.ne_of_val_ne (by simp)) _ _
      have unchanged (j : Fin k) (older : i < j) : q j.succ = p j.succ :=
        Function.update_of_ne (by simpa using (ne_of_gt older)) _ _
      have same (j : Fin k) (hj : m ≤ j.val) : g.body η q j = g.body η p j :=
        causal j q p chosen' (fun t later => unchanged t (show i < t from lt_of_le_of_lt hj later))
      apply allocate m (by omega) q (chosen'.trans picked) keep.weaken
      intro j hj
      rw [same j hj]
      by_cases atHead : j = i
      · subst j
        rw [show q i.succ = Y from Function.update_self ..]
        exact .newest
      · have lt : i < j := lt_of_le_of_ne hj (Ne.symm atHead)
        rw [unchanged j lt]
        exact (known j lt).weaken
  intro _ _ budget refs
  exact allocate k (Nat.le_refl _) (fun _ => chosen) rfl (Vars.id Γ)
    (fun j hj => False.elim (Nat.not_le_of_lt j.isLt hj)) budget refs

def specialize (g : GateSpec F C k) (η : Env M C F) (causal : Causal g η)
    (chosen : Nat → Prop) (wide : 2 ≤ V)
    (binder : Var Γ (BM4FixedCap.B (BM4GateProof.GateType (g.body η) (g.root η))))
    (next : ∀ p : GateNames M k, p 0 = chosen →
      Seq M V (K ⟨0,g.root η p⟩ :: Γ) d) : Seq M V Γ (d+1+k) :=
  introduceAll g η causal chosen (by omega) (fun p selected keep marks =>
    BM4GateProof.gateLeft wide (keep.get binder) p marks
      (BM4FixedCap.structural (.cons .newest keep.weaken) (next p selected)))

def cell (params : Assignment M F) (chosen : Nat → Prop) (t : Nat) :
    Atom F → Ty M 0
  | .falsum => .bot
  | .equal l r => .eqv (s := N) (l.read params t) (r.read params t)
  | .member a set => .mem (a.read params t) (set.elim chosen (fun i => params i))

def wireType (params : Assignment M F) (chosen : Nat → Prop)
    (regs : Fin k → Nat → Prop) (w : Wire (Atom F) k) (t : Nat) : Ty M 0 :=
  match w with
  | .input a => cell params chosen t a
  | .reg i => .mem t (regs i)

def gateType (params : Assignment M F) (chosen : Nat → Prop)
    (regs : Fin k → Nat → Prop) (g : Gate (Atom F) k) (t : Nat) : Ty M 1 :=
  match g with
  | .nand a b => .clash N (fun _ => wireType params chosen regs a t) (fun _ => wireType params chosen regs b t)
  | .allNeg a => .clash N (fun u => wireType params chosen regs a (ops.pairCode t u))
      (fun u => wireType params chosen regs a (ops.pairCode t u))

private theorem cell_value (a : Atom F) (η : Env M B F) (x : SetTerm B F) (t : Number B F) :
    (a.literal x t).value η = cell η.freeVal (x.eval η) (t.eval η) a := by
  cases a with
  | falsum => rfl
  | equal l r =>
    change Ty.eqv (s := N) ((l.term t).eval η) ((r.term t).eval η) = _
    rw [eval_address,eval_address]; rfl
  | member a set =>
    cases set with
    | none =>
      change Ty.mem ((a.term t).eval η) (x.eval η) = _
      rw [eval_address]; rfl
    | some v =>
      change Ty.mem ((a.term t).eval η) (η.freeVal v) = _
      rw [eval_address]; rfl

theorem wire_value (w : Wire (Atom F) k) (η : Env M C F) (x : SetTerm C F)
    (regs : Fin k → SetTerm C F) (t : Number C F) :
    (wireLiteral x regs t w).value η =
      wireType η.freeVal (x.eval η) (fun i => (regs i).eval η) w (t.eval η) := by
  cases w with
  | input a => exact cell_value a η x t
  | reg i => rfl

private theorem operand_value (w : Wire (Atom F) k) (ext : Bool) (η : Env M B F)
    (p : GateNames M k) (t v : Nat) :
    (operand (B := B) w ext).value (((gateEnvironment η (k+1) p).pushBound t).pushBound v) =
      wireType η.freeVal (p 0) (fun i => p i.succ) w (if ext then ops.pairCode t v else t) := by
  rw [operand,wire_value]
  change wireType (gateEnvironment η (k+1) p).freeVal
    ((gateEnvironment η (k+1) p).boundVal (setVar B (k+1) 0))
    (fun i => (gateEnvironment η (k+1) p).boundVal (setVar B (k+1) i.succ)) w _ = _
  rw [free_lookup,set_lookup]
  simp only [set_lookup]
  cases ext <;> rfl

theorem clause_value (g : Gate (Atom F) k) (η : Env M B F) (p : GateNames M k) (t : Nat) :
    let env := (gateEnvironment η (k+1) p).pushBound t
    Ty.clash N (fun v => (leftOperand g).value (env.pushBound v))
      (fun v => (rightOperand g).value (env.pushBound v)) =
      gateType η.freeVal (p 0) (fun i => p i.succ) g t := by
  cases g <;> simp only [leftOperand,rightOperand,operand_value,Bool.false_eq_true,if_false,if_true,gateType]

private theorem wire_map_type (params : Assignment M F) (x : Nat → Prop) (f : Fin i → Fin j)
    (r : Fin j → Nat → Prop) (w : Wire (Atom F) i) (t : Nat) :
    wireType params x r (mapWire f w) t = wireType params x (fun i => r (f i)) w t := by
  cases w <;> rfl

private theorem gate_map_type (params : Assignment M F) (x : Nat → Prop) (f : Fin i → Fin j)
    (r : Fin j → Nat → Prop) (g : Gate (Atom F) i) :
    gateType params x r (mapGate f g) = gateType params x (fun i => r (f i)) g := by
  funext t
  cases g <;> simp only [mapGate,gateType,wire_map_type]

private def Older (params : Assignment M F) (x : Nat → Prop) (defs : Fin i → Gate (Atom F) i) : Prop :=
  ∀ j r s, (∀ l, j < l → r l = s l) → gateType params x r (defs j) = gateType params x s (defs j)

private theorem layout_older (p : Program (Atom F) i j) (params : Assignment M F) (x : Nat → Prop)
    (defs : Fin i → Gate (Atom F) i) (before : Older params x defs) : Older params x (layout p defs) := by
  induction p with
  | skip => exact before
  | seq a b ha hb => exact hb _ (ha _ before)
  | @step k g =>
    intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · intro r s same
      simp only [layout,Fin.cases_zero,gate_map_type]
      have eq : (fun i : Fin k => r i.succ) = (fun i => s i.succ) :=
        funext fun i => same i.succ (by simp)
      rw [eq]
    · intro r s same
      simp only [layout,Fin.cases_succ,gate_map_type]
      exact before l _ _ (fun j older => same j.succ (by simpa using older))

theorem spec_causal (start : Nat) (e : Expr (Atom F)) (η : Env M B F) : Causal (spec start e) η := by
  let p := (compile e 0).program
  let defs := layout p Fin.elim0
  have repr (i : Fin (compile e 0).size) (v : GateNames M (compile e 0).size) :
      (spec start e).body η v i = gateType η.freeVal (v 0) (fun j => v j.succ) (defs i) :=
    funext (clause_value (defs i) η v)
  intro i v w chosen agree
  rw [repr,repr,chosen]
  exact layout_older p η.freeVal (w 0) Fin.elim0 (fun i => Fin.elim0 i) i _ _ agree

/-- The operational left rule for the compiler's actual literal specification.
    Every generated declaration has rank one and receives a fresh name. -/
def specializeCompiled (start : Nat) (e : Expr (Atom F)) (η : Env M C F)
    (chosen : Nat → Prop) (wide : 2 ≤ V)
    (binder : Var Γ (BM4FixedCap.B (BM4GateProof.GateType ((spec start e).body η) ((spec start e).root η))))
    (next : ∀ p : GateNames M (compile e 0).size, p 0 = chosen →
      Seq M V (K ⟨0,(spec start e).root η p⟩ :: Γ) d) :
    Seq M V Γ (d+1+(compile e 0).size) :=
  specialize _ η (spec_causal start e η) chosen wide binder next

/-- The proof-search form retains every declaration in the continuation
    where the right-hand root is decomposed or matched with other atoms. -/
def specializeKeepingMarkers (start : Nat) (e : Expr (Atom F)) (η : Env M C F)
    (chosen : Nat → Prop) (wide : 2 ≤ V)
    (binder : Var Γ (BM4FixedCap.B (BM4GateProof.GateType ((spec start e).body η) ((spec start e).root η))))
    (next : ∀ {Δ} (p : GateNames M (compile e 0).size), p 0 = chosen → Vars Δ Γ →
      Vars Δ (List.ofFn fun i => Tag.marker (p i.succ) 1 ((spec start e).body η p i)) →
      Seq M V (K ⟨0,(spec start e).root η p⟩ :: Δ) d) : Seq M V Γ (d+1+(compile e 0).size) :=
  introduceAll _ η (spec_causal start e η) chosen (by omega) (fun p h keep marks =>
    BM4GateProof.gateLeft wide (keep.get binder) p marks (next p h keep marks))

#print axioms specializeCompiled
#print axioms specializeKeepingMarkers

end Recipes
end Correctness
end BMSBounds.LiteralGates

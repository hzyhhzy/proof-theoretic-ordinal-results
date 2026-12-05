import PassCertificate

namespace BM4GateProof

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open BM4UpperIntrinsicQuantified (Ty GateNames S N)
open BM4UpperIntrinsicDescriptor (Tag args)
open Item1IntrinsicCode (Vars)
open BM4UpperIntrinsicSevenCompiler (Cmd)
open BM4FixedCap (Seq B K ValueProof)

variable {I : Structure.{0,0,0,0} sig} {V k : Nat}

abbrev GateType (g : GateNames I k → Fin k → I.Carrier N → Ty I 1)
    (a : GateNames I k → Ty I 0) : BM4FixedCap.T I := ⟨2,.gates k g a⟩

private def save {Γ Δ t d e} (fuel : e ≤ d) (cap : BM4UpperIntrinsicDescriptor.row t ≤ V)
    (kind : BM4UpperIntrinsicDescriptor.Ordinary t) (refs : Vars Γ Δ)
    (body : ∀ p, Cmd I V (args t p ++ Δ) e) (next : Cmd I V (t::Γ) d) :
    Cmd I V Γ (d+1) :=
  ⟨.alloc fuel cap kind refs (fun p => (body p).1) next.1,fun p => (body p).2,next.2⟩

def gateRight {C d} {g : GateNames I k → Fin k → I.Carrier N → Ty I 1}
    {a : GateNames I k → Ty I 0} (wide : 3 ≤ V)
    (entries : ∀ p, Seq I V (args (B (GateType g a)) p ++ C) d) :
    Seq I V (K (GateType g a)::C) (d+1) := by
  intro Γ paid enough env
  cases paid with
  | zero => omega
  | succ paid =>
    cases env with | cons goal retained =>
      apply save (t := B (GateType g a)) (e := d) (by omega) (by change 2 ≤ V; omega) trivial retained
      · intro p; exact entries p (Nat.le_refl _) (Vars.id _)
      · exact ⟨.call (t := K (GateType g a)) wide goal.weaken () (.cons .newest .nil),trivial⟩

/-- Once the declarations and the root token have been supplied, a left
    specialization is a single existing descriptor call. -/
def gateCall {Γ d} {g : GateNames I k → Fin k → I.Carrier N → Ty I 1}
    {a : GateNames I k → Ty I 0} (wide : 2 ≤ V)
    (v : Item1IntrinsicCode.Var Γ (B (GateType g a))) (p : GateNames I k)
    (refs : Vars Γ (args (B (GateType g a)) p)) : Cmd I V Γ d :=
  ⟨.call (t := B (GateType g a)) wide v p refs,trivial⟩

private def appendVars {T : Type} {Γ a b : List T} (xs : Vars Γ a) (ys : Vars Γ b) : Vars Γ (a++b) :=
  match xs with
  | .nil => ys
  | .cons x tail => .cons x (appendVars tail ys)

/-- Each literal gate declaration has been introduced in dependency order.
    This final left rule supplies the complete argument list to the binder. -/
def gateLeft {C d} {g : GateNames I k → Fin k → I.Carrier N → Ty I 1}
    {a : GateNames I k → Ty I 0} (wide : 2 ≤ V)
    (f : Item1IntrinsicCode.Var C (B (GateType g a))) (p : GateNames I k)
    (marks : Vars C (List.ofFn fun i : Fin k => Tag.marker (p i.succ) 1 (g p i)))
    (prem : Seq I V (K ⟨0,a p⟩ :: C) d) : Seq I V C (d+1) := by
  intro Γ paid enough env
  cases paid with
  | zero => omega
  | succ paid =>
    let handler : Cmd I V (B ⟨0,a p⟩ :: C) 0 :=
      gateCall wide f.weaken p (appendVars marks.weaken (.cons .newest .nil))
    let run := prem (by omega : d ≤ paid) (.cons .newest env.weaken)
    exact save (t := K ⟨0,a p⟩) (e := 0) (Nat.zero_le _) (by change 1 ≤ V; omega)
      trivial env (fun _ => handler) run

theorem projection {X Z : Type*} (valid : X → Z → Prop) (root : X → Z → Prop) (φ : X → Prop)
    (total : ∀ x, ∃ z, valid x z) (truth : ∀ x z, valid x z → (root x z ↔ φ x)) :
    (∀ x z, valid x z → ¬root x z) ↔ ∀ x, ¬φ x := by
  constructor
  · intro h x hx
    obtain ⟨z,hz⟩ := total x
    exact h x z hz ((truth x z hz).mpr hx)
  · intro h x z hz r
    exact h x ((truth x z hz).mp r)

namespace Circuit

variable {D E : Type*}

/-- The tail contains the earlier gates. Fixed external parameters are
    included in the test function. A literal gate tests two input atoms. -/
abbrev Test (D : Type*) := List (D → Prop) → D → D → Prop

def eval (D : Type*) : List (Test D) → List (D → Prop)
  | [] => []
  | gate :: rest =>
    let prior := eval D rest
    (fun t => ∀ u, ¬gate prior t u) :: prior

def Valid (member : E → D → Prop) : List (Test D) → List E → Prop
  | [], [] => True
  | gate :: rest, w :: prior =>
    Valid member rest prior ∧ ∀ t, member w t ↔ ∀ u, ¬gate (prior.map member) t u
  | _, _ => False

theorem total (member : E → D → Prop) (gates : List (Test D))
    (closed : ∀ gate ∈ gates, ∀ prior : List E,
      ∃ w, ∀ t, member w t ↔ ∀ u, ¬gate (prior.map member) t u) :
    ∃ result, Valid member gates result := by
  induction gates with
  | nil => exact ⟨[],trivial⟩
  | cons gate rest ih =>
    obtain ⟨prior,h⟩ := ih (fun op hop => closed op (List.mem_cons_of_mem _ hop))
    obtain ⟨w,hw⟩ := closed gate List.mem_cons_self prior
    exact ⟨w::prior,h,hw⟩

theorem correct (member : E → D → Prop) {gates : List (Test D)} {sets : List E}
    (valid : Valid member gates sets) : sets.map member = eval D gates := by
  induction gates generalizing sets with
  | nil => cases sets with | nil => rfl | cons => exact valid.elim
  | cons gate rest ih =>
    cases sets with
    | nil => exact valid.elim
    | cons w prior =>
      have tail := ih valid.1
      have head : member w = fun t => ∀ u, ¬gate (eval D rest) t u := by
        funext t
        rw [←tail]
        exact propext (valid.2 t)
      exact congrArg₂ List.cons head tail

end Circuit

namespace Arithmetic

/-- The running number encodes the assignments of the free number variables. -/
inductive Expr (A : Type*) where
  | atom (a : A)
  | nand (left right : Expr A)
  | all (body : Expr A)

variable {A D : Type*}

def Expr.holds (read : A → D → Prop) (push : D → D → D) : Expr A → D → Prop
  | .atom a,t => read a t
  | .nand f g,t => ¬(f.holds read push t ∧ g.holds read push t)
  | .all f,t => ∀ v, f.holds read push (push t v)

/-- A gate can access external atoms and previously allocated registers. -/
inductive Wire (A : Type*) (k : Nat) where
  | input (a : A)
  | reg (i : Fin k)

def Wire.readAt {k} (read : A → D → Prop) (env : Fin k → D → Prop) : Wire A k → D → Prop
  | .input a => read a
  | .reg i => env i

theorem Wire.read_reg {k} (read : A → D → Prop) (env : Fin k → D → Prop) (i : Fin k) :
    (Wire.reg i).readAt read env = env i := rfl

def Wire.weaken {k} : Wire A k → Wire A (k+1)
  | .input a => .input a
  | .reg i => .reg i.succ

inductive Gate (A : Type*) (k : Nat) where
  | nand (left right : Wire A k)
  | allNeg (wire : Wire A k)

def Gate.readAt {k} (read : A → D → Prop) (push : D → D → D) (env : Fin k → D → Prop) :
    Gate A k → D → Prop
  | .nand a b,t => ∀ _ : D, ¬(a.readAt read env t ∧ b.readAt read env t)
  | .allNeg a,t => ∀ v : D, ¬(a.readAt read env (push t v) ∧ a.readAt read env (push t v))

inductive Program (A : Type*) : Nat → Nat → Type _ where
  | skip {k : Nat} : Program A k k
  | step {k : Nat} (gate : Gate A k) : Program A k (k+1)
  | seq {i j k : Nat} (first : Program A i j) (second : Program A j k) : Program A i k

def Program.run (read : A → D → Prop) (push : D → D → D) :
    {i j : Nat} → Program A i j → (Fin i → D → Prop) → Fin j → D → Prop
  | _,_,.skip,env => env
  | _,_,.step g,env => Fin.cases (g.readAt read push env) env
  | _,_,.seq p q,env => q.run read push (p.run read push env)

def Program.retain : {i j : Nat} → Program A i j → Wire A i → Wire A j
  | _,_,.skip,w => w
  | _,_,.step _,w => w.weaken
  | _,_,.seq p q,w => q.retain (p.retain w)

theorem Program.read_retain {i j} (p : Program A i j)
    (read : A → D → Prop) (push : D → D → D) (env : Fin i → D → Prop) (w : Wire A i) :
    (p.retain w).readAt read (p.run read push env) = w.readAt read env := by
  induction p with
  | skip => rfl
  | step g => cases w <;> rfl
  | seq p q ih₁ ih₂ => exact (ih₂ _ _).trans (ih₁ _ _)

structure Result (A : Type*) (k : Nat) where
  size : Nat
  program : Program A k size
  output : Wire A size

def compile (φ : Expr A) (k : Nat) : Result A k :=
  match φ with
  | .atom a => ⟨k,.skip,.input a⟩
  | .nand f g =>
    let p := compile f k
    let q := compile g p.size
    let gate := Gate.nand (q.program.retain p.output) q.output
    ⟨q.size+1,.seq p.program (.seq q.program (.step gate)),.reg 0⟩
  | .all f =>
    let p := compile f k
    let inv := Gate.nand p.output p.output
    let gate : Gate A (p.size+1) := .allNeg (.reg 0)
    ⟨p.size+2,.seq p.program (.seq (.step inv) (.step gate)),.reg 0⟩

/-- The same compiler works over every nonempty number domain, including
    nonstandard domains, for any interpretations of the external atoms. -/
theorem compile_correct [Nonempty D] (φ : Expr A) (k : Nat) (read : A → D → Prop)
    (push : D → D → D) (env : Fin k → D → Prop) (t : D) :
    (compile φ k).output.readAt read ((compile φ k).program.run read push env) t ↔
      φ.holds read push t := by
  classical
  induction φ generalizing k t with
  | atom => rfl
  | nand f g ih₁ ih₂ =>
    simp only [compile, Wire.read_reg, Program.run, Fin.cases_zero, Gate.readAt, Expr.holds]
    rw [Program.read_retain]
    simp [ih₁, ih₂]
  | all f ih =>
    simp [compile, Wire.read_reg, Program.run, Fin.cases_zero, Gate.readAt, Expr.holds, ih]

end Arithmetic

inductive Declarations (I : Structure.{0,0,0,0} sig) (V d : Nat) : List (Tag I) → Nat → Type where
  | done {C} (leaf : Seq I V C d) : Declarations I V d C 0
  | next {C k F} (φ : BM4UpperIntrinsicQuantified.RowFormula (N::F) []) (η : Env I [] F)
      (cost : φ.weight = 1) (wide : 1 ≤ V)
      (rest : ∀ Y, Declarations I V d (.marker Y φ.weight (fun n => φ.value (η.pushFree n)) :: C) k) :
      Declarations I V d C (k+1)

def Declarations.compile {d C k} (schedule : Declarations I V d C k) : Seq I V C (d+k) :=
  match schedule with
  | .done leaf => leaf
  | .next φ η cost wide rest =>
    BM4PassiveRules.declare φ η (cost ▸ wide) (fun Y => (rest Y).compile)

/-- Index zero is the last set block; the four compatibility operands at
    each outer block have rank two. -/
def blockRank : Nat → Nat
  | 0 => 2
  | j+1 => BM4UpperIntrinsicQuantified.peak (blockRank j) 2 2 2 2 + 1

theorem blockRank_eq (j : Nat) : blockRank j = j+2 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [blockRank, ih, BM4UpperIntrinsicQuantified.peak]; omega

theorem fixedPresentation [BM4Numeric.Palette] {n g : Nat} (hn : 3 ≤ n)
    {R : Nat → Nat → Prop} [IsWellOrder Nat R] {f : BM4PassiveRules.FormulaR}
    (rep : ∀ y x, R y x → f y x = 0)
    (proof : ValueProof BM4Numeric.model (n+1) (BM4PassiveRules.wo f) g) :
    Ordinal.type R < BM4PassiveRules.rowOrdinal (n+2) :=
  BM4PassiveRules.rankProof rep (by omega) proof

theorem fixedSequent [BM4Numeric.Palette] {n g : Nat} (hn : 2 ≤ n)
    {R : Nat → Nat → Prop} [IsWellOrder Nat R] {f : BM4PassiveRules.FormulaR}
    (rep : ∀ y x, R y x → f y x = 0)
    (proof : Seq BM4Numeric.model (n+1)
      [B (BM4PassiveRules.nonemptySet BM4PassiveRules.P),B (BM4PassiveRules.noLeast f BM4PassiveRules.P)] g) :
    Ordinal.type R < BM4PassiveRules.rowOrdinal (n+2) :=
  BM4PassiveRules.rankSequent rep (by omega) proof

theorem fourRows [BM4Numeric.Palette] {g : Nat}
    {R : Nat → Nat → Prop} [IsWellOrder Nat R] {f : BM4PassiveRules.FormulaR}
    (rep : ∀ y x, R y x → f y x = 0)
    (proof : Seq BM4Numeric.model 3
      [B (BM4PassiveRules.nonemptySet BM4PassiveRules.P),B (BM4PassiveRules.noLeast f BM4PassiveRules.P)] g) :
    Ordinal.type R < BM4PassiveRules.rowOrdinal 4 :=
  fixedSequent (n := 2) (by decide) rep proof

#print axioms gateRight
#print axioms gateCall
#print axioms gateLeft
#print axioms projection
#print axioms Circuit.total
#print axioms Circuit.correct
#print axioms Arithmetic.compile_correct
#print axioms Declarations.compile
#print axioms BM4PassiveProof.inductionCompact
#print axioms blockRank_eq
#print axioms fixedPresentation
#print axioms fixedSequent
#print axioms fourRows

end BM4GateProof

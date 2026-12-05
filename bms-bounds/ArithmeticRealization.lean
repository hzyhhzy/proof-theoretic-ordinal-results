import HenkinGateGraphs

/-! Source-language arithmetical comprehension from realizations of the
literal machine gates in the same Henkin set domain. -/
namespace BMSBounds.ArithmeticRealization

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Item1StructuralExample (SortName)
open BM4UpperIntrinsicQuantified (N S)
open BM4GateProof.Arithmetic
open HenkinGates (D Sets mem)

variable {J : Structure.{0,0,0,0} sig}

/-- Two final NANDs put the truth value in an actual output register,
including when the compiler would otherwise return an immediate input. -/
theorem realizeExpression (ex : HenkinSource.Expansion J) (closed : HenkinGates.GateClosure ex.machine)
    (e : Expr (LiteralGates.Atom E)) (η : Env ex.machine [] E) (choice : Sets J) :
    ∃ Y : Sets J, ∀ t : D J, mem J Y t ↔
      e.holds (HenkinGates.input («I» := ex.machine) η.freeVal choice) (HenkinGates.pair ex.machine) t := by
  classical
  letI := J.nonempty N
  let read := HenkinGates.input («I» := ex.machine) η.freeVal choice
  let push := HenkinGates.pair ex.machine
  let root := (compile e 0).output
  obtain ⟨out,run⟩ := HenkinGates.realizeProgram closed (compile e 0).program η choice Fin.elim0
  obtain ⟨inv,hi⟩ := closed (.nand root root) η choice out
  let first : Wire (LiteralGates.Atom E) 1 := .reg 0
  obtain ⟨Y,hY⟩ := closed (.nand first first) η choice (fun _ => inv)
  refine ⟨Y,fun t => ?_⟩
  have correct := compile_correct e 0 read push (fun i : Fin 0 => mem ex.machine (Fin.elim0 i)) t
  rw [show (compile e 0).program.run read push (fun i : Fin 0 => mem ex.machine (Fin.elim0 i)) =
    fun i => mem ex.machine (out i) from run] at correct
  have negated : mem ex.machine inv t ↔ ¬ root.readAt read (fun i => mem ex.machine (out i)) t := by
    simpa only [Gate.readAt,and_self,forall_const,read] using iff_of_eq (congrFun hi t)
  have restored : mem ex.machine Y t ↔ ¬ mem ex.machine inv t := by
    simpa only [Gate.readAt,first,Wire.read_reg,and_self,forall_const] using iff_of_eq (congrFun hY t)
  exact restored.trans ((not_congr negated).trans (not_not.trans correct))

private def named {E : SortContext sig} : {s : SortName} → Variable E s → GateCompiler.Value E s
  | .num, v => LiteralGates.Address.var v
  | .set, v => some v

private theorem named_read (ex : HenkinSource.Expansion J) (params : Assignment ex.machine E)
    (choice : Sets J) (t : D J) {s : SortName} (v : Variable E s) :
    HenkinSource.value ex params choice t (named v) = params v := by
  cases s <;> rfl

private def freeNames (F : SortContext sig) : GateCompiler.Names [] (N::F) F where
  bound v := nomatch v
  free := fun {_} v => match v with
    | .here => LiteralGates.Address.arg
    | .there w => named w

/-- The free output variable convention used by the actual fragment schema. -/
theorem openComprehension (ex : HenkinSource.Expansion J) (ops : HenkinSource.Operations ex)
    (closed : HenkinGates.GateClosure ex.machine) (a : OpenFormula sig (N::F)) (ar : ArithMatrix a)
    (η : Env J [] F) : ∃ Y : Sets J, ∀ t : D J, mem J Y t ↔ a.satisfies (η.pushFree t) := by
  classical
  let X := Classical.choice (J.nonempty S)
  let n := freeNames F
  let env : Env ex.machine [] F := ⟨Assignment.empty,@η.freeVal⟩
  obtain ⟨Y,hy⟩ := realizeExpression ex closed (GateCompiler.expression a n) env X
  refine ⟨Y,fun t => (hy t).trans ((HenkinSource.expression_correct ex ops a ar n env.freeVal X t).trans ?_)⟩
  apply Iff.of_eq; apply congrArg a.satisfies; apply Env.ext
  · intro s v; exact nomatch v
  · intro s v
    cases v with
    | here => rfl
    | there w => exact named_read ex env.freeVal X t w

open HenkinGateGraphs (leftVar rightVar appendAssignment left_read right_read)

private def boundNames (B F : SortContext sig) : GateCompiler.Names (N::B) F (B++F) where
  bound := fun {_} v => match v with
    | .here => LiteralGates.Address.arg
    | .there w => named (leftVar F w)
  free v := named (rightVar B v)

/-- Closure under the literal gates realizes every source arithmetical
formula as a member of the original set domain, with arbitrary parameters. -/
theorem comprehension (ex : HenkinSource.Expansion J) (ops : HenkinSource.Operations ex)
    (closed : HenkinGates.GateClosure ex.machine) : HenkinGates.ArithmeticComprehension J := by
  classical
  intro B F a ar η
  let X := Classical.choice (J.nonempty S)
  let n := boundNames B F
  let p : Assignment ex.machine (B++F) := appendAssignment B η.boundVal η.freeVal
  let env : Env ex.machine [] (B++F) := ⟨Assignment.empty,@p⟩
  obtain ⟨Y,hy⟩ := realizeExpression ex closed (GateCompiler.expression a n) env X
  refine ⟨Y,fun t => (hy t).trans ((HenkinSource.expression_correct ex ops a ar n p X t).trans ?_)⟩
  apply Iff.of_eq; apply congrArg a.satisfies; apply Env.ext
  · intro s v
    cases v with
    | here => rfl
    | there w => exact (named_read ex p X t (leftVar F w)).trans (left_read η.boundVal η.freeVal w)
  · intro s v
    exact (named_read ex p X t (rightVar B v)).trans (right_read η.boundVal η.freeVal v)

#print axioms comprehension
end BMSBounds.ArithmeticRealization

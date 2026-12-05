import GateWireData

/-! Truth of the actual register names introduced by the terminal search
    rule. Members of the quotient number domain may be nonstandard. -/
namespace BMSBounds.GateWireSemantics

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open BM4UpperIntrinsicQuantified (N S)
open BM4GateProof.Arithmetic
open ProofSearch DeclarationSearch GateWireData
open ProofSearch.Arithmetic.Comparison (model)

variable [ops : BM4Numeric.Palette] (b : AtomicBranch)
private noncomputable abbrev target := (HenkinQuotient.expansion b).machine
local notation "Q" => Quotient b.numberEquality

def name (i : Nat) : (model b).Carrier S := ⟨b.extension i,⟨i,rfl⟩⟩

private theorem chosen (p : Params F) (ns : Fin (k+1) → Nat) (w : Wire (LiteralGates.Atom F) k) :
    name b (symbol p ns w) =
      QuotientGates.wireName b (QuotientGates.values b p) (name b (ns 0)) (fun i => name b (ns i.succ)) w := by
  cases w with
  | reg => rfl
  | input a =>
    cases a with
    | falsum | equal => rfl
    | member a v =>
      cases v with
      | none => rfl
      | some i => exact Subtype.ext (QuotientGates.setLookup b p i)

variable (arith : GateCompiler.ArithmeticOperations ops)
include arith

private theorem read_data (p : Params F) (ns : Fin (k+1) → Nat)
    (l r : Wire (LiteralGates.Atom F) k) (pushed : Bool) (i : Nat)
    (eqn : GateSaturation.Equation b (data p ns pushed l r) i) (t : Q) :
    b.extension i t ↔ ∀ u : Q, let z := if pushed then b.pairValue t u else t
      let input := HenkinGates.input («I» := target b) (QuotientGates.values b p) (name b (ns 0))
      let regs := fun j : Fin k => b.extension (ns j.succ)
      ¬(l.readAt input regs z ∧ r.readAt input regs z) := by
  induction t using Quotient.inductionOn with
  | _ t =>
    apply (eqn t).trans
    let q := params p ns l r
    let arg := QuotientGates.inputAddress (E := QuotientGates.extended F) pushed
    let input := HenkinGates.input («I» := target b) (QuotientGates.values b p) (name b (ns 0))
    let regs := fun j : Fin k => b.extension (ns j.succ)
    have both (u : NumericTerm) : _ ↔ l.readAt input regs (Quotient.mk b.numberEquality (arg.symbol q t u)) ∧
        r.readAt input regs (Quotient.mk b.numberEquality (arg.symbol q t u)) := and_congr
      (QuotientGates.wire_correct b arith q (QuotientGates.values b p) (fun _ => rfl)
        _ _ l .here (chosen b p ns l) t u arg)
      (QuotientGates.wire_correct b arith q (QuotientGates.values b p) (fun _ => rfl)
        _ _ r (.there .here) (chosen b p ns r) t u arg)
    have key (u : NumericTerm) : Quotient.mk b.numberEquality (arg.symbol q t u) =
        (if pushed then b.pairValue (Quotient.mk _ t) (Quotient.mk _ u) else Quotient.mk _ t) := by
      cases pushed <;> rfl
    constructor
    · intro h v
      induction v using Quotient.inductionOn with
      | _ u => simpa only [key] using (not_congr (both u)).mp (h u)
    · intro h u
      apply (not_congr (both u)).mpr
      rw [key]
      exact h (Quotient.mk _ u)

private theorem read_gate (p : Params F) (ns : Fin (k+1) → Nat)
    (g : Gate (LiteralGates.Atom F) k) (i : Nat) (h : GateSaturation.Equation b (gateSpec p ns g) i) :
    b.extension i = g.readAt (HenkinGates.input («I» := target b) (QuotientGates.values b p) (name b (ns 0)))
      (HenkinGates.pair (target b)) (fun j => b.extension (ns j.succ)) := by
  funext t
  cases g with
  | nand l r => exact propext (read_data b arith p ns l r false i h t)
  | allNeg w => exact propext (read_data b arith p ns w w true i h t)

/-- Every tuple of names satisfying the tagged register equations gives the
    correct matrix value, including tuples chosen by the negative rule. -/
theorem read_matrix (p : Params F) (a : Formula sig [S] F) (ok : ArithMatrix a)
    (ns : Fin ((compile (GateCompiler.expression a (GateCompiler.initial F)) 0).size+1) → Nat)
    (registered : ∀ i, GateSaturation.Equation b (gateSpec p ns
      (LiteralGates.layout (compile (GateCompiler.expression a (GateCompiler.initial F)) 0).program Fin.elim0 i))
      (ns i.succ)) :
    b.facts (root p ns (compile (GateCompiler.expression a (GateCompiler.initial F)) 0).output) ↔
      a.satisfies (HenkinSource.sourceEnv (HenkinQuotient.expansion b) (QuotientGates.values b p) (name b (ns 0))) := by
  letI : Nonempty (HenkinGates.D (target b)) := (target b).nonempty N
  let ex := HenkinQuotient.expansion b
  let e := GateCompiler.expression a (GateCompiler.initial F)
  let c := compile e 0
  let v := @QuotientGates.values _ b F p
  let x := name b (ns 0)
  let input := HenkinGates.input («I» := target b) v x
  let regs := fun j : Fin c.size => b.extension (ns j.succ)
  have eqs : LiteralGates.Equations input (HenkinGates.pair (target b)) (LiteralGates.layout c.program Fin.elim0) regs :=
    fun i => read_gate b arith p ns _ _ (registered i)
  obtain ⟨q,_,exec⟩ := (LiteralGates.layout_iff c.program input _ Fin.elim0 regs).mp eqs
  have empty : q = Fin.elim0 := funext fun i => Fin.elim0 i
  subst q
  let w := c.output
  have bit := QuotientGates.wire_correct b arith (params p ns w w) v (fun _ => rfl)
    _ _ w .here (chosen b p ns w) (.numeral 0) (.numeral 0) (.literal 0)
  change b.facts (root p ns w) ↔ _
  apply bit.trans
  change w.readAt input regs (Quotient.mk _ (.numeral 0)) ↔ _
  rw [← exec]
  apply (compile_correct e 0 input (HenkinGates.pair (target b)) Fin.elim0 _).trans
  apply (HenkinSource.expression_correct ex
    (HenkinQuotient.operations b arith) a ok (GateCompiler.initial F) v x (Quotient.mk _ (.numeral 0))).trans
  exact iff_of_eq (congrArg a.satisfies (HenkinSource.initialEnv ex v x (Quotient.mk _ (.numeral 0))))

#print axioms read_matrix
end BMSBounds.GateWireSemantics

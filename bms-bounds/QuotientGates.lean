import ArithmeticSearch
import HenkinQuotient

/-! Actual signed equations delivered by the search realize arbitrary
finite circuit gates in the term quotient, at nonstandard arguments as well
as at all the standard numerals. -/
namespace BMSBounds.QuotientGates

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open BM4UpperIntrinsicQuantified (N S)
open ProofSearch DeclarationSearch
open ProofSearch.Arithmetic.Comparison (model)
open BM4GateProof.Arithmetic (Wire Gate)
open Item1StructuralExample (SortName)
variable [ops : BM4Numeric.Palette] (b : AtomicBranch)

private abbrev Num := Quotient b.numberEquality
private abbrev SetName := (model b).Carrier S
private abbrev rep (t : NumericTerm) : Num b := Quotient.mk _ t

def values : {F : SortContext sig} → Params F → Assignment (model b) F
  | _, .nil => Assignment.empty
  | _, .num t p => Assignment.push (sort := N) (rep b t) (values p)
  | _, .set i p => Assignment.push (M := model b) (sort := S) ⟨b.extension i,⟨i,rfl⟩⟩ (values p)

theorem represent {F : SortContext sig} (v : Assignment (model b) F) :
    ∃ p : Params F, @values _ b F p = @v := by
  induction F with
  | nil => exact ⟨.nil,by funext s i; cases i⟩
  | cons s F ih =>
    let tail : Assignment (model b) F := fun i => v (.there i)
    obtain ⟨p,hp⟩ := ih tail
    cases s with
    | num =>
      obtain ⟨t,ht⟩ := Quotient.exists_rep (v (.here : Variable (N::F) N))
      refine ⟨.num t p,?_⟩
      funext s i
      cases i with | here => exact ht | there i => exact congrFun (congrFun hp _) i
    | set =>
      obtain ⟨i,hi⟩ := (v (.here : Variable (S::F) S)).property
      refine ⟨.set i p,?_⟩
      funext s j
      cases j with | here => exact Subtype.ext hi | there j => exact congrFun (congrFun hp _) j

theorem numberLookup (p : Params F) (i : Variable F N) :
    rep b (ArithmeticSearch.numParam p i) = values b p i := by
  induction p with
  | nil => cases i
  | num t p ih => cases i with | here => rfl | there i => exact ih i
  | set k p ih => cases i with | there i => exact ih i

theorem setLookup (p : Params F) (i : Variable F S) :
    b.extension (ArithmeticSearch.setParam p i) = (values b p i).val := by
  induction p with
  | nil => cases i
  | num t p ih => cases i with | there i => exact ih i
  | set k p ih => cases i with | here => rfl | there i => exact ih i

abbrev extended (F : SortContext sig) : SortContext sig := S::S::F

def addr (arg : ArithmeticSearch.Address (extended F)) :
    LiteralGates.Address F → ArithmeticSearch.Address (extended F)
  | .arg => arg
  | .var i => .param (.there (.there i))
  | .lit n => .literal n
  | .pair l r => .pair (addr arg l) (addr arg r)
  | .index k x => .index k (addr arg x)

def wireName (v : Assignment (model b) F) (x : SetName b) (regs : Fin k → SetName b) :
    Wire (LiteralGates.Atom F) k → SetName b
  | .reg i => regs i
  | .input (.member _ s) => s.elim x (fun i => v i)
  | .input _ => x

def atom (name : Variable (extended F) S) (arg : ArithmeticSearch.Address (extended F)) :
    Wire (LiteralGates.Atom F) k → ArithmeticSearch.Atom (extended F)
  | .reg _ => .bit name arg
  | .input .falsum => .equals (.literal 0) (.literal 1)
  | .input (.equal l r) => .equals (addr arg l) (addr arg r)
  | .input (.member a _) => .bit name (addr arg a)

section
variable (arith : GateCompiler.ArithmeticOperations ops)
include arith
private noncomputable abbrev machine := (HenkinQuotient.expansion b).machine

theorem addr_correct (p : Params (extended F)) (v : Assignment (model b) F)
    (keeps : ∀ {s} (i : Variable F s), values b p (.there (.there i)) = v i)
    (t u : NumericTerm) (arg : ArithmeticSearch.Address (extended F)) (a : LiteralGates.Address F) :
    rep b ((addr arg a).symbol p t u) =
      HenkinGates.address (I := machine b) v (rep b (arg.symbol p t u)) a := by
  induction a with
  | arg => rfl
  | var i => exact (numberLookup b p _).trans (keeps i)
  | lit n => exact (HenkinQuotient.machine_number b arith n).symm
  | pair l r ih jh => exact congrArg₂ b.pairValue ih jh
  | index k a ih =>
    exact (congrArg (b.applyValue k) ih).trans (HenkinQuotient.index_eq b arith k _).symm

theorem wire_correct (p : Params (extended F)) (v : Assignment (model b) F)
    (keeps : ∀ {s} (i : Variable F s), values b p (.there (.there i)) = v i)
    (x : SetName b) (regs : Fin k → SetName b) (w : Wire (LiteralGates.Atom F) k)
    (name : Variable (extended F) S) (chosen : values b p name = wireName b v x regs w)
    (t u : NumericTerm) (arg : ArithmeticSearch.Address (extended F)) :
    b.facts ((atom name arg w).fact p t u) ↔
      w.readAt (HenkinGates.input (I := machine b) v x) (fun i => HenkinGates.mem (machine b) (regs i))
        (rep b (arg.symbol p t u)) := by
  have memberRead (a : ArithmeticSearch.Address (extended F)) :
      b.facts (.member (ArithmeticSearch.setParam p name) (a.symbol p t u)) ↔
        (wireName b v x regs w).val (rep b (a.symbol p t u)) := by
    change b.extension (ArithmeticSearch.setParam p name) (rep b (a.symbol p t u)) ↔ _
    rw [setLookup b p name,chosen]
  cases w with
  | reg i => exact memberRead arg
  | input a =>
    cases a with
    | falsum =>
      change b.facts (.equal (.numeral 0) (.numeral 1)) ↔ False
      exact ⟨fun h => Nat.zero_ne_one (HenkinQuotient.numeral_injective b (Quotient.sound h)),False.elim⟩
    | equal l r =>
      change b.facts (.equal _ _) ↔ _
      exact (Quotient.eq (r := b.numberEquality)).symm.trans (by
        rw [show Quotient.mk b.numberEquality _ = _ from addr_correct b arith p v keeps t u arg l,
          show Quotient.mk b.numberEquality _ = _ from addr_correct b arith p v keeps t u arg r]
        rfl)
    | member a name =>
      apply (memberRead (addr arg a)).trans
      rw [addr_correct b arith p v keeps t u arg a]
      rfl

def inputAddress (extended : Bool) : ArithmeticSearch.Address E :=
  if extended then .pair .atNumber .witness else .atNumber

private theorem one_gate (eqs : ArithmeticSearch.Equations b) (v : Assignment (model b) F)
    (x : SetName b) (regs : Fin k → SetName b) (l r : Wire (LiteralGates.Atom F) k)
    (pushed : Bool) :
    ∃ Y : SetName b, ∀ t : Num b, Y.val t ↔ ∀ u : Num b,
      let z := if pushed then b.pairValue t u else t
      ¬(l.readAt (HenkinGates.input (I := machine b) v x) (fun i => HenkinGates.mem (machine b) (regs i)) z ∧
        r.readAt (HenkinGates.input (I := machine b) v x) (fun i => HenkinGates.mem (machine b) (regs i)) z) := by
  let vals : Assignment (model b) (extended F) := Assignment.push (sort := S) (wireName b v x regs l)
    (Assignment.push (sort := S) (wireName b v x regs r) v)
  obtain ⟨p,hp⟩ := represent b vals
  have atSlot {s} (i : Variable (extended F) s) : values b p i = vals i := congrFun (congrFun hp _) i
  have keeps {s} (i : Variable F s) : values b p (.there (.there i)) = v i := atSlot _
  let arg := inputAddress (E := extended F) pushed
  obtain ⟨i,hi⟩ := eqs p (atom .here arg l) (atom (.there .here) arg r)
  refine ⟨⟨b.extension i,⟨i,rfl⟩⟩,fun t => ?_⟩
  induction t using Quotient.inductionOn with
  | _ t =>
    apply (hi t).trans
    have key (u : NumericTerm) : rep b (arg.symbol p t u) =
        (if pushed then b.pairValue (rep b t) (rep b u) else rep b t) := by cases pushed <;> rfl
    have both (u : NumericTerm) := and_congr
      (wire_correct b arith p v keeps x regs l .here (atSlot _) t u arg)
      (wire_correct b arith p v keeps x regs r (.there .here) (atSlot _) t u arg)
    constructor
    · intro assumes q
      induction q using Quotient.inductionOn with
      | _ u => simpa only [key] using (not_congr (both u)).mp (assumes u)
    · intro assumes u
      apply (not_congr (both u)).mpr
      rw [key]
      exact assumes (rep b u)

/-- Gate markers on the same search branch realize the complete arithmetic
circuit interface in its own two-sorted term quotient. -/
theorem closure_of_equations (eqs : ArithmeticSearch.Equations b) :
    HenkinGates.GateClosure (HenkinQuotient.expansion b).machine := by
  intro B F k g η x regs
  cases g with
  | nand l r =>
    obtain ⟨Y,h⟩ := one_gate b arith eqs η.freeVal x regs l r false
    exact ⟨Y,funext (fun t => propext (h t))⟩
  | allNeg w =>
    obtain ⟨Y,h⟩ := one_gate b arith eqs η.freeVal x regs w w true
    exact ⟨Y,funext (fun t => propext (h t))⟩

#print axioms closure_of_equations
end
end BMSBounds.QuotientGates

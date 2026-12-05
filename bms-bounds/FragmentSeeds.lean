import FragmentTransfer

/-! A strict row bound from one edge a row above the ordinary lower-bound
cliques. Only the two-column diagonal is needed. -/
namespace BMSBounds.FragmentSeeds

open YesMetaZFC.BMS StabilityFrame
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member)
open OrdinalChart (Code IsWellOrder)
open FormalEndpoint (number)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
variable {M : Structure.{0,0,0,0} sig}

/-- The first expansion with index one gives the immediately shorter seed. -/
theorem diagonal_one (h : Nat) : diagonal h 1 = Item1Reduction.Oracle.seedMatrix h :=
  Subtype.ext (validSeed_succ_expand_one h)

theorem rank_diagonal_one (h : Nat) : matrixRank (diagonal (h+1) 1) = rowLimit h := by
  rw [diagonal_one, rowLimit_eq_seedRank]

/-- The cap only lies above the edge. No row relation to the cap is required.
The history and order are those evaluated by the numerical certificate checker. -/
def Seed (h : Nat) (M : Structure.{0,0,0,0} sig) : Prop :=
  ∃ (W : Code M) (o E : Real M) (height a b cap : Num M), IsWellOrder W ∧
    (∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y) ∧
    DiagramRecursion.RowsOn W height o E ∧ W.lt b cap ∧
    DiagramFormula.historyEntry E (number M h) a b

theorem chartOfSeed (hM : Theory.Models M (theory (level+1))) {h : Nat} (seed : Seed h M) :
    FixedWidthDiagramChart (h+1) 1 M := by
  obtain ⟨W,o,E,height,a,b,cap,wo,ord,rows,bc,edge⟩ := seed
  have ab := ((SegmentRows.reflection wo ord rows bc.1).mp edge).1
  let ys : Fin 2 → Num M := Fin.cases a (fun _ => b)
  apply FragmentTransfer.fixedWidthChart_of_adjacent hM wo ord rows ys bc.2.1
  · exact Fin.cases (wo.trans ab bc) (fun _ => bc)
  · intro i
    have eq : i=0 := Subsingleton.elim i 0
    subst i
    exact edge

/-- A single *standard-width* chart in the next height gives a strict
inequality, since its initial diagonal has rank exactly the row limit. -/
theorem strict_of_twoColumnChart {n h : Nat} (supply : ∀ (M : Structure.{0,0,0,0} sig),
    Theory.Models M (theory n) → (widthGuard (h+1) 1).TrueIn M → FixedWidthDiagramChart (h+1) 1 M) :
    rowLimit h < pto n := by
  rw [← rank_diagonal_one]
  apply diagonalRank_lt_of_guard (widthGuard (h+1) 1) (widthGuard_arithmetic _ _) (widthGuard_standard _ _)
  intro M model guard
  exact cutMinimumFromRoot model _ _ _ (CertifiedPresentation.Raw.arithmetic _) <|
    fixedDiagramToRoot model (FragmentPairing.facts model) guard (supply M model guard)

theorem strict_of_seed {level h : Nat} (supply : ∀ (M : Structure.{0,0,0,0} sig),
    Theory.Models M (theory (level+1)) → Seed h M) : rowLimit h < pto (level+1) :=
  strict_of_twoColumnChart (fun M model _ => chartOfSeed model (supply M model))

#print axioms strict_of_seed
end BMSBounds.FragmentSeeds

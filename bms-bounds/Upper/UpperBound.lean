import Z2BM4.Equality
import SharedRanking

/-! The fixed-cap program theorem and its interface to upstream presentations.
    The unrestricted upstream compiler also gives a numeric cap depending on
    its Hilbert proof. The uniform extraction hypothesis is stated separately. -/

namespace BMSBounds.Upper

open YesMetaZFC.BMS StabilityFrame
open BM4FixedCap (Seq B)

private def withPalette [BM4Numeric.Palette] (p : Z2BM4.Presentation) (v : Nat) : Prop :=
  ∃ (comparison : BM4PassiveRules.FormulaR) (grade : Nat),
    (∀ y x, p.lt y x → comparison y x = 0) ∧
    Nonempty (Seq BM4Numeric.model v
      [B (BM4PassiveRules.nonemptySet BM4PassiveRules.P),
       B (BM4PassiveRules.noLeast comparison BM4PassiveRules.P)] grade)

/-- The number operations, arithmetic comparison and finite-grade program may
    depend on the presentation. The row cap is fixed outside these choices. -/
def CertifiedAt (p : Z2BM4.Presentation) (v : Nat) : Prop :=
  ∃ ops : BM4Numeric.Palette, @withPalette ops p v

/-- A numerical comparator for the actual relation of an upstream presentation. -/
noncomputable def comparison (p : Z2BM4.Presentation) (y x : Nat) : Nat := by
  classical
  exact if p.lt y x then 0 else 1

@[simp] theorem comparison_zero (p : Z2BM4.Presentation) (y x : Nat) :
    comparison p y x = 0 ↔ p.lt y x := by
  classical
  simp [comparison]

theorem comparison_computable (p : Z2BM4.Presentation) :
    Computable (fun a : Nat × Nat => comparison p a.1 a.2) := by
  obtain ⟨dec, runs⟩ := p.recursive
  apply (runs.cond (Computable.const (0 : Nat)) (Computable.const 1)).of_eq
  intro a
  by_cases h : Z2BM4.interprets p.formula a.1 a.2 <;>
    simp [comparison, Z2BM4.Presentation.lt, h]

/-- Index zero names the presentation's comparison on paired arguments.
    The remaining indices are available for any fixed sequence of number
    functions used by the derivation. -/
@[instance_reducible] noncomputable def palette (p : Z2BM4.Presentation) (operations : Nat → Nat → Nat) :
    BM4Numeric.Palette where
  pairCode := Nat.pair
  applyIndex
    | 0, z => comparison p z.unpair.1 z.unpair.2
    | k+1, z => operations k z

@[simp] theorem palette_comparison (p : Z2BM4.Presentation) (operations : Nat → Nat → Nat) (y x : Nat) :
    (palette p operations).applyIndex 0 ((palette p operations).pairCode y x) = 0 ↔ p.lt y x := by
  change comparison p (Nat.unpair (Nat.pair y x)).1 (Nat.unpair (Nat.pair y x)).2 = 0 ↔ _
  rw [Nat.unpair_pair]
  exact comparison_zero p y x

@[simp] theorem palette_index (p : Z2BM4.Presentation) (operations : Nat → Nat → Nat) (k z : Nat) :
    (palette p operations).applyIndex (k+1) z = operations k z := rfl

theorem certify [ops : BM4Numeric.Palette] (p : Z2BM4.Presentation) {v g : Nat}
    (comparison : BM4PassiveRules.FormulaR) (rep : ∀ y x, p.lt y x → comparison y x = 0)
    (proof : Seq BM4Numeric.model v [B (BM4PassiveRules.nonemptySet BM4PassiveRules.P),
      B (BM4PassiveRules.noLeast comparison BM4PassiveRules.P)] g) :
    CertifiedAt p v :=
  ⟨ops, comparison, g, rep, ⟨proof⟩⟩

theorem type_lt_rowOrdinal_of_certified (p : Z2BM4.Presentation) {v : Nat} (cap : 2 ≤ v)
    (compiled : CertifiedAt p v) : Ordinal.type p.lt < BM4PassiveRules.rowOrdinal v := by
  obtain ⟨ops, comparison, grade, rep, ⟨program⟩⟩ := compiled
  letI : BM4Numeric.Palette := ops
  exact BM4SharedRow.programBound cap rep program

theorem iSup_le_rowOrdinal_of_certified {ι : Type} (family : ι → Z2BM4.Presentation)
    {v : Nat} (cap : 2 ≤ v) (compiled : ∀ i, CertifiedAt (family i) v) :
    (⨆ i, Ordinal.type (family i).lt) ≤ BM4PassiveRules.rowOrdinal v := by
  apply Ordinal.iSup_le
  exact fun i => (type_lt_rowOrdinal_of_certified _ cap (compiled i)).le

local instance : IsWellOrder GeneratedArray GeneratedStrictDescent where
  wf := Z2BM4.bm4WellOrdered.wellFounded
  trichotomous a b hab hba :=
    (Z2BM4.bm4WellOrdered.trichotomy a b).resolve_right (fun h => h.elim hab hba)

/-- A strict bound for each actual Hilbert presentation, without any
    additional program certificate. This uses the proof-dependent cap of
    the upstream compiler, which can vary within one comprehension fragment. -/
theorem type_lt_rowOrdinal_proofCap (p : Z2BM4.Presentation) :
    Ordinal.type p.lt <
      BM4PassiveRules.rowOrdinal (Item1IntrinsicZ2Ranking.proofCap p.arithmetic p.derivation + 2) := by
  let v := Item1IntrinsicZ2Ranking.proofCap p.arithmetic p.derivation
  let source := Item1IntrinsicDescriptorHeap.fullSupply
  let cmd := Item1IntrinsicZ2Ranking.closedCommand (R := p.lt) p.arithmetic p.derivation
    (fun _ _ edge => edge)
  let initial := Item1IntrinsicLinkedExecution.start source v (v + 1) cmd.1 cmd.2
  have empty : Item1IntrinsicReceiptHistory.EnvSeen Item1IntrinsicSevenChallenger.P []
      initial.state.env := by
    rintro _ ⟨i, hi⟩
    cases i <;> contradiction
  obtain ⟨f, below, mono⟩ := Item1IntrinsicSourceRanking.rankFromEntry
    Z2BM4.bm4WellOrdered (Nat.lt_succ_self v) Item1IntrinsicSevenChallenger.externalP initial empty
  have bounded : Ordinal.type p.lt ≤ Ordinal.typein GeneratedStrictDescent initial.state.world.matrix := by
    rw [← Ordinal.type_subrel]
    exact Ordinal.type_le_iff'.mpr
      ⟨RelEmbedding.ofMonotone (fun x => ⟨f x, below x⟩) (fun _ _ h => mono h)⟩
  apply bounded.trans_lt
  exact (Ordinal.typein_lt_typein GeneratedStrictDescent).mpr
    (Item1IntrinsicFueledExecution.startBelow source v (v + 1) cmd.1)

/-- For each fixed cap there is an upstream Z₂ presentation too long to admit
    a program at that cap. A uniform fragment compiler must use its restriction
    on the Hilbert derivation. -/
theorem exists_presentation_not_certified (v : Nat) (cap : 2 ≤ v) :
    ∃ p : Z2BM4.Presentation, BM4PassiveRules.rowOrdinal v ≤ Ordinal.type p.lt ∧
      ¬ CertifiedAt p v := by
  obtain ⟨p, f, reflects⟩ := Z2BM4.fixedHeightCovers (v + 1)
  have long : BM4PassiveRules.rowOrdinal v ≤ Ordinal.type p.lt := by
    unfold BM4PassiveRules.rowOrdinal
    rw [← Ordinal.type_subrel]
    exact Ordinal.type_le_iff'.mpr ⟨RelEmbedding.ofMonotone f reflects⟩
  exact ⟨p, long, fun h => (type_lt_rowOrdinal_of_certified p cap h).not_ge long⟩

#print axioms type_lt_rowOrdinal_of_certified
#print axioms iSup_le_rowOrdinal_of_certified
#print axioms type_lt_rowOrdinal_proofCap
#print axioms exists_presentation_not_certified

end BMSBounds.Upper

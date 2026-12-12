import OmegaDescent.Copy

/-! The column at the end of a proper step can be chosen among
    the columns of the previous final omega model. -/
namespace BMSBounds.OmegaDescent
open YesMetaZFC.BMS StabilityFrame

namespace Table
open ExpansionReflectionState
variable (t : Table) {H : Nat} {X : Real}

theorem under (p : t.Projects) (names : t.Names H) {a : ValidArray}
    (u : StableRepresentation (t.frame H X) a) (q : Nat)
    (last : Fin a.raw.length) (lastEq : last.val + 1 = a.raw.length) :
    ∃ w : StableRepresentation (t.frame H X) (a.expand q),
      w.BoundedBy (u.label last) := by
  cases mx : maximalParentRow a.raw with
  | none =>
    have len : a.raw.length = last.val + 1 := lastEq.symm
    exact ⟨terminalExpansionRepresentation q last.val len mx u,
      terminalExpansionRepresentation_boundedBy q last.val len mx u⟩
  | some r =>
    let c := Classical.choice (exists_expansionContext_of_maximalParentRow_eq_some mx)
    have refl : FiniteReflectionPrinciple (t.frame H X) := t.reflect (X := X) p names
    let st := iteratedState c u refl (t.finite H X)
      (t.lt_trans p) (t.row_trans p) q
    let witness := st.reflectionWitness refl
    let w := st.boundedExpansionRepresentation witness
      (t.lt_trans p) (t.row_trans p)
    have bound : w.BoundedBy st.reflectionInput.lowerBound :=
      st.boundedExpansionRepresentation_boundedBy witness
        (t.lt_trans p) (t.row_trans p)
    let root : Fin c.blockLength := ⟨0,c.blockLength_pos⟩
    have eq : st.reflectionInput.lowerBound = u.label (st.upperColumn root) := by
      change st.current.label st.lowerBoundColumn = _
      simpa [lowerBoundColumn, upperColumn, root] using st.lastCopy_eq root
    have smaller : st.upperColumn root < last := by
      change c.parentColumn + 0 < last.val
      have h := c.parentColumn_lt_lastIndex
      have hlen := c.array_length
      omega
    refine ⟨w, ?_⟩
    intro i
    have e := bound i
    rw [eq] at e
    exact t.lt_trans p e (u.strictlyIncreasing smaller)

def Full (H : Nat) (X : Real) (m : Nat) : Prop :=
  ∃ f : Fin m → t.Label X, ∀ {i j : Fin m}, i < j →
    t.row (H - 1) (f i).val (f j).val

theorem start {a : ValidArray} (h : HeightDescent.height_l a ≤ H)
    (init : t.Full H X a.raw.length) :
    Nonempty (StableRepresentation (t.frame H X) a) := by
  obtain ⟨f,ok⟩ := init
  refine ⟨⟨f,fun ij => (ok ij).1, ?_⟩⟩
  intro k i j anc
  have small : k < H := by
    apply Nat.lt_of_not_ge
    intro kh
    have bad := isAncestor_trimZeroRows_eq_false_of_le a.raw (Nat.le_trans h kh)
      i.val j.val
    rw [a.trimmed_eq, anc] at bad
    contradiction
  have edge := ok (i := i) (j := j) (isAncestor_lt anc)
  exact ⟨small, edge.1,
    fun s hs => edge.2 s (Nat.le_trans hs (by omega))⟩

#print axioms under
#print axioms start
end Table
end BMSBounds.OmegaDescent

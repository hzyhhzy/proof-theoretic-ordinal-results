import Primitive
import SeedIndependence
import Hierarchy

/-! Cofinality and the first fragment that can prove each guarded
diagonal family, including the boundary between ACA₀ and Π¹₁-CA₀. -/

namespace BMSBounds

/-- Every ordinal below the fragment is the rank of a point of an
order presented with a finite proof in the fragment, and conversely. -/
theorem lt_pto_iff_typein (n : ℕ) (α : Ordinal.{0}) :
    α < pto n ↔ ∃ (q : FragmentPresentation n) (x : ℕ),
      Ordinal.typein q.toPresentation.lt x = α := by
  constructor
  · intro h
    by_contra! no
    apply h.not_ge
    apply Ordinal.iSup_le
    intro q
    by_contra! small
    obtain ⟨x,e⟩ := Ordinal.typein_surj q.toPresentation.lt small
    exact no q x e
  · rintro ⟨q,x,rfl⟩
    exact (Ordinal.typein_lt_type _ _).trans (Segment.presentation_lt_pto q)

/-- There is always room for a successor below the supremum. -/
theorem succ_lt_pto {n : ℕ} {α : Ordinal.{0}} (l : α < pto n) : Order.succ α < pto n := by
  obtain ⟨q,x,rfl⟩ := (lt_pto_iff_typein n α).mp l
  exact (Order.succ_le_iff.mpr (Ordinal.typein_lt_type _ _)).trans_lt
    (Segment.presentation_lt_pto q)

/-- The raw diagonal ranks are cofinal even without adding one. -/
theorem lt_pto_iff_diagonal (n : ℕ) (α : Ordinal.{0}) :
    α < pto n ↔ ∃ t : ℕ, α < matrixRank (diagonal (n+1) t) := by
  constructor
  · intro h
    by_contra! no
    apply (succ_lt_pto h).not_ge
    rw [pto_eq_rowLimit,rowLimit_eq_iSup_diagonal]
    exact Ordinal.iSup_le fun t => Order.succ_le_succ (no t)
  · rintro ⟨t,h⟩
    exact h.trans (next_diagonal_lt_pto_all n t)

theorem pto_eq_iSup_diagonal (n : ℕ) :
    pto n = ⨆ t : ℕ, matrixRank (diagonal (n+1) t) := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨t,u⟩ := (lt_pto_iff_diagonal n _).mp h
    exact u.not_ge (Ordinal.le_iSup (fun t => matrixRank (diagonal (n+1) t)) t)
  · exact Ordinal.iSup_le fun t => (next_diagonal_lt_pto_all n t).le

theorem pto_lt_z2Ordinal (n : ℕ) : pto n < Z2BM4.z2Ordinal :=
  (pto_eq_rowLimit n).trans_lt (rowLimit_lt_z2Ordinal _)

#print axioms lt_pto_iff_typein
#print axioms succ_lt_pto
#print axioms lt_pto_iff_diagonal
#print axioms pto_eq_iSup_diagonal
#print axioms pto_lt_z2Ordinal

theorem lt_pto_iff_primitive_typein (n : ℕ) (α : Ordinal.{0}) :
    α < pto n ↔ ∃ (q : PrimitivePresentation n) (x : ℕ),
      Ordinal.typein q.1.toPresentation.lt x = α := by
  constructor
  · intro l
    obtain ⟨t,v⟩ := (lt_pto_iff_diagonal n α).mp l
    obtain ⟨q,w⟩ := (next_guarded_diagonal n t).primitive
    exact ⟨q,Ordinal.typein_surj _ (v.trans w)⟩
  · rintro ⟨q,x,rfl⟩
    exact (lt_pto_iff_typein n _).mpr ⟨q.1,x,rfl⟩

theorem GuardedDiagonal.mono {m n h t : ℕ} (p : GuardedDiagonal m h t) (le : m ≤ n) :
    GuardedDiagonal n h t := by
  obtain ⟨g,a,u,e⟩ := p
  exact ⟨g,a,u,fun M hm => e M (fun s v => hm s (Hierarchy.theory_le le v))⟩

theorem guarded_seed_iff (n h : ℕ) : GuardedDiagonal n (h+1) 1 ↔ h ≤ n := by
  refine ⟨fun p => ?_,(next_guarded_diagonal h 1).mono⟩
  have bound := p.strict
  rw [FragmentSeeds.rank_diagonal_one,pto_eq_rowLimit,rowLimit_strictMono.lt_iff_lt] at bound
  omega

/-- The quantifier over widths is external. Each width may use its own
true arithmetic guard and its own finite derivation. -/
theorem guarded_diagonals_iff (n h : ℕ) : (∀ t, GuardedDiagonal n (h+1) t) ↔ h ≤ n :=
  ⟨fun e => (guarded_seed_iff _ _).mp (e 1),fun le t => (next_guarded_diagonal h t).mono le⟩

#print axioms lt_pto_iff_primitive_typein
#print axioms guarded_seed_iff
#print axioms guarded_diagonals_iff

end BMSBounds

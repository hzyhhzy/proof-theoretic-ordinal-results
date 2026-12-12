import ACA.Reduction

/-! One level of cuts costs at most exponentiation by ω. After all
cuts are gone, the rank of the input order is bounded by the tree height. -/

namespace BMSBounds.ACA
open Ordinal
variable {R : ℕ → ℕ → Prop} {k : ℕ} {α β : Ordinal.{0}}

open Form
variable {Γ : Ctx} {γ : Ordinal.{0}}

theorem join_lt (l : β < α) (r : γ < α) :
    omega0 ^ β + 1 + omega0 ^ γ < omega0 ^ α := by
  have principal := isPrincipal_add_omega0_opow α
  have m := (isNormal_opow one_lt_omega0).strictMono
  exact principal (principal (m l) (one_lt_opow.mpr ⟨one_lt_omega0,(zero_le.trans_lt l).ne'⟩))
    (m r)

theorem Der.lower (p : Der R (k+1) Γ α) : Der R k Γ (omega0 ^ α) := by
  have m := (isNormal_opow (one_lt_omega0 : 1 < (omega0 : Ordinal.{0}))).strictMono
  induction p with
  | bad a => exact .bad a
  | clash a b => exact .clash a b
  | pick a i l _ ih => exact .pick a i (m l) ih
  | split a l _ ih => exact .split a (fun i => m (l i)) ih
  | first l _ ih => exact .first (fun i => m (l i)) ih
  | down a l _ ih => exact .down a (fun i r => m (l i r)) ih
  | cut h l r _ _ ih jh =>
    rcases orient _ with g | g
    · exact (ih.reduce g h Set.Subset.rfl jh).raise (join_lt r l).le
    · exact (jh.reduce g h.dual Set.Subset.rfl (by simpa only [dual_dual] using ih)).raise
        (join_lt l r).le

theorem Der.eliminate (p : Der R k Γ α) (h : α < epsilon 0) :
    ∃ β, β < epsilon 0 ∧ Der R 0 Γ β := by
  induction k generalizing α with
  | zero => exact ⟨_,h,p⟩
  | succ k ih =>
    exact ih p.lower (((isNormal_opow one_lt_omega0).strictMono h).trans_eq (omega0_opow_epsilon _))

variable [IsWellOrder ℕ R]

def Above (R : ℕ → ℕ → Prop) [IsWellOrder ℕ R] (α : Ordinal.{0}) (Γ : Ctx) :=
  ∀ a ∈ Γ, ∃ i, a = lit i true ∧ α < typein R i

theorem Above.extend {i : ℕ} (s : Above R α Γ) (h : typein R i = α) (lt : β < α) :
    Above R β (insert (lit i true) Γ) := by
  rintro a (rfl | m)
  · exact ⟨_,rfl,lt.trans_eq h.symm⟩
  obtain ⟨j,e,l⟩ := s _ m
  exact ⟨_,e,lt.trans l⟩

theorem Der.rank (p : Der R 0 Γ α) (s : Above R α Γ) (t : α < type R) : False := by
  induction p with
  | bad m =>
    obtain ⟨_,e,_⟩ := s _ m
    cases e
  | clash _ m =>
    obtain ⟨_,e,_⟩ := s _ m
    cases e
  | pick m _ _ _ _ =>
    obtain ⟨_,e,_⟩ := s _ m
    cases e
  | split m _ _ _ =>
    obtain ⟨_,e,_⟩ := s _ m
    cases e
  | first l _ ih =>
    obtain ⟨i,e⟩ := typein_surj R t
    exact ih i (s.extend e (l i)) ((l i).trans t)
  | down m l _ ih =>
    obtain ⟨_,e,r⟩ := s _ m
    obtain rfl := (Form.lit.inj e).1
    obtain ⟨i,u⟩ := typein_surj R t
    have a := (typein_lt_typein R).mp (u.trans_lt r)
    exact ih i a (s.extend u (l i a)) ((l i a).trans t)
  | cut h => exact h.elim

theorem type_lt_of_derivation (p : Der R k ∅ α) (h : α < epsilon 0) : type R < epsilon 0 := by
  obtain ⟨β,b,d⟩ := p.eliminate h
  exact (le_of_not_gt (d.rank (fun _ m => m.elim))).trans_lt b

#print axioms type_lt_of_derivation

end BMSBounds.ACA

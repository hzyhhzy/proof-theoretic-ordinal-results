import Mathlib.SetTheory.Ordinal.CantorNormalForm

/-! The highest differing coefficient in base ω determines comparison below
an arbitrary power of ω. Exponents may range over any well-order. -/
namespace BMSBounds.OrdinalDigits
open Ordinal
universe u

private theorem splitCoeff {e x : Ordinal.{u}} (small : x / omega0 ^ e < omega0) :
    CNF.coeff omega0 x = Finsupp.single e (x / omega0 ^ e) + CNF.coeff omega0 (x % omega0 ^ e) := by
  have rem := Ordinal.mod_lt x (opow_ne_zero e omega0_ne_zero)
  have eq := Ordinal.div_add_mod x (omega0 ^ e)
  by_cases q : x / omega0 ^ e = 0
  · rw [q,mul_zero,zero_add] at eq
    rw [q,eq,Finsupp.single_zero,zero_add]
  · exact (congrArg (CNF.coeff omega0) eq.symm).trans (CNF.coeff_opow_mul_add one_lt_omega0 q small rem)

theorem highest_difference {x y α : Ordinal.{u}} (xy : x<y) (bound : y<omega0 ^ α) :
    ∃ e<α, CNF.coeff omega0 x e < CNF.coeff omega0 y e ∧
      ∀ d, e<d → CNF.coeff omega0 x d = CNF.coeff omega0 y d := by
  let e := log omega0 y
  have yn : y ≠ 0 := (zero_le.trans_lt xy).ne'
  have ea : e<α := (lt_opow_iff_log_lt one_lt_omega0 yn).mp bound
  let B : Ordinal := omega0 ^ e
  have bn : B ≠ 0 := opow_ne_zero _ omega0_ne_zero
  have qle : x/B ≤ y/B := div_le_left xy.le B
  have small : y/B < omega0 := div_opow_log_lt y one_lt_omega0
  have rx : x%B<B := Ordinal.mod_lt _ bn
  have ry : y%B<B := Ordinal.mod_lt _ bn
  have sx := splitCoeff (e:=e) (x:=x) (qle.trans_lt small)
  have sy := splitCoeff (e:=e) (x:=y) small
  have headx : CNF.coeff omega0 x e = x/B := by rw [sx,Finsupp.add_apply,Finsupp.single_eq_same,CNF.coeff_eq_zero_of_lt rx,add_zero]
  have heady : CNF.coeff omega0 y e = y/B := by rw [sy,Finsupp.add_apply,Finsupp.single_eq_same,CNF.coeff_eq_zero_of_lt ry,add_zero]
  rcases qle.lt_or_eq with lt | eq
  · refine ⟨e,ea,headx.trans_lt (lt.trans_eq heady.symm),fun d ed => ?_⟩
    have yd : y<omega0 ^ d := (lt_opow_iff_log_lt one_lt_omega0 yn).mpr ed
    rw [CNF.coeff_eq_zero_of_lt yd,CNF.coeff_eq_zero_of_lt (xy.trans yd)]
  · have rxy : x%B<y%B := by
      have big : B*(x/B) + x%B < B*(y/B) + y%B := by simpa only [div_add_mod] using xy
      rw [eq] at big
      exact lt_of_add_lt_add_left big
    obtain ⟨k,ke,less,higher⟩ := highest_difference rxy ry
    have dx (o : Ordinal) (ne : e≠o) :
        CNF.coeff omega0 x o = CNF.coeff omega0 (x%B) o := by
      rw [sx,Finsupp.add_apply,Finsupp.single_eq_of_ne' ne,zero_add]
    have dy (o : Ordinal) (ne : e≠o) :
        CNF.coeff omega0 y o = CNF.coeff omega0 (y%B) o := by
      rw [sy,Finsupp.add_apply,Finsupp.single_eq_of_ne' ne,zero_add]
    refine ⟨k,ke.trans ea,(dx _ ke.ne').trans_lt (less.trans_eq (dy _ ke.ne').symm),fun d kd => ?_⟩
    rcases eq_or_ne e d with rfl | ne
    · exact headx.trans (eq.trans heady.symm)
    · exact (dx _ ne).trans ((higher _ kd).trans (dy _ ne).symm)
termination_by y
decreasing_by exact mod_opow_log_lt_self _ yn

theorem coeff_finite (x e : Ordinal.{u}) : CNF.coeff omega0 x e < omega0 := by
  by_cases h : e ∈ (CNF omega0 x).map Prod.fst
  · obtain ⟨⟨i,c⟩,mem,eq⟩ := List.mem_map.mp h
    subst e
    rw [CNF.coeff_of_mem_CNF mem]
    exact CNF.snd_lt one_lt_omega0 mem
  · rw [CNF.coeff_of_notMem_CNF h]
    exact omega0_pos

noncomputable def digit (x e : Ordinal.{u}) : Nat := Classical.choose (lt_omega0.mp (coeff_finite x e))

theorem cast_digit (x e : Ordinal.{u}) : (digit x e : Ordinal) = CNF.coeff omega0 x e :=
  (Classical.choose_spec (lt_omega0.mp (coeff_finite x e))).symm

noncomputable def digits (x : Ordinal.{u}) : Ordinal.{u} →₀ Nat := by
  classical
  refine Finsupp.onFinset (CNF.coeff omega0 x).support (digit x) (fun e ne => ?_)
  apply Finsupp.mem_support_iff.mpr
  rw [← cast_digit]
  exact Nat.cast_ne_zero.mpr ne

theorem digits_apply (x e : Ordinal.{u}) : digits x e = digit x e := rfl

/-- The finite natural coefficients indexed by an arbitrary well-order. -/
noncomputable def indexed {W : Type u} (r : W → W → Prop) [IsWellOrder W r] (x : Ordinal.{u}) : W →₀ Nat :=
  Finsupp.comapDomain (typein r) (digits x) (typein_injective r).injOn

theorem indexed_cast {W : Type u} (r : W → W → Prop) [IsWellOrder W r] (x : Ordinal.{u}) (w : W) :
    (indexed r x w : Ordinal) = CNF.coeff omega0 x (typein r w) := cast_digit ..

theorem indexed_difference {W : Type u} (r : W → W → Prop) [IsWellOrder W r]
    {x y : Ordinal.{u}} (lt : x<y) (bound : y < omega0 ^ type r) :
    ∃ w : W, indexed r x w < indexed r y w ∧ ∀ z, r w z → indexed r x z = indexed r y z := by
  obtain ⟨e,er,h,higher⟩ := highest_difference lt bound
  obtain ⟨w,rfl⟩ := typein_surj r er
  refine ⟨w,?_,fun z wz => ?_⟩
  · have p := (indexed_cast r x w).trans_lt (h.trans_eq (indexed_cast r y w).symm)
    exact_mod_cast p
  · have p := (indexed_cast r x z).trans ((higher _ ((typein_lt_typein r).mpr wz)).trans (indexed_cast r y z).symm)
    exact_mod_cast p

#print axioms indexed_difference
end BMSBounds.OrdinalDigits

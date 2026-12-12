import ColumnDescent.Localization

/-! The finite relative reflection principle implies a lower bound in
the original proof-theoretic ordinal. There is one instance per standard
width, with no uniform internal quantifier over widths. -/

namespace BMSBounds.ColumnDescent
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
variable {M : Structure.{0,0,0,0} sig}
open Context (Ar Tm V)

theorem supply_of_reflection {n h : Nat} (hm : Theory.Models M (theory (n+1)))
    (hh : 1 ≤ h) (refl : RelativeReflection M h) (t : Nat) : LocalSupply M h t := by
  intro P
  obtain ⟨X,R,ep,er,r⟩ := payload hm P
  obtain ⟨L,U,⟨A⟩⟩ := refl X (t+1)
  obtain ⟨B⟩ := Book.existsBook hm A.top
  obtain ⟨chain⟩ := B.chain hm A
  have names := B.names hm er r
  have pos : below (zero M) (number M h) := (FiniteLabels.number_lt hm 0 h).mpr hh
  exact ⟨_,_,B.named hm ep names chain pos⟩

/-- A principle about coded models of the two-sorted language only.
It does not mention the order under study. -/
def FragmentReflection (n : Nat) :=
  ∀ M : Structure.{0,0,0,0} sig, Theory.Models M (theory n) → RelativeReflection M n

end BMSBounds.ColumnDescent

namespace BMSBounds
open ColumnDescent

/-- Conditional only on finite relative reflection with the numerical
tests specified in `ColumnDescent.Principle`. The conclusion uses the
actual Hilbert-derivation ordinal of `theory n`. -/
theorem rowLimit_le_pto_of_reflection (n : Nat) (hn : 1 ≤ n) (refl : FragmentReflection n) :
    rowLimit n ≤ pto n := by
  cases n with
  | zero => omega
  | succ n =>
    exact rowLimit_le_pto_of_supply (fun t M hm =>
      supply_of_reflection hm hn (refl M hm) t)

theorem rowLimit_lt_next_pto_of_reflection (n : Nat) (refl : FragmentReflection (n+1)) :
    rowLimit n < pto (n+1) :=
  (rowLimit_strictMono (Nat.lt_succ_self n)).trans_le
    (rowLimit_le_pto_of_reflection _ (Nat.succ_pos n) refl)

#print axioms ColumnDescent.supply_of_reflection
#print axioms rowLimit_le_pto_of_reflection
#print axioms rowLimit_lt_next_pto_of_reflection
end BMSBounds

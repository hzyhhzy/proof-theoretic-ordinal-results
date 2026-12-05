import FragmentPairing
import HenkinGateGraphs

/-! A relation defined by one existential set witness and an arithmetic
matrix can be collected in the finite fragment. The comparison is over
the actual Henkin structure, including both number and set parameters. -/
namespace BMSBounds.AnalyticGraphs
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramFormula (N S NT)
open DiagramColumns (Num Real member column pair pairAt)
variable {M : Structure.{0,0,0,0} sig} {n : Nat} {F : SortContext sig}

theorem unary (hM : Theory.Models M (theory (n+1))) (d : Formula sig [S] (N::F))
    (ar : ArithMatrix d) (η : Env M [] F) : ∃ C : Real M, ∀ z,
      member z C ↔ ∃ X : Real M, d.satisfies ((η.pushFree (sort := N) z).pushBound (sort := S) X) := by
  let comp : OpenFormula sig (N::F) := .forallE S (.neg d)
  obtain ⟨D,without⟩ := DiagramColumns.comprehension_read comp
    (hM _ (.comprehension _ (.all (.matrix ar)))) η
  let opposite : OpenFormula sig [N,S] := .neg (.rel () (.cons (.fvar .here) (.cons (.fvar (.there .here)) .nil)))
  obtain ⟨C,hC⟩ := DiagramColumns.comprehension_read opposite (hM _ (.comprehension _ (.matrix trivial)))
    ((Env.empty (M := M)).pushFree (sort := S) D)
  refine ⟨C,fun z => (hC z).trans ?_⟩
  change ¬member z D ↔ _
  rw [without]; change (¬∀ X : Real M, ¬_) ↔ _
  push Not; rfl

private def bind (F : SortContext sig) : Substitution sig [S] (N::N::F) [N,N,S] (N::F) :=
  .map (fun v => match v with
      | .here => .bvar (.there (.there .here))
      | .there i => nomatch i)
    (fun v => match v with
      | .here => .bvar .here
      | .there .here => .bvar (.there .here)
      | .there (.there j) => .fvar (.there j))

private def paired (d : Formula sig [S] (N::N::F)) : Formula sig [S] (N::F) := .existsE N <| .existsE N <|
  .conj (.equal (.fvar .here) (pairAt (.bvar (.there .here)) (.bvar .here))) (d.substitute (bind F))

private theorem read (d : Formula sig [S] (N::N::F)) (η : Env M [] F) (z : Num M) (X : Real M) :
    (paired d).satisfies ((η.pushFree (sort := N) z).pushBound (sort := S) X) ↔
      ∃ i j : Num M, z=pair i j ∧ d.satisfies (((η.pushFree (sort := N) i).pushFree (sort := N) j).pushBound (sort := S) X) := by
  simp only [paired,Formula.satisfies,Formula.satisfies_substitute]
  apply exists_congr; intro i; apply exists_congr; intro j
  apply and_congr Iff.rfl
  apply Iff.of_eq; apply congrArg d.satisfies; apply Env.ext
  · intro _ v; cases v with | here => rfl | there w => cases w
  · intro s v; cases s <;> cases v <;> first | rfl | (rename_i w; cases w <;> rfl)

theorem binary (hM : Theory.Models M (theory (n+1))) (d : Formula sig [S] (N::N::F))
    (ar : ArithMatrix d) (η : Env M [] F) : ∃ R : Real M, ∀ i j,
      column R i j ↔ ∃ X : Real M, d.satisfies (((η.pushFree (sort := N) i).pushFree (sort := N) j).pushBound (sort := S) X) := by
  have matrix : ArithMatrix (paired d) := ⟨rfl,rfl,rfl,HenkinGateGraphs.substitute_arith _ ar _⟩
  obtain ⟨R,hr⟩ := unary hM (paired d) matrix η
  refine ⟨R,fun i j => (hr (pair i j)).trans ?_⟩
  apply exists_congr; intro X; rw [read]
  constructor
  · rintro ⟨i',j',eq,truth⟩
    obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hM eq
    exact truth
  · exact fun truth => ⟨i,j,rfl,truth⟩

#print axioms binary
end BMSBounds.AnalyticGraphs

import HenkinGates
import ColumnMatrix
import ProofSearch

/-! Column packing in a possibly nonstandard number domain. Only finite
unions, one-column projections and arithmetical comprehension occur. -/
namespace BMSBounds.HenkinColumns

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open BM4UpperIntrinsicQuantified (N S)
open HenkinGates (D Sets mem)

variable {I : Structure.{0,0,0,0} sig}

def address (I : Structure sig) (i : Nat) (x : D I) :=
  Z2BM4.DiagramColumns.pair (Z2BM4.FormalEndpoint.number I i) x

private theorem numeral_read (i : Nat) (η : Env I B F) :
    (ColumnMatrix.numeral i).eval η = Z2BM4.FormalEndpoint.number I i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change I.funcInterp .succ (.cons ((ColumnMatrix.numeral i).eval η) .nil) = _
    rw [ih]; rfl

theorem code_read (η : Env I B F) (i : Nat) (x : Term sig B F N) :
    (ColumnMatrix.codeTerm i x).eval η = address I i (x.eval η) := by
  let add (a b : D I) := I.funcInterp .add (.cons a (.cons b .nil))
  let mul (a b : D I) := I.funcInterp .mul (.cons a (.cons b .nil))
  change add (mul (add ((ColumnMatrix.numeral i).eval η) _) (add ((ColumnMatrix.numeral i).eval η) _))
    ((ColumnMatrix.numeral i).eval η) = _
  rw [numeral_read]; rfl

def Disjoint (I : Structure sig) : Prop :=
  ∀ i j (x y : D I), address I i x = address I j y → i = j ∧ x = y

private def collision (i j : Nat) : Sentence sig :=
  let x : Term sig [N,N] [] N := .bvar (.there .here)
  let y : Term sig [N,N] [] N := .bvar .here
  .forallE N (.forallE N (.imp (.equal (ColumnMatrix.codeTerm i x) (ColumnMatrix.codeTerm j y))
    (if i=j then .equal x y else .falsum)))

private theorem collision_read (i j) : (collision i j).TrueIn I ↔
    ∀ x y : D I, address I i x = address I j y → i=j ∧ x=y := by
  by_cases eq : i=j
  · simp only [collision,eq,if_true,Formula.TrueIn,Formula.satisfies,code_read,true_and]
    rfl
  · simp only [collision,Formula.TrueIn,Formula.satisfies,code_read,eq,false_and]
    rfl

theorem quotient_disjoint (p : Z2BM4.Presentation) :
    letI := ProofSearch.Arithmetic.palette p (ProofSearch.Arithmetic.Comparison.primitives p)
    ∀ b : ProofSearch.AtomicBranch, Disjoint (ProofSearch.Arithmetic.Comparison.model b) := by
  letI := ProofSearch.Arithmetic.palette p (ProofSearch.Arithmetic.Comparison.primitives p)
  intro b i j
  apply (collision_read i j).mp
  apply ProofSearch.Arithmetic.Comparison.true_arithmetic p _ _ _ b
  · by_cases eq : i=j <;> simp only [collision,if_pos,eq] <;> repeat' constructor
  · apply (collision_read i j).mpr
    exact fun x y h => ColumnMatrix.code_inj (i := i) (j := j) (x := x) (y := y) (by
      have read (k z : Nat) : address fullModel k z = ColumnMatrix.code k z := by
        have num : Z2BM4.FormalEndpoint.number fullModel k = k := by induction k with
          | zero => rfl
          | succ k ih => exact congrArg Nat.succ ih
        unfold address; rw [num]; rfl
      simpa only [read] using h)

private def takeColumn (j : Nat) : Formula sig [N] [S] :=
  .rel () (.cons (ColumnMatrix.codeTerm j (.bvar .here)) (.cons (.fvar .here) .nil))

private def addColumn (j : Nat) : Formula sig [N] [S,S] :=
  let old := Formula.rel (σ := sig) () (.cons (.bvar .here) (.cons (.fvar .here) .nil))
  let part := Formula.rel (σ := sig) () (.cons (.bvar .here) (.cons (.fvar (.there .here)) .nil))
  .disj old (.existsE N (.conj (.equal (ColumnMatrix.codeTerm j (.bvar .here)) (.bvar (.there .here))) part))

private theorem take (comp : HenkinGates.ArithmeticComprehension I) (j : Nat) (X : Sets I) :
    ∃ Y : Sets I, ∀ t, mem I Y t ↔ mem I X (address I j t) := by
  obtain ⟨Y,h⟩ := comp (takeColumn j) trivial ((Env.empty (M := I)).pushFree (sort := S) X)
  refine ⟨Y,fun t => (h t).trans ?_⟩
  change mem I X ((ColumnMatrix.codeTerm j _).eval _) ↔ _
  rw [code_read]; rfl

private theorem insert (comp : HenkinGates.ArithmeticComprehension I) (j : Nat) (A X : Sets I) :
    ∃ Y : Sets I, ∀ z, mem I Y z ↔ mem I A z ∨ ∃ t, address I j t = z ∧ mem I X t := by
  have ar : ArithMatrix (addColumn j) := ⟨trivial,rfl,rfl,trivial⟩
  obtain ⟨Y,h⟩ := comp (addColumn j) ar (((Env.empty (M := I)).pushFree (sort := S) X).pushFree (sort := S) A)
  refine ⟨Y,fun z => (h z).trans ?_⟩
  simp only [addColumn,Formula.satisfies,code_read]
  rfl

private theorem join (comp : HenkinGates.ArithmeticComprehension I) (k : Nat)
    (X : Fin k → Sets I) : ∃ Y : Sets I, ∀ z, mem I Y z ↔ ∃ (i : Fin k) (t : D I), address I i t=z ∧ mem I (X i) t := by
  induction k with
  | zero =>
    obtain ⟨Y,h⟩ := comp (.falsum : Formula sig [N] []) trivial Env.empty
    exact ⟨Y,fun z => (h z).trans ⟨False.elim,fun ⟨i,_⟩ => Fin.elim0 i⟩⟩
  | succ k ih =>
    obtain ⟨A,hA⟩ := ih (fun i => X i.castSucc)
    obtain ⟨Y,hY⟩ := insert comp k A (X (Fin.last k))
    refine ⟨Y,fun z => (hY z).trans ?_⟩
    rw [hA]
    constructor
    · rintro (⟨i,t,h⟩ | ⟨t,h⟩)
      · exact ⟨i.castSucc,t,h⟩
      · exact ⟨Fin.last k,t,h⟩
    · rintro ⟨i,t,h⟩
      exact Fin.lastCases (motive := fun i => address I i t=z ∧ mem I (X i) t → _)
        (fun a => Or.inr ⟨t,a⟩) (fun i a => Or.inl ⟨i,t,a⟩) i h

structure Columns (I : Structure sig) where
  slice : Sets I → Nat → Sets I
  reads : ∀ X j t, mem I (slice X j) t ↔ mem I X (address I j t)
  packs : ∀ k (X : Fin k → Sets I), ∃ Y, ∀ i : Fin k, slice Y i = X i

noncomputable def columns (comp : HenkinGates.ArithmeticComprehension I) (apart : Disjoint I)
    (ext : ∀ X Y : Sets I, (∀ t, mem I X t ↔ mem I Y t) → X=Y) : Columns I where
  slice X j := (take comp j X).choose
  reads X j := (take comp j X).choose_spec
  packs k X := by
    obtain ⟨Y,read⟩ := join comp k X
    refine ⟨Y,fun i => ext _ _ fun t => ((take comp i Y).choose_spec t).trans ((read _).trans ?_)⟩
    constructor
    · rintro ⟨l,u,eq,mem⟩
      obtain ⟨hi,rfl⟩ := apart l i u t eq
      exact (Fin.ext hi) ▸ mem
    · intro h; exact ⟨i,t,rfl,h⟩

end BMSBounds.HenkinColumns

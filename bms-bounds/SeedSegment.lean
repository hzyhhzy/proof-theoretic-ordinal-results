import FragmentSeeds

/-! An unpadded presentation of the strict predecessors of a diagonal. Noncanonical and unrelated codes have no edges. -/

namespace BMSBounds.Segment
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramFormula (N S NT)
open DiagramColumns (Num Real member below)
open CertifiedPresentation (Binary Unary Rel Holds at₁ at₂ at₁_read at₂_read comparison_read)
open Item1IntrinsicSevenChallenger (sentence)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open FormalEndpoint (number)
variable {M : Structure.{0,0,0,0} sig} {n h t : Nat}

/-- Only codes of generated matrices strictly below the displayed root participate.
The last conjunct is the actual BM4 comparison on these codes. -/
noncomputable def segment (h t : Nat) : Binary :=
  let y : NT [] [N,N] := .fvar .here
  let x : NT [] [N,N] := .fvar (.there .here)
  let r := CertifiedPresentation.Raw.formula h
  let c := cutNumeral (B:=[]) (F:=[N,N]) (diagonalCode h t)
  .conj (at₁ (rowActive h) y) (.conj (at₁ (rowActive h) x)
    (.conj (at₂ r y c) (.conj (at₂ r x c) r)))

/-- The arithmetic guard is true in the standard model. -/
noncomputable def guarded (h t : Nat) := guardFormula (widthGuard h t) (segment h t)

theorem arithmetic (h t : Nat) : Arithmetic (segment h t) := by
  have ar := CertifiedPresentation.Raw.arithmetic h
  exact ⟨ar.1.1,ar.1.2.1,arithmetic_subst _ _ ar,arithmetic_subst _ _ ar,ar⟩

theorem guard_arithmetic (h t : Nat) : Arithmetic (guarded h t) :=
  ⟨arithmetic_subst _ _ (widthGuard_arithmetic h t),arithmetic h t⟩

noncomputable abbrev raw (h : Nat) := CertifiedPresentation.Raw.formula h

theorem read (h t : Nat) (y x : Num M) :
    let c := number M (diagonalCode h t)
    Rel (segment h t) y x ↔ Holds (rowActive h) y ∧ Holds (rowActive h) x ∧
      Rel (raw h) y c ∧ Rel (raw h) x c ∧ Rel (raw h) y x := by
  change (segment h t).satisfies _ ↔ _
  simp only [segment,Formula.satisfies,at₁_read,at₂_read,cutNumeral_model]
  rfl

theorem guarded_read (h t : Nat) (y x : Num M) :
    Rel (guarded h t) y x ↔ (widthGuard h t).TrueIn M ∧ Rel (segment h t) y x := by
  change (guarded h t).satisfies _ ↔ _
  simp only [guarded,guardFormula,Formula.satisfies,Formula.satisfies_substitute]
  apply and_congr_left
  intro _
  apply Iff.of_eq
  apply congrArg (fun e => (widthGuard h t).satisfies e)
  apply Env.ext <;> intro k v <;> cases v

theorem active (h x : Nat) : Holds (M:=fullModel) (rowActive h) x ↔ Comparison.Active h x := by
  open CertifiedPresentation.Raw in
    exact (CertifiedPresentation.guardedActive_read _ _ _).trans
      (Iff.trans ⟨And.left,fun v => ⟨v,CertifiedPresentation.canonical_exists fullModel_models
        _ _ (hasCandidate (tables h) x)⟩⟩ (good_standard (tables h) x))

open YesMetaZFC.BMS StabilityFrame
open ConstructibleBridge.ArithmeticPresentation (code_l decode_l decode_code_l norm_code_l)

theorem raw_read {y x : Nat} (v : Comparison.Active h y) (w : Comparison.Active h x) :
    Rel (M:=fullModel) (raw h) y x ↔ GeneratedStrictDescent (decode_l y) (decode_l x) := by
  rw [raw,CertifiedPresentation.Raw.standard]
  simp [Comparison.Padded,v,w]

theorem endpoint (h t : Nat) : Comparison.Active h (diagonalCode h t) :=
  ⟨norm_code_l _,by rw [diagonalCode,decode_code_l]; exact diagonal_height h t⟩

/-- Exact standard interpretation, including codes outside the segment. -/
theorem standard (h t y x : Nat) :
    Rel (M:=fullModel) (segment h t) y x ↔
      Comparison.Active h y ∧ Comparison.Active h x ∧
      GeneratedStrictDescent (decode_l y) (diagonal h t) ∧
      GeneratedStrictDescent (decode_l x) (diagonal h t) ∧
      GeneratedStrictDescent (decode_l y) (decode_l x) := by
  have num (i : Nat) : number fullModel i = i := by
    induction i with | zero => rfl | succ i ih => exact congrArg Nat.succ ih
  have d : decode_l (diagonalCode h t) = diagonal h t := decode_code_l _
  simp only [read,active,num]
  refine and_congr_right fun v => and_congr_right fun w => ?_
  rw [raw_read v (endpoint h t),raw_read w (endpoint h t),raw_read v w,d]

theorem guarded_standard (h t y x : Nat) :
    Rel (M:=fullModel) (guarded h t) y x ↔ Rel (M:=fullModel) (segment h t) y x :=
  (guarded_read (M:=fullModel) h t y x).trans (and_iff_right (widthGuard_standard h t))

theorem coded (h t : Nat) (a b : GeneratedArray) :
    Rel (M:=fullModel) (segment h t) (code_l a) (code_l b) ↔
      GeneratedStrictDescent a (diagonal h t) ∧ GeneratedStrictDescent b (diagonal h t) ∧
        GeneratedStrictDescent a b := by
  rw [standard,decode_code_l,decode_code_l]
  refine ⟨fun q => q.2.2,fun q => ⟨?_,?_,q⟩⟩
  · exact ⟨norm_code_l _,by rw [decode_code_l]; exact (height_le_of_descent q.1).trans (diagonal_height h t)⟩
  · exact ⟨norm_code_l _,by rw [decode_code_l]; exact (height_le_of_descent q.2.1).trans (diagonal_height h t)⟩

theorem seed (h : Nat) (a b : GeneratedArray) :
    Rel (M:=fullModel) (segment (h+1) 1) (code_l a) (code_l b) ↔
      HeightDescent.height_l a.val ≤ h ∧ HeightDescent.height_l b.val ≤ h ∧
        GeneratedStrictDescent a b := by
  rw [coded,FragmentSeeds.diagonal_one,←rows_iff_below_seed,←rows_iff_below_seed]

/-- Canonical codes in the strict segment, omitting the isolated numbers. -/
abbrev Codes (h t : Nat) :=
  {x : Nat // Comparison.Active h x ∧ GeneratedStrictDescent (decode_l x) (diagonal h t)}

def lt (h t : Nat) (x y : Codes h t) := Rel (M:=fullModel) (segment h t) x.val y.val

theorem pairs (h t : Nat) (x y : Nat) :
    Rel (M:=fullModel) (segment h t) x y ↔
      ∃ a b : Codes h t, x=a.val ∧ y=b.val ∧ lt h t a b := by
  constructor
  · intro w
    obtain ⟨f,g,u,v,_⟩ := (standard h t x y).mp w
    exact ⟨⟨x,f,u⟩,⟨y,g,v⟩,rfl,rfl,w⟩
  · rintro ⟨_,_,rfl,rfl,w⟩
    exact w

noncomputable def iso (h t : Nat) :
    lt h t ≃r Subrel GeneratedStrictDescent (fun x => GeneratedStrictDescent x (diagonal h t)) where
  toEquiv := {
    toFun := fun x => ⟨decode_l x.val,x.property.2⟩
    invFun := fun x => ⟨code_l x.val,⟨norm_code_l _,by
      rw [decode_code_l]
      exact (height_le_of_descent x.property).trans (diagonal_height h t)⟩,by
        rw [decode_code_l]; exact x.property⟩
    left_inv := fun x => Subtype.ext x.property.1.1
    right_inv := fun x => Subtype.ext (decode_code_l x.val) }
  map_rel_iff' := by
    intro a b
    exact Iff.symm ((standard h t a.val b.val).trans
      ⟨fun q => q.2.2.2.2,fun r => ⟨a.property.1,b.property.1,a.property.2,b.property.2,r⟩⟩)

attribute [local instance] generatedDescentWellOrder

instance (h t : Nat) : IsWellOrder (Codes h t) (lt h t) :=
  (iso h t).toRelEmbedding.isWellOrder

theorem orderType (h t : Nat) :
    Ordinal.type (lt h t) = matrixRank (diagonal h t) := by
  unfold matrixRank
  rw [←Ordinal.type_subrel]
  exact Ordinal.type_eq.mpr ⟨iso h t⟩

theorem seed_type (h : Nat) : Ordinal.type (lt (h+1) 1) = rowLimit h :=
  (orderType _ _).trans (FragmentSeeds.rank_diagonal_one h)

theorem a4_type : Ordinal.type (lt 4 1) = rowLimit 3 := seed_type 3

#print axioms orderType
#print axioms a4_type
#print axioms standard
#print axioms seed

end BMSBounds.Segment

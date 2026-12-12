import SeedSegment

/-! Removing or restoring the numerical padding preserves the minimum principle even in nonstandard fragment models. -/

namespace BMSBounds.Segment
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramFormula (N S NT)
open DiagramColumns (Num Real member below)
open CertifiedPresentation (Binary Unary Rel Holds at₁ at₂ at₁_read at₂_read comparison_read)
open Item1IntrinsicSevenChallenger (sentence)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open FormalEndpoint (number)
variable {M : Structure.{0,0,0,0} sig} {n h t : Nat}

def Minimum (M : Structure.{0,0,0,0} sig) (r : Binary) :=
  ∀ P : Real M, (∃ x, member x P) →
    ∃ x, member x P ∧ ∀ y, Rel r y x → ¬member y P

theorem minimum_iff (r : Binary) : (sentence r).TrueIn M ↔ Minimum M r := by
  exact (Item1CounterexampleSource.satisfies_iff_minimumSentence language.toMembership _ M).symm.trans
    (Item1CounterexampleSource.satisfies_iff_minimal language.toMembership _ M)

theorem restrict {r s : Binary} (min : Minimum M s) (sub : ∀ y x : Num M, Rel r y x → Rel s y x) :
    Minimum M r := by
  intro P b
  obtain ⟨x,m,l⟩ := min P b
  exact ⟨x,m,fun y v => l y (sub y x v)⟩

theorem cut_read (h t : Nat) (y x : Num M) :
    let c := number M (diagonalCode h t)
    Rel (diagonalFormula h t) y x ↔
      (Rel (raw h) y c ∧ Rel (raw h) x c ∧ Rel (raw h) y x) ∨
      (Rel (raw h) y c ∧ ¬Rel (raw h) x c) ∨
      (¬Rel (raw h) y c ∧ ¬Rel (raw h) x c ∧ below y x) := by
  change (cutFormula (raw h) (diagonalCode h t)).satisfies _ ↔ _
  simp only [cutFormula,Formula.satisfies,at₂_read,cutNumeral_model,DiagramColumns.below_read]
  rfl

theorem from_cut (u : Minimum M (diagonalFormula h t)) : Minimum M (segment h t) :=
  restrict u fun y x w => (cut_read _ _ y x).mpr (.inl ((read _ _ y x).mp w).2.2)

private theorem filter (hm : Theory.Models M (theory n)) (r : Binary) (ar : Arithmetic r)
    (P : Real M) (c : Num M) :
    ∃ Q : Real M, ∀ x, member x Q ↔ member x P ∧ Rel r x c := by
  let x : NT [] [N,N,S] := .fvar .here
  let f : OpenFormula sig [N,N,S] := .conj
    (.rel () (.cons x (.cons (.fvar (.there (.there .here))) .nil)))
    (at₂ r x (.fvar (.there .here)))
  have q : ArithMatrix f := ⟨trivial,arithmeticWithParameters _ (arithmetic_subst _ _ ar)⟩
  obtain ⟨Q,w⟩ := DiagramColumns.comprehension_read f (hm _ (.comprehension _ (.matrix q)))
    (((Env.empty (M:=M)).pushFree (sort:=S) P).pushFree (sort:=N) c)
  refine ⟨Q,fun i => (w i).trans ?_⟩
  simp only [f,Formula.satisfies,at₂_read]
  rfl

private theorem inactive (hm : Theory.Models M (theory n)) (h : Nat) (P : Real M) (c : Num M) :
    ∃ Z : Real M, ∀ x, member x Z ↔ member x P ∧ ¬Holds (rowActive h) x := by
  let a : Binary := at₁ (rowActive h) (.fvar .here)
  have ar : Arithmetic a := (CertifiedPresentation.Raw.arithmetic h).1.1
  obtain ⟨Z,r⟩ := filter hm (.neg a) ar P c
  refine ⟨Z,fun i => (r i).trans (and_congr_right fun _ => ?_)⟩
  exact not_congr (at₁_read (rowActive h) (.fvar .here) _)

theorem to_cut (hm : Theory.Models M (theory n)) (v : Minimum M (segment h t)) :
    Minimum M (diagonalFormula h t) := by
  let c := number M (diagonalCode h t)
  intro P inh
  obtain ⟨Q,u⟩ := filter hm (raw h) (CertifiedPresentation.Raw.arithmetic h) P c
  by_cases any : ∃ x, member x Q
  · obtain ⟨Z,z⟩ := inactive hm h Q c
    by_cases pre : ∃ x, member x Z
    · obtain ⟨x,f,l⟩ := fragmentLeastNumber hm Z pre
      obtain ⟨xq,na⟩ := (z x).mp f
      obtain ⟨xp,xc⟩ := (u x).mp xq
      refine ⟨x,xp,?_⟩
      intro y e yp
      have yx := (cut_read h t y x).mp e
      rcases yx with ⟨yc,_,q⟩|⟨_,nx⟩|⟨_,nx,_⟩
      · rcases (comparison_read (rowActive h) (rowStep h) y x).mp q with
          ⟨ny,_,lt⟩|⟨_,a⟩|⟨_,a,_⟩
        · exact l y lt ((z y).mpr ⟨(u y).mpr ⟨yp,yc⟩,ny⟩)
        · exact na a
        · exact na a
      · exact nx xc
      · exact nx xc
    · have on (i : Num M) (f : member i Q) : Holds (rowActive h) i := by
        by_contra e
        exact pre ⟨i,(z i).mpr ⟨f,e⟩⟩
      obtain ⟨x,xq,l⟩ := v Q any
      obtain ⟨xp,xc⟩ := (u x).mp xq
      refine ⟨x,xp,?_⟩
      intro y e yp
      rcases (cut_read h t y x).mp e with ⟨yc,_,q⟩|⟨_,nx⟩|⟨_,nx,_⟩
      · have yq := (u y).mpr ⟨yp,yc⟩
        exact l y ((read h t y x).mpr ⟨on _ yq,on _ xq,yc,xc,q⟩) yq
      · exact nx xc
      · exact nx xc
  · obtain ⟨x,xp,l⟩ := fragmentLeastNumber hm P inh
    refine ⟨x,xp,?_⟩
    intro y e yp
    rcases (cut_read h t y x).mp e with ⟨yc,_,_⟩|⟨yc,_⟩|⟨_,_,lt⟩
    · exact any ⟨y,(u y).mpr ⟨yp,yc⟩⟩
    · exact any ⟨y,(u y).mpr ⟨yp,yc⟩⟩
    · exact l y lt yp

theorem padding (hm : Theory.Models M (theory n)) (h t : Nat) :
    (sentence (segment h t)).TrueIn M ↔ (sentence (diagonalFormula h t)).TrueIn M :=
  (minimum_iff _).trans ((Iff.intro (to_cut hm) from_cut).trans (minimum_iff _).symm)

#print axioms padding

end BMSBounds.Segment

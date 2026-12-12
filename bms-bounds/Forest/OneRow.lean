import Forest.PlainRoot
import Forest.Pullback

/-! A separate arithmetic proof at each fixed one-row diagonal. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (eligible Closed)
variable {M : Structure.{0,0,0,0} sig} {n h : Nat}

namespace Uniform

theorem protectMonoid {D : Algebra} (e : Effective D) (v : D fullModel = Word.ground) :
    Guard (fun M => Plain.MonoidLaws (D M)) := by
  apply Guard.ofAr
  · unfold Plain.MonoidLaws
    numeric e
  · rw [v]
    simp only [Plain.MonoidLaws,Word.ground,Word.word_code,List.nil_append,
      Word.code_word,List.append_assoc,forall_const,and_self]

theorem one_diagonal_guard (t : ℕ) :
    GuardedDiagonal 0 1 t := by
  obtain ⟨c⟩ := programs
  obtain ⟨b⟩ := functionCode (Picture.image_pr 0)
  have e := c.effective
  have v := c.standard
  have laws := protectRules e (h:=0) (by rw [v]; exact Word.rules 0)
  obtain ⟨φ,a,u,s⟩ := (protectMonoid e v).both (laws.both ((peelsGuard e v b).both
    ((startGuard e v b t).both (scopeGuard e v 0 t (t+1) le_rfl))))
  refine ⟨φ,a,u,?_⟩
  intro M hm g
  obtain ⟨ml,w,p,start,scope⟩ := s M g
  letI := e.readable M
  apply (Segment.padding hm _ _).mp
  apply (Segment.minimum_iff _).mpr
  exact minimum_of_spine hm _ b p start (Plain.run hm w ml _ _ scope)

theorem one_diagonal_lt (t : ℕ) :
    matrixRank (BMSBounds.diagonal 1 t) < pto 0 :=
  (one_diagonal_guard t).strict

theorem one_row_le_aca : rowLimit 1 ≤ pto 0 := by
  rw [rowLimit_eq_iSup_diagonal]
  exact Ordinal.iSup_le fun t => Order.succ_le_iff.mpr (one_diagonal_lt t)

#print axioms one_diagonal_lt
#print axioms one_row_le_aca
end Uniform

end BMSBounds.Forest

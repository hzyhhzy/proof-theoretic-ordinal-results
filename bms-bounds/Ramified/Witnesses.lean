import Ramified.Saturation

/-! Transfer of arithmetic closure to any sufficiently saturated family.
For a coded family this supplies an eligible model and correctness. -/

namespace BMSBounds.Ramified
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open ColumnDescent (ArithmeticMatrix Matrix)
open RelativeChains (matrixCode bitAt eligible)
variable {X x y : Bits M} {A B : Domain M} {h : Nat}

theorem requestSolve (hm : Theory.Models M (theory n))
    (cx : Present X) (px : Present x) {F : Matrix M} (ar : ArithmeticMatrix X F) (b : Num M)
    (a : ∃ w, Present w ∧ F b x w) :
    ∃ q, (∃ z, Present z ∧ request X q x z) ∧
      ∀ z, Present z → request X q x z → F b x (fst z) := by
  obtain ⟨X,rfl⟩ := cx
  obtain ⟨f,hf⟩ := matrixCode hm ar
  refine ⟨pair (f.code M) b,?_,?_⟩
  · obtain ⟨y,py,ok⟩ := a
    obtain ⟨G,D,pg,pd,t⟩ := available hm ⟨X,rfl⟩ px py f
    have full := present_mix hm py (present_mix hm pg pd)
    refine ⟨_,full,?_⟩
    simp only [request,fst_mix hm,snd_mix hm]
    refine ⟨_,_,rfl,t,?_⟩
    unfold bitAt
    rw [f.sound hm t]
    exact (hf _ _ _ px py _).mpr ok
  · rintro z pz ⟨i,j,e,t,read⟩
    obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm e
    unfold bitAt at read
    rw [f.sound hm t] at read
    exact (hf b x _ px (pz.part hm _) _).mp read

namespace Saturates
variable (r : Saturates X h B A)

theorem compose (hm : Theory.Models M (theory n)) {D : Domain M}
    (b : Saturates X h B A) (a : Saturates X h A D) : Saturates X h B D := by
  refine ⟨fun u => a.1 (b.1 u),?_⟩
  intro x bx y by' t ok
  obtain ⟨w,aw,e⟩ := a.2 x (b.1 bx) y (b.1 by') t ok
  obtain ⟨v,bv,q⟩ := b.2 x bx y by' t ⟨w,aw,(a.task_iff hm aw x y t).mpr e⟩
  exact ⟨v,bv,(a.task_iff hm (b.1 bv) x y t).mp q⟩

include r

theorem project (hm : Theory.Models M (theory n)) (cl : Rich X A) (bx : B x) (i) :
    B (part x i) := by
  have ok : Task X h A x x (slot 1 i) (part x i) := by
    refine ⟨fun e => ?_,fun j e => ?_,fun _ e => ?_,fun _ _ _ e => ?_⟩
    all_goals try cases (disjoint hm e).1
    rw [(disjoint hm e).2]
  obtain ⟨z,bz,t⟩ := r.2 x bx x bx _ ⟨_,cl.project hm (r.1 bx) i,ok⟩
  exact (t.2.1 i rfl) ▸ bz

theorem rich (hm : Theory.Models M (theory n)) (cl : Rich X A) (base : B X) : Rich X B := by
  refine ⟨base,fun w => cl.real (r.1 w),?_,?_⟩
  · intro x y bx by'
    have ok : Task X h A x y (slot 0 (zero M)) (mix x y) := by
      refine ⟨fun _ => rfl,fun _ e => ?_,fun _ e => ?_,fun _ _ _ e => ?_⟩
      all_goals cases (disjoint hm e).1
    obtain ⟨z,bz,t⟩ := r.2 x bx y by' _ ⟨_,cl.join (r.1 bx) (r.1 by'),ok⟩
    exact (t.1 rfl) ▸ bz
  · intro x bx F ar b a
    obtain ⟨q,yes,solve⟩ := requestSolve hm (cl.real cl.seed) (cl.real (r.1 bx)) ar b a
    obtain ⟨w,aw,s⟩ := cl.choose (r.1 bx) (requestAr X) q yes
    have ok : Task X h A x x (slot 2 q) w := by
      refine ⟨fun e => ?_,fun _ e => ?_,fun i e => ?_,fun _ _ _ e => ?_⟩
      all_goals try cases (disjoint hm e).1
      exact (disjoint hm e).2 ▸ s
    obtain ⟨z,bz,t⟩ := r.2 x bx x bx _ ⟨_,aw,ok⟩
    exact ⟨_,r.project hm cl bz (number M 0),solve z (cl.real (r.1 bz)) (t.2.2.1 _ rfl)⟩

end Saturates

theorem goodCode (hm : Theory.Models M (theory n)) {s : Bits M}
    (r : Saturates X h (owns s) A) (cl : Rich X A) (base : owns s X) :
    eligible X s ∧ Correct X h A s := by
  have b := r.rich hm cl base
  refine ⟨⟨rich_closed hm b,base⟩,correct_from_rich hm b ?_⟩
  intro p u k e
  rw [←arg_id hm p]
  exact r.agree hm le_rfl u _ _ _

#print axioms goodCode

end BMSBounds.Ramified

import Forest.Closure

/-! The number of copies is unrestricted in the ambient model. Apply
number induction to membership at the entries of the given sequence. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (eligible Closed)
variable {M : Structure.{0,0,0,0} sig} {n h : Nat}

variable {X : Real M} {D : Ops M} [Readable D] {P : Calls M} {L : Language (bits X) h}
  {u a : Bits M} {d p f m q t g z : Num M} {K : Family M} (E : System D L P)

theorem iterate (hm : Theory.Models M (theory n)) {C : Context M} (c : C.D)
    (P : Num M → Prop) (r : C.more.Ar (fun v => P v.2))
    (i : Num M) (hi : C.Tm (fun _ => i))
    (z : P (zero M)) (s : ∀ k, below k i → P k → P (succ k)) : P i := by
  apply Context.ind hm c (fun k => below k (succ i) → P k)
    ((Ar.below (Tm.last C) hi.wk.succ).imp r) (fun _ => z) _ i (ltNext hm _)
  intro k prev more
  have ki := (succLt hm).mp more
  exact s k ki (prev (ltLift hm ki))

include E

set_option maxHeartbeats 650000 in
theorem W.copies (pu : Present u) (gu : L.good u) (ua : owns u a)
    (s : Stack L a d p) (vf : D.valid d f) (wf : W D L P u a d p f) (run : Copies D f z) :
    W D L P u a d p z := by
  obtain ⟨t,m,base,last,next⟩ := run
  obtain ⟨U,rfl⟩ := pu
  obtain ⟨j,rfl⟩ := ua
  obtain ⟨C,⟨c⟩,x,v,i,y,r,k⟩ := Context.parameters X U d p t m
  have induction : ∀ w, D.atTime t m = w → D.valid d w ∧ W D L P (bits U) (part (bits U) j) d p w := by
    have openJ : ∃ B : Context M, Nonempty B.D ∧ B.V (fun _ => bits X) ∧
        B.V (fun _ => bits U) ∧ B.Tm (fun _ => j) ∧ B.Tm (fun _ => d) ∧
        B.Tm (fun _ => p) ∧ B.Tm (fun _ => t) ∧ B.Tm (fun _ => m) := by
      let B : Context M := ⟨Unit,N :: C.B,C.F,fun _ =>
        (C.atEnv c).pushBound (sort := N) j⟩
      have specialize {w : Num M} (a : C.Tm (fun _ => w)) : B.Tm (fun _ => w) := by
        obtain ⟨e,he⟩ := a.wk
        exact ⟨e,fun _ => he (c,j)⟩
      have specializeV {w : Bits M} (a : C.V (fun _ => w)) : B.V (fun _ => w) := by
        obtain ⟨e,ar,he⟩ := a.wk
        exact ⟨e,ar,fun b => he ((c,j),b.2)⟩
      exact ⟨B,⟨()⟩,specializeV x,specializeV v,⟨.bvar .here,fun _ => rfl⟩,specialize i,
        specialize y,specialize r,specialize k⟩
    obtain ⟨B,⟨b⟩,cx,cu,cj,cd,cp,ct,cm⟩ := openJ
    refine iterate E.model b (fun l => ∀ w, D.atTime t l = w →
      D.valid d w ∧ W D L P (bits U) (part (bits U) j) d p w) ?_ m cm ?_ ?_
    · repeat' with_reducible (first | apply wAr (P:=P) E.ar | frame_atom)
    · intro w eq
      rw [← eq,base]
      exact ⟨E.laws.hor.empty _,W.nil E s⟩
    · intro l lm prev w eq
      obtain ⟨good,old⟩ := prev _ rfl
      rw [← eq,next l lm]
      exact ⟨E.laws.hor.join vf good,W.join E ⟨U,rfl⟩ gu ⟨j,rfl⟩ vf good wf old⟩
  exact (induction _ last).2

/-- Substitution into the last hole targeting the new root keeps the
child forest in the very same family. This can be iterated inside M. -/
theorem thread (pa : Present a) (d p f g z : Num M) (v : D.valid (succ d) g)
    (run : Thread D d f g z)
    (base : ∀ w, D.step (succ d) g w → P a d p w)
    (more : ∀ b w, D.valid (succ d) b → P a d p b → D.hole g d f b w → P a d p w) :
    ∃ b, D.valid (succ d) b ∧ P a d p b ∧ z = D.node d f b := by
  obtain ⟨t,m,first,last,next⟩ := run
  obtain ⟨A,rfl⟩ := pa
  obtain ⟨C,⟨c⟩,x,u,i,y,r,k⟩ := Context.parameters X A d p t m
  have induction : ∀ w, D.atTime t m = w → D.valid (succ d) w ∧ P (bits A) d p w := by
    refine iterate E.model c (fun l => ∀ w, D.atTime t l = w →
      D.valid (succ d) w ∧ P (bits A) d p w) ?_ m k ?_ ?_
    · have pc : CallsAr (bits X) P := E.ar
      unfold CallsAr at pc
      repeat' with_reducible (first | apply pc | frame_atom)
    · rintro w rfl
      exact ⟨E.laws.ver.stepValid v first,base _ first⟩
    · rintro l lm prev w rfl
      obtain ⟨good,old⟩ := prev _ rfl
      exact ⟨E.laws.ver.holeValid v (next l lm),more _ _ good old (next l lm)⟩
  exact ⟨_,(induction _ rfl).1,(induction _ rfl).2,last.symm⟩

end BMSBounds.Forest

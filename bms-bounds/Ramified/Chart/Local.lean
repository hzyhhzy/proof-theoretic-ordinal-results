import Ramified.Chart.Compare

/-! Definability of queries inside a named initial segment. -/

namespace BMSBounds.Ramified.Chart
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V parameters)
open RelativeChains (graph Graph Domain someIn graphAr extend newest termExt valueExt)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}
variable {C : ColumnDescent.Context M}

open RelativeChains (relativeAr)
variable {L : C.D → Frame M}

theorem haveAr {a} {P : C.D → Bits M → Prop} (l : Symbols C L) (m : C.Tm a)
    (h : C.more.more.Ar (fun z => P z.1.1 ((L z.1.1).entry z.1.2 z.2))) :
    C.Ar (fun z => ∃ w, (L z).domain (a z) w ∧ P z w) := by
  refine ColumnDescent.Context.Ar.congr
    (p:=fun z => ∃ i j, (L z).lt i (a z) ∧ P z ((L z).entry i j)) ?_ ?_
  · apply ColumnDescent.Context.Ar.ex
    apply ColumnDescent.Context.Ar.ex
    apply ColumnDescent.Context.Ar.and _ h; frame_arith
  · intro z
    exact ⟨fun ⟨i,j,u,r⟩ => ⟨_,⟨i,j,u,rfl⟩,r⟩,by rintro ⟨_,⟨i,j,u,rfl⟩,r⟩; exact ⟨i,j,u,r⟩⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem probeAr (h : Nat) {X a k u p}
    (l : Symbols C L) (x : C.V X) (d : C.Tm a) (m : C.Tm k) (r : C.Tm u) (v : C.V p) :
    C.Ar (fun z => probe (X z) ((L z).domain (a z)) h (k z) (u z) (p z)) := by
  induction h generalizing C with
  | zero => exact ColumnDescent.Context.Ar.false _
  | succ h ih =>
    simp only [probe,accept,challenge]
    apply ColumnDescent.Context.Ar.and
    · frame_arith
    apply haveAr l d
    repeat' with_reducible (first
      | apply ih | apply checkBodyAr | apply markedAr | apply inputV | frame_atom)

set_option maxHeartbeats 2000000 in
theorem taskAr (h : Nat) {X a x y b w}
    (l : Symbols C L) (s : C.V X) (d : C.Tm a) (u : C.V x) (v : C.V y)
    (m : C.Tm b) (r : C.V w) :
    C.Ar (fun z => Task (X z) h ((L z).domain (a z)) (x z) (y z) (b z) (w z)) := by
  unfold Task accept challenge
  repeat' with_reducible (first
    | apply probeAr | apply markedAr | apply inputV | apply checkBodyAr
    | apply argAr | apply requestRelative | frame_atom)

set_option maxHeartbeats 800000 in
theorem readyAr (h : Nat) {X a r s} (l : Symbols C L) (v : C.V X) (d : C.Tm a)
    (m : C.Tm r) (u : C.V s) :
    C.Ar (fun z => Ready (X z) h (r z) ((L z).domain (a z)) (s z)) := by
  unfold Ready Correct
  repeat' with_reducible (first
    | apply seriesAr | apply relativeAr | apply probeAr | frame_atom)

#print axioms taskAr

end BMSBounds.Ramified.Chart

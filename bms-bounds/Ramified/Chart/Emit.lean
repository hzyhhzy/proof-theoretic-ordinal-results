import Ramified.Chart.Advice

/-! Entries at one position. The table at key 2 carries the evidence for the arithmetic searches. -/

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

def emit (X E A : Bits M) (z : Num M) : Bits M := fun k =>
  (z=slot 0 (zero M) ∧ X k) ∨ (z=slot 1 (zero M) ∧ E k) ∨ (z=slot 2 (zero M) ∧ A k) ∨
  (∃ i j, z=slot 3 (pair i j) ∧ mix (part E i) (part E j) k) ∨
  ∃ i j, z=slot 4 (pair i j) ∧ fst (answer A i j) k

theorem emitV {X E A z} (x : C.V X) (e : C.V E) (a : C.V A) (v : C.Tm z) :
    C.V (fun t => emit (X t) (E t) (A t) (z t)) := by
  unfold ColumnDescent.Context.V emit answer raw
  tab_arith

theorem emitPresent (hm : Theory.Models M (theory n)) {X E A : Bits M}
    (x : Present X) (e : Present E) (a : Present A) : Present (tab (emit X E A)) := by
  obtain ⟨C,⟨z⟩,u,v,w,_⟩ := room (zero M) (zero M) (zero M) x e a a
  apply tabPresent (C:=C) hm z
  exact (emitV u.wk.wk.wk v.wk.wk.wk w.wk.wk.wk
    (ColumnDescent.Context.Tm.last C.more).wk).atTm (ColumnDescent.Context.Tm.last _)

theorem emit_seed (hm : Theory.Models M (theory n)) (X E A : Bits M) :
    emit X E A (slot 0 (zero M))=X := by
  funext l
  apply propext
  refine ⟨?_,fun h => .inl ⟨rfl,h⟩⟩
  rintro (⟨e,u⟩|⟨e,_⟩|⟨e,_⟩|⟨_,_,e,_⟩|⟨_,_,e,_⟩)
  all_goals try cases (disjoint hm e).1
  exact u

theorem emit_deck (hm : Theory.Models M (theory n)) (X E A : Bits M) :
    emit X E A (slot 1 (zero M))=E := by
  funext l
  apply propext
  refine ⟨?_,fun h => .inr (.inl ⟨rfl,h⟩)⟩
  rintro (⟨e,_⟩|⟨e,u⟩|⟨e,_⟩|⟨_,_,e,_⟩|⟨_,_,e,_⟩)
  all_goals try cases (disjoint hm e).1
  exact u

theorem emit_advice (hm : Theory.Models M (theory n)) (X E A : Bits M) :
    emit X E A (slot 2 (zero M))=A := by
  funext l
  apply propext
  refine ⟨?_,fun h => .inr (.inr (.inl ⟨rfl,h⟩))⟩
  rintro (⟨e,_⟩|⟨e,_⟩|⟨e,u⟩|⟨_,_,e,_⟩|⟨_,_,e,_⟩)
  all_goals try cases (disjoint hm e).1
  exact u

theorem emit_join (hm : Theory.Models M (theory n)) (X E A : Bits M) (i j : Num M) :
    emit X E A (slot 3 (pair i j))=mix (part E i) (part E j) := by
  funext l
  apply propext
  refine ⟨?_,fun h => .inr (.inr (.inr (.inl ⟨i,j,rfl,h⟩)))⟩
  rintro (⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨_,_,e,u⟩|⟨_,_,e,_⟩)
  all_goals try cases (disjoint hm e).1
  obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm (disjoint hm e).2
  exact u

theorem emit_pick (hm : Theory.Models M (theory n)) (X E A : Bits M) (i j : Num M) :
    emit X E A (slot 4 (pair i j))=fst (answer A i j) := by
  funext l
  apply propext
  refine ⟨?_,fun h => .inr (.inr (.inr (.inr (⟨i,j,rfl,h⟩))))⟩
  rintro (⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨_,_,e,_⟩|⟨_,_,e,u⟩)
  all_goals try cases (disjoint hm e).1
  obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm (disjoint hm e).2
  exact u

#print axioms emitPresent

end BMSBounds.Ramified.Chart

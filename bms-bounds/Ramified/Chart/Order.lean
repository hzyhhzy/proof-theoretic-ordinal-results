import Ramified.Chart.Frame

/-! Internally wellordered frames. Only sets belonging to the original model are used for induction. -/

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

def Linear (L : Frame M) :=
  (∀ i, ¬L.lt i i) ∧ (∀ i j k, L.lt i j → L.lt j k → L.lt i k) ∧
    ∀ i j, L.field i → L.field j → L.lt i j ∨ i=j ∨ L.lt j i

def Founded (L : Frame M) :=
  ∀ v, Present v → (∃ i, L.field i ∧ v i) →
    ∃ i, L.field i ∧ v i ∧ ∀ j, L.lt j i → ¬v j

structure Order (L : Frame M) : Prop where
  internal : L.Internal
  linear : Linear L
  founded : Founded L

theorem linearAr {L} (s : Symbols C L) : C.Ar (fun z => Linear (L z)) := by
  unfold Linear; frame_arith

theorem foundedPi {L} (s : Symbols C L) : Univ C 1 (fun z => Founded (L z)) := by
  unfold Founded
  apply Proj.every
  apply Proj.ar
  frame_arith

variable {L : Frame M} {a b c : Num M}
namespace Order

theorem irr (l : Order L) (i) : ¬L.lt i i := l.linear.1 i

theorem tr (l : Order L) (p : L.lt a b) (q : L.lt b c) : L.lt a c :=
  l.linear.2.1 _ _ _ p q

theorem cmp (l : Order L) (p : L.field a) (q : L.field b) :
    L.lt a b ∨ a=b ∨ L.lt b a := l.linear.2.2 _ _ p q

theorem asymm (l : Order L) (p : L.lt a b) : ¬L.lt b a :=
  fun q => l.irr _ (l.tr p q)

theorem least (hm : Theory.Models M (theory n)) (l : Order L) (x : C.D) (P : Bits M)
    (s : C.V (fun _ => P)) (u : ∃ i, L.field i ∧ P i) :
    ∃ i, L.field i ∧ P i ∧ ∀ j, L.lt j i → ¬P j :=
  l.founded P (actual hm x s) u

theorem strong (hm : Theory.Models M (theory n)) (l : Order L) (x : C.D) (P : Bits M)
    (s : C.more.Ar (fun z => P z.2)) (step : ∀ i, L.field i → (∀ j, L.lt j i → P j) → P i) :
    ∀ i, L.field i → P i := by
  intro i fi
  by_contra no
  obtain ⟨m,fm,b,p⟩ := l.least (C:=C) hm x (fun j => ¬P j) s.neg ⟨i,fi,no⟩
  exact b (step m fm fun j lt => not_not.mp (p j lt))

end Order

def FirstAt (L : Frame M) (P : Bits M) (i : Num M) :=
  L.field i ∧ P i ∧ ∀ j, L.lt j i → ¬P j

theorem minAr {L P i} (l : Symbols C L) (p : C.V P) (r : C.Tm i) :
    C.Ar (fun z => FirstAt (L z) (P z) (i z)) := by
  unfold FirstAt
  frame_arith

theorem FirstAt.unique (l : Order L) {P} (p : FirstAt L P a) (q : FirstAt L P b) : a=b := by
  rcases l.cmp p.1 q.1 with lt | e | gt
  · exact (q.2.2 a lt p.2.1).elim
  · exact e
  · exact (p.2.2 b gt q.2.1).elim

theorem FirstAt.before (l : Order L) {P} (p : FirstAt L P a) (fb : L.field b) (pb : P b) :
    L.lt a b ∨ a=b :=
  (l.cmp p.1 fb).imp_right fun t => t.resolve_right (fun gt => p.2.2 b gt pb)

end BMSBounds.Ramified.Chart

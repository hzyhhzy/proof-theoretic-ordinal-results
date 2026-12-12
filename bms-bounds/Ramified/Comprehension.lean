import Ramified.Projective

/-! Induction and choices over the original number domain. -/

namespace BMSBounds.Ramified
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

theorem room {X0 X1 X2 X3 : Bits M} (x0 x1 x2 : Num M)
    (h0 : Present X0)
    (h1 : Present X1)
    (h2 : Present X2)
    (h3 : Present X3) :
    ∃ C : ColumnDescent.Context M, Nonempty C.D ∧
      C.V (fun _ => X0) ∧
      C.V (fun _ => X1) ∧
      C.V (fun _ => X2) ∧
      C.V (fun _ => X3) ∧
      C.Tm (fun _ => x0) ∧
      C.Tm (fun _ => x1) ∧
      C.Tm (fun _ => x2) := by
  obtain ⟨X0,rfl⟩ := h0
  obtain ⟨X1,rfl⟩ := h1
  obtain ⟨X2,rfl⟩ := h2
  obtain ⟨X3,rfl⟩ := h3
  let e := ((((((((Env.empty (M:=M)).pushFree (sort:=N) x2).pushFree (sort:=N) x1).pushFree (sort:=N) x0).pushFree (sort:=S) X3).pushFree (sort:=S) X2).pushFree (sort:=S) X1).pushFree (sort:=S) X0)
  let C : ColumnDescent.Context M := ⟨Unit,[],[S,S,S,S,N,N,N],fun _ => e⟩
  refine ⟨C,⟨()⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · exact V.ofTerm (C := C) (.fvar .here)
  · exact V.ofTerm (C := C) (.fvar (.there (.here)))
  · exact V.ofTerm (C := C) (.fvar (.there (.there (.here))))
  · exact V.ofTerm (C := C) (.fvar (.there (.there (.there (.here)))))
  · exact ⟨.fvar (.there (.there (.there (.there (.here))))),fun _ => rfl⟩
  · exact ⟨.fvar (.there (.there (.there (.there (.there (.here)))))),fun _ => rfl⟩
  · exact ⟨.fvar (.there (.there (.there (.there (.there (.there (.here))))))),fun _ => rfl⟩

open ColumnDescent.Context (parameters)
variable {C : ColumnDescent.Context M} {b : Bool} {h : Nat}

theorem Proj.ind (hm : Theory.Models M (theory n)) (le : h ≤ n)
    (x : C.D) (P : Num M → Prop) (p : Proj C.more b h (fun t => P t.2))
    (base : P (zero M)) (step : ∀ i, P i → P (succ i)) : ∀ i, P i := by
  obtain ⟨Y,r⟩ := Proj.collect hm le p x
  have ax : ∀ Y : Real M, (member (zero M) Y ∧ (∀ i, member i Y → member (succ i) Y)) →
      ∀ i, member i Y := hm _ .induction
  exact fun i => (r i).mp (ax Y ⟨(r _).mpr base,fun j hj =>
    (r _).mpr (step j ((r _).mp hj))⟩ i)

theorem Proj.least (hm : Theory.Models M (theory n)) (le : h ≤ n)
    (x : C.D) (P : Num M → Prop) (p : Proj C.more b h (fun t => P t.2))
    (w : ∃ i, P i) : ∃ i, P i ∧ ∀ j, below j i → ¬P j := by
  obtain ⟨Y,r⟩ := Proj.collect hm le p x
  obtain ⟨D,⟨d⟩,u,_⟩ := parameters Y Y (zero M) (zero M) (zero M) (zero M)
  have f : D.more.Ar (fun t => P t.2) := u.congr fun z => r z.2
  exact ColumnDescent.Context.least (C:=D) hm d P f w

theorem Proj.tab (hm : Theory.Models M (theory n)) (x : C.D)
    (P : Num M → Num M → Prop) (p : Exist C.more.more.more (h+1) (fun v => P v.1.2 v.2))
    (hn : h+1 ≤ n) : ∃ Y, Present Y ∧ ∀ i j, graph Y i j ↔ P i j := by
  have ar : Exist C.more (h+1) (fun t => ∃ i j, t.2 = pair i j ∧ P i j) := by
    apply Proj.num hm
    apply Proj.num hm
    apply Proj.both _ p
    apply Proj.ar; col_arith
  obtain ⟨Y,r⟩ := Proj.collect hm hn ar x
  refine ⟨_,⟨Y,rfl⟩,fun i j => (r _).trans ⟨?_,fun q => ⟨i,j,rfl,q⟩⟩⟩
  rintro ⟨a,b,e,q⟩
  obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm e
  exact q

theorem le_of_trichotomy (hm : Theory.Models M (theory n)) {a b : Num M}
    (h : ¬below b a) : below a b ∨ a=b := by
  rcases FragmentPairing.below_trichotomy hm a b with lt | eq | gt
  · exact .inl lt
  · exact .inr eq
  · exact (h gt).elim

theorem at_succ (hm : Theory.Models M (theory n)) (a : Num M) : below a (succ a) :=
  (FiniteLabels.below_succ hm _ _).mpr (.inr rfl)

theorem succ_le (hm : Theory.Models M (theory n)) {a b : Num M}
    (lt : below a b) : below (succ a) b ∨ succ a=b := by
  refine le_of_trichotomy hm ?_
  intro r
  rcases (FiniteLabels.below_succ hm _ _).mp r with l | e
  · exact FragmentPairing.below_irrefl hm _ (FragmentPairing.below_trans hm l lt)
  · exact FragmentPairing.below_irrefl hm _ (e ▸ lt)

theorem under (hm : Theory.Models M (theory n)) {a b c : Num M}
    (h : below a b) (k : below b c ∨ b=c) : below a c := by
  rcases k with lt | e
  · exact FragmentPairing.below_trans hm h lt
  · exact e ▸ h

#print axioms Proj.tab

end BMSBounds.Ramified

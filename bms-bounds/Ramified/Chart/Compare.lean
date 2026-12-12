import Ramified.Chart.Match

/-! Internal comparison of wellorders, including the missing-point argument. -/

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

variable {L K J : Frame M} {R : Graph M} {i j k l : Num M}

theorem refl (hm : Theory.Models M (theory n)) (p : L.Internal) (e : L.field i) :
    eqAt L L i i := by
  let r (x y) := L.field x ∧ x=y
  have ok : Pairing L L r := by
    rintro a _ ⟨u,rfl⟩
    exact ⟨u,u,fun x l => ⟨x,l,l.1,rfl⟩,fun y l => ⟨y,l,l.1,rfl⟩⟩
  obtain ⟨C,⟨x⟩,u,_⟩ := oneFrame hm p p.1 p.1 p.1 i i i
  exact ok.match_of (Small.ofTab hm (tabPresent (C:=C) hm x r (by unfold r; frame_arith))) ⟨e,rfl⟩

namespace eqAt

theorem left (f : eqAt L K i j) : L.field i := (eqAtPairing L K _ _ f).1
theorem right (f : eqAt L K i j) : K.field j := (eqAtPairing L K _ _ f).2.1

theorem forth (f : eqAt L K i j) (u : L.lt k i) :
    ∃ l, K.lt l j ∧ eqAt L K k l := (eqAtPairing L K _ _ f).2.2.1 _ u

theorem back (f : eqAt L K i j) (u : K.lt l j) :
    ∃ k, L.lt k i ∧ eqAt L K k l := (eqAtPairing L K _ _ f).2.2.2 _ u

theorem symm (hm : Theory.Models M (theory n)) (e : eqAt L K i j) :
    eqAt K L j i := by
  obtain ⟨P,p,r,t⟩ := e
  exact r.flip.match_of (Small.flip hm (R:=graph P) ⟨P,p,rfl⟩) t

theorem trans (hm : Theory.Models M (theory n)) (a : eqAt L K i j) (b : eqAt K J j k) :
    eqAt L J i k := by
  obtain ⟨P,p,r,t⟩ := a
  obtain ⟨Q,q,s,u⟩ := b
  exact (r.comp s).match_of (Small.comp hm (R:=graph P) (S':=graph Q)
    ⟨P,p,rfl⟩ ⟨Q,q,rfl⟩) ⟨j,t,u⟩

theorem unique (hm : Theory.Models M (theory n)) (hn : 1 ≤ n)
    (o : Order L) (p : Order K) (u : eqAt L K i j) (v : eqAt L K i k) : j=k :=
  (eqAtPairing L K).unique hm o p (eqAtSmall hm hn o.internal p.internal) u v

theorem self (hm : Theory.Models M (theory n)) (hn : 1 ≤ n)
    (o : Order L) (u : eqAt L L i j) : i=j :=
  unique hm hn o o (refl hm o.internal u.left) u

theorem order (hm : Theory.Models M (theory n)) (hn : 1 ≤ n)
    (o : Order L) (p : Order K) (u : eqAt L K i j) (v : eqAt L K k l) :
    L.lt i k ↔ K.lt j l := by
  constructor
  · intro h
    obtain ⟨a,t,e⟩ := v.forth h
    exact (unique hm hn o p e u) ▸ t
  · intro h
    obtain ⟨a,t,e⟩ := v.back h
    exact (unique hm hn p o (e.symm hm) (u.symm hm)) ▸ t

theorem fill (hm : Theory.Models M (theory n)) (hn : 1 ≤ n)
    (p : L.Internal) (q : K.Internal) (fi : L.field i) (fj : K.field j)
    (f : ∀ a, L.lt a i → ∃ b, K.lt b j ∧ eqAt L K a b)
    (g : ∀ b, K.lt b j → ∃ a, L.lt a i ∧ eqAt L K a b) : eqAt L K i j := by
  have s := Small.add hm (eqAtSmall hm hn p q) i j
  refine Pairing.match_of ?_ s (.inr ⟨rfl,rfl⟩)
  intro x y t
  have u : L.field x ∧ K.field y ∧
      (∀ a, L.lt a x → ∃ b, K.lt b y ∧ eqAt L K a b) ∧
      (∀ b, K.lt b y → ∃ a, L.lt a x ∧ eqAt L K a b) := by
    rcases t with h | ⟨rfl,rfl⟩
    · exact eqAtPairing L K _ _ h
    · exact ⟨fi,fj,f,g⟩
  refine ⟨u.1,u.2.1,?_,?_⟩
  · intro a lt
    obtain ⟨b,w,r⟩ := u.2.2.1 _ lt
    exact ⟨b,w,.inl r⟩
  · intro b lt
    obtain ⟨a,w,r⟩ := u.2.2.2 _ lt
    exact ⟨a,w,.inl r⟩

end eqAt

def Included (L K : Frame M) := ∀ i, L.field i → ∃ j, eqAt L K i j

theorem firstGap (hm : Theory.Models M (theory n)) (hn : 1 ≤ n)
    (o : Order L) (p : Order K) (m : ¬Included L K) :
    ∃ i, L.field i ∧ (¬∃ j, eqAt L K i j) ∧ ∀ a, L.lt a i → ∃ b, eqAt L K a b := by
  obtain ⟨_,⟨P,rfl⟩,e⟩ := eqAtSmall hm hn o.internal p.internal
  obtain ⟨C,⟨x⟩,u,_⟩ := parameters P P (zero M) (zero M) (zero M) (zero M)
  unfold Included at m
  push Not at m
  have a : ∃ i, L.field i ∧ ¬∃ j, eqAt L K i j := by
    obtain ⟨i,fi,h⟩ := m
    exact ⟨i,fi,fun ⟨j,r⟩ => h j r⟩
  obtain ⟨i,fi,t,v⟩ := o.least (C:=C) hm x (fun i => ¬∃ j, eqAt L K i j)
    (by rw [←e]; unfold ColumnDescent.Context.V; tab_arith) a
  exact ⟨i,fi,t,fun i h => not_not.mp (v i h)⟩

theorem comparable (hm : Theory.Models M (theory n)) (hn : 1 ≤ n)
    (o : Order L) (p : Order K) : Included L K ∨ Included K L := by
  by_contra bad
  obtain ⟨i,fi,no,f⟩ := firstGap hm hn o p (fun h => bad (.inl h))
  obtain ⟨j,fj,no',g⟩ := firstGap hm hn p o (fun h => bad (.inr h))
  refine no ⟨j,eqAt.fill hm hn o.internal p.internal fi fj ?_ ?_⟩
  · intro a lt
    obtain ⟨b,e⟩ := f a lt
    refine ⟨b,?_,e⟩
    rcases p.cmp e.right fj with l | rfl | l
    · exact l
    · exact (no' ⟨a,e.symm hm⟩).elim
    · obtain ⟨y,_,k⟩ := e.back l
      exact (no' ⟨y,k.symm hm⟩).elim
  · intro b lt
    obtain ⟨a,e⟩ := g b lt
    refine ⟨a,?_,e.symm hm⟩
    rcases o.cmp e.right fi with l | rfl | l
    · exact l
    · exact (no ⟨b,e.symm hm⟩).elim
    · obtain ⟨y,_,k⟩ := e.back l
      exact (no ⟨y,k.symm hm⟩).elim

#print axioms comparable

end BMSBounds.Ramified.Chart

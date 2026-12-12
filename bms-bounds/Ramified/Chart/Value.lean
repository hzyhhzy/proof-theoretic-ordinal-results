import Ramified.Chart.Terms

/-! Determinacy and the range of the term evaluations. -/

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

structure Value (X : Bits M) (h : Nat) (L : Frame M) (a : Num M) (T : Bits M) : Prop where
  present : Present T
  solves : Solves X h L a T

def Reached (T : Bits M) (x : Num M) := ∃ i, graph T i x

variable {X T U : Bits M} {h : Nat} {L : Frame M} {a r x y : Num M}

theorem reachedAr {T x} (u : C.V T) (v : C.Tm x) :
    C.Ar (fun z => Reached (T z) (x z)) := by unfold Reached; tab_arith

namespace Value

variable (v : Value X h L a T)
include v

theorem root : graph T (zero M) a := (v.solves _ _).mpr (.inl ⟨rfl,rfl⟩)

theorem start : Reached T a := ⟨_,v.root⟩

theorem apply_act {i j k t u b c d}
    (p : graph T i u) (q : graph T j b) (s : graph T k c)
    (f : Act X h L u b c t d) : graph T (branch i j k t) d :=
  (v.solves _ _).mpr (.inr ⟨i,j,k,t,u,b,c,rfl,p,q,s,f⟩)

theorem closed {t u b c d} (p : Reached T u) (q : Reached T b) (s : Reached T c)
    (f : Act X h L u b c t d) : Reached T d := by
  obtain ⟨i,e⟩ := p
  obtain ⟨j,g⟩ := q
  obtain ⟨k,z⟩ := s
  exact ⟨_,v.apply_act e g z f⟩

theorem agree (hm : Theory.Models M (theory n)) (o : Order L)
    (w : Value X h L a U) : ∀ r x y, graph T r x → graph U r y → x=y := by
  obtain ⟨C,⟨z⟩,p,q,_⟩ := room a a a v.present w.present v.present w.present
  apply Ramified.induction (C:=C) hm z (fun r => ∀ x y, graph T r x → graph U r y → x=y)
  · tab_arith
  intro f ih x y b c
  rcases (v.solves _ _).mp b with ⟨rfl,rfl⟩ | ⟨i,j,k,t,u,m,l,rfl,b₁,b₂,b₃,s⟩
  · rcases (w.solves _ _).mp c with ⟨_,e⟩ | ⟨_,_,_,_,_,_,_,e,_⟩
    · exact e.symm
    · exact (nonzero hm _ e.symm).elim
  rcases (w.solves _ _).mp c with ⟨e,_⟩ | ⟨_,_,_,_,_,_,_,e,c₁,c₂,c₃,g⟩
  · exact (nonzero hm _ e).elim
  obtain ⟨rfl,rfl,rfl,rfl⟩ := branch_inj hm e
  obtain ⟨p₁,p₂,p₃⟩ := children hm i j k t
  rw [ih _ p₁ _ _ b₁ c₁,ih _ p₂ _ _ b₂ c₂,ih _ p₃ _ _ b₃ c₃] at s
  exact s.unique o g

theorem fn (hm : Theory.Models M (theory n)) (o : Order L)
    (p : graph T r x) (q : graph T r y) : x=y := v.agree hm o v r x y p q

theorem bounded (hm : Theory.Models M (theory n)) (o : Order L) (p : Reached T x) :
    L.lt x a ∨ x=a := by
  obtain ⟨C,⟨z⟩,l,g,_,_,b,_⟩ := oneFrame hm o.internal v.present v.present v.present a a a
  obtain ⟨r,f⟩ := p
  suffices ∀ i j, graph T i j → L.lt j a ∨ j=a from this r x f
  apply Ramified.induction (C:=C) hm z (fun i => ∀ j, graph T i j → L.lt j a ∨ j=a)
  · frame_arith
  intro i ih j t
  rcases (v.solves _ _).mp t with ⟨_,rfl⟩ | ⟨l,m,k,q,u,_,_,rfl,s,_,_,c⟩
  · exact .inr rfl
  rcases ih l (children hm l m k q).1 u s with lt|e
  · exact .inl (o.tr c.lt lt)
  · exact .inl (e ▸ c.lt)

theorem on (hm : Theory.Models M (theory n)) (o : Order L) (fa : L.field a)
    (p : Reached T x) : L.field x := by
  rcases v.bounded hm o p with l | rfl
  · exact l.1
  · exact fa

end Value

#print axioms Value.agree

end BMSBounds.Ramified.Chart

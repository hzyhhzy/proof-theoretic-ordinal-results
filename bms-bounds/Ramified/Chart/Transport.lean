import Ramified.Chart.Value

/-! Evaluation commutes with a closed restriction, in both directions. -/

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

def Sync (R : Graph M) (T U : Bits M) (r : Num M) :=
  (∀ x, graph T r x → ∃ y, graph U r y ∧ R x y) ∧
  (∀ y, graph U r y → ∃ x, graph T r x ∧ R x y)

variable {L K : Frame M} {X T U : Bits M} {h : Nat} {R : Graph M}
variable {a b i j : Num M}

theorem Slice.transport (hm : Theory.Models M (theory n))
    (q : Order L) (p : Order K) (cx : Present X)
    (s : Slice X h L K R) (g : Small R) (m : R a b)
    (u : Value X h L a T) (v : Value X h K b U) : ∀ r, Sync R T U r := by
  obtain ⟨F,f,rfl⟩ := g
  obtain ⟨C,⟨z⟩,e,l,d,_⟩ := room a a a f u.present v.present cx
  apply Ramified.induction (C:=C) hm z (Sync (graph F) T U)
  · unfold Sync; tab_arith
  intro r ih
  constructor
  · intro x y
    rcases (u.solves _ _).mp y with ⟨rfl,rfl⟩ | ⟨i,j,k,t,_,_,_,rfl,g₁,g₂,g₃,c⟩
    · exact ⟨b,v.root,m⟩
    obtain ⟨l₁,l₂,l₃⟩ := children hm i j k t
    obtain ⟨_,a₁,b₁⟩ := (ih _ l₁).1 _ g₁
    obtain ⟨_,a₂,b₂⟩ := (ih _ l₂).1 _ g₂
    obtain ⟨_,a₃,b₃⟩ := (ih _ l₃).1 _ g₃
    obtain ⟨_,w,d⟩ := s.forth hm q p cx b₁ b₂ b₃ c
    exact ⟨_,v.apply_act a₁ a₂ a₃ d,w⟩
  · intro x y
    rcases (v.solves _ _).mp y with ⟨rfl,rfl⟩ | ⟨i,j,k,t,_,_,_,rfl,g₁,g₂,g₃,c⟩
    · exact ⟨a,u.root,m⟩
    obtain ⟨l₁,l₂,l₃⟩ := children hm i j k t
    obtain ⟨_,a₁,b₁⟩ := (ih _ l₁).2 _ g₁
    obtain ⟨_,a₂,b₂⟩ := (ih _ l₂).2 _ g₂
    obtain ⟨_,a₃,b₃⟩ := (ih _ l₃).2 _ g₃
    obtain ⟨_,w,d⟩ := s.back hm p cx b₁ b₂ b₃ c
    exact ⟨_,u.apply_act a₁ a₂ a₃ d,w⟩

/-- Use the least term naming a position as its numerical name. -/
def Names (T : Bits M) (t x : Num M) :=
  graph T t x ∧ ∀ i, below i t → ¬graph T i x

theorem namesAr {T t x} (u : C.V T) (v : C.Tm t) (w : C.Tm x) :
    C.Ar (fun z => Names (T z) (t z) (x z)) := by unfold Names; tab_arith

theorem name_exists (hm : Theory.Models M (theory n)) (p : Present T)
    (f : Reached T i) : ∃ t, Names T t i := by
  obtain ⟨C,⟨z⟩,l,_,_,_,w,_⟩ := room i i i p p p p
  exact ColumnDescent.Context.least (C:=C) hm z (fun t => graph T t i) (by tab_arith) f

theorem Names.unique (hm : Theory.Models M (theory n)) {x : Num M}
    (u : Names T i x) (v : Names T j x) : i=j := by
  rcases FragmentPairing.below_trichotomy hm i j with l|e|g
  · exact (v.2 i l u.1).elim
  · exact e
  · exact (u.2 j g v.1).elim

theorem names_iff (s : Embeds L K R) (f : ∀ r, Sync R T U r) (m : R i j)
    (t) :
    Names T t i ↔ Names U t j := by
  have same (r) : graph T r i ↔ graph U r j := by
    constructor
    · intro g
      obtain ⟨_,z,e⟩ := (f r).1 i g
      exact s.fn e m ▸ z
    · intro g
      obtain ⟨_,z,e⟩ := (f r).2 j g
      exact s.inj e m ▸ z
  simp only [Names,same]

#print axioms Slice.transport

end BMSBounds.Ramified.Chart

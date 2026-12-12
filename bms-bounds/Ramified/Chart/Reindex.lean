import Ramified.Chart.Agreement

/-! Pull back a coded order along a partial injection. Off the new field all entries are empty. -/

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

def copy (K : Frame M) (R : Graph M) : Frame M where
  field := fun i => ∃ x, R i x
  order := tab (fun i j => ∃ x y, R i x ∧ R j y ∧ K.lt x y)
  data := tab (fun i => tab fun d t => ∃ x, R i x ∧ K.entry x d t)

def Tidy (L : Frame M) :=
  L.order=tab L.lt ∧ L.data=tab (fun i => tab fun d t => L.field i ∧ L.entry i d t)

theorem tidyAr {L} (s : Symbols C L) : C.Ar (fun z => Tidy (L z)) := by
  have o := s.order
  have d := s.data
  unfold Tidy
  apply ColumnDescent.Context.Ar.and
  · apply o.eq; frame_arith
  · apply d.eq; frame_arith

variable {L K : Frame M} {R : Graph M} {a b : Num M}

theorem Tidy.ext (l : Tidy L) (k : Tidy K) (e : L.field=K.field)
    (r : ∀ i j, L.field i → L.field j → (L.lt i j ↔ K.lt i j))
    (v : ∀ i, L.field i → L.entry i=K.entry i) : L=K := by
  have eq : L.lt=K.lt := by
    funext i j
    apply propext
    exact ⟨fun t => (r _ _ t.1 t.2.1).mp t,fun t =>
      (r _ _ (e.symm ▸ t.1) (e.symm ▸ t.2.1)).mpr t⟩
  have e₁ := l.1.trans ((congrArg tab eq).trans k.1.symm)
  have e₂ : L.data=K.data := by
    rw [l.2,k.2,←e]
    apply congrArg tab
    funext i
    apply congrArg tab
    funext d t
    exact propext (and_congr_right fun f => by rw [v i f])
  cases L
  cases K
  congr

structure Injection (K : Frame M) (R : Graph M) : Prop where
  right : ∀ {i x}, R i x → K.field x
  fn : ∀ {i j k}, R i j → R i k → j=k
  inj : ∀ {i j k}, R i k → R j k → i=j

theorem copy_internal (hm : Theory.Models M (theory n)) (k : K.Internal) (m : Small R) :
    (copy K R).Internal := by
  obtain ⟨P,g,rfl⟩ := m
  obtain ⟨C,⟨z⟩,s,p,_⟩ := oneFrame hm k g g g (zero M) (zero M) (zero M)
  simp only [Frame.Internal,copy]
  refine ⟨actual (C:=C) hm z ?_,actual (C:=C) hm z ?_,actual (C:=C) hm z ?_⟩
  · unfold ColumnDescent.Context.V; frame_arith
  · frame_arith
  · frame_arith

theorem copy_lt (hm : Theory.Models M (theory n)) (K : Frame M) (R : Graph M) (i j) :
    (copy K R).lt i j ↔ ∃ x y, R i x ∧ R j y ∧ K.lt x y := by
  simp only [Frame.lt,copy,graph_tab hm]
  exact ⟨fun h => h.2.2,fun h => ⟨by obtain ⟨_,_,u,_⟩ := h; exact ⟨_,u⟩,
    by obtain ⟨_,_,_,u,_⟩ := h; exact ⟨_,u⟩,h⟩⟩

theorem copy_tidy (hm : Theory.Models M (theory n)) (K : Frame M) (R : Graph M) :
    Tidy (copy K R) := by
  constructor
  · apply congrArg tab
    funext i j
    exact propext (copy_lt hm K R i j).symm
  · apply congrArg tab
    funext i
    apply congrArg tab
    funext d t
    simp only [Frame.entry,copy,part_tab hm]
    exact propext ⟨fun h => ⟨by obtain ⟨_,w,_⟩ := h; exact ⟨_,w⟩,h⟩,And.right⟩

namespace Injection
variable (s : Injection K R)
include s

theorem entry (hm : Theory.Models M (theory n)) (r : R a b) :
    (copy K R).entry a=K.entry b := by
  funext d t
  simp only [Frame.entry,copy,part_tab hm]
  exact propext ⟨fun ⟨_,u,v⟩ => s.fn u r ▸ v,fun v => ⟨_,r,v⟩⟩

theorem embeds (hm : Theory.Models M (theory n)) : Embeds (copy K R) K R := by
  refine ⟨fun u => ⟨_,u⟩,s.right,s.fn,s.inj,?_,?_⟩
  · intro i j x y u v
    rw [copy_lt hm]
    refine ⟨?_,fun lt => ⟨x,y,u,v,lt⟩⟩
    rintro ⟨z,w,l,f,t⟩
    rw [s.fn l u,s.fn f v] at t
    exact t
  · intro i j x _ l
    exact l.1

theorem order (hm : Theory.Models M (theory n)) (o : Order K) (m : Small R) :
    Order (copy K R) := by
  have e := s.embeds hm
  refine ⟨copy_internal hm o.internal m,⟨?_,?_,?_⟩,?_⟩
  · intro i t
    obtain ⟨x,u⟩ := t.1
    exact o.irr _ ((e.cmp u u).mp t)
  · intro i j l t r
    obtain ⟨_,u⟩ := t.1
    obtain ⟨_,v⟩ := t.2.1
    obtain ⟨_,w⟩ := r.2.1
    exact (e.cmp u w).mpr (o.tr ((e.cmp u v).mp t) ((e.cmp v w).mp r))
  · rintro i j ⟨x,u⟩ ⟨y,v⟩
    rcases o.cmp (s.right u) (s.right v) with l|rfl|g
    · exact .inl ((e.cmp u v).mpr l)
    · exact .inr (.inl (s.inj u v))
    · exact .inr (.inr ((e.cmp v u).mpr g))
  · rintro V t ⟨i,⟨x,u⟩,w⟩
    obtain ⟨P,p,rfl⟩ := m
    obtain ⟨C,⟨z⟩,c,d,_⟩ := room i i i t p t p
    obtain ⟨y,_,⟨j,v,b⟩,g⟩ := o.least (C:=C) hm z (fun y => ∃ j, graph P j y ∧ V j)
      (by unfold ColumnDescent.Context.V; tab_arith) ⟨x,s.right u,i,u,w⟩
    refine ⟨j,⟨y,v⟩,b,?_⟩
    intro k lt q
    obtain ⟨l,r⟩ := lt.1
    exact g l ((e.cmp r v).mp lt) ⟨k,r,q⟩

end Injection

#print axioms Injection.order

end BMSBounds.Ramified.Chart

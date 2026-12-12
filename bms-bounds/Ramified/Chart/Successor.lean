import Ramified.Chart.Ordered

/-! Adjoin a greatest position numbered zero, shifting the old positions by one. -/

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

def cap (L : Frame M) (Y : Bits M) : Frame M where
  field := fun i => i=zero M ∨ ∃ a, i=succ a ∧ L.field a
  order := tab (fun i j => ∃ a, i=succ a ∧
    (j=zero M ∨ ∃ b, j=succ b ∧ L.lt a b))
  data := tab (fun i t => (i=zero M ∧ Y t) ∨ ∃ a, i=succ a ∧ part L.data a t)

def lift (L : Frame M) : Graph M := fun a i => L.field a ∧ i=succ a

variable {L : Frame M} {X Y : Bits M} {a b i j : Num M}

theorem cap_internal (hm : Theory.Models M (theory n)) (l : L.Internal) (y : Present Y) :
    (cap L Y).Internal := by
  obtain ⟨C,⟨z⟩,s,w,_⟩ := oneFrame hm l y y y (zero M) (zero M) (zero M)
  simp only [Frame.Internal,cap]
  refine ⟨actual (C:=C) hm z ?_,actual (C:=C) hm z ?_,actual (C:=C) hm z ?_⟩
  · unfold ColumnDescent.Context.V; frame_arith
  · frame_arith
  · have d := s.data
    frame_arith

theorem cap_root (L : Frame M) (Y : Bits M) : (cap L Y).field (zero M) := .inl rfl

theorem cap_old (Y : Bits M) (f : L.field a) : (cap L Y).field (succ a) :=
  .inr ⟨a,rfl,f⟩

theorem cap_lt (hm : Theory.Models M (theory n)) :
    (cap L Y).lt i j ↔ ∃ a, i=succ a ∧ L.field a ∧
      (j=zero M ∨ ∃ b, j=succ b ∧ L.lt a b) := by
  unfold Frame.lt
  simp only [cap,graph_tab hm]
  constructor
  · rintro ⟨f,_,a,rfl,v⟩
    refine ⟨_,rfl,?_,v⟩
    obtain ⟨b,e,t⟩ := f.resolve_left (nonzero hm _)
    exact (inject hm e).symm ▸ t
  · rintro ⟨a,rfl,t,r⟩
    refine ⟨.inr ⟨_,rfl,t⟩,?_,_,rfl,r⟩
    rcases r with e|⟨b,f,l⟩
    · exact .inl e
    · exact .inr ⟨b,f,l.2.1⟩

theorem cap_below (hm : Theory.Models M (theory n)) (Y : Bits M) (f : L.field a) :
    (cap L Y).lt (succ a) (zero M) := (cap_lt hm).mpr ⟨a,rfl,f,.inl rfl⟩

theorem cap_max (hm : Theory.Models M (theory n)) : ¬(cap L Y).lt (zero M) i := by
  intro l
  obtain ⟨_,e,_⟩ := (cap_lt hm).mp l
  exact nonzero hm _ e.symm

theorem cap_cmp (hm : Theory.Models M (theory n)) :
    (cap L Y).lt (succ a) (succ b) ↔ L.lt a b := by
  refine ⟨?_,fun l => (cap_lt hm).mpr ⟨_,rfl,l.1,.inr ⟨_,rfl,l⟩⟩⟩
  intro l
  obtain ⟨_,e,_,q⟩ := (cap_lt hm).mp l
  obtain ⟨_,g,r⟩ := q.resolve_left (nonzero hm _)
  obtain rfl := inject hm e
  obtain rfl := inject hm g
  exact r

theorem cap_row (hm : Theory.Models M (theory n)) (L : Frame M) (Y : Bits M) :
    part (cap L Y).data (zero M)=Y := by
  simp only [cap,part_tab hm]
  funext k
  exact propext ⟨fun t => t.elim And.right (fun ⟨_,e,_⟩ => (nonzero hm _ e.symm).elim),
    fun t => .inl ⟨trivial,t⟩⟩

theorem cap_entry (hm : Theory.Models M (theory n)) (L : Frame M) (Y : Bits M) (a : Num M) :
    (cap L Y).entry (succ a)=L.entry a := by
  have e : part (cap L Y).data (succ a)=part L.data a := by
    simp only [cap,part_tab hm]
    funext k
    apply propext
    refine ⟨?_,fun t => .inr ⟨_,rfl,t⟩⟩
    rintro (⟨m,_⟩|⟨b,q,t⟩)
    · exact (nonzero hm _ m).elim
    · exact (inject hm q).symm ▸ t
  funext j
  exact congrArg (fun s => part s j) e

theorem cap_domain (hm : Theory.Models M (theory n)) (L : Frame M) (Y : Bits M) :
    (cap L Y).domain (zero M)=L.all := by
  funext w
  apply propext
  constructor
  · rintro ⟨i,j,q,rfl⟩
    obtain ⟨a,rfl,f,_⟩ := (cap_lt hm).mp q
    exact ⟨a,j,f,congrFun (cap_entry hm L Y a).symm j⟩
  · rintro ⟨a,j,f,rfl⟩
    exact ⟨_,j,cap_below hm Y f,congrFun (cap_entry hm L Y a) j⟩

theorem liftSmall (hm : Theory.Models M (theory n)) (l : L.Internal) : Small (lift L) := by
  obtain ⟨C,⟨z⟩,s,_⟩ := oneFrame hm l l.1 l.1 l.1 (zero M) (zero M) (zero M)
  exact Small.ofTab hm (tabPresent (C:=C) hm z (lift L) (by unfold lift; frame_arith))

theorem liftSlice (hm : Theory.Models M (theory n)) (X : Bits M) (h : Nat)
    (L : Frame M) (Y : Bits M) : Slice X h L (cap L Y) (lift L) := by
  constructor
  · refine ⟨fun t => t.1,?_,fun t u => t.2.trans u.2.symm,
      fun t u => inject hm (t.2.symm.trans u.2),?_,?_⟩
    · rintro _ _ ⟨f,rfl⟩
      exact cap_old Y f
    · rintro _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩
      exact (cap_cmp hm).symm
    · intro _ _ _ _ t
      exact ⟨_,t.1,rfl⟩
  · rintro _ _ a _ _ ⟨_,rfl⟩ _ j
    exact congrFun (cap_entry hm L Y a).symm j
  · intro _ _ _ _ _ _ _ _ _ _ _ w
    obtain ⟨_,e,f,_⟩ := (cap_lt hm).mp w.lt
    exact ⟨_,f,e⟩

#print axioms liftSlice

end BMSBounds.Ramified.Chart

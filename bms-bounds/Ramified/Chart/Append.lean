import Ramified.Chart.Successor

/-! Choose the new row using temporary data at the root, which is invisible to the searches there. -/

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

open RelativeChains (Program)

variable {L : Frame M} {X Y Z : Bits M} {h : Nat} {p : Program}

theorem cap_order (hm : Theory.Models M (theory n)) (o : Order L) (y : Present Y) :
    Order (cap L Y) := by
  refine ⟨cap_internal hm o.internal y,⟨?_,?_,?_⟩,?_⟩
  · intro i t
    obtain ⟨a,rfl,_⟩ := (cap_lt hm).mp t
    exact o.irr a ((cap_cmp hm).mp t)
  · intro i j k u v
    obtain ⟨a,rfl,fa,_⟩ := (cap_lt hm).mp u
    obtain ⟨b,rfl,_,_⟩ := (cap_lt hm).mp v
    rcases v.2.1 with rfl|⟨c,rfl,_⟩
    · exact cap_below hm Y fa
    · exact (cap_cmp hm).mpr (o.tr ((cap_cmp hm).mp u) ((cap_cmp hm).mp v))
  · rintro i j (rfl|⟨a,rfl,u⟩) (rfl|⟨b,rfl,v⟩)
    · exact .inr (.inl rfl)
    · exact .inr (.inr (cap_below hm Y v))
    · exact .inl (cap_below hm Y u)
    · rcases o.cmp u v with lt|rfl|gt
      · exact .inl ((cap_cmp hm).mpr lt)
      · exact .inr (.inl rfl)
      · exact .inr (.inr ((cap_cmp hm).mpr gt))
  · rintro V t ⟨i,f,w⟩
    by_cases r : ∃ a, L.field a ∧ V (succ a)
    · obtain ⟨C,⟨z⟩,c,_⟩ := room i i i t t t t
      obtain ⟨a,fa,d,g⟩ := o.least (C:=C) hm z (fun a => V (succ a))
        (by unfold ColumnDescent.Context.V; col_arith) r
      refine ⟨_,cap_old Y fa,d,?_⟩
      intro j l q
      obtain ⟨_,rfl,_⟩ := (cap_lt hm).mp l
      exact g _ ((cap_cmp hm).mp l) q
    · refine ⟨i,f,w,?_⟩
      intro j l q
      obtain ⟨a,rfl,fa,_⟩ := (cap_lt hm).mp l
      exact r ⟨a,fa,q⟩

def diag (L : Frame M) : Graph M := fun i j => L.field i ∧ i=j

theorem diagSmall (hm : Theory.Models M (theory n)) (l : L.Internal) : Small (diag L) := by
  obtain ⟨C,⟨z⟩,s,_⟩ := oneFrame hm l l.1 l.1 l.1 (zero M) (zero M) (zero M)
  exact Small.ofTab hm (tabPresent (C:=C) hm z (diag L) (by unfold diag; frame_arith))

theorem capSlice (hm : Theory.Models M (theory n)) (X : Bits M) (h : Nat)
    (L : Frame M) (Y Z : Bits M) :
    Slice X h (cap L Y) (cap L Z) (diag (cap L Y)) := by
  constructor
  · refine ⟨fun e => e.1,?_,fun e f => e.2.symm.trans f.2,
      fun e f => e.2.trans f.2.symm,?_,fun _ l => ⟨_,l.1,rfl⟩⟩
    · rintro _ _ ⟨q,rfl⟩
      exact q
    · rintro _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩
      exact Iff.rfl
  · rintro _ _ _ _ _ ⟨_,rfl⟩ l i
    obtain ⟨a,rfl,_⟩ := (cap_lt hm).mp l
    rw [cap_entry hm,cap_entry hm]
  · exact fun _ _ _ u => ⟨_,u.1,rfl⟩

theorem Slice.send (hm : Theory.Models M (theory n)) (hn : 1 ≤ n)
    {K : Frame M} {R : Graph M} {a b : Num M} (cx : Present X) (q : Order L) (o : Order K)
    (s : Slice X h L K R) (g : Small R) (m : R a b)
    (e : L.entry a=K.entry b) (f : Follows X h p L a) : Follows X h p K b := by
  intro T t r
  obtain ⟨U,z⟩ := evalAt hm hn cx q.internal h a
  rw [←e,←s.deck_eq hm q o cx g m z ⟨t,r⟩]
  exact f.law z

theorem append (hm : Theory.Models M (theory n)) (hn : 2 ≤ n) (cx : Present X)
    (l : Valid X h p L) : ∃ Y, Valid X h p (cap L Y) := by
  have one : 1 ≤ n := by omega
  have o := cap_order hm l.toOrder (blankPresent hm)
  obtain ⟨T,t⟩ := evalAt hm one cx o.internal h (zero M)
  let E := deck X (cap L (blank M)) (zero M) T
  have e : Present E := deckPresent hm cx o.internal _ t.present
  obtain ⟨A,pa,w⟩ := advise hm hn cx e p
  let Y := tab (emit X E A)
  have k : Order (cap L Y) := cap_order hm l.toOrder (emitPresent hm cx e pa)
  refine ⟨Y,k,?_⟩
  rintro i (rfl|⟨a,rfl,fa⟩)
  · intro U pu f
    have eq := (capSlice hm X h L Y (blank M)).deck_eq hm k o cx
      (diagSmall hm k.internal) (a:=zero M) (b:=zero M) ⟨cap_root _ _,rfl⟩ ⟨pu,f⟩ t
    have j : (cap L Y).entry (zero M)=emit X E A := by
      funext i
      unfold Frame.entry
      rw [cap_row hm]
      exact part_tab hm _ _
    rw [eq,j]
    change Law X p E (emit X E A)
    unfold Law
    rw [emit_advice hm]
    exact ⟨w,fun _ => rfl⟩
  · have sl := liftSlice hm X h L Y
    exact (sl.send hm one cx l.toOrder k (liftSmall hm l.internal) ⟨fa,rfl⟩
      (cap_entry hm L Y a).symm (l.follows a fa))

#print axioms append

end BMSBounds.Ramified.Chart

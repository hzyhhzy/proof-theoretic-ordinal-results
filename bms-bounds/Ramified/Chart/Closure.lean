import Ramified.Chart.Append

/-! Spans of normal frames fit into a single deck one position higher. Arbitrary valid frames give saturated decks. -/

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

def nil (M : Structure.{0,0,0,0} sig) : Frame M := ⟨blank M,blank M,blank M⟩

theorem nil_valid (hm : Theory.Models M (theory n)) (X : Bits M) (h : Nat) (p : Program) :
    Valid X h p (nil M) := by
  have e := blankPresent hm
  refine ⟨⟨⟨e,e,e⟩,⟨fun _ t => t.1,fun _ _ _ t => False.elim t.1,
    fun _ _ f => False.elim f⟩,?_⟩,fun _ t => False.elim t⟩
  rintro _ _ ⟨_,f,_⟩
  exact False.elim f

variable {L : Frame M} {X Y T : Bits M} {h : Nat} {p : Program}

theorem contains (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (cx : Present X)
    (l : Normal X h p L) (k : Valid X h p (cap L Y))
    (t : Value X h (cap L Y) (zero M) T) :
    ∀ w, L.all w → owns (deck X (cap L Y) (zero M) T) w := by
  have m : Last (cap L Y) (zero M) (succ (zero M)) := by
    intro a lt f
    obtain ⟨b,rfl,fb,_⟩ := (cap_lt hm).mp lt
    have u := (cap_cmp hm).mp f
    rcases l.top hm hn cx fb with g|rfl
    · exact l.toOrder.asymm u g
    · exact l.toOrder.irr _ u
  have root := t.last hm k.toOrder cx (cap_below hm Y l.root) m
  obtain ⟨U,u⟩ := evalAt hm hn cx l.internal h (zero M)
  obtain ⟨V,v⟩ := evalAt hm hn cx k.internal h (succ (zero M))
  have f := (liftSlice hm X h L Y).transport hm l.toOrder k.toOrder cx
    (liftSmall hm l.internal) ⟨l.root,rfl⟩ u v
  rintro _ ⟨i,j,fi,rfl⟩
  obtain ⟨a,s,_,rfl⟩ := (f i).1 i (l.names u fi).1
  rw [←cap_entry hm L Y i]
  exact t.has hm k.toOrder (t.trans hm v root ⟨_,s⟩) (cap_below hm Y fi) j

theorem rich (hm : Theory.Models M (theory n)) (hn : 2 ≤ n)
    (cx : Present X) (h : Nat) (m : Master X p) : Rich X (names X h p).dom := by
  have one : 1 ≤ n := by omega
  apply m.rich hm
  · obtain ⟨Y,v⟩ := append hm hn cx (nil_valid hm X h p)
    exact named hm one cx v ⟨_,_,cap_root _ _,v.seed hm one cx (cap_root _ _)⟩
  · intro x hx
    obtain ⟨_,l,i,j,_,rfl⟩ := represented hm hx
    exact l.internal.entry hm i j
  · intro x y hx hy
    obtain ⟨L,l,r,s⟩ := together hm one cx hx hy
    obtain ⟨Y,k⟩ := append hm hn cx l.toValid
    obtain ⟨T,t⟩ := evalAt hm one cx k.internal h (zero M)
    have f := contains hm one cx l k t
    exact named hm one cx k (k.has_join hm (cap_root _ _) t (f _ r) (f _ s))
  · intro x hx q
    obtain ⟨L,l,r⟩ := represented hm hx
    obtain ⟨Y,k⟩ := append hm hn cx l.toValid
    obtain ⟨T,t⟩ := evalAt hm one cx k.internal h (zero M)
    obtain ⟨w,s,b,c,d⟩ := k.has_pick hm (cap_root _ _) t (contains hm one cx l k t _ r) q
    exact ⟨_,s,b,c,named hm one cx k d⟩

/-- The extension property for any union already represented by a valid frame. -/
theorem extend_all (hm : Theory.Models M (theory n)) (hn : 2 ≤ n)
    (cx : Present X) (l : Valid X h p L) (fx : L.all X) :
    ∃ s, (names X h p).dom s ∧ owns s X ∧ Saturates X h (owns s) L.all ∧
      ∀ r, (∃ y, L.all y ∧ Ready X h r L.all y) →
        ∃ z, owns s z ∧ Ready X h r L.all z := by
  have one : 1 ≤ n := by omega
  obtain ⟨Y,k⟩ := append hm hn cx l
  obtain ⟨T,t⟩ := evalAt hm one cx k.internal h (zero M)
  refine ⟨_,named hm one cx k (k.has_deck hm (cap_root _ _) t),hasX hm _ _ _ _,?_⟩
  rw [←cap_domain hm L Y]
  refine ⟨t.saturated hm k.toOrder cx ?_,t.keeps_ready hm k.toOrder cx⟩
  obtain ⟨i,_,fi,_⟩ := fx
  obtain ⟨d,r,w⟩ := t.prior hm k.toOrder cx (cap_below hm Y fi)
  exact ⟨d,_,r,w,k.seed hm one cx w.1⟩

#print axioms rich
#print axioms extend_all

end BMSBounds.Ramified.Chart

import Ramified.Chart.Deck

/-! The same enumeration is obtained after compression. Entries used at a reachable root stay reachable. -/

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

variable {X T U : Bits M} {L K : Frame M} {R : Graph M} {a b i d z : Num M} {h : Nat}

theorem Slice.deck_eq (hm : Theory.Models M (theory n))
    (q : Order L) (p : Order K) (cx : Present X)
    (s : Slice X h L K R) (g : Small R) (m : R a b)
    (u : Value X h L a T) (v : Value X h K b U) :
    deck X L a T = deck X K b U := by
  have f := s.transport hm q p cx g m u v
  apply congrArg tab
  funext z
  rw [←part_tab hm (stack X L a T),←part_tab hm (stack X K b U)]
  by_cases ok : ∃ d i, Locates L a T z d i
  · obtain ⟨d,i,t,e,y,w⟩ := ok
    obtain ⟨l,u',r⟩ := (f _).1 _ y
    exact (found hm q u ⟨t,e,y,w⟩).trans ((s.same m r w i).trans
      (found hm p v ⟨t,e,u',(s.cmp r m).mp w⟩).symm)
  refine (missing hm X ok).trans (missing hm X (L:=K) (a:=b) (T:=U) (z:=z) ?_).symm
  rintro ⟨l,i,t,e,y,w⟩
  obtain ⟨d,u',r⟩ := (f _).2 _ y
  exact ok ⟨d,i,t,e,u',(s.cmp r m).mpr w⟩

namespace Value

theorem trans (hm : Theory.Models M (theory n)) (v : Value X h L a T)
    (u : Value X h L b U) (r : Reached T b) (w : Reached U d) : Reached T d := by
  obtain ⟨C,⟨z⟩,p,q,_⟩ := room a b d v.present u.present v.present u.present
  obtain ⟨k,f⟩ := w
  suffices ∀ i j, graph U i j → Reached T j from this k d f
  apply Ramified.induction (C:=C) hm z (fun i => ∀ j, graph U i j → Reached T j)
  · unfold Reached; tab_arith
  intro i ih j g
  rcases (u.solves _ _).mp g with ⟨_,rfl⟩|⟨l,m,k,t,_,_,_,rfl,p,q,e,c⟩
  · exact r
  obtain ⟨b₁,b₂,b₃⟩ := children hm l m k t
  exact v.closed (ih _ b₁ _ p) (ih _ b₂ _ q) (ih _ b₃ _ e) c

theorem last (hm : Theory.Models M (theory n)) (o : Order L) (cx : Present X)
    (v : Value X h L a T) (ba : L.lt b a) (lb : Last L a b) : Reached T b := by
  obtain ⟨x,s⟩ := select hm o cx ⟨b,lastCandidate hm ba lb X h⟩
  have e : x=b := by
    rcases o.cmp s.1 ba.1 with lt|e|gt
    · exact (s.2.1.2.1 rfl b ba lt).elim
    · exact e
    · exact (lb x s.lt gt).elim
  exact e ▸ v.closed v.start v.start v.start s

theorem prior (hm : Theory.Models M (theory n)) (o : Order L) (cx : Present X)
    (v : Value X h L a T) (lt : L.lt b a) : ∃ d, Reached T d ∧ L.lt d a := by
  have c : Candidate X h L a a a (slot 0 (zero M)) b := by
    refine ⟨lt,fun e => ?_,fun e => ?_,fun _ e => ?_,fun _ _ _ e => ?_⟩
    all_goals cases (disjoint hm e).1
  obtain ⟨d,s⟩ := select hm o cx ⟨b,c⟩
  exact ⟨_,v.closed v.start v.start v.start s,s.lt⟩

theorem saturated (hm : Theory.Models M (theory n)) (o : Order L) (cx : Present X)
    (v : Value X h L a T) (e : ∃ d i, Reached T d ∧ L.lt d a ∧ L.entry d i=X) :
    Saturates X h (owns (deck X L a T)) (L.domain a) := by
  have unpack {Y} (r : owns (deck X L a T) Y) :
      ∃ d i, Reached T d ∧ L.lt d a ∧ L.entry d i=Y := by
    rcases v.unpack hm o r with rfl|w
    · exact e
    · exact w
  constructor
  · intro y r
    obtain ⟨d,i,_,lt,f⟩ := unpack r
    exact ⟨d,i,lt,f⟩
  rintro x fx y fy q ⟨_,⟨d,k,da,rfl⟩,r⟩
  obtain ⟨b,i,rb,ba,rfl⟩ := unpack fx
  obtain ⟨c,j,rc,ca,rfl⟩ := unpack fy
  obtain ⟨l,s⟩ := select hm o cx ⟨d,taskCandidate hm da ba ca r⟩
  obtain ⟨_,_,f,g⟩ := s.2.1.2.2.2.2 i j q rfl
  exact ⟨_,v.has hm o (v.closed v.start rb rc s) s.lt f,g⟩

theorem keeps_ready (hm : Theory.Models M (theory n)) (o : Order L) (cx : Present X)
    (v : Value X h L a T) (r : Num M)
    (e : ∃ y, L.domain a y ∧ Ready X h r (L.domain a) y) :
    ∃ y, owns (deck X L a T) y ∧ Ready X h r (L.domain a) y := by
  obtain ⟨_,⟨d,k,da,rfl⟩,q⟩ := e
  obtain ⟨_,s⟩ := select hm o cx ⟨d,readyCandidate hm da q⟩
  obtain ⟨j,g⟩ := s.2.1.2.2.2.1 r rfl
  exact ⟨_,v.has hm o (v.closed v.start v.start v.start s) s.lt j,g⟩

end Value

#print axioms Value.saturated

end BMSBounds.Ramified.Chart

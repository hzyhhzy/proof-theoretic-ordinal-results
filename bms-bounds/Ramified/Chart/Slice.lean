import Ramified.Chart.Action

/-! Preservation of the local tests under restriction to a set of positions closed under Act. -/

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

structure Embeds (L K : Frame M) (R : Graph M) : Prop where
  left : ∀ {i j}, R i j → L.field i
  right : ∀ {i j}, R i j → K.field j
  fn : ∀ {i j k}, R i j → R i k → j=k
  inj : ∀ {i j k}, R i k → R j k → i=j
  cmp : ∀ {i j x y}, R i x → R j y → (L.lt i j ↔ K.lt x y)
  down : ∀ {i j x}, R i x → L.lt j i → ∃ y, R j y

structure Slice (X : Bits M) (h : Nat) (L K : Frame M) (R : Graph M) : Prop
    extends Embeds L K R where
  same : ∀ {a u d z}, R a u → R d z → L.lt d a → ∀ i, L.entry d i=K.entry z i
  closed : ∀ {a b c u v w t z}, R a u → R b v → R c w → Act X h K u v w t z → ∃ d, R d z

variable {L K : Frame M} {X : Bits M} {h : Nat} {R : Graph M}
variable {a b c d u v w z t : Num M}
namespace Slice

variable (r : Slice X h L K R)
include r

theorem sat (hm : Theory.Models M (theory n)) (p : Order K) (cx : Present X)
    (m : R a u) : Saturates X h (L.domain a) (K.domain u) := by
  constructor
  · rintro _ ⟨b,i,lt,rfl⟩
    obtain ⟨v,s⟩ := r.down m lt
    exact ⟨v,i,(r.cmp s m).mp lt,(r.same m s lt i).symm⟩
  rintro _ ⟨b,i,ba,rfl⟩ _ ⟨c,j,ca,rfl⟩ q ⟨_,⟨y,k,yu,rfl⟩,t⟩
  obtain ⟨v,s⟩ := r.down m ba
  obtain ⟨w,o⟩ := r.down m ca
  rw [r.same m s ba i,r.same m o ca j] at t ⊢
  obtain ⟨z,l⟩ := select hm p cx ⟨y,taskCandidate hm yu ((r.cmp s m).mp ba)
    ((r.cmp o m).mp ca) t⟩
  obtain ⟨d,e⟩ := r.closed m s o l
  have da := (r.cmp e m).mpr l.lt
  obtain ⟨_,_,f,g⟩ := l.2.1.2.2.2.2 i j q rfl
  exact ⟨_,⟨d,f,da,r.same m e da f⟩,g⟩

theorem last_iff (hm : Theory.Models M (theory n)) (p : Order K) (cx : Present X)
    (m : R a u) (s : R d z) : Last L a d ↔ Last K u z := by
  constructor
  · intro l y yu zy
    obtain ⟨k,b⟩ := select hm p cx ⟨y,afterCandidate hm yu zy X h⟩
    obtain ⟨i,t⟩ := r.closed m s s b
    exact l i ((r.cmp t m).mpr b.lt) ((r.cmp s t).mpr (b.2.1.2.2.1 rfl))
  · intro l i ia di
    obtain ⟨k,t⟩ := r.down m ia
    exact l k ((r.cmp t m).mp ia) ((r.cmp s t).mp di)

theorem candidates (hm : Theory.Models M (theory n)) (p : Order K) (cx : Present X)
    (m : R a u) (s : R b v) (o : R c w) (e : R d z) :
    Candidate X h L a b c t d ↔ Candidate X h K u v w t z := by
  unfold Candidate
  rw [←r.cmp e m,←r.last_iff hm p cx m e,←r.cmp s e,←r.cmp s m,←r.cmp o m]
  refine and_congr_right fun da => and_congr_right fun _ => and_congr_right fun _ => ?_
  have sat := r.sat hm p cx m
  have bd (i) : L.domain a (L.entry d i) := ⟨d,i,da,rfl⟩
  constructor
  · rintro ⟨f,g⟩
    constructor
    · intro k tk
      obtain ⟨i,j⟩ := f k tk
      exact ⟨i,r.same m e da i ▸ (sat.ready_iff hm (bd i) k).mp j⟩
    · intro i j k tk
      obtain ⟨ba,ca,l,y⟩ := g i j k tk
      rw [←r.same m s ba i,←r.same m o ca j]
      exact ⟨ba,ca,l,r.same m e da l ▸ (sat.task_iff hm (bd l) _ _ _).mp y⟩
  · rintro ⟨f,g⟩
    constructor
    · intro k tk
      obtain ⟨i,j⟩ := f k tk
      rw [←r.same m e da i] at j
      exact ⟨i,(sat.ready_iff hm (bd i) k).mpr j⟩
    · intro i j k tk
      obtain ⟨ba,ca,l,y⟩ := g i j k tk
      rw [←r.same m s ba i,←r.same m o ca j,←r.same m e da l] at y
      exact ⟨ba,ca,l,(sat.task_iff hm (bd l) _ _ _).mpr y⟩

theorem back (hm : Theory.Models M (theory n)) (p : Order K) (cx : Present X)
    (m : R a u) (s : R b v) (o : R c w) (l : Act X h K u v w t z) :
    ∃ d, R d z ∧ Act X h L a b c t d := by
  obtain ⟨d,e⟩ := r.closed m s o l
  refine ⟨d,e,r.left e,(r.candidates hm p cx m s o e).mpr l.2.1,?_⟩
  intro i id q
  obtain ⟨j,g⟩ := r.down e id
  exact l.2.2 j ((r.cmp g e).mp id) ((r.candidates hm p cx m s o g).mp q)

theorem forth (hm : Theory.Models M (theory n)) (q : Order L) (p : Order K) (cx : Present X)
    (m : R a u) (s : R b v) (o : R c w) (l : Act X h L a b c t d) :
    ∃ z, R d z ∧ Act X h K u v w t z := by
  obtain ⟨y,e⟩ := r.down m l.lt
  obtain ⟨z,j⟩ := select hm p cx ⟨y,(r.candidates hm p cx m s o e).mp l.2.1⟩
  obtain ⟨i,f,g⟩ := r.back hm p cx m s o j
  exact ⟨z,g.unique q l ▸ f,j⟩

end Slice

#print axioms Slice.forth

end BMSBounds.Ramified.Chart

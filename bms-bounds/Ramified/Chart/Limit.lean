import Ramified.Chart.Union

/-! The union is internally wellordered and satisfies the local laws by restriction to components. -/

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

namespace System

variable {X F D G : Bits M} {h : Nat} {p : Program} {i j a b x y : Num M}
variable (u : System X h p F D G)
include u

theorem common (hm : Theory.Models M (theory n)) (hn : 1 ≤ n)
    (v : (union F D G).field x) (w : (union F D G).field y) :
    ∃ i a b, F i ∧ Rep G i a x ∧ Rep G i b y := by
  obtain ⟨i,a,f,s⟩ := v
  obtain ⟨j,b,g,t⟩ := w
  rcases comparable hm hn (u.valid _ f).toOrder (u.valid _ g).toOrder with l|r
  · obtain ⟨c,e⟩ := l a (u.indexed.field hm s)
    exact ⟨j,c,b,g,u.indexed.shift hm e s,t⟩
  · obtain ⟨c,e⟩ := r b (u.indexed.field hm t)
    exact ⟨i,a,c,f,s,u.indexed.shift hm e t⟩

theorem linear (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) : Linear (union F D G) := by
  refine ⟨?_,?_,?_⟩
  · intro x l
    obtain ⟨i,a,f,r⟩ := l.1
    exact (u.valid i f).toOrder.irr _ ((u.reflects hm hn f r r).mpr l)
  · intro x y z l t
    obtain ⟨i,c,f,w⟩ := t.2.1
    obtain ⟨b,v,bc⟩ := u.back hm w t
    obtain ⟨a,r,ab⟩ := u.back hm v l
    exact (u.reflects hm hn f r w).mp ((u.valid i f).toOrder.tr ab bc)
  · intro x y v w
    obtain ⟨i,a,b,f,r,s⟩ := u.common hm hn v w
    rcases (u.valid i f).toOrder.cmp (u.indexed.field hm r) (u.indexed.field hm s)
      with lt|rfl|gt
    · exact .inl ((u.reflects hm hn f r s).mp lt)
    · exact .inr (.inl (r.unique hm s))
    · exact .inr (.inr ((u.reflects hm hn f s r).mp gt))

/-- Start with any element of an inhabited subset. Pull the subset
back to that component. Nothing below its local minimum can be missing. -/
theorem founded (hm : Theory.Models M (theory n)) : Founded (union F D G) := by
  rintro V t ⟨x,⟨i,a,f,r⟩,w⟩
  obtain ⟨C,⟨z⟩,c,d,_,_,v,_⟩ := room i i i t u.codes t t
  let P (b) := ∃ y, Rep G i b y ∧ V y
  obtain ⟨b,_,⟨y,s,q⟩,l⟩ := (u.valid i f).toOrder.least (C:=C) hm z P
    (by unfold ColumnDescent.Context.V P; union_arith) ⟨a,u.indexed.field hm r,x,r,w⟩
  refine ⟨y,⟨i,b,f,s⟩,q,?_⟩
  intro k lt g
  obtain ⟨j,v,bj⟩ := u.back hm s lt
  exact l j bj ⟨k,v,g⟩

theorem order (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) : Order (union F D G) :=
  ⟨unionInternal hm u.live u.table u.codes,u.linear hm hn,u.founded hm⟩

theorem slice (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (cx : Present X) (f : F i) :
    Slice X h (piece D i) (union F D G) (Rep G i) := by
  constructor
  · exact ⟨u.indexed.field hm,fun r => ⟨i,_,f,r⟩,Rep.unique hm,u.inj hm hn f,
      u.reflects hm hn f,fun _ lt => u.total hm lt.1⟩
  · exact fun _ r _ => congrFun (u.row hm hn cx f r)
  · intro _ _ _ _ _ _ _ _ r _ _ t
    obtain ⟨_,v,_⟩ := u.back hm r t.lt
    exact ⟨_,v⟩

theorem limit (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (cx : Present X) :
    Valid X h p (union F D G) := by
  refine ⟨u.order hm hn,?_⟩
  rintro x ⟨i,a,f,r⟩
  have v := u.valid i f
  exact (u.slice hm hn cx f).send hm hn cx v.toOrder (u.order hm hn)
    (repSmall hm u.codes i) r (u.row hm hn cx f r) (v.follows a (u.indexed.field hm r))

end System

#print axioms System.limit

end BMSBounds.Ramified.Chart

import Ramified.Chart.Representatives

/-! Form the union of the orders. Below any position, every predecessor has a representative in the same component. -/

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

def union (F D G : Bits M) : Frame M where
  field := fun x => ∃ i a, F i ∧ Rep G i a x
  order := tab (fun x y => ∃ i a b, F i ∧ Rep G i a x ∧ Rep G i b y ∧ (piece D i).lt a b)
  data := tab (fun x => tab fun j k => ∃ i a, F i ∧ Rep G i a x ∧ (piece D i).entry a j k)

structure System (X : Bits M) (h : Nat) (p : Program) (F D G : Bits M) : Prop where
  live : Present F
  table : Present D
  codes : Present G
  indexed : Matches D G
  valid : ∀ i, F i → Valid X h p (piece D i)

variable {X F D G : Bits M} {h : Nat} {p : Program} {i j a b x y : Num M}

macro "union_arith" : tactic =>
  `(tactic| repeat' with_reducible (first | apply repAr | apply pieceSym | frame_atom))

set_option maxHeartbeats 1200000 in
theorem unionInternal (hm : Theory.Models M (theory n)) (f : Present F) (d : Present D)
    (g : Present G) : (union F D G).Internal := by
  obtain ⟨C,⟨z⟩,t,u,v,_⟩ := room (zero M) (zero M) (zero M) f d g g
  simp only [Frame.Internal,union]
  refine ⟨actual (C:=C) hm z ?_,actual (C:=C) hm z ?_,actual (C:=C) hm z ?_⟩
  · unfold ColumnDescent.Context.V; union_arith
  · union_arith
  · union_arith

theorem union_lt (hm : Theory.Models M (theory n)) :
    (union F D G).lt x y ↔ ∃ i a b, F i ∧ Rep G i a x ∧ Rep G i b y ∧ (piece D i).lt a b := by
  simp only [Frame.lt,union,graph_tab hm]
  refine ⟨fun q => q.2.2,?_⟩
  rintro ⟨i,a,b,f,r,s,t⟩
  exact ⟨⟨i,a,f,r⟩,⟨i,b,f,s⟩,i,a,b,f,r,s,t⟩

namespace System

variable (u : System X h p F D G)
include u

theorem total (hm : Theory.Models M (theory n)) (f : (piece D i).field a) :
    ∃ x, Rep G i a x := u.indexed.total hm u.table u.codes f

theorem inj (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (f : F i)
    (r : Rep G i a x) (s : Rep G i b x) : a=b :=
  eqAt.self hm hn (u.valid i f).toOrder (u.indexed.same hm r s)

theorem back (hm : Theory.Models M (theory n)) (s : Rep G i b y)
    (l : (union F D G).lt x y) : ∃ a, Rep G i a x ∧ (piece D i).lt a b := by
  obtain ⟨j,v,w,_,t,r,e⟩ := (union_lt hm).mp l
  obtain ⟨a,q,m⟩ := (u.indexed.same hm r s).forth e
  exact ⟨a,u.indexed.shift hm m t,q⟩

theorem reflects (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (f : F i)
    (r : Rep G i a x) (s : Rep G i b y) :
    (piece D i).lt a b ↔ (union F D G).lt x y := by
  refine ⟨fun q => (union_lt hm).mpr ⟨i,a,b,f,r,s,q⟩,?_⟩
  intro l
  obtain ⟨_,v,w⟩ := u.back hm s l
  exact u.inj hm hn f v r ▸ w

theorem row (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (cx : Present X)
    (f : F i) (r : Rep G i a x) : (piece D i).entry a=(union F D G).entry x := by
  funext j k
  simp only [Frame.entry,union,part_tab hm]
  apply propext
  refine ⟨fun b => ⟨i,a,f,r,b⟩,?_⟩
  rintro ⟨l,c,g,s,t⟩
  have e := agreement hm hn cx (u.valid l g) (u.valid i f) (u.indexed.same hm s r)
  change (piece D l).entry c j k at t
  rw [e] at t
  exact t

theorem domain (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (cx : Present X) :
    (union F D G).all = (fun v => ∃ i, F i ∧ (piece D i).all v) := by
  funext v
  apply propext
  constructor
  · rintro ⟨x,j,⟨i,a,f,r⟩,rfl⟩
    exact ⟨i,f,a,j,u.indexed.field hm r,congrFun (u.row hm hn cx f r) j⟩
  · rintro ⟨i,f,a,j,d,rfl⟩
    obtain ⟨x,r⟩ := u.total hm d
    exact ⟨x,j,⟨i,a,f,r⟩,congrFun (u.row hm hn cx f r).symm j⟩

end System

#print axioms System.domain

end BMSBounds.Ramified.Chart

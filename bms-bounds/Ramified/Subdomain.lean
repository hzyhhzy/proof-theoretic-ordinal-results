import Ramified.Steps

/-! Construct a coded family of names whose combined domain is saturated
for every requested query. No assumption of strong dependent choice. -/

namespace BMSBounds.Ramified
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open RelativeChains (Program extend newest termExt valueExt graphAr)
namespace Catalogue
variable {K : Catalogue M} {X x y w s : Bits M} {b : Num M} {d : Nat}
variable {C : ColumnDescent.Context M}

/-- The antecedent enumeration is also allowed to list later columns
of its own top node. This larger list is used for taking unions. -/
def span (K : Catalogue M) (a : Bits M) : Domain M := fun w => ∃ i, K.prior a i=w

structure Nested (K : Catalogue M) : Prop where
  self : ∀ {a}, Present a → K.ok a → K.span a (K.val a)
  sub : ∀ {a}, Present a → K.ok a → ∀ i, K.dom (K.prior a i)
  chain : ∀ {a b}, Present a → K.ok a → Present b → K.ok b →
    (∀ x, K.span a x → K.span b x) ∨ (∀ x, K.span b x → K.span a x)

structure Family (K : Catalogue M) where
  live : Bits M
  table : Bits M
  pl : Present live
  pt : Present table
  valid : ∀ i, live i → K.ok (part table i)

namespace Family
variable (f : K.Family)

def domain : Domain M := fun x => ∃ i, f.live i ∧ K.span (part f.table i) x

theorem member (hm : Theory.Models M (theory n)) (q : K.Nested)
    {i} (m : f.live i) : f.domain (K.val (part f.table i)) :=
  ⟨_,m,q.self (f.pt.part hm _) (f.valid i m)⟩

theorem two (hm : Theory.Models M (theory n)) (q : K.Nested)
    (ax : f.domain x) (ay : f.domain y) :
    ∃ i, f.live i ∧ K.span (part f.table i) x ∧ K.span (part f.table i) y := by
  obtain ⟨i,fi,u⟩ := ax
  obtain ⟨j,fj,v⟩ := ay
  rcases q.chain (f.pt.part hm i) (f.valid i fi) (f.pt.part hm j) (f.valid j fj) with l | r
  · exact ⟨j,fj,l _ u,v⟩
  · exact ⟨i,fi,u,r _ v⟩

theorem subset (hm : Theory.Models M (theory n)) (q : K.Nested)
    (ax : f.domain x) : K.dom x := by
  obtain ⟨i,fi,j,rfl⟩ := ax
  exact q.sub (f.pt.part hm _) (f.valid _ fi) j

end Family

theorem saturated_family (hm : Theory.Models M (theory n)) (le : d+2 ≤ n)
    (r : K.Readable X) (o : K.Ordered) (q : K.Nested) (c : Rich X K.dom) (u : K.dom x) :
    ∃ f : K.Family, f.domain x ∧ Saturates X (d+2) f.domain K.dom := by
  obtain ⟨s,ps,os,rfl⟩ := u
  have det : Path.Deterministic (K.step X d) := deterministic hm o X d
  obtain ⟨F,G,p⟩ := Path.collect (R:=K.step X d) hm le (step_level hm r d) det (c.real c.seed) ps
  let f : K.Family := ⟨F,G,p.live,p.table,fun i m => reaches_ok os (p.read i m)⟩
  have cover := fun {i v} (z : Path.Reaches (K.step X d) s i v) =>
    p.covers (R:=K.step X d) hm det z
  obtain ⟨m,e⟩ := cover (Path.Reaches.base hm _ ps)
  have base : f.domain (K.val s) := by rw [←e]; exact f.member hm q m
  refine ⟨f,base,fun t => f.subset hm q t,?_⟩
  intro x ax y ay b yes
  obtain ⟨i,fi,⟨j,rfl⟩,⟨k,rfl⟩⟩ := f.two hm q ax ay
  obtain ⟨w,pw,a,t⟩ := realizes hm le r o c j k b (f.subset hm q ax) (f.subset hm q ay) yes
  obtain ⟨l,eq⟩ := cover ((p.read i fi).more hm pw a)
  refine ⟨_,?_,t⟩
  rw [←eq]
  exact f.member hm q l

#print axioms saturated_family
end Catalogue

end BMSBounds.Ramified

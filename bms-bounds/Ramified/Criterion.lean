import Ramified.Subdomain

/-! It suffices to extend coded unions. This condition concerns
arithmetic tests on a coded domain only, and makes no demand about the
correctness of an individual stage in the full class of names. -/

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

/-- In a single extension keep some successful instance of each
available length as well as the elementary witnesses in the coded union. -/
def Extends (K : Catalogue M) (X : Bits M) (h : Nat) :=
  ∀ f : K.Family, f.domain X → ∃ s, K.dom s ∧ owns s X ∧
    Saturates X h (owns s) f.domain ∧
    ∀ r, (∃ y, f.domain y ∧ Ready X h r f.domain y) →
      ∃ z, owns s z ∧ Ready X h r f.domain z

structure Adequate (K : Catalogue M) (X : Bits M) (h : Nat) : Prop where
  readable : K.Readable X
  order : K.Ordered
  nested : K.Nested
  rich : Rich X K.dom
  extension : K.Extends X h

theorem progress (hm : Theory.Models M (theory n)) (le : d+2 ≤ n)
    (a : K.Adequate X (d+2)) : Progress X (d+2) K.dom := by
  have sat := fun {x} (m : K.dom x) => saturated_family hm le a.readable a.order a.nested a.rich m
  constructor
  · obtain ⟨f,fx,sa⟩ := sat a.rich.seed
    obtain ⟨s,m,u,b,_⟩ := a.extension f fx
    exact ⟨s,m,goodCode hm (b.compose hm sa) a.rich u⟩
  · rintro r ⟨y,ay,ry⟩
    obtain ⟨f,fy,sa⟩ := sat ay
    have fx : f.domain X := by
      obtain ⟨i,e⟩ := ry.1.1.2
      exact e ▸ sa.project hm a.rich fy i
    obtain ⟨s,m,u,b,more⟩ := a.extension f fx
    obtain ⟨z,sz,q⟩ := more r ⟨y,fy,(sa.ready_iff hm fy _).mpr ry⟩
    obtain ⟨good,eq⟩ := goodCode hm (b.compose hm sa) a.rich u
    exact ⟨s,z,m,good,eq,sz,(sa.ready_iff hm (b.1 sz) _).mp q⟩

end Catalogue

def Supply (M : Structure.{0,0,0,0} sig) (h : Nat) :=
  ∀ X : Real M, ∃ K : Catalogue M, K.Adequate (bits X) h

theorem reflect (hm : Theory.Models M (theory n)) {d : Nat} (le : d+2 ≤ n)
    (s : Supply M (d+2)) : RelativeChains.Reflection M (d+2) := by
  intro X t
  obtain ⟨K,a⟩ := s X
  exact (Catalogue.progress hm le a).instanceAt hm a.rich.real t

#print axioms reflect

end BMSBounds.Ramified

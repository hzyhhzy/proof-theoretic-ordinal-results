import Ramified.Chart.Limit

/-! The catalogue required by the selection and chain construction exists in every model of the fragment. -/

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
variable {X : Bits M} {h : Nat} {p : Program}

theorem realize_family (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (cx : Present X)
    (f : (names X h p).Family) : ∃ L, Valid X h p L ∧ L.all=f.domain := by
  obtain ⟨G,g,r⟩ := matchTable hm hn f.pt
  have v (i) (a : f.live i) : Normal X h p (piece f.table i) :=
    (canonical_iff (pieceInternal hm f.pt i)).mp (f.valid i a).2
  have s : System X h p f.live f.table G :=
    ⟨f.pl,f.pt,g,r,fun i a => (v i a).toValid⟩
  refine ⟨_,s.limit hm hn cx,(s.domain hm hn cx).trans ?_⟩
  funext y
  apply propext
  apply exists_congr
  intro i
  apply and_congr_right
  intro a
  have t : (names X h p).span (part f.table i)=(piece f.table i).all := by
    obtain ⟨j,e⟩ := (f.valid i a).1
    exact (congrArg (names X h p).span e).trans (span_eq hm (v i a) j)
  rw [t]

theorem extension (hm : Theory.Models M (theory n)) (hn : 2 ≤ n)
    (cx : Present X) (h : Nat) (p : Program) : (names X h p).Extends X h := by
  intro f fx
  obtain ⟨L,l,e⟩ := realize_family hm (by omega) cx f
  rw [←e] at fx ⊢
  exact extend_all hm hn cx l fx

theorem adequate (hm : Theory.Models M (theory n)) (hn : 2 ≤ n)
    (cx : Present X) (h : Nat) (m : Master X p) : (names X h p).Adequate X h :=
  ⟨readable hm X h p,ordered hm (by omega) cx h p,nested hm (by omega) cx h p,
   rich hm hn cx h m,extension hm hn cx h p⟩

theorem supply (hm : Theory.Models M (theory n)) (hn : 2 ≤ n) (h : Nat) : Supply M h := by
  intro X
  have cx : Present (bits X) := ⟨X,rfl⟩
  obtain ⟨p,m⟩ := master hm cx
  exact ⟨_,adequate hm hn cx h m⟩

#print axioms realize_family
#print axioms supply

end BMSBounds.Ramified.Chart

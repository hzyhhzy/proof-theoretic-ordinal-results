import Forest.Singleton
import Forest.Iteration

/-! A boundary remembers two descriptions of the same parameters, one
with and one without the final label. Reinterpreting this label as a
root does not change a call to an earlier position. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (eligible Closed)
variable {M : Structure.{0,0,0,0} sig} {n h : Nat}

variable {X : Real M} {D : Ops M} [Readable D] {P : Calls M} {L : Language (bits X) h}
  {u a : Bits M} {d p f m q t g z : Num M} {K : Family M} (E : System D L P)
variable {y : Bits M} {v i : Num M}

structure Boundary (L : Language (bits X) h) (a : Bits M) (d p : Num M)
    (y : Bits M) (v : Num M) : Prop where
  big : Stack L a (succ d) p
  tip : label a (succ d) p d = y
  cut : Slice a (succ d) p d v

section
variable (hm : Theory.Models M (theory n)) (c : Boundary L a d p y v)
include hm c

theorem Boundary.small : Stack L y d v :=
  c.tip ▸ c.big.slice hm (ltLift hm (ltNext hm d)) c.cut

theorem Boundary.inside : owns a y :=
  c.tip ▸ c.big.ownsAt hm (ltNext hm d)

theorem Boundary.same (l : below i (succ d)) :
    label a (succ d) p i = label y d v i := by
  rw [← c.tip]
  exact (c.cut.agree hm l).symm

omit [Readable D] in
theorem Boundary.fits (e : Fits D L y d v f u) : Fits D L a (succ d) p f u := by
  intro k j edge
  obtain ⟨s,b⟩ := e k j edge
  rw [c.same hm ((succLt hm).mpr s)]
  exact ⟨ltLift hm s,b⟩

theorem Boundary.slice (lt : below i (succ d)) (s : Slice y d v i q) :
    Slice a (succ d) p i q := by
  intro j l
  rw [c.same hm lt,c.same hm (FragmentPairing.below_trans hm l lt)]
  exact s _ l

omit [Readable D] in
theorem Boundary.call {b e : Num M} (id : below i d) (sl : Slice y d v (succ i) q)
    (sc : Scoped D h i e) (fit : Fits D L y d v e (label y d v (succ i)))
    (yes : P (label y d v (succ i)) i q b) (good : D.valid (succ i) b)
    (hole : D.hole g i e b z) : Move D L P a (succ d) p g z := by
  have l := (succLt hm).mpr id
  refine .inr ⟨i,q,e,b,ltLift hm id,c.slice hm l sl,sc,?_,?_,good,hole⟩
  · rw [c.same hm l]
    exact c.fits hm fit
  · rwa [c.same hm l]

omit [Readable D] in
theorem Boundary.rootCall (fit : Fits D L y d v f a) (good : D.valid (succ d) z)
    (yes : P a d p z) (hole : D.hole g d f z t) : Move D L P a (succ d) p g t := by
  have self : Slice a (succ d) p (succ d) p := by
    intro j l
    rw [label_top,label_before hm l]
  refine .inr ⟨d,p,f,z,ltNext hm _,self,fit.scoped,?_,?_,good,hole⟩
  · rw [label_top]
    exact c.fits hm fit
  · rwa [label_top]
end

include E

omit [Readable D] in
theorem Boundary.fill (c : Boundary L a d p y v) (pa : Present a)
    (fit : Fits D L y d v f a) (ok : P a d p g) :
    W D L P a y d v (D.node d f g) := by
  have body := (E.sol a pa c.big.1 d p g).mp ok
  obtain ⟨r,refl,mv⟩ := Along.refl E.laws.maps a (succ d) p
  have yes := body d p r g c.big refl (mv _) v c.cut
  rw [c.tip] at yes
  exact yes f fit _ rfl

/-- One step under the new root. In the last internal case the raw
iteration is witnessed in the numerical structure and processed by
induction within the model. -/
theorem Boundary.under (c : Boundary L a d p y v) (pa : Present a)
    (fit : Fits D L y d v f a) (vg : D.valid (succ d) g) (nz : g ≠ D.nil)
    (ready : ∀ w, Move D L P a (succ d) p g w → P a d p w)
    (mv : Move D L P y d v (D.node d f g) z) : W D L P a y d v z := by
  rcases mv with st|⟨i,q,e,b,id,sl,sc,fe,body,good,plug⟩
  · rcases E.laws.ver.step vg nz st with
      ⟨r,step,_,rfl⟩|⟨r,step,vr,copy⟩|run
    · exact c.fill E pa fit (ready r (.inl step))
    · exact W.copies E pa c.big.1 (c.inside E.model) (c.small E.model)
        (E.laws.hor.node vr) (c.fill E pa fit (ready r (.inl step))) copy
    · obtain ⟨b,_,yes,rfl⟩ := thread E pa _ p _ _ _ vg run
        (fun w l => ready w (.inl l))
        (fun _ w good yes hole => ready w (c.rootCall E.model fit good yes hole))
      exact c.fill E pa fit yes
  · obtain ⟨w,hole,_,rfl⟩ := E.laws.ver.hole vg nz plug
    exact c.fill E pa fit (ready w (c.call E.model id sl sc fe body good hole))

end BMSBounds.Forest

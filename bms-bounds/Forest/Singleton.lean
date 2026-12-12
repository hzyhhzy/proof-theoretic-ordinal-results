import Forest.Headers
import Forest.Reflection

/-! Reflection for an outgoing call of a single leaf. Failure against
one particular closed family is reflected, with the shortened interface
and a new witness for failure. -/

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
variable {i e b w : Num M}
include E

theorem rejectImpossible (pu : Present u) (gu : L.good u) (ua : owns u a)
    (s : Stack L a d p) (fit : Fits D L a d p f u)
    (nu : Named u K) (closed : InductiveOn D L P a K)
    (id : below i d) (sl : Slice a d p (succ i) w)
    (sc : Scoped D h i e) (fe : Fits D L a d p e (label a d p (succ i)))
    (body : P (label a d p (succ i)) i w b)
    (hole : D.hole (D.node d f D.nil) i e b z) : K d p z := by
  by_contra bad
  have hm := E.model
  obtain ⟨r,c,t,active,emb,fix,zval,edges⟩ := E.laws.ver.plug id fit.scoped sc hole
  let y := label a d p (succ i)
  have sy := s.goodAt hm ((succLt hm).mpr id)
  have py : Present y := labelPresent hm (pu.project hm ua) _ _ _
  obtain ⟨v,q,J,yv,sq,keep,links,nj,cl,no⟩ :=
    Request.reflect E pu gu ua s fit active sl nu closed bad
  obtain ⟨l,whole,top,cut,eq⟩ := sq.up hm (py.project hm yv) py sy yv
  have match' : Along D y (succ i) w (succ d) l t := by
    refine ⟨emb,?_⟩
    intro j small j' ij
    rw [← ij,fix j small,eq j (FragmentPairing.below_trans hm small ((succLt hm).mpr id))]
    exact ((label_before hm small y w).trans (sl _ small)).trans (keep j small).symm
  have accept := (E.sol y py sy _ _ _).mp body (d) l t _ whole match' rfl q cut
  change label y (succ d) l d = v at top
  rw [top] at accept
  have fc : Fits D L v d q c y := by
    intro k j mark
    rcases edges k j mark with ed|⟨low,ed⟩
    · have ji := (succLt hm).mpr (sc k j ed).2
      rw [keep _ ji]
      exact fe k j ed
    · exact ⟨(fit k j ed).1,links k low j ed⟩
  exact no (W.test E sq (accept c fc z zval.symm) nj cl)

theorem W.singleton (pu : Present u) (gu : L.good u) (ua : owns u a)
    (fit : Fits D L a d p f u) : W D L P u a d p (D.node d f D.nil) := by
  apply W.singletonTest E (E.laws.hor.empty _) fit
  intro m q e s fe l cl z mv
  rcases mv with st|⟨i,w,c,b,id,sl,sc,fc,body,_,hole⟩
  · rw [E.laws.ver.singleton st]
    exact W.test E s (W.nil E s) (u:=u) ⟨l,rfl⟩ cl
  · exact rejectImpossible E pu gu ua s fe ⟨l,rfl⟩ cl id sl sc fc body hole

#print axioms W.singleton

end BMSBounds.Forest

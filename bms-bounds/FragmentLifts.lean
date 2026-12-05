import FiniteLabels
import FragmentRuntime

/-! Runtime labels of a certificate in a finite fragment. A copy uses the
same numerical output wherever its request reappears. -/
namespace BMSBounds.FragmentLifts

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair zero succ below)
open CertificateInterpretation (V T Test Values)
open CertificateSyntax (Req Smaller Tuple Beta fact ready col image)
open CertificateValuation (Lift Candidate Chosen)
open GraphRow (EntryValue)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

theorem liftWord (hM : Theory.Models M (theory (n+1))) (facts : Facts M) (st : PositiveState M)
    {width vec : Num M} (tu : Tuple width vec)
    (total : ∀ i x, below i width → Beta vec i x → ∃ y, column st.D x y) :
    ∃ f, Lift st.D width vec f := by
  let q : Test := .ex .sym <| .and (.beta V.word V.ix V.sym) (.col .table V.sym V.value)
  let e : Values M := ⟨fun _ => vec,fun _ => st.D⟩
  obtain ⟨G,hG⟩ := FragmentTests.graphOf hM facts.2 q e .ix .value
  have graph i y : column G i y ↔ ∃ x, Beta vec i x ∧ column st.D x y := hG i y
  have fn : FiniteDiagramCode.Functional G width := by
    intro i hi
    obtain ⟨x,hx,old⟩ := tu i hi
    obtain ⟨y,hy⟩ := total i x hi hx
    refine ⟨y,(graph ..).mpr ⟨x,hx,hy⟩,?_⟩
    intro z hz
    obtain ⟨x',hx',hz'⟩ := (graph ..).mp hz
    exact FragmentRuntime.unique st hM facts ((old _ hx') ▸ hz') hy
  obtain ⟨f,raw⟩ := FiniteLabels.codeGraph hM facts.2 G width fn
  have read i (hi : below i width) y := (raw i y).trans (and_iff_right hi)
  refine ⟨f,fun i hi => ?_,?_⟩
  · obtain ⟨y,hy,only⟩ := fn i hi
    exact ⟨y,(read i hi y).mpr hy,fun z hz => only z ((read i hi z).mp hz)⟩
  · intro i x hi hx y
    obtain ⟨_,_,only⟩ := tu i hi
    apply (read i hi y).trans ((graph i y).trans ?_)
    exact ⟨fun ⟨z,hz,dz⟩ => ((only z hz).trans (only x hx).symm) ▸ dz,fun d => ⟨x,hx,d⟩⟩

/-- A request to the label structure concerns the actual two coded blocks,
of any internal lengths. It is independent of valuation and certificate
syntax. -/
abbrev ReflectsBlocks (st : PositiveState M) := ReflectsLabelBlocks st.W st.E

theorem prepare (hM : Theory.Models M (theory (n+1))) (facts : Facts M) (st : PositiveState M)
    (reflect : ReflectsBlocks st) {known : Num M → Prop} {r : Req (M := M)}
    (ok : CertificateSyntax.ValidRequest known r) (ih : ∀ s x y, known (fact s x y) → st.GoodFact s x y) :
    st.GoodReady r := by
  obtain ⟨a,b,da,db,ab,ed⟩ := ih _ _ _ ok.pivot
  have edge : DiagramFormula.historyEntry st.E r.row a b := by
    rcases ed with zeroCase | ⟨k,eq,yes⟩
    · exact (hM _ .nonzero _ zeroCase).elim
    · exact (show r.row=k from hM _ .injective _ _ eq) ▸ yes
  obtain ⟨f,lower⟩ := liftWord hM facts st ok.lowerTotal (by
    intro i x hi got
    obtain ⟨v,_,dv,_,_⟩ := ih _ _ _ (ok.lower i x ⟨hi,got⟩)
    exact ⟨v,dv⟩)
  obtain ⟨g,upper⟩ := liftWord hM facts st ok.upperTotal (by
    intro i x hi got
    obtain ⟨v,_,dv,_,_⟩ := ih _ _ _ (ok.upper i x ⟨hi,got⟩).2
    exact ⟨v,dv⟩)
  have fromWord {w vec p} (tu : Tuple w vec) (lift : Lift st.D w vec p) i (hi : below i w) y
      (got : EntryValue p i y) : ∃ x, Beta vec i x ∧ column st.D x y := by
    obtain ⟨x,bx,_⟩ := tu i hi
    exact ⟨x,bx,(lift.2 i x hi bx y).mp got⟩
  have actual {q v x y} (dx : column st.D q x) (dy : column st.D v y) (small : known (fact (zero M) q v)) : st.W.lt x y := by
    obtain ⟨x',y',d1,d2,xy,_⟩ := ih _ _ _ small
    exact FragmentRuntime.unique st hM facts d1 dx ▸ FragmentRuntime.unique st hM facts d2 dy ▸ xy
  apply And.intro ok.smaller
  apply FragmentRuntime.least hM facts
  have low : GraphRow.TupleBelow st.W.lt r.lowerWidth f a := by
    refine ⟨lower.1,?_⟩
    intro i hi y ey
    obtain ⟨x,bx,dx⟩ := fromWord ok.lowerTotal lower i hi y ey
    exact actual dx da (ok.lower i x ⟨hi,bx⟩)
  have high : GraphRow.TupleBelow st.W.lt r.upperWidth g b := by
    refine ⟨upper.1,?_⟩
    intro i hi y ey
    obtain ⟨x,bx,dx⟩ := fromWord ok.upperTotal upper i hi y ey
    exact actual dx db (ok.upper i x ⟨hi,bx⟩).2
  obtain ⟨v,wit⟩ := reflect ab.2.1 edge low high (by
    intro i hi y ey
    obtain ⟨x,bx,dx⟩ := fromWord ok.upperTotal upper i hi y ey
    rcases (ok.upper i x ⟨hi,bx⟩).1 with before | eq
    · exact .inl (actual da dx before)
    · exact .inr (FragmentRuntime.unique st hM facts (eq ▸ da) dx))
  exact ⟨v,a,b,f,g,da,db,lower,upper,wit⟩

#print axioms prepare
end BMSBounds.FragmentLifts

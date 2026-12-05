import FragmentLifts
import FragmentTrace

/-! Soundness for all rule constructors of the upstream certificate checker
with fragment comprehension. The geometrical hypothesis is precisely that a
pair of numerical blocks can be reflected at a pivot. -/
namespace BMSBounds.FragmentRules

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real below zero succ column)
open GraphRow (EntryValue)
open CertificateSyntax (Rule fact ready col image Req Smaller)
open CertificateValuation (Lift Chosen)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

theorem rowOf (st : PositiveState M) (hM : Theory.Models M (theory n)) {k u v : Num M}
    (h : st.Meaning (succ k) u v) : DiagramFormula.historyEntry st.E k u v := by
  rcases h.2 with ord | ⟨j,eq,row⟩
  · exact (hM _ .nonzero _ ord).elim
  · exact (show k=j from hM _ .injective _ _ eq).symm ▸ row

theorem actual (st : PositiveState M) (hM : Theory.Models M (theory n)) (facts : Facts M)
    {s x y u v : Num M} (good : st.GoodFact s x y) (xu : column st.D x u) (yv : column st.D y v) : st.Meaning s u v := by
  obtain ⟨u',v',xu',yv',h⟩ := good
  exact FragmentRuntime.unique st hM facts xu' xu ▸ FragmentRuntime.unique st hM facts yv' yv ▸ h

private theorem lifted {D : Real M} {width vec word i x : Num M} (l : Lift D width vec word)
    (hi : below i width) (hx : CertificateSyntax.Beta vec i x) : ∃ u, column D x u ∧ EntryValue word i u := by
  obtain ⟨u,hu,_⟩ := l.1 i hi
  exact ⟨u,(l.2 i x hi hx u).mp hu,hu⟩

private theorem copied (st : PositiveState M) {r : Req (M := M)} {output j : Num M}
    (sm : Smaller r) (chosen : Chosen st.W st.E st.D r output) (hj : below j r.upperWidth) :
    ∃ u, column st.D (image r j) u ∧ EntryValue output j u := by
  obtain ⟨_,_,_,_,_,_,_,_,wit⟩ := chosen.1
  obtain ⟨u,got,_⟩ := wit.bounded.1 j hj
  exact ⟨u,FragmentRuntime.imageVal st sm hj chosen got,got⟩

theorem ruleSound (hM : Theory.Models M (theory (n+1))) (facts : Facts M) (st : PositiveState M)
    (reflect : FragmentLifts.ReflectsBlocks st) {known : Num M → Prop} {item : Num M}
    (ih : ∀ i, known i → st.TrueItem i) (rule : Rule st.h st.w st.bits known item) : st.TrueItem item := by
  have knownFact {s x y} (h : known (fact s x y)) : st.GoodFact s x y := (FragmentRuntime.fact_iff st hM facts ..).mp (ih _ h)
  have knownCopy {r} (h : known (ready r)) : st.GoodReady r := (FragmentRuntime.ready_iff st hM facts r).mp (ih _ h)
  cases rule with
  | order i j ij small =>
    have left := FragmentTrace.below_trans hM ij small
    obtain ⟨u,iu,_⟩ := st.rep.total i left
    obtain ⟨v,jv,_⟩ := st.rep.total j small
    exact .inl ⟨_,_,_,rfl,u,v,FragmentRuntime.colVal st left iu,FragmentRuntime.colVal st small jv,
      (st.rep.pairs i left u iu j small v jv).1 ij,.inl rfl⟩
  | bounded i small =>
    obtain ⟨u,iu,_⟩ := st.rep.total i small
    exact .inl ⟨_,_,_,rfl,u,st.b,FragmentRuntime.colVal st small iu,FragmentRuntime.baseVal st,st.rep.bounded i small u iu,.inl rfl⟩
  | ancestor k i j kh hi hj mark =>
    obtain ⟨u,iu,_⟩ := st.rep.total i hi
    obtain ⟨v,jv,_⟩ := st.rep.total j hj
    have row := (st.rep.pairs i hi u iu j hj v jv).2 k kh mark
    have lt := st.positive.oriented (st.rep.bounded j hj v jv).1 row
    exact .inl ⟨_,_,_,rfl,u,v,FragmentRuntime.colVal st hi iu,FragmentRuntime.colVal st hj jv,lt,.inr ⟨k,rfl,row⟩⟩
  | trans s x y z xy yz =>
    obtain ⟨u,v,xu,yv,f⟩ := knownFact xy
    obtain ⟨v',w,yv',zw,g⟩ := knownFact yz
    obtain rfl := FragmentRuntime.unique st hM facts yv yv'
    refine .inl ⟨_,_,_,rfl,u,w,xu,zw,st.wo.trans f.1 g.1,?_⟩
    rcases f.2 with ord | ⟨k,rfl,row⟩
    · exact .inl ord
    · exact .inr ⟨k,rfl,st.positive.transitive f.1.2.1 g.1.2.1 row (rowOf st hM g)⟩
  | forget k x y xy =>
    obtain ⟨u,v,xu,yv,h⟩ := knownFact xy
    exact .inl ⟨_,_,_,rfl,u,v,xu,yv,h.1,.inl rfl⟩
  | prepare r ok => exact .inr ⟨r,rfl,FragmentLifts.prepare hM facts st reflect ok (fun _ _ _ cert => knownFact cert)⟩
  | prefixOrder r i j x request li hj =>
    obtain ⟨sm,v,ch⟩ := knownCopy request
    obtain ⟨_,_,_,_,_,_,lo,_,out⟩ := ch.1
    obtain ⟨u,du,lu⟩ := lifted lo li.1 li.2
    obtain ⟨y,dy,cy⟩ := copied st sm ch hj
    exact .inl ⟨_,_,_,rfl,u,y,du,dy,out.prefixOrder i li.1 u lu j hj y cy,.inl rfl⟩
  | imageBound r j request hj =>
    obtain ⟨sm,v,ch⟩ := knownCopy request
    obtain ⟨a,_,_,_,da,_,_,_,out⟩ := ch.1
    obtain ⟨x,dx,cx⟩ := copied st sm ch hj
    exact .inl ⟨_,_,_,rfl,x,a,dx,da,out.bounded.2 j hj x cx,.inl rfl⟩
  | prefixRow r i j x y k request li uj xy =>
    obtain ⟨sm,v,ch⟩ := knownCopy request
    obtain ⟨_,_,_,_,_,_,lo,up,out⟩ := ch.1
    obtain ⟨u,du,lu⟩ := lifted lo li.1 li.2
    obtain ⟨w,dw,uw⟩ := lifted up uj.1 uj.2
    obtain ⟨z,dz,vz⟩ := copied st sm ch uj.1
    have row := rowOf st hM (actual st hM facts (knownFact xy) du dw)
    exact .inl ⟨_,_,_,rfl,u,z,du,dz,out.prefixOrder i li.1 u lu j uj.1 z vz,
      .inr ⟨k,rfl,out.prefixRows i li.1 u lu j uj.1 w uw z vz k row⟩⟩
  | inside r i j x y s request ui uj xy =>
    obtain ⟨sm,v,ch⟩ := knownCopy request
    obtain ⟨_,_,_,_,_,_,_,up,out⟩ := ch.1
    obtain ⟨u,du,uu⟩ := lifted up ui.1 ui.2
    obtain ⟨w,dw,uw⟩ := lifted up uj.1 uj.2
    obtain ⟨z,dz,vz⟩ := copied st sm ch ui.1
    obtain ⟨z',dz',vz'⟩ := copied st sm ch uj.1
    have source := actual st hM facts (knownFact xy) du dw
    have preserved := out.inside i ui.1 u uu z vz j uj.1 w uw z' vz'
    exact .inl ⟨_,_,_,rfl,z,z',dz,dz',preserved.1 source.1,
      source.2.imp_right (fun ⟨k,eq,row⟩ => ⟨k,eq,preserved.2 k row⟩)⟩
  | boundary r j x k request uj kr xb =>
    obtain ⟨sm,v,ch⟩ := knownCopy request
    obtain ⟨a,b,_,_,da,db,_,up,out⟩ := ch.1
    obtain ⟨u,du,uu⟩ := lifted up uj.1 uj.2
    obtain ⟨z,dz,vz⟩ := copied st sm ch uj.1
    have row := rowOf st hM (actual st hM facts (knownFact xb) du db)
    exact .inl ⟨_,_,_,rfl,z,a,dz,da,out.bounded.2 j uj.1 z vz,.inr ⟨k,rfl,out.boundary j uj.1 u uu z vz k kr row⟩⟩

#print axioms ruleSound
end BMSBounds.FragmentRules

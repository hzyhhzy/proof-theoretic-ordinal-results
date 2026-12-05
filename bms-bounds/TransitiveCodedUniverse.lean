import BetaCodedUniverse

/-! Exact membership and exhaustiveness of the transitive set encoded in
the next model. The source objects are arbitrary pointed well-founded
graphs, identified by bisimulation. -/
namespace BMSBounds.TransitiveCodedUniverse
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair)
open CodedTreeQuotient (Graph Equality QuotientCode)
open CodedUniverseRoot (old root)
open BetaCodedUniverse (component)
variable {M : CodedModel.Model} {n : Nat}

private theorem oldChildren {G Q : Graph M} {E : Real M} (quot : QuotientCode G E Q) (eq : Equality G E)
    {x r q : Num M} (xr : column E x r) : column Q.relation q r ↔
      ∃ y, member y G.domain ∧ column G.relation y x ∧ column E y q := by
  constructor
  · intro edge
    obtain ⟨u,hu,ur,qu⟩ := (quot.edge q r).mp edge
    obtain ⟨v,hv,vx,uv⟩ := eq.child (eq.symm xr) u hu ur
    exact ⟨v,hv,vx,eq.symm (eq.trans qu uv)⟩
  · rintro ⟨y,hy,yx,yq⟩
    obtain ⟨u,hu,ur,yu⟩ := eq.child xr y hy yx
    exact (quot.edge q r).mpr ⟨u,hu,ur,eq.trans (eq.symm yq) yu⟩

/-- `rep i j x q` says that the component with field-column `i` and
membership-column `j`, pointed at `x`, is represented by the old node `q`.
It is one arithmetic relation with the parameters `E` and `Q.domain`. -/
def RepresentsNode (Q : Graph M) (E : Real M) (i j x q : Num M) :=
  member q Q.domain ∧ column E (pair (pair i j) x) q

structure Universe (A : Real M) (Q U : Graph M) (E : Real M) : Prop where
  wellFounded : U.WF
  extensional : U.Extensional
  rootMember : member (root M) U.domain
  oldMember : ∀ q, member q Q.domain → member (old q) U.domain
  transitive : ∀ {x y}, column U.relation x y → column U.relation x (root M)
  present : ∀ i j x, (component A i j).WF → column A i x → ∃ q, RepresentsNode Q E i j x q
  members : ∀ z, column U.relation z (root M) ↔ ∃ i j x q,
    (component A i j).WF ∧ column A i x ∧ z=old q ∧ RepresentsNode Q E i j x q
  children : ∀ i j x r, (component A i j).WF → column A i x → RepresentsNode Q E i j x r →
    ∀ q, member q Q.domain → (column U.relation (old q) (old r) ↔
      ∃ y, column A i y ∧ column A j (pair y x) ∧ RepresentsNode Q E i j y q)

theorem collect (hM : Theory.Models M (theory (n+1))) (A : Real M) (correct : ChartAbsoluteness.BetaOne hM A) :
    ∃ (Q U : Graph M) (E : Real M), Universe A Q U E := by
  obtain ⟨T,spec,total⟩ := BetaCodedUniverse.enumerate_all hM A
  obtain ⟨C,G,E,Q,chosen,union,_,equality,quot,wf,ext,reps⟩ := WellFoundedForest.collapse hM T
  obtain ⟨U,code⟩ := CodedUniverseRoot.make hM Q
  obtain ⟨uWF,uExt⟩ := CodedUniverseRoot.rooted hM code wf ext
  have agrees i j := BetaCodedUniverse.agreement hM correct spec i j
  have eq := CodedTreeQuotient.equality hM equality
  have present (i j x : Num M) (g : (component A i j).WF) (d : column A i x) : ∃ q, RepresentsNode Q E i j x q :=
    reps _ x ((agrees i j).mpr g) ((spec.1 i j x).mpr d)
  refine ⟨Q,U,E,⟨uWF,uExt,(code.domain _).mpr (.inl rfl),fun q hq => (code.contains q hq).1,code.transitiveRoot,present,?_,?_⟩⟩
  · intro z
    constructor
    · intro edge
      obtain ⟨q,rfl,dq,_⟩ := (code.edge z _).mp edge
      have gq := ((quot.domain q).mp dq).1
      obtain ⟨p,x,qx,cp,dx⟩ := (union.node q).mp gq
      obtain ⟨i,j,rfl⟩ := total p x dx
      refine ⟨i,j,x,q,(agrees i j).mp ((chosen _).mp cp),(spec.1 i j x).mp dx,rfl,dq,?_⟩
      rw [←qx]; exact eq.refl q gq
    · rintro ⟨_,_,_,q,_,_,rfl,rq⟩
      exact (code.contains q rq.1).2
  · intro i j x r good xfield xr q hq
    apply (code.oldEdge hM hq xr.1).trans ((oldChildren quot eq xr.2).trans ?_)
    constructor
    · rintro ⟨v,hv,vx,vq⟩
      obtain ⟨p,y,x',rfl,same,edge⟩ := (union.edge v _).mp vx
      obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hM same
      obtain ⟨p',y',same,_,yn⟩ := (union.node _).mp hv
      obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hM same
      exact ⟨y,(spec.1 i j y).mp yn,(spec.2 i j y x).mp edge,hq,vq⟩
    · rintro ⟨y,df,ed,yr⟩
      have gy := (union.node _).mpr ⟨pair i j,y,rfl,(chosen _).mpr ((agrees i j).mpr good),(spec.1 i j y).mpr df⟩
      exact ⟨_,gy,(union.edge ..).mpr ⟨pair i j,y,x,rfl,rfl,(spec.2 i j y x).mpr ed⟩,yr.2⟩

#print axioms collect
end BMSBounds.TransitiveCodedUniverse

import FragmentTests
import FragmentPairing

/-! Forming the well-founded membership code for a family of tree codes in
an ambient Henkin model. Nodes from different trees may code the same set.
All tests of well-foundedness here quantify over the model's own sets. -/
namespace BMSBounds.CodedTreeQuotient

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column below zero)
open CertificateInterpretation (Test Values V)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

structure Graph (M : Structure.{0,0,0,0} sig) where
  domain : Real M
  relation : Real M

def Graph.WF (G : Graph M) :=
  ∀ P : Real M, (∃ u, member u G.domain ∧ member u P) → ∃ u,
    member u G.domain ∧ member u P ∧ ∀ v, member v G.domain → column G.relation v u → ¬member v P

def Graph.Extensional (G : Graph M) := ∀ x y : Num M, member x G.domain → member y G.domain →
  (∀ v, member v G.domain → (column G.relation v x ↔ column G.relation v y)) → x=y

structure Equality (G : Graph M) (E : Real M) : Prop where
  refl : ∀ x, member x G.domain → column E x x
  symm : ∀ {x y : Num M}, column E x y → column E y x
  trans : ∀ {x y z : Num M}, column E x y → column E y z → column E x z
  child : ∀ {x y : Num M}, column E x y → ∀ v, member v G.domain → column G.relation v x →
    ∃ w, member w G.domain ∧ column G.relation w y ∧ column E v w
  complete : ∀ x y, member x G.domain → member y G.domain →
    (∀ v, member v G.domain → column G.relation v x → ∃ w, member w G.domain ∧ column G.relation w y ∧ column E v w) →
    (∀ w, member w G.domain → column G.relation w y → ∃ v, member v G.domain ∧ column G.relation v x ∧ column E w v) →
    column E x y

def Canonical (G : Graph M) (E : Real M) (q : Num M) :=
  member q G.domain ∧ ∀ w, below w q → member w G.domain → ¬column E w q

private theorem representative (hM : Theory.Models M (theory (n+1))) {G : Graph M} {E : Real M}
    (eq : Equality G E) (x : Num M) (hx : member x G.domain) :
    ∃ q, Canonical G E q ∧ column E x q := by
  let e : Values M := ⟨fun _ => x,fun p => match p with | .field => G.domain | _ => E⟩
  let classOf : Test := .and (.mem .field V.ix) (.col .table V.ix V.x)
  obtain ⟨T,hT⟩ := FragmentTests.realOf hM (FragmentPairing.facts hM).2 classOf e .ix
  have read v : member v T ↔ member v G.domain ∧ column E v x := hT v
  obtain ⟨q,hq,small⟩ := fragmentLeastNumber hM T ⟨x,(read x).mpr ⟨hx,eq.refl x hx⟩⟩
  obtain ⟨dom,qx⟩ := (read q).mp hq
  exact ⟨q,⟨dom,fun w wq hw eqv => small w wq ((read _).mpr ⟨hw,eq.trans eqv qx⟩)⟩,eq.symm qx⟩

private def childClass (G : Graph M) (E : Real M) (q u : Num M) :=
  ∃ v, member v G.domain ∧ column G.relation v u ∧ column E q v

structure QuotientCode (G : Graph M) (E : Real M) (Q : Graph M) : Prop where
  domain : ∀ x, member x Q.domain ↔ Canonical G E x
  edge : ∀ x y, column Q.relation x y ↔ childClass G E x y

private theorem codes (hM : Theory.Models M (theory (n+1))) (G : Graph M) (E : Real M) :
    ∃ Q, QuotientCode G E Q := by
  let e : Values M := ⟨fun _ => zero M,fun p => match p with
    | .field => G.domain | .hist => G.relation | _ => E⟩
  let canon : Test := .and (.mem .field V.x) (.all .v (.imp (.small V.v V.x)
    (.imp (.mem .field V.v) (.neg (.col .table V.v V.x)))))
  let edge : Test := .ex .v (.and (.mem .field V.v) (.and (.col .hist V.v V.y) (.col .table V.x V.v)))
  obtain ⟨D,dom⟩ := FragmentTests.realOf hM (FragmentPairing.facts hM).2 canon e .x
  obtain ⟨R,rel⟩ := FragmentTests.graphOf hM (FragmentPairing.facts hM).2 edge e .x .y
  exact ⟨⟨D,R⟩,⟨dom,rel⟩⟩

theorem quotient (hM : Theory.Models M (theory (n+1))) {G : Graph M} {E : Real M}
    (wf : G.WF) (eq : Equality G E) : ∃ Q, QuotientCode G E Q ∧ Q.WF ∧ Q.Extensional ∧
      ∀ x, member x G.domain → ∃ q, member q Q.domain ∧ column E x q := by
  obtain ⟨Q,desc⟩ := codes hM G E
  have reps x (hx : member x G.domain) : ∃ q, member q Q.domain ∧ column E x q := by
    obtain ⟨q,h,e⟩ := representative hM eq x hx
    exact ⟨q,(desc.domain q).mpr h,e⟩
  have same {u v : Num M} (hu : member u Q.domain) (hv : member v Q.domain) (equiv : column E u v) : u=v := by
    obtain ⟨du,cu⟩ := (desc.domain _).mp hu
    obtain ⟨dv,cv⟩ := (desc.domain _).mp hv
    exact ((FragmentPairing.facts hM).1 u v).elim (fun uv => (cv u uv du equiv).elim)
      (fun either => either.elim id (fun vu => (cu v vu dv (eq.symm equiv)).elim))
  refine ⟨Q,desc,?_,?_,reps⟩
  · intro P ne
    let e : Values M := ⟨fun _ => zero M,fun s => match s with | .field => Q.domain | .extra => P | _ => E⟩
    let preimage : Test := .ex .y (.and (.mem .field V.y) (.and (.mem .extra V.y) (.col .table V.x V.y)))
    obtain ⟨U,hU⟩ := FragmentTests.realOf hM (FragmentPairing.facts hM).2 preimage e .x
    have pre x : member x U ↔ ∃ q, member q Q.domain ∧ member q P ∧ column E x q := hU x
    obtain ⟨y,dy,py⟩ := ne
    have gy := ((desc.domain y).mp dy).1
    obtain ⟨x,gx,ux,min⟩ := wf U ⟨y,gy,(pre y).mpr ⟨y,dy,py,eq.refl y gy⟩⟩
    obtain ⟨q,dq,pq,xq⟩ := (pre x).mp ux
    refine ⟨q,dq,pq,?_⟩
    intro z dz edge pz
    obtain ⟨v,dv,vq,zv⟩ := (desc.edge z q).mp edge
    obtain ⟨w,dw,wx,vw⟩ := eq.child (eq.symm xq) v dv vq
    exact min w dw wx ((pre w).mpr ⟨z,dz,pz,eq.symm (eq.trans zv vw)⟩)
  · intro x y hx hy children
    have find {a b : Num M} (both : ∀ r, member r Q.domain → column Q.relation r a → column Q.relation r b)
        (v : Num M) (dv : member v G.domain) (va : column G.relation v a) :
        ∃ w, member w G.domain ∧ column G.relation w b ∧ column E v w := by
      obtain ⟨r,dr,vr⟩ := reps v dv
      have ra := (desc.edge r a).mpr ⟨v,dv,va,eq.symm vr⟩
      obtain ⟨w,dw,wb,rw⟩ := (desc.edge r b).mp (both r dr ra)
      exact ⟨w,dw,wb,eq.trans vr rw⟩
    exact same hx hy (eq.complete x y ((desc.domain x).mp hx).1 ((desc.domain y).mp hy).1
      (find (fun r dr => (children r dr).mp)) (find (fun r dr => (children r dr).mpr)))

#print axioms quotient
end BMSBounds.CodedTreeQuotient

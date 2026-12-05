import HCInterpretation

/-! The ordinary ordinal height of the interpreted transitive set. A single
arithmetically defined relation in the outer model keeps only the ordinal
children of the collector root. The value of that pointed graph is precisely
the set of ordinals belonging to the inner interpretation. -/
namespace BMSBounds.HCOrdinalHeight
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column)
open CertificateInterpretation (Test Values V)
open CodedTreeQuotient (Graph)
open CodedModel (model)
open BetaCodedUniverse (component)
open CodedUniverseRoot (root)
open TransitiveCodedUniverse (Universe)
open HCHeight (Field Edge Point Sound)
open HCInterpretation (value mem_value hc)
variable {M : CodedModel.Model} {n : Nat}

theorem value_injective {G : Graph M} (w : WellFounded (Edge G)) (ext : G.Extensional) :
    Function.Injective (value w) := by
  intro x
  induction x using w.induction with
  | h x ih =>
    intro y same
    apply Subtype.ext
    apply ext _ _ x.property y.property
    intro z hz
    let v : Field G := ⟨z,hz⟩
    constructor
    · intro zx
      have contained := (mem_value w x _).mpr ⟨v,zx,rfl⟩
      obtain ⟨t,ty,eq⟩ := (mem_value w y _).mp (same ▸ contained)
      have vt : v=t := ih v zx eq.symm
      exact (show Edge G v y from vt.symm ▸ ty)
    · intro zy
      have contained := (mem_value w y _).mpr ⟨v,zy,rfl⟩
      obtain ⟨t,tx,eq⟩ := (mem_value w x _).mp (same.symm ▸ contained)
      have tv : t=v := ih t tx eq
      exact (show Edge G v x from tv ▸ tx)

theorem value_mem_iff {G : Graph M} (w : WellFounded (Edge G)) (ext : G.Extensional) (x y : Field G) :
    value w x ∈ value w y ↔ Edge G x y := by
  apply (mem_value w y _).trans
  exact ⟨fun ⟨v,e,eq⟩ => value_injective w ext eq ▸ e,fun e => ⟨x,e,rfl⟩⟩

def RawTrans (G : Graph M) (x : Num M) := ∀ y, member y G.domain → column G.relation y x →
  ∀ z, member z G.domain → column G.relation z y → column G.relation z x

def RawOrdinal (G : Graph M) (x : Num M) := RawTrans G x ∧
  ∀ y, member y G.domain → column G.relation y x → RawTrans G y

private theorem trans_read {G : Graph M} (w : WellFounded (Edge G)) (ext : G.Extensional) (x : Field G) :
    RawTrans G x.val ↔ (value w x).IsTransitive := by
  constructor
  · intro h
    apply ZFSet.isTransitive_iff_mem_trans.mpr
    intro z y zy yx
    obtain ⟨b,bx,rfl⟩ := (mem_value w x y).mp yx
    obtain ⟨a,ab,rfl⟩ := (mem_value w b z).mp zy
    exact (value_mem_iff w ext a x).mpr (h _ b.property bx _ a.property ab)
  · intro h y hy yx z hz zy
    let a : Field G := ⟨z,hz⟩
    let b : Field G := ⟨y,hy⟩
    exact (value_mem_iff w ext a x).mp
      (h.mem_trans ((value_mem_iff w ext a b).mpr zy) ((value_mem_iff w ext b x).mpr yx))

private theorem ordinal_read {G : Graph M} (w : WellFounded (Edge G)) (ext : G.Extensional) (x : Field G) :
    RawOrdinal G x.val ↔ (value w x).IsOrdinal := by
  apply Iff.trans _ ZFSet.isOrdinal_iff_forall_mem_isTransitive.symm
  apply and_congr (trans_read w ext x)
  constructor
  · intro all y yx
    obtain ⟨b,bx,rfl⟩ := (mem_value w x y).mp yx
    exact (trans_read w ext b).mp (all _ b.property bx)
  · intro all y hy yx
    let b : Field G := ⟨y,hy⟩
    exact (trans_read w ext b).mpr (all _ ((value_mem_iff w ext b x).mpr yx))

private def transTest (target : V) : Test := .all .b <| .imp (.mem .field V.b) <| .imp (.col .hist V.b target) <|
    .all .a <| .imp (.mem .field V.a) <| .imp (.col .hist V.a V.b) (.col .hist V.a target)

private def ordTest : Test := .and (transTest .x) (.all .v (.imp (.mem .field V.v) (.imp (.col .hist V.v V.x) (transTest .v))))

private theorem filterCode (hM : Theory.Models M (theory (n+1))) (U : Graph M) (t : Num M) :
    ∃ R : Real M, ∀ x y, column R x y ↔ column U.relation x y ∧ (y=t → RawOrdinal U x) := by
  let test : Test := .and (.col .hist V.x V.y) (.imp (.eq V.y V.stage) ordTest)
  let e : Values M := ⟨fun _ => t,fun p => match p with | .field => U.domain | _ => U.relation⟩
  obtain ⟨R,spec⟩ := FragmentTests.graphOf hM (FragmentPairing.facts hM).2 test e .x .y
  exact ⟨R,spec⟩

def ordinals (x : ZFSet.{0}) := ZFSet.sep ZFSet.IsOrdinal x

theorem ordinals_isOrdinal {x : ZFSet.{0}} (tr : x.IsTransitive) : (ordinals x).IsOrdinal := by
  apply ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr
  refine ⟨ZFSet.isTransitive_iff_mem_trans.mpr ?_,fun _ mem => (ZFSet.mem_sep.mp mem).2⟩
  intro a b ab bin
  obtain ⟨bx,ord⟩ := ZFSet.mem_sep.mp bin
  exact ZFSet.mem_sep.mpr ⟨tr.mem_trans ab bx,ord.mem ab⟩

/-- The new presentation has the same nodes as the original and changes
only edges ending at its top. -/
private theorem select {A : Real M} {Q U : Graph M} {E : Real M} (hM : Theory.Models M (theory (n+1)))
    (u : Universe A Q U E) (uw : WellFounded (Edge U)) : ∃ G : Graph M, ∃ w : WellFounded (Edge G),
      ∃ top : Field G, value w top = ordinals (hc A) := by
  let t := root M
  let top : Field U := ⟨t,u.rootMember⟩
  obtain ⟨R,spec⟩ := filterCode hM U t
  let G : Graph M := ⟨U.domain,R⟩
  have w : WellFounded (Edge G) := uw.mono fun x y e => ((spec x.val y.val).mp e).1
  have noTop (x : Field U) (e : Edge U top x) : False :=
    uw.irrefl.irrefl top (u.transitive e)
  have stable (x : Field U) : x.val ≠ t → value w x = value uw x := by
    induction x using uw.induction with
    | h x ih =>
      intro ne
      apply ZFSet.ext
      intro z
      apply (mem_value w x z).trans
      apply Iff.trans _ (mem_value uw x z).symm
      have earlier (y : Field U) (yx : Edge U y x) : y.val ≠ t := by
        intro eq
        exact noTop x ((Subtype.ext eq : y=top) ▸ yx)
      constructor
      · rintro ⟨y,ex,st⟩
        have old := ((spec y.val x.val).mp ex).1
        exact ⟨y,old,(ih y old (earlier y old)).symm.trans st⟩
      · rintro ⟨y,ex,st⟩
        exact ⟨y,(spec y.val x.val).mpr ⟨ex,fun eq => (ne eq).elim⟩,(ih y ex (earlier y ex)).trans st⟩
  refine ⟨G,w,top,?_⟩
  apply ZFSet.ext
  intro z
  apply (mem_value w top z).trans
  apply Iff.trans _ ZFSet.mem_sep.symm
  have rootValue := HCInterpretation.root_value u uw
  constructor
  · rintro ⟨v,edge,rfl⟩
    obtain ⟨vt,ord⟩ := (spec v.val t).mp edge
    have ne (eq : v.val=t) : False := noTop top ((congrArg (fun z : Field U => Edge U z top) (Subtype.ext eq : v=top)).mp vt)
    rw [stable v ne,←rootValue]
    exact ⟨(mem_value uw top _).mpr ⟨v,vt,rfl⟩,(ordinal_read uw u.extensional v).mp (ord rfl)⟩
  · rintro ⟨inh,isOrd⟩
    obtain ⟨v,vt,rfl⟩ := (mem_value uw top _).mp (rootValue.symm ▸ inh)
    have ne (eq : v.val=t) : False := noTop top ((congrArg (fun z : Field U => Edge U z top) (Subtype.ext eq : v=top)).mp vt)
    exact ⟨v,(spec v.val t).mpr ⟨vt,fun _ => (ordinal_read uw u.extensional v).mpr isOrd⟩,stable v ne⟩

theorem ordinals_mem {B : Real M} (outer : Sound B) (hB : Theory.Models (model B) (theory (n+1)))
    (A : Real (model B)) (inner : ChartAbsoluteness.BetaOne hB A) : ordinals (hc A) ∈ hc B := by
  obtain ⟨Q,U,E,u⟩ := TransitiveCodedUniverse.collect hB A inner
  obtain ⟨i,hi⟩ := U.domain.property
  obtain ⟨j,hj⟩ := U.relation.property
  have ui : U.domain = CodedModel.atIndex B i := Subtype.ext hi.symm
  have uj : U.relation = CodedModel.atIndex B j := Subtype.ext hj.symm
  have same : U = component B i j := by cases U; exact congrArg₂ Graph.mk ui uj
  subst U
  obtain ⟨G,w,top,val⟩ := select hB u (outer i j u.wellFounded)
  obtain ⟨v,hv⟩ := G.domain.property
  obtain ⟨k,hk⟩ := G.relation.property
  have gv : G.domain = CodedModel.atIndex B v := Subtype.ext hv.symm
  have gk : G.relation = CodedModel.atIndex B k := Subtype.ext hk.symm
  have same : G = component B v k := by cases G; exact congrArg₂ Graph.mk gv gk
  subst G
  exact ZFSet.mem_range.mpr ⟨⟨v,k,w,top⟩,val⟩

/-- This is the usual ordinal height: the von Neumann ordinal consisting
of the ordinals belonging to the transitive interpretation. -/
noncomputable def height (A : Real M) : Ordinal := (ordinals (hc A)).rank

theorem strict {B : Real M} (outer : Sound B) (hB : Theory.Models (model B) (theory (n+1)))
    (A : Real (model B)) (inner : ChartAbsoluteness.BetaOne hB A) : height A < height B :=
  ZFSet.rank_lt_of_mem (ZFSet.mem_sep.mpr ⟨ordinals_mem outer hB A inner,
    ordinals_isOrdinal (HCInterpretation.transitive A)⟩ : ordinals (hc A) ∈ ordinals (hc B))

theorem strict_of_beta {B : Real fullModel} (hM : Theory.Models fullModel (theory (n+1)))
    (outer : ChartAbsoluteness.BetaOne hM B) (hB : Theory.Models (model B) (theory (m+1)))
    (A : Real (model B)) (inner : ChartAbsoluteness.BetaOne hB A) : height A < height B :=
  strict (HCHeight.sound_of_beta hM outer) hB A inner

#print axioms strict_of_beta
end BMSBounds.HCOrdinalHeight

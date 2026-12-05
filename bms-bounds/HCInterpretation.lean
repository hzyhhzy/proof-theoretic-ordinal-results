import HCHeight
import Mathlib.SetTheory.ZFC.Ordinal

/-! Set-valued Mostowski interpretation of a coded β-model. The collection
of all actual pointed codes in the smaller model is itself represented by
one pointed code of the larger model. All sets in this statement are
mathlib ZF sets, and membership is their actual membership relation. -/
namespace BMSBounds.HCInterpretation
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair)
open CodedTreeQuotient (Graph)
open CodedModel (model)
open BetaCodedUniverse (component)
open CodedUniverseRoot (root old)
open TransitiveCodedUniverse (Universe RepresentsNode)
open HCHeight (Field Edge Point Sound)
variable {M : CodedModel.Model} {n : Nat}

/-- Bottom-up interpretation by the set of the interpretations of the children. -/
noncomputable def value {G : Graph M} (wf : WellFounded (Edge G)) : Field G → ZFSet.{0} :=
  wf.fix fun x children => ZFSet.range fun y : {y // Edge G y x} => children y.val y.property

theorem mem_value {G : Graph M} (wf : WellFounded (Edge G)) (x : Field G) (z : ZFSet.{0}) :
    z ∈ value wf x ↔ ∃ y : Field G, Edge G y x ∧ value wf y = z := by
  conv_lhs => rw [value,WellFounded.fix_eq]
  exact ZFSet.mem_range.trans ⟨fun ⟨y,eq⟩ => ⟨y.val,y.property,eq⟩,fun ⟨y,h,eq⟩ => ⟨⟨y,h⟩,eq⟩⟩

noncomputable def hc (A : Real M) : ZFSet.{0} := ZFSet.range fun p : Point A => value p.wf p.node

/-- The collection of interpreted codes is transitive without any closure
assumption on the original code: re-point a graph at a child. -/
theorem transitive (A : Real M) : (hc A).IsTransitive := by
  apply ZFSet.isTransitive_iff_mem_trans.mpr
  intro x y xy yh
  obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp yh
  obtain ⟨u,_,rfl⟩ := (mem_value _ _ _).mp xy
  exact ZFSet.mem_range.mpr ⟨{p with node := u},rfl⟩

private theorem corresponding {A : Real M} {Q U : Graph M} {E : Real M} (u : Universe A Q U E)
    (uw : WellFounded (Edge U)) {i j : Num M} (iw : (component A i j).WF) :
    ∃ w : WellFounded (Edge (component A i j)), ∀ (x : Field (component A i j)) q
      (rep : RepresentsNode Q E i j x.val q), value w x = value uw ⟨old q,u.oldMember _ rep.1⟩ := by
  classical
  let G := component A i j
  have supply (x : Field G) := u.present i j x.val iw x.property
  let f (x : Field G) : Field U := ⟨old (supply x).choose,u.oldMember _ (supply x).choose_spec.1⟩
  have preserve (x y : Field G) (xy : Edge G x y) : Edge U (f x) (f y) :=
    (u.children _ _ _ _ iw y.property (supply y).choose_spec _ (supply x).choose_spec.1).mpr
      ⟨x.val,x.property,xy,(supply x).choose_spec⟩
  have w : WellFounded (Edge G) := (InvImage.wf f uw).mono preserve
  refine ⟨w,?_⟩
  intro x
  induction x using w.induction with
  | h x ih =>
    intro q rep
    let p : Field U := ⟨old q,u.oldMember _ rep.1⟩
    apply ZFSet.ext
    intro z
    apply (mem_value w x z).trans
    apply Iff.trans _ (mem_value uw p z).symm
    constructor
    · rintro ⟨y,below,rfl⟩
      obtain ⟨s,ys⟩ := supply y
      refine ⟨⟨old s,u.oldMember _ ys.1⟩,?_,(ih y below s ys).symm⟩
      exact (u.children _ _ _ _ iw x.property rep _ ys.1).mpr ⟨y.val,y.property,below,ys⟩
    · rintro ⟨y,edge,rfl⟩
      obtain ⟨_,_,_,s,_,_,oldY,ys⟩ := (u.members y.val).mp (u.transitive edge)
      have eq : y = (⟨old s,u.oldMember _ ys.1⟩ : Field U) := Subtype.ext oldY
      have child : column U.relation (old s) (old q) := oldY ▸ edge
      obtain ⟨v,hv,vx,vs⟩ := (u.children _ _ _ _ iw x.property rep _ ys.1).mp child
      exact ⟨⟨v,hv⟩,vx,eq ▸ ih ⟨v,hv⟩ vx s vs⟩

/-- The actual value of the collector root is exactly the collection of
well-founded codes in the smaller model. -/
theorem root_value {A : Real M} {Q U : Graph M} {E : Real M} (u : Universe A Q U E)
    (uw : WellFounded (Edge U)) : value uw ⟨root M,u.rootMember⟩ = hc A := by
  apply ZFSet.ext
  intro z
  apply (mem_value uw ⟨root M,u.rootMember⟩ z).trans
  apply Iff.trans _ ZFSet.mem_range.symm
  constructor
  · rintro ⟨v,edge,rfl⟩
    obtain ⟨i,j,x,q,iw,hx,oldV,rep⟩ := (u.members v.val).mp edge
    obtain ⟨w,matchValue⟩ := corresponding u uw iw
    have eq : v = (⟨old q,u.oldMember _ rep.1⟩ : Field U) := Subtype.ext oldV
    exact ⟨⟨i,j,w,⟨x,hx⟩⟩,eq ▸ matchValue ⟨x,hx⟩ q rep⟩
  · rintro ⟨p,rfl⟩
    have iw := HCHeight.internally_wf p.wf
    obtain ⟨q,rep⟩ := u.present _ _ p.node.val iw p.node.property
    obtain ⟨_,matchValue⟩ := corresponding u uw iw
    refine ⟨⟨old q,u.oldMember _ rep.1⟩,?_,(matchValue p.node q rep).symm⟩
    exact (u.members _).mpr ⟨_,_,p.node.val,q,iw,p.node.property,rfl,rep⟩

theorem hc_mem {B : Real M} (outer : Sound B) (hB : Theory.Models (model B) (theory (n+1)))
    (A : Real (model B)) (inner : ChartAbsoluteness.BetaOne hB A) : hc A ∈ hc B := by
  obtain ⟨Q,U,E,u⟩ := TransitiveCodedUniverse.collect hB A inner
  obtain ⟨i,hi⟩ := U.domain.property
  obtain ⟨j,hj⟩ := U.relation.property
  have ui : U.domain = CodedModel.atIndex B i := Subtype.ext hi.symm
  have uj : U.relation = CodedModel.atIndex B j := Subtype.ext hj.symm
  have eq : U = component B i j := by cases U; exact congrArg₂ Graph.mk ui uj
  subst U
  have uw := outer i j u.wellFounded
  exact ZFSet.mem_range.mpr ⟨⟨i,j,uw,⟨root _,u.rootMember⟩⟩,root_value u uw⟩

theorem hc_mem_of_beta {B : Real fullModel} (hM : Theory.Models fullModel (theory (n+1)))
    (beta : ChartAbsoluteness.BetaOne hM B) (hB : Theory.Models (model B) (theory (m+1)))
    (A : Real (model B)) (inner : ChartAbsoluteness.BetaOne hB A) : hc A ∈ hc B :=
  hc_mem (HCHeight.sound_of_beta hM beta) hB A inner

#print axioms hc_mem_of_beta
end BMSBounds.HCInterpretation

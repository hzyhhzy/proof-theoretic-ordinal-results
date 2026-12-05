import TransitiveCodedUniverse
import Mathlib.SetTheory.Ordinal.Rank

/-! The external ordinal height of the sets represented by pointed, well-founded
codes. A coded β-model inside a β-model of Π¹₁ comprehension has strictly smaller
height: one actual code of the outer model contains representatives for all its
well-founded codes as children of a single root. -/
namespace BMSBounds.HCHeight
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair)
open CodedTreeQuotient (Graph)
open CodedModel (model)
open BetaCodedUniverse (component)
open CodedUniverseRoot (root old)
open TransitiveCodedUniverse (Universe RepresentsNode)
variable {M : CodedModel.Model} {n : Nat}

def Field (G : Graph M) := {x : Num M // member x G.domain}
def Edge (G : Graph M) (x y : Field G) := column G.relation x.val y.val

theorem internally_wf {G : Graph M} (wf : WellFounded (Edge G)) : G.WF := by
  classical
  intro P
  rintro ⟨x,hx,px⟩
  let u : Field G := ⟨x,hx⟩
  have find (z : Field G) (acc : Acc (Edge G) z) : member z.val P → ∃ q,
      member q G.domain ∧ member q P ∧ ∀ v, member v G.domain → column G.relation v q → ¬member v P := by
    induction acc with
    | intro y _ ih =>
      intro py
      by_cases has : ∃ v : Field G, Edge G v y ∧ member v.val P
      · obtain ⟨v,e,p⟩ := has
        exact ih v e p
      · exact ⟨y.val,y.property,py,fun v hv vy pv => has ⟨⟨v,hv⟩,vy,pv⟩⟩
  exact find u (wf.apply u) px

structure Point (A : Real M) where
  fieldIndex : Num M
  edgeIndex : Num M
  wf : WellFounded (Edge (component A fieldIndex edgeIndex))
  node : Field (component A fieldIndex edgeIndex)

noncomputable def height (A : Real M) : Ordinal := ⨆ p : Point A, Order.succ (p.wf.apply p.node).rank

/-- Correctness about coded well-foundedness is the only external requirement.
It follows from β₁ correctness whenever the ambient universe has all reals. -/
def Sound (A : Real M) : Prop := ∀ i j, (component A i j).WF → WellFounded (Edge (component A i j))

private theorem rank_mono {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (maps : ∀ {x y}, r x y → s (f x) (f y)) {x : α}
    (hx : Acc r x) (hy : Acc s (f x)) : hx.rank ≤ hy.rank := by
  induction hx with
  | intro x _ ih =>
    calc _ = ⨆ u : {u // r u x}, Order.succ (_) := Acc.rank_eq _
         _ ≤ hy.rank := by
           apply Ordinal.iSup_le
           intro u
           exact Order.succ_le_of_lt ((ih u.val u.2 (hy.inv (maps u.2))).trans_lt (Acc.rank_lt_of_rel hy (maps u.2)))

private theorem bounded {A : Real M} {Q U : Graph M} {E : Real M} (univ : Universe A Q U E)
    (uw : WellFounded (Edge U)) :
    height A ≤ (uw.apply ⟨root M,univ.rootMember⟩).rank := by
  classical
  apply Ordinal.iSup_le
  intro p
  let G := component A p.fieldIndex p.edgeIndex
  have iw : G.WF := internally_wf p.wf
  have supply (z : Field G) := univ.present p.fieldIndex p.edgeIndex z.val iw z.property
  let q (z : Field G) := (supply z).choose
  have rep (z : Field G) : RepresentsNode Q E p.fieldIndex p.edgeIndex z.val (q z) := (supply z).choose_spec
  let f (z : Field G) : Field U := ⟨old (q z),univ.oldMember _ (rep z).1⟩
  have maps {z y : Field G} (edge : Edge G z y) : Edge U (f z) (f y) :=
    (univ.children _ _ _ _ iw y.property (rep y) _ (rep z).1).mpr ⟨z.val,z.property,edge,rep z⟩
  let top : Field U := ⟨root M,univ.rootMember⟩
  have below : Edge U (f p.node) top := (univ.members _).mpr
    ⟨p.fieldIndex,p.edgeIndex,p.node.val,q p.node,iw,p.node.property,rfl,rep p.node⟩
  exact Order.succ_le_of_lt ((rank_mono f maps (p.wf.apply p.node) (uw.apply _)).trans_lt
    (Acc.rank_lt_of_rel (uw.apply top) below))

/-- The strict inequality supplies an actual pointed code of the larger model
whose rank bounds the ranks-plus-one of *all* smaller presentations. -/
theorem strict {B : Real M} (outer : Sound B) (hB : Theory.Models (model B) (theory (n+1)))
    (A : Real (model B)) (inner : ChartAbsoluteness.BetaOne hB A) : height A < height B := by
  obtain ⟨Q,U,E,h⟩ := TransitiveCodedUniverse.collect hB A inner
  obtain ⟨i,hi⟩ := U.domain.property
  obtain ⟨j,hj⟩ := U.relation.property
  have ui : U.domain = CodedModel.atIndex B i := Subtype.ext hi.symm
  have uj : U.relation = CodedModel.atIndex B j := Subtype.ext hj.symm
  have same : U = component B i j := by
    cases U
    exact congrArg₂ Graph.mk ui uj
  subst U
  have uw := outer i j h.wellFounded
  let p : Point B := ⟨i,j,uw,⟨root (model B),h.rootMember⟩⟩
  exact (bounded h uw).trans_lt ((Order.lt_succ (uw.apply p.node).rank).trans_le
    (Ordinal.le_iSup (fun v : Point B => Order.succ (v.wf.apply v.node).rank) p))

/-- Absolute β₁ correctness into the full second-order model converts the
internal minimum principle into ordinary external well-foundedness. -/
theorem sound_of_beta {B : Real fullModel} (hM : Theory.Models fullModel (theory (n+1)))
    (beta : ChartAbsoluteness.BetaOne hM B) : Sound B := by
  classical
  intro i j internal
  let G := component B i j
  let D := ChartAbsoluteness.liftSet hM (CodedModel.atIndex B i)
  let R := ChartAbsoluteness.liftSet hM (CodedModel.atIndex B j)
  have dom (x : Nat) : member x D ↔ member x G.domain := ChartAbsoluteness.liftSet_read hM _ _
  have rel (x y : Nat) : column R x y ↔ column G.relation x y := ChartAbsoluteness.liftSet_read hM _ _
  have good := BetaCodedUniverse.transfer hM B beta i j internal
  constructor
  intro u
  by_contra bad
  let P : Real fullModel := fun x => ∃ d : member x G.domain, ¬Acc (Edge G) ⟨x,d⟩
  obtain ⟨x,dx,px,least⟩ := good P ⟨u.val,(dom _).mpr u.property,u.property,bad⟩
  obtain ⟨d,no⟩ := px
  apply no
  constructor
  intro v edge
  by_contra notAcc
  apply least v.val ((dom _).mpr v.property) ((rel _ _).mpr edge)
  exact ⟨v.property,notAcc⟩

theorem strict_of_beta {B : Real fullModel} (hM : Theory.Models fullModel (theory (n+1)))
    (outer : ChartAbsoluteness.BetaOne hM B) (hB : Theory.Models (model B) (theory (m+1)))
    (A : Real (model B)) (inner : ChartAbsoluteness.BetaOne hB A) : height A < height B :=
  strict (sound_of_beta hM outer) hB A inner

#print axioms strict_of_beta
end BMSBounds.HCHeight

import Forest.Guard
import Forest.Localize

/-! A guard for all the equations and implications used by the abstract
proof. The hypothesis at the standard model was verified in Forest.Laws. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open CertifiedPresentation (Binary Unary Rel Holds at₁ at₂ at₁_read at₂_read)

namespace Uniform


open Scene
variable {D : Algebra} {h : ℕ}

set_option maxHeartbeats 1000000 in
theorem protectMaps (e : Effective D) {h : ℕ} (u : Maps (D fullModel) h) :
    Guard (fun M => Maps (D M) h) := by
  have t0 := Guard.ofTrue (fun M => @Maps.mk M (D M) h)
  have t1 := t0.use (by numeric e) u.ident
  have t2 := t1.use (by numeric e) u.comp
  have t3 := t2.use (by numeric e) u.endAt
  have t4 := t3.use (by numeric e) u.before
  have t5 := t4.use (by numeric e) u.atZero
  have t6 := t5.use (by numeric e) u.extend
  have t7 := t6.use (by numeric e) u.valid
  have t8 := t7.use (by numeric e) u.nil
  have t9 := t8.use (by numeric e) u.nonempty
  have t10 := t9.use (by numeric e) u.join
  have t11 := t10.use (by unfold Scoped; numeric e) u.node
  exact t11

set_option maxHeartbeats 1000000 in
theorem protectVertical (e : Effective D) {h : ℕ} (u : Vertical (D fullModel) h) :
    Guard (fun M => Vertical (D M) h) := by
  have t0 := Guard.ofTrue (fun M => @Vertical.mk M (D M) h)
  have t1 := t0.use (by numeric e) u.singleton
  have t2 := t1.use (by unfold Scoped; numeric e) u.plug
  have t3 := t2.use (by numeric e) u.hole
  have t4 := t3.use (by unfold Copies Thread; numeric e) u.step
  have t5 := t4.use (by numeric e) u.stepValid
  have t6 := t5.use (by numeric e) u.holeValid
  exact t6

theorem protectRules (e : Effective D) (b : Rules (D fullModel) h) :
    Guard (fun M => Rules (D M) h) := by
  have t := Guard.ofTrue (fun M => @Rules.mk M (D M) h)
  exact ((t.apply (protectMaps e b.maps)).apply (protectHorizontal e b.hor)).apply
    (protectVertical e b.ver)

#print axioms protectRules

end Uniform

end BMSBounds.Forest

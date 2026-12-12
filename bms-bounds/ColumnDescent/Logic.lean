import ColumnDescent.Arithmetic

/-! Closure of arithmetic predicates with numerical and set parameters.
The parameter context is fixed before choosing a sequence of models. -/

namespace BMSBounds.ColumnDescent
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
variable {M : Structure.{0,0,0,0} sig}
open Context (Ar Tm V)

namespace Context
variable {C : Context M} {X : Bits M} {n : Nat}

theorem V.read (h : C.V (fun _ => X)) {f : C.D → Num M} (u : C.Tm f) :
    C.Ar (fun v => X (f v)) := h.atTm u

theorem V.drop {u : C.more.D → Bits M}
    (no : ∀ v, u v = u (v.1, DiagramColumns.zero M))
    (h : C.V (fun v => u (v,DiagramColumns.zero M))) : C.more.V u := by
  have eq : (fun v : C.more.D => u (v.1,DiagramColumns.zero M)) = u :=
    funext (fun v => (no v).symm)
  rw [← eq]
  exact h.wk

theorem Tm.drop {u : C.more.D → Num M}
    (no : ∀ v, u v = u (v.1, DiagramColumns.zero M))
    (h : C.Tm (fun v => u (v,DiagramColumns.zero M))) : C.more.Tm u := by
  have eq : (fun v : C.more.D => u (v.1,DiagramColumns.zero M)) = u :=
    funext (fun v => (no v).symm)
  rw [← eq]
  exact h.wk

theorem Ar.drop {u : C.more.D → Prop}
    (no : ∀ v, u v = u (v.1, DiagramColumns.zero M))
    (h : C.Ar (fun v => u (v,DiagramColumns.zero M))) : C.more.Ar u := by
  have eq : (fun v : C.more.D => u (v.1,DiagramColumns.zero M)) = u :=
    funext (fun v => (no v).symm)
  rw [← eq]
  exact h.wk

end Context

open Context

macro "col_atom" : tactic => `(tactic|
  first
  | assumption
  | apply Context.Tm.last
  | apply Context.Tm.zero
  | apply Context.Tm.number
  | apply Context.Tm.pair
  | apply Context.Tm.succ
  | apply Context.Tm.add
  | apply Context.V.part
  | apply Context.Ar.and
  | apply Context.Ar.or
  | apply Context.Ar.iff
  | apply Context.Ar.neg
  | apply Context.Ar.all
  | apply Context.Ar.ex
  | apply Context.Ar.imp
  | apply Context.Ar.below
  | apply Context.Ar.eq
  | apply Context.Ar.false
  | apply Context.V.eq
  | apply Context.V.owns
  | apply Context.V.read
  | apply Context.V.atTm
  | refine Context.Tm.drop (fun _ => rfl) ?_
  | refine Context.V.drop (fun _ => rfl) ?_
  | refine Context.Ar.drop (fun _ => rfl) ?_)
macro "col_arith" : tactic => `(tactic| repeat' with_reducible col_atom)


end BMSBounds.ColumnDescent

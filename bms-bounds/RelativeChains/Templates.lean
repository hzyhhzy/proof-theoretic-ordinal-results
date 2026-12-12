import RelativeChains.Compile

/-! Uniform expression codes for the two arithmetic matrices of a test.
The selected identity environment ranges over all actual input tuples. -/

namespace BMSBounds.RelativeChains
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open ColumnDescent (Matrix FilterTest ArithmeticMatrix ArithmeticFilter)
open ColumnDescent.Context.Tm (last)
variable {X : Real M}

private abbrev slot (X : Real M) : Inputs M (Num M × Real M × Real M) where
  X _ := bits X
  p x := bits x.2.1
  v x := bits x.2.2
  q := Prod.fst

private abbrev ctx (X : Real M) : ColumnDescent.Context M where
  D := Num M × Real M × Real M
  B := []
  F := [N,S,S,S]
  atEnv v := ((((Env.empty (M := M)).pushFree (sort := S) X).pushFree
    (sort := S) v.2.2).pushFree (sort := S) v.2.1).pushFree (sort := N) v.1

private theorem handles (X : Real M) : (slot X).Handles (ctx X).atEnv := by
  constructor
  · intro i; cases i
  · intro i; cases i
  · intro i
    match i with
    | .here => exact Inputs.Computes.input _
  · intro i
    match i with
    | .there .here => exact .inr (.inl rfl)
    | .there (.there .here) => exact .inr (.inr rfl)
    | .there (.there (.there .here)) => exact .inl rfl

private theorem inputSlots (X : Real M) :
    (ctx X).V (fun _ => bits X) ∧ (ctx X).Tm (slot X).q ∧
    (ctx X).V (slot X).p ∧ (ctx X).V (slot X).v :=
  ⟨ColumnDescent.Context.V.ofTerm (C := ctx X) (.fvar (.there (.there (.there .here)))),⟨.fvar .here,fun _ => rfl⟩,
    ColumnDescent.Context.V.ofTerm (C := ctx X) (.fvar (.there .here)),ColumnDescent.Context.V.ofTerm (C := ctx X) (.fvar (.there (.there .here)))⟩

def assignment (b l j i e : Num M) := pair (pair (pair (pair b l) j) i) e

theorem matrixCode (hm : Theory.Models M (theory n)) {m : Matrix M}
    (ar : ArithmeticMatrix (bits X) m) :
    ∃ c : Program, ∀ b p v, Present p → Present v → ∀ y, c.run (bits X) p v b y ↔ m b p v := by
  obtain ⟨x,t,f,w⟩ := inputSlots X
  obtain ⟨c,hc⟩ := Inputs.decides hm (C := ctx X) (handles X) (ar x t f w)
  refine ⟨c,?_⟩
  rintro b _ _ ⟨P,rfl⟩ ⟨V,rfl⟩
  exact hc (b,P,V)

theorem filterCode (hm : Theory.Models M (theory n)) {m : FilterTest M}
    (ar : ArithmeticFilter (bits X) m) :
    ∃ c : Program, ∀ b p v, Present p → Present v → ∀ l j i e y,
      c.run (bits X) p v (assignment b l j i e) y ↔ m b p v l j i e := by
  obtain ⟨x,t,f,w⟩ := inputSlots X
  have check := ar x.wk.wk.wk.wk t.wk.wk.wk.wk f.wk.wk.wk.wk w.wk.wk.wk.wk
    (last (ctx X)).wk.wk.wk (last (ctx X).more).wk.wk (last (ctx X).more.more).wk
    (last (ctx X).more.more.more)
  have opts := ((((handles X).extend hm).extend hm).extend hm).extend hm
  obtain ⟨c,hc⟩ := Inputs.decides hm (C := (ctx X).more.more.more.more) opts check
  refine ⟨c,?_⟩
  rintro b _ _ ⟨P,rfl⟩ ⟨V,rfl⟩ l j i e
  exact hc (((((b,P,V),l),j),i),e)

#print axioms filterCode

end BMSBounds.RelativeChains

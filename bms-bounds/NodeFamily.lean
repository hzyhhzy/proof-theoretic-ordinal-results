import ProjectiveBlocks
import ProjectiveMarkers
import DeclarationSearch

/-! A saved definition has a distinguished numerical input. Moving that
input past the set choices in an alternating prefix preserves the actual
machine type, including the literal register bodies of a terminal gate. -/
namespace BMSBounds.NodeFamily

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open BM4UpperIntrinsicQuantified (N S Ty RowFormula)
open DeclarationSearch ProjectiveBlocks
open Item1StructuralExample (SortName)
private abbrev Model := Structure.{0,0,0,0} sig

abbrev extras (k : Nat) (F : SortContext sig) := List.replicate k S ++ F
abbrev source (k : Nat) (F : SortContext sig) := extras k (N::F)

def skip : Variable (N::F) s → Variable (N::S::F) s
  | .here => .here
  | .there v => .there (.there v)

def position (F : SortContext sig) : (k : Nat) → {s : SortName} →
    Variable (source k F) s → Variable (N::extras k F) s
  | 0, _, i => i
  | k+1, _, .here => .there .here
  | k+1, _, .there i => skip (position F k i)

def reorder (k : Nat) (F : SortContext sig) : VariableSubstitution sig (source k F) [] (N::extras k F) :=
  fun i => .fvar (position F k i)

def family {k n F} (d : Blocks (source k F) n) (p : Params (extras k F)) : Family :=
  ⟨_,d.compile (reorder k F),p⟩

private theorem doubled {I : Model} {r s} {a : I.Carrier S → Ty I r} {b : I.Carrier S → Ty I s}
    (h : ∀ x, (⟨r,a x⟩ : BM4UpperIntrinsicQuantified.Tag I) = ⟨s,b x⟩) :
    BM4UpperIntrinsicQuantified.clash a a = BM4UpperIntrinsicQuantified.clash b b := by
  obtain ⟨x⟩ := I.nonempty S
  obtain rfl : r=s := congrArg Sigma.fst (h x)
  have eqn : a=b := funext fun y => eq_of_heq (Sigma.mk.inj (h y)).2
  rw [eqn]

/-- Equality of the source assignments suffices for equality of the
compiled machine types in two different syntactic contexts. -/
theorem same {I : Model} (d : Blocks F n)
    (v : VariableSubstitution sig F B G) (w : VariableSubstitution sig F C H)
    (η : Env I B G) (ξ : Env I C H) (agree : ∀ {s} (i : Variable F s), (v i).eval η = (w i).eval ξ) :
    (⟨_,(d.compile v).value η⟩ : BM4UpperIntrinsicQuantified.Tag I) = ⟨_,(d.compile w).value ξ⟩ := by
  induction d generalizing B C G H with
  | last a ar =>
    let g := LiteralGates.spec (B := []) 0 (GateCompiler.expression a (GateCompiler.initial _))
    let l := Substitution.map VariableSubstitution.empty v
    let r := Substitution.map VariableSubstitution.empty w
    have env : η.pullback l = ξ.pullback r := Env.ext (fun {_} i => nomatch i) (fun {_} i => agree i)
    change (⟨2,(RowFormula.gates (specSub g l)).value η⟩ : BM4UpperIntrinsicQuantified.Tag I) =
      ⟨2,(RowFormula.gates (specSub g r)).value ξ⟩
    unfold RowFormula.value
    congr 2
    · funext p i
      rw [body_substitute,body_substitute,env]
    · funext p; rw [root_substitute,root_substitute,env]
  | more d ih =>
    apply doubled
    intro x
    apply ih
    intro s i
    cases i with
    | here => rfl
    | there i =>
      change ((v i).weakenBound S).eval (η.pushBound x) = ((w i).weakenBound S).eval (ξ.pushBound x)
      rw [Term.eval_weakenBound,Term.eval_weakenBound,agree]

theorem skip_read {I : Model} (η : Env I [] F) (x : I.Carrier S) (t : I.Carrier N)
    {s} (i : Variable (N::F) s) :
    ((η.pushFree x).pushFree t).freeVal (skip i) = (η.pushFree t).freeVal i := by cases i <;> rfl

theorem child_type {I : Model} (k : Nat) (d : Blocks (source (k+1) F) n)
    (η : Env I [] (extras k F)) (x : I.Carrier S) (t : I.Carrier N) :
    (⟨_,(d.compile (bindSet (reorder k F))).value ((η.pushFree t).pushBound x)⟩ :
      BM4UpperIntrinsicQuantified.Tag I) =
      ⟨_,(d.compile (reorder (k+1) F)).value ((η.pushFree x).pushFree t)⟩ := by
  apply same
  intro s i
  change Variable (S::source k F) s at i
  cases i with
  | here => rfl
  | there i => exact (skip_read η x t (position F k i)).symm

section
variable [BM4Numeric.Palette]
local notation "M" => BM4Numeric.model

theorem more_marker (k : Nat) (d : Blocks (source (k+1) F) n) (p : Params (extras k F))
    (outer : Nat) (v : Nat → Nat) (s : Nat → BM4Numeric.model.Carrier S) :
    (Entry.mk outer (family (k := k) (.more d) p)).tag v s =
      BM4UpperIntrinsicDescriptor.Tag.marker (s outer) (max (d.compile (reorder (k+1) F)).weight
        (d.compile (reorder (k+1) F)).weight+1)
      (ProjectiveMarkers.parent (I := M) (d.compile (reorder (k+1) F))
        (fun X => by exact (p.env v s).pushFree (sort := S) X)) := by
  have markerEq {i j} (left : Nat → Ty M i) (right : Nat → Ty M j)
      (all : ∀ t, (⟨i,left t⟩ : BM4UpperIntrinsicQuantified.Tag M) = ⟨j,right t⟩) :
      BM4UpperIntrinsicDescriptor.Tag.marker (s outer) i left =
      BM4UpperIntrinsicDescriptor.Tag.marker (s outer) j right := by
    obtain rfl : i=j := congrArg Sigma.fst (all 0)
    exact congrArg _ (funext fun t => eq_of_heq (Sigma.mk.inj (all t)).2)
  apply markerEq
  intro t
  exact doubled (fun X => child_type k d (p.env v s) X t)

omit [BM4Numeric.Palette] in
theorem ordinary {I : Model} (d : Blocks F n) (v : VariableSubstitution sig F B G) (e : Env I B G) :
    BM4UpperIntrinsicDescriptor.Ordinary (BM4FixedCap.B ⟨_,(d.compile v).value e⟩) := by
  cases d <;> trivial

end
end BMSBounds.NodeFamily

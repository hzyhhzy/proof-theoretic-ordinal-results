import PassGuarded

namespace BM4PassiveProof

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1IntrinsicCode (Var Vars)
open BM4UpperIntrinsicQuantified (N S Ty kont mem)
open BM4UpperIntrinsicDescriptor (Tag Param args Ordinary)
open BM4UpperIntrinsicSevenCompiler (Cmd)
open BM4FixedCap (T B K Seq ValueProof)

section Rules
variable {I : Structure.{0,0,0,0} sig} {V : Nat}

private def save {Γ Δ t d e} (fuel : e ≤ d) (cap : BM4UpperIntrinsicDescriptor.row t ≤ V)
    (ordinary : Ordinary t) (refs : Vars Γ Δ)
    (body : ∀ p, Cmd I V (args t p ++ Δ) e)
    (next : Cmd I V (t::Γ) d) : Cmd I V Γ (d+1) :=
  ⟨.alloc fuel cap ordinary refs (fun p => (body p).1) next.1, fun p => (body p).2,next.2⟩

private def call {Γ t d} (cap : BM4UpperIntrinsicDescriptor.row t ≤ V) (f : Var Γ t)
    (p : Param t) (xs : Vars Γ (args t p)) : Cmd I V Γ d := ⟨.call cap f p xs,trivial⟩

private def afterList {T : Type} {Γ : List T} {a : T} (l : List T) (v : Var Γ a) : Var (l ++ Γ) a :=
  match l with
  | [] => v
  | _::l => (afterList l v).weaken

private def firstVars {T : Type} (l D : List T) : Vars (l ++ D) l :=
  match l with
  | [] => .nil
  | _::l => .cons .newest (firstVars l D).weaken

/-- The negative premise has already been inverted. At a Q-binder its input
    list consists of the positive subformulas at the eigenparameter. -/
def inspectFocused {C g h r} (Y : I.Carrier S) (D : I.Carrier N → Ty I r) (n : I.Carrier N)
    (marker : Var C (.marker Y r D)) (kind : Ordinary (B ⟨r,D n⟩))
    (cap : r ≤ V) (unitCap : 1 ≤ V)
    (yes : Seq I V (B (mem n Y)::B ⟨r,D n⟩::C) g)
    (no : ∀ p : Param (B ⟨r,D n⟩), Seq I V (args (B ⟨r,D n⟩) p ++ K (mem n Y)::C) h) :
    Seq I V C (max (g+1) h+3) := by
  intro Γ grade fuel env
  cases grade with
  | zero => omega
  | succ grade => cases grade with
    | zero => omega
    | succ grade => cases grade with
      | zero => omega
      | succ grade =>
        apply save (t := K (mem n Y)) (e := g+1) (by omega) unitCap trivial env
        · intro _
          apply save (t := B ⟨r,D n⟩) (e := 0) (Nat.zero_le _) cap kind
            (.cons marker.weaken (.cons (Var.newest (A := B (mem n Y))) .nil))
          · intro p
            let l := args (B ⟨r,D n⟩) p
            exact ⟨.unpack (Y := Y) (D := D) cap n (afterList l .newest) (afterList l ⟨1,rfl⟩)
              p (firstVars l _),trivial⟩
          · exact yes (Nat.le_refl _) (.cons ⟨1,rfl⟩ (.cons .newest (Vars.id C).weaken.weaken))
        · apply save (t := B ⟨r,D n⟩) (e := h) (by omega) cap kind (.cons .newest env.weaken)
          · intro p; exact no p (Nat.le_refl _) (Vars.id _)
          · let finish := call (I := I) (V := V) (Γ := B (mem n Y)::B ⟨r,D n⟩::K (mem n Y)::Γ)
                (d := grade) (t := K (mem n Y)) unitCap ⟨2,rfl⟩ () (.cons .newest .nil)
            exact ⟨.pack (Y := Y) (D := D) cap n (env.get marker).weaken.weaken .newest finish.1,finish.2⟩
end Rules

section Induction
open BM4NumericInduction (Token Steps Arrow)
variable [BM4Numeric.Palette] {V : Nat}
local notation "M" => BM4Numeric.model

/-- An open branch has a failed base, a true target, or a counterexample at
    one successor. The uniform numeral-indexed iteration uses width four. -/
def inductionFocused {C a b c} (wide : 4 ≤ V) (X : BM4Numeric.model.Carrier S) (n : Nat)
    (baseCase : Seq M V (K (Token X 0)::C) a) (targetCase : Seq M V (B (Token X n)::C) b)
    (failure : ∀ i, Seq M V (B (Token X i)::K (Token X (i+1))::C) c) :
    Seq M V C (max a (max b (max (c+1) 2))+3) := by
  intro Γ grade fuel env
  cases grade with
  | zero => omega
  | succ grade => cases grade with
    | zero => omega
    | succ grade => cases grade with
      | zero => omega
      | succ grade =>
        apply save (t := B (Steps X)) (e := c+1) (by omega) wide trivial env
        · intro i
          apply save (t := B (Arrow X i)) (e := c) (Nat.le_refl _) (by change 2 ≤ V; omega) trivial (Vars.id C).weaken
          · intro _; exact failure i (Nat.le_refl _) (Vars.id _)
          · exact call (t := K (Arrow X i)) (by change 3 ≤ V; omega) ⟨1,rfl⟩ () (.cons .newest .nil)
        · apply save (t := K (Token X n)) (e := b) (by omega) (by change 1 ≤ V; omega) trivial env.weaken
          · intro _; exact targetCase (Nat.le_refl _) (Vars.id _)
          · apply save (t := K (Token X 0)) (e := 2) (by omega) (by change 1 ≤ V; omega) trivial
              (.cons (⟨1,rfl⟩ : Var _ (B (Steps X))) (.cons (Var.newest (A := K (Token X n))) .nil))
            · intro _
              exact BM4NumericInduction.emit (BM4NumericInduction.plan wide X n .newest ⟨1,rfl⟩ ⟨2,rfl⟩)
            · exact baseCase (by omega) (.cons .newest env.weaken.weaken.weaken)
def inductionCompact {C a b c} (wide : 2 ≤ V) (X : BM4Numeric.model.Carrier S) (n : Nat)
    (baseCase : Seq M V (K (Token X 0)::C) a) (targetCase : Seq M V (B (Token X n)::C) b)
    (failure : ∀ i, Seq M V (B (Token X i)::K (Token X (i+1))::C) c) :
    Seq M V C (max a (max b (max (c+1) 2))+3) := by
  intro Γ grade fuel env
  cases grade with
  | zero => omega
  | succ grade => cases grade with
    | zero => omega
    | succ grade => cases grade with
      | zero => omega
      | succ grade =>
        apply save (t := B (BM4NumericInduction.CompactSteps X)) (e := c+1) (by omega) wide trivial env
        · intro i
          exact failure i (by omega) (Vars.id _)
        · apply save (t := K (Token X n)) (e := b) (by omega) (by change 1 ≤ V; omega) trivial env.weaken
          · intro _; exact targetCase (Nat.le_refl _) (Vars.id _)
          · apply save (t := K (Token X 0)) (e := 2) (by omega) (by change 1 ≤ V; omega) trivial
              (.cons (⟨1,rfl⟩ : Var _ (B (BM4NumericInduction.CompactSteps X))) (.cons (Var.newest (A := K (Token X n))) .nil))
            · intro _
              exact BM4NumericInduction.emit (BM4NumericInduction.compactPlan wide X n .newest ⟨1,rfl⟩ ⟨2,rfl⟩)
            · exact baseCase (by omega) (.cons .newest env.weaken.weaken.weaken)
end Induction

namespace Semantics

/-- The two premises exhaust precisely the assignments respecting comprehension. -/
theorem inspect_cases {Z : Type*} (member : Prop) (joint : Z → Prop) :
    (member ↔ ∀ z, ¬joint z) ↔
      (member ∧ ∀ z, ¬joint z) ∨ (¬member ∧ ∃ z, joint z) := by
  classical
  constructor
  · intro agree
    by_cases hm : member
    · exact Or.inl ⟨hm,agree.mp hm⟩
    · right
      refine ⟨hm,?_⟩
      by_contra none
      exact hm (agree.mpr (fun z h => none ⟨z,h⟩))
  · rintro (⟨m,all⟩|⟨nm,z,yes⟩)
    · exact ⟨fun _ => all,fun _ => m⟩
    · exact ⟨fun m => (nm m).elim,fun all => (all z yes).elim⟩

theorem induction_cases (P : Nat → Prop) (t : Nat) :
    ¬P 0 ∨ P t ∨ ∃ i, P i ∧ ¬P (i+1) := by
  classical
  by_cases base : P 0
  · by_cases counter : ∃ i, P i ∧ ¬P (i+1)
    · exact Or.inr (Or.inr counter)
    · right; left
      induction t with
      | zero => exact base
      | succ i ih => exact Classical.byContradiction (fun h => counter ⟨i,ih,h⟩)
  · exact Or.inl base

end Semantics

theorem rowBudget (n : Nat) (hn : 2 ≤ n) :
    BM4PassiveRules.Budget.level (n-1) = n+2 ∧ 4 ≤ n+2 ∧ (n+2)+1 = n+3 := by
  rw [BM4PassiveRules.Budget.level_eq]; omega

theorem presentation_bound [BM4Numeric.Palette] {n g : Nat} (hn : 2 ≤ n)
    {R : Nat → Nat → Prop} [IsWellOrder Nat R] {f : BM4PassiveRules.FormulaR}
    (rep : ∀ y x, R y x → f y x = 0)
    (proof : ValueProof BM4Numeric.model (n+2) (BM4PassiveRules.wo f) g) :
    Ordinal.type R < BM4PassiveRules.rowOrdinal (n+3) :=
  BM4PassiveRules.rankProof rep (by omega) (fun fuel k => proof fuel k)

#print axioms inspectFocused
#print axioms inductionFocused
#print axioms Semantics.inspect_cases
#print axioms Semantics.induction_cases
#print axioms BM4PassiveRules.clashLeft
#print axioms BM4PassiveRules.fiveLeft
#print axioms BM4PassiveRules.declare
#print axioms BM4PassiveRules.rowOrdinal_eq_type
#print axioms rowBudget
#print axioms presentation_bound

end BM4PassiveProof

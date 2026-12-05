import InductionSearch

/-! Search at the actual order challenger. If a width-bounded program does
not exist, the one designated set in the resulting quotient has a member and
has a smaller member below each of its members. -/
namespace BMSBounds.RootSearch

open ProofSearch InductionSearch
open BM4FixedCap (B K Seq structural)
open BM4PassiveRules (edge noLeast nonemptySet leastAt emptySet clashLeft clashRight)
open Item1IntrinsicCode (Var Vars)
open BM4UpperIntrinsicQuantified (N S)
variable [ops : BM4Numeric.Palette]
local notation "M" => BM4Numeric.model
local notation "Tok" => BM4NumericInduction.Token

def cmp (y x : Nat) := ops.applyIndex 0 (ops.pairCode y x)
def less (y x : NumericTerm) := Literal.equal (.apply 0 (.pair y x)) (.numeral 0)

def base : Base := fun _ names => [B (nonemptySet (names 0)), B (noLeast cmp (names 0))]

def first {C g} (wide : 2 ≤ V) (Y : BM4Numeric.model.Carrier S)
    (ref : Var C (B (nonemptySet Y))) (prem : ∀ y : Nat, Seq M V (B (Tok Y y)::C) g) :
    Seq M V C (max (g+1) ((g+1)+1) + 1) := by
  have e : Seq M V (K (emptySet Y)::C) (g+1) :=
    clashRight (q := N) wide (fun y => structural (.cons .newest (Vars.id C).weaken.weaken) (prem y))
  intro Γ d fuel refs
  exact structural (.cons ref (Vars.id C)) (clashLeft (I := M) (q := N) wide 0 e e) fuel refs

def smaller {C g h} (wide : 2 ≤ V) (Y : BM4Numeric.model.Carrier S) (x : Nat)
    (ref : Var C (B (noLeast cmp Y))) (outside : Seq M V (K (Tok Y x)::C) g)
    (below : ∀ y : Nat, Seq M V (B (edge cmp y x)::B (Tok Y y)::C) h) :
    Seq M V C (max g ((h+1)+1) + 1) := by
  have e : Seq M V (K (leastAt cmp Y x)::C) (h+1) := clashRight (q := N) wide below
  intro Γ d fuel refs
  exact structural (.cons ref (Vars.id C)) (clashLeft (I := M) (q := N) wide x outside e) fuel refs

private noncomputable def rootSlot {v s} (D : List Literal) :
    Vars (D.map (Literal.tag v s) ++ base v s) (base v s) :=
  selectSlots _ (fun _ h => List.mem_append_right _ h)

def obligation (r : Option NumericTerm) (facts : Literal → Prop) : Prop :=
  match r with
  | none => ∃ y, facts (.member 0 y)
  | some t => facts (.absent 0 t) ∨ ∃ y, facts (less y t) ∧ facts (.member 0 y)

private theorem extendRoot (wide : 2 ≤ V) (r : Option NumericTerm) (D : List Literal)
    (unresolved : ¬ClosedAt V base D) :
    ∃ E, (∀ l ∈ D, l ∈ E) ∧ ¬ClosedAt V base E ∧ obligation r (· ∈ E) := by
  classical
  cases r with
  | none =>
    let k := listBound D
    let u := NumericTerm.var k
    let l := Literal.member 0 u
    refine ⟨l::D,fun _ h => .tail _ h,?_,⟨u,.head _⟩⟩
    rintro ⟨g,⟨pg⟩⟩
    apply unresolved
    refine ⟨_,⟨fun v s => first (g := g) wide (s 0) ((rootSlot D).get .newest) (fun y => ?_)⟩⟩
    let w := Function.update v k y
    have e : u.eval w = y := Function.update_self ..
    have ctx : D.map (Literal.tag w s) = D.map (Literal.tag v s) := diagram_update D v s (Nat.le_refl _) y
    have same : (l::D).map (Literal.tag w s) ++ base w s =
        B (Tok (s 0) y) :: (D.map (Literal.tag v s) ++ base v s) := by
      simp only [List.map_cons,List.cons_append,l,Literal.tag,e,ctx,base]
    intro Γ d fuel refs
    exact pg w s fuel (same.symm ▸ refs)
  | some t =>
    let k := max (listBound D) (bound t)
    let u := NumericTerm.var k
    let l := Literal.absent 0 t
    let p := less u t
    let q := Literal.member 0 u
    by_cases closed : ClosedAt V base (l::D)
    · refine ⟨p::q::D,fun _ h => .tail _ (.tail _ h),?_,.inr ⟨u,.head _,.tail _ (.head _)⟩⟩
      rintro ⟨h,⟨ph⟩⟩
      obtain ⟨g,⟨pg⟩⟩ := closed
      apply unresolved
      refine ⟨_,⟨fun v s => smaller (g := g) (h := h) wide (s 0) (t.eval v)
        ((rootSlot D).get (.weaken .newest)) (pg v s) (fun y => ?_)⟩⟩
      let w := Function.update v k y
      have e : u.eval w = y := Function.update_self ..
      have et : t.eval w = t.eval v := eval_update t v (Nat.le_max_right ..) y
      have ctx : D.map (Literal.tag w s) = D.map (Literal.tag v s) :=
        diagram_update D v s (Nat.le_max_left ..) y
      have same : (p::q::D).map (Literal.tag w s) ++ base w s =
          B (edge cmp y (t.eval v)) :: B (Tok (s 0) y) :: (D.map (Literal.tag v s) ++ base v s) := by
        simp only [List.map_cons,List.cons_append,p,q,less,Literal.tag,NumericTerm.eval,et,ctx,base,cmp,edge]
        change B (BM4UpperIntrinsicQuantified.eqv (I := M) (s := N) (ops.applyIndex 0 (ops.pairCode (u.eval w) (t.eval v))) 0) ::
          B (Tok (s 0) (u.eval w)) :: _ = _
        rw [e]
      intro Γ d fuel refs
      exact ph w s fuel (same.symm ▸ refs)
    · exact ⟨l::D,fun _ hl => .tail _ hl,closed,Or.inl (.head _)⟩

def order (b : AtomicBranch) (y x : Quotient b.numberEquality) : Prop :=
  b.applyValue 0 (b.pairValue y x) = Quotient.mk _ (.numeral 0)

/-- Joint saturation at the genuine challenger. All named sets satisfy
induction. Name zero witnesses failure of the minimum principle. -/
theorem open_challenger (wide : 2 ≤ V) (a : GateCompiler.ArithmeticOperations ops)
    (op : ¬ClosedAt V base []) :
    ∃ b : AtomicBranch, (∃ q, b.extension 0 q) ∧
      (∀ x, b.extension 0 x → ∃ y, order b y x ∧ b.extension 0 y) ∧
      ∀ i, b.extension i (Quotient.mk _ (.numeral 0)) →
        (∀ q, b.extension i q → b.extension i (success q)) → ∀ q, b.extension i q := by
  letI : Countable NumericTerm := NumericTerm.code_injective.countable
  have mono (r) {P Q : Literal → Prop} (inc : ∀ l, P l → Q l) : obligation r P → obligation r Q := by
    cases r with
    | none => exact fun ⟨y,h⟩ => ⟨y,inc _ h⟩
    | some t => exact Or.imp (inc _) (fun ⟨y,h,p⟩ => ⟨y,inc _ h,inc _ p⟩)
  obtain ⟨b,_,yes,ind⟩ := fair_extensions wide a (base := base)
    ⟨0,fun _ _ _ _ _ => rfl⟩ obligation mono (extendRoot wide) op
  obtain ⟨u,hu⟩ := yes none
  refine ⟨b,⟨Quotient.mk _ u,hu⟩,?_,ind⟩
  intro x
  induction x using Quotient.inductionOn with
  | _ t =>
    intro present
    rcases yes (some t) with absent | ⟨y,edgeY,bit⟩
    · obtain ⟨_,_,ok⟩ := b.locallyRealizable [.member 0 t,.absent 0 t] (by
        simp [absent,show b.facts (.member 0 t) from present])
      exact False.elim (ok (.absent 0 t) (by simp) (ok (.member 0 t) (by simp)))
    · exact ⟨Quotient.mk _ y,Quotient.sound edgeY,bit⟩

/-- Specialization of a uniformly closed symbolic root gives exactly
the program required by the finite-row ranking theorem. -/
theorem certify (p : Z2BM4.Presentation) (rep : ∀ y x, p.lt y x → cmp y x = 0)
    (h : ClosedAt V base []) : Upper.CertifiedAt p V := by
  obtain ⟨g,⟨pg⟩⟩ := h
  exact Upper.certify p cmp rep (@pg (fun _ => 0) (fun _ => BM4PassiveRules.P))

#print axioms open_challenger

end BMSBounds.RootSearch

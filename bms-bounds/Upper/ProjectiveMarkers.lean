import ProjectiveBlocks

/-! Passing signed requests through a genuine declaration. The continuation
    for a negative child uses one row above its body, already present when
    the parent is a duplicated set clash. -/
namespace BMSBounds.ProjectiveMarkers

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Item1IntrinsicCode (Var Vars)
open BM4UpperIntrinsicQuantified (N S Ty mem clash RowFormula)
open BM4UpperIntrinsicDescriptor (Tag Ordinary Param args row)
open BM4UpperIntrinsicSevenCompiler (Cmd)
open BM4FixedCap (T B K Seq)

variable {I : Structure.{0,0,0,0} sig} {V r : Nat}
variable {Y : I.Carrier S} {D : I.Carrier N → Ty I r} {n : I.Carrier N}

private def skip {A : Type} {C : List A} {a : A} (l : List A) (v : Var C a) : Var (l ++ C) a :=
  match l with
  | [] => v
  | _ :: tail => (skip tail v).weaken

private def front {A : Type} (xs C : List A) : Vars (xs++C) xs :=
  match xs with
  | [] => .nil
  | _ :: tail => .cons .newest (front tail C).weaken

private def save {Γ Δ t d e} (fuel : e ≤ d) (cap : row t ≤ V) (kind : Ordinary t)
    (refs : Vars Γ Δ) (branch : ∀ p, Cmd I V (args t p ++ Δ) e) (next : Cmd I V (t :: Γ) d) :
    Cmd I V Γ (d+1) :=
  ⟨.alloc fuel cap kind refs (fun p => (branch p).1) next.1,fun p => (branch p).2,next.2⟩

private def cut {C g h} (a : T I) (cap : a.1+1 ≤ V) (deny : Seq I V (K a :: C) g)
    (affirm : Seq I V (B a :: C) h) : Seq I V C (max g h+1) := by
  intro Γ d fuel refs
  cases d with
  | zero => omega
  | succ d =>
    apply save (t := K a) (e := h) (by omega) cap trivial refs
    · intro _; exact affirm (Nat.le_refl _) (Vars.id _)
    · exact deny (by omega) (.cons .newest refs.weaken)

/-- Given the child, actually pack its value to obtain positive membership. -/
def positiveToken {C g} (cap : r ≤ V) (mark : Var C (.marker Y r D))
    (child : Var C (B ⟨r,D n⟩)) (next : Seq I V (B (mem n Y)::C) g) : Seq I V C (g+1) := by
  intro Γ d fuel refs
  cases d with
  | zero => omega
  | succ d =>
    let branch := next (by omega : g ≤ d) (.cons .newest refs.weaken)
    exact ⟨.pack cap n (refs.get mark) (refs.get child) branch.1,branch.2⟩

/-- A positive token can supply an ordinary child value on every call of
    its interface. Its saved handler performs a literal unpack. -/
def positiveBody {C g} (cap : r ≤ V) (kind : Ordinary (B ⟨r,D n⟩))
    (mark : Var C (.marker Y r D)) (tok : Var C (B (mem n Y)))
    (next : Seq I V (B ⟨r,D n⟩::C) g) : Seq I V C (g+1) := by
  intro Γ d fuel refs
  cases d with
  | zero => omega
  | succ d =>
    let branch (p : Param (B ⟨r,D n⟩)) : Cmd I V (args (B ⟨r,D n⟩) p ++ [.marker Y r D,B (mem n Y)]) 0 :=
      let xs := args (B ⟨r,D n⟩) p
      ⟨.unpack (Y := Y) (D := D) cap n (skip xs .newest) (skip xs ⟨1,rfl⟩) p (front xs _),trivial⟩
    let rest := next (by omega : g ≤ d) (.cons .newest refs.weaken)
    exact save (t := B ⟨r,D n⟩) (Nat.zero_le _) cap kind
      (.cons (refs.get mark) (.cons (refs.get tok) .nil)) branch rest

/-- A negative child supplies negative membership without declaring or
    calling anything at the rank of its parent's continuation. -/
def negativeToken {C g} (cap : r+1 ≤ V) (kind : Ordinary (B ⟨r,D n⟩))
    (mark : Var C (.marker Y r D)) (child : Var C (K ⟨r,D n⟩))
    (next : Seq I V (K (mem n Y)::C) g) : Seq I V C (max g 1+1) :=
  cut (mem n Y) (by change 1 ≤ V; omega) next <|
    positiveBody (by omega) kind mark.weaken .newest
      (BM4FixedCap.identityRule cap .newest child.weaken.weaken)

/-- Conversely a negative member can discharge the child's negative
    request by packing any positive answer to it. -/
def negativeBody {C g} (cap : r+1 ≤ V) (mark : Var C (.marker Y r D))
    (absent : Var C (K (mem n Y))) (next : Seq I V (K ⟨r,D n⟩::C) g) :
    Seq I V C (max g 1+1) :=
  cut ⟨r,D n⟩ cap next <| positiveToken (by omega) mark.weaken .newest
    (BM4FixedCap.identityRule (by change 1 ≤ V; omega) .newest absent.weaken.weaken)

#print axioms negativeToken

abbrev child {F} (φ : RowFormula (N::F) []) (η : I.Carrier S → Env I [] F)
    (X : I.Carrier S) (t : I.Carrier N) : Ty I φ.weight := φ.value ((η X).pushFree t)

abbrev parent {F} (φ : RowFormula (N::F) []) (η : I.Carrier S → Env I [] F)
    (t : I.Carrier N) : Ty I (max φ.weight φ.weight+1) :=
  (clash (fun X => child φ η X t) (fun X => child φ η X t)).2

def parentGrade (g h : Nat) :=
  let a := max g 1 + 1
  max (max a (a+1) + 1 + 1) (h+2) + 3

/-- Inspect the real parent marker. On the member side choose any already
    declared child and pass negative membership to the continuation. On the
    nonmember side the opposite party supplies a set X. A fresh declaration
    for the body with that very parameter is added before positive membership
    is passed on. Both continuations keep the original context. -/
def inspectParent {F C g h} (φ : RowFormula (N::F) []) (η : I.Carrier S → Env I [] F)
    (t : I.Carrier N) (chosen outer inner : I.Carrier S) (cap : φ.weight+1 ≤ V)
    (kind : Ordinary (B ⟨φ.weight,child φ η chosen t⟩))
    (outerMark : Var C (.marker outer (max φ.weight φ.weight+1) (parent φ η)))
    (innerMark : Var C (.marker inner φ.weight (child φ η chosen)))
    (yes : Seq I V (K (mem t inner) :: B (mem t outer) :: C) g)
    (no : ∀ X Z, Seq I V (B (mem t Z) :: K (mem t outer) :: .marker Z φ.weight (child φ η X) :: C) h) :
    Seq I V C (parentGrade g h) := by
  let a := max g 1 + 1
  let b := max a (a+1) + 1
  have wide : max φ.weight φ.weight+1 ≤ V := by simpa only [Nat.max_self] using cap
  apply BM4PassiveProof.inspectFocused (g := b) (h := h+2) outer (parent φ η) t outerMark trivial wide (by omega)
  · let denied : Seq I V (K ⟨φ.weight,child φ η chosen t⟩ :: B (mem t outer) :: C) a :=
      negativeToken cap kind innerMark.weaken.weaken .newest <|
        BM4FixedCap.structural (.cons .newest (.cons ⟨2,rfl⟩ (Vars.id C).weaken.weaken.weaken)) yes
    let choice : Seq I V (B (clash (fun X => child φ η X t) (fun X => child φ η X t)) :: B (mem t outer) :: C) b :=
      BM4PassiveRules.clashLeft (q := S) (a := fun X => child φ η X t) (b := fun X => child φ η X t)
      wide chosen denied denied
    intro Γ d fuel refs
    cases refs with | cons pos rest =>
      cases rest with | cons binder kept => exact choice fuel (.cons binder (.cons pos kept))
  · intro X
    apply BM4PassiveRules.declare φ (η X) (by omega)
    intro Z
    apply positiveToken (Y := Z) (D := child φ η X) (n := t) (by omega) .newest ⟨1,rfl⟩
    exact BM4FixedCap.structural (.cons .newest (.cons ⟨4,rfl⟩
      (.cons ⟨1,rfl⟩ (Vars.id C).weaken.weaken.weaken.weaken.weaken))) (no X Z)

#print axioms inspectParent
end BMSBounds.ProjectiveMarkers

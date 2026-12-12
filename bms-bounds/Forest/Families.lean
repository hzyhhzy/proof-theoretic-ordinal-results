import Forest.Stacks

/-! Closure under forest moves with external calls. The parameter P is
used only on labels that are already named. It will be instantiated by
a diagonal arithmetic predicate, without recursion on the model codes. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (eligible Closed)
variable {M : Structure.{0,0,0,0} sig} {n h : Nat}

abbrev Family (M : Structure.{0,0,0,0} sig) := Num M → Num M → Num M → Prop
abbrev Calls (M : Structure.{0,0,0,0} sig) := Bits M → Family M
def arg (d p f : Num M) := pair d (pair p f)
def read (K : Bits M) : Family M := fun d p f => K (pair (arg d p f) (zero M))

variable {X : Bits M} {C : Context M} {L : Language X h} {D : Ops M}
  {P : Calls M}

def Move (D : Ops M) (L : Language X h) (P : Calls M) (a : Bits M) (d p f z : Num M) : Prop :=
  D.step d f z ∨ ∃ i w e b, below i d ∧ Slice a d p (succ i) w ∧
    Scoped D h i e ∧ Fits D L a d p e (label a d p (succ i)) ∧
    P (label a d p (succ i)) i w b ∧ D.valid (succ i) b ∧ D.hole f i e b z

/-- A family must pass the one-step test after every insertion of
parameters preserving the anchor. -/
def Ready (D : Ops M) (L : Language X h) (P : Calls M) (a : Bits M)
    (K : Family M) (d p f : Num M) : Prop :=
  ∀ m q t g, Stack L a m q → Along D a d p m q t → D.move t f = g →
    ∀ z, Move D L P a m q g z → K m q z

def InductiveOn (D : Ops M) (L : Language X h) (P : Calls M) (a : Bits M)
    (K : Family M) : Prop :=
  ∀ d p f, Stack L a d p → D.valid d f → Ready D L P a K d p f → K d p f

/-- Membership in every closed column of u, even after weakening. -/
def W (D : Ops M) (L : Language X h) (P : Calls M) (u a : Bits M) : Family M :=
  fun d p f => ∀ m q t g, Stack L a m q → Along D a d p m q t → D.move t f = g →
    ∀ l, InductiveOn D L P a (read (part u l)) → read (part u l) m q g

/-- Adding a root under every permissible annotation, including those
which refer to labels inserted immediately before a. -/
def Lift (D : Ops M) (L : Language X h) (P : Calls M) (a : Bits M) : Family M :=
  fun d p f => ∀ m q t g, Stack L a (succ m) q → Along D a (succ d) p (succ m) q t →
    D.move t f = g → ∀ v, Slice a (succ m) q m v →
      ∀ e, Fits D L (label a (succ m) q m) m v e a →
        ∀ z, D.node m e g = z → W D L P a (label a (succ m) q m) m v z

/-- Well-scoped arithmetic self-reference. Only the indicated frames
and inputs will be used in the proof. -/
def Solves (D : Ops M) (L : Language X h) (P : Calls M) : Prop :=
  ∀ a, Present a → L.good a → ∀ d p f, P a d p f ↔ Lift D L P a d p f

def CallsAr (X : Bits M) (P : Calls M) :=
  ∀ {C : Context M} {a d p f}, C.V (fun _ => X) → C.V a → C.Tm d → C.Tm p → C.Tm f →
    C.Ar (fun x => P (a x) (d x) (p x) (f x))

theorem readAr {K d p f} (c : C.V K) (r : C.Tm d) (u : C.Tm p) (v : C.Tm f) :
    C.Ar (fun x => read (K x) (d x) (p x) (f x)) :=
  c.atTm ((r.pair (u.pair v)).pair (Tm.zero _))

variable [Readable D]

macro "frame_atom" : tactic => `(tactic|
  first
  | apply readAr
  | apply alongAr
  | apply sliceAr
  | apply fitsAr
  | apply stackAr
  | apply labelAr
  | forest_atom)
macro "frame_arith" : tactic => `(tactic| repeat' with_reducible frame_atom)

abbrev OpenCalls (M : Structure.{0,0,0,0} sig) := Num M → Bits M → Calls M

def OpenAr (X : Bits M) (B : OpenCalls M) :=
  ∀ {C : Context M} {r u a d p f}, C.V (fun _ => X) → C.Tm r → C.V u →
    C.V a → C.Tm d → C.Tm p → C.Tm f →
    C.Ar (fun x => B (r x) (u x) (a x) (d x) (p x) (f x))

theorem CallsAr.openAr (pc : CallsAr X P) : OpenAr X (fun _ _ => P) :=
  fun x _ _ a d p f => pc x a d p f

section
variable {B : OpenCalls M}

set_option maxHeartbeats 850000 in
theorem moveAr (pc : OpenAr X B) {a d p f z r₀ u₀} (x : C.V (fun _ => X))
    (r₁ : C.Tm r₀) (u₁ : C.V u₀) (v : C.V a)
    (i : C.Tm d) (b : C.Tm p) (y : C.Tm f) (r : C.Tm z) :
    C.Ar (fun u => Move D L (B (r₀ u) (u₀ u)) (a u) (d u) (p u) (f u) (z u)) := by
  unfold OpenAr at pc
  unfold Move Scoped
  repeat' with_reducible (first | apply pc | frame_atom)

theorem readyAr (pc : OpenAr X B) {a K d p f r₀ u₀} (x : C.V (fun _ => X))
    (r₁ : C.Tm r₀) (u₁ : C.V u₀) (v : C.V a)
    (k : C.V K) (i : C.Tm d) (b : C.Tm p) (y : C.Tm f) :
    C.Ar (fun u => Ready D L (B (r₀ u) (u₀ u)) (a u) (read (K u)) (d u) (p u) (f u)) := by
  unfold Ready
  repeat' with_reducible (first | apply moveAr pc | frame_atom)

theorem indOpenAr (pc : OpenAr X B) {a K r₀ u₀} (x : C.V (fun _ => X))
    (r₁ : C.Tm r₀) (u₁ : C.V u₀) (v : C.V a) (k : C.V K) :
    C.Ar (fun u => InductiveOn D L (B (r₀ u) (u₀ u)) (a u) (read (K u))) := by
  unfold InductiveOn
  repeat' with_reducible (first | apply readyAr pc | frame_atom)

set_option maxHeartbeats 500000 in
theorem wOpenAr (pc : OpenAr X B) {a y d p f r₀ u₀} (x : C.V (fun _ => X))
    (r₁ : C.Tm r₀) (u₁ : C.V u₀) (v : C.V a)
    (u : C.V y) (i : C.Tm d) (b : C.Tm p) (g : C.Tm f) :
    C.Ar (fun z => W D L (B (r₀ z) (u₀ z)) (a z) (y z) (d z) (p z) (f z)) := by
  unfold W
  repeat' with_reducible (first | apply indOpenAr pc | frame_atom)

set_option maxHeartbeats 950000 in
theorem liftAr (pc : OpenAr X B) {a d p f r₀ u₀} (x : C.V (fun _ => X))
    (r₁ : C.Tm r₀) (u₁ : C.V u₀) (v : C.V a)
    (i : C.Tm d) (b : C.Tm p) (g : C.Tm f) :
    C.Ar (fun z => Lift D L (B (r₀ z) (u₀ z)) (a z) (d z) (p z) (f z)) := by
  unfold Lift
  repeat' with_reducible (first | apply wOpenAr pc | frame_atom)

end

theorem indAr (pc : CallsAr X P) {a K} (x : C.V (fun _ => X)) (v : C.V a) (k : C.V K) :
    C.Ar (fun u => InductiveOn D L P (a u) (read (K u))) :=
  indOpenAr (D:=D) (L:=L) (B:=fun _ _ => P) (CallsAr.openAr (P:=P) pc) x (Tm.zero _) x v k

theorem wAr (pc : CallsAr X P) {a y d p f} (x : C.V (fun _ => X)) (v : C.V a)
    (u : C.V y) (i : C.Tm d) (b : C.Tm p) (g : C.Tm f) :
    C.Ar (fun z => W D L P (a z) (y z) (d z) (p z) (f z)) :=
  wOpenAr (D:=D) (L:=L) (B:=fun _ _ => P) (CallsAr.openAr (P:=P) pc) x (Tm.zero _) x v u i b g

end BMSBounds.Forest

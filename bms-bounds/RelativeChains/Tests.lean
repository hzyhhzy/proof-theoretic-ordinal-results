import RelativeChains.Templates

/-! The universal tests, built by induction on an external block bound.
Each new test quantifies over a proposed witness and four evaluation
tables, then rules out specified lower tests. -/

namespace BMSBounds.RelativeChains
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

abbrev Domain (M : Structure.{0,0,0,0} sig) := Bits M → Prop
abbrev Tests (M : Structure.{0,0,0,0} sig) := Domain M → Num M → Num M → Bits M → Prop

/-- Quantification over a set domain. -/
def someIn (A : Domain M) (P : Bits M → Prop) := ∃ V, A V ∧ P V

def bitAt (D : Bits M) (q : Num M) := graph (part D (zero M)) q (zero M)

def block (X : Bits M) (t : Tests M) (A : Domain M) (k u : Num M) (p : Bits M) :=
  ∃ f g b, u = pair (pair f g) b ∧
    someIn A fun v => someIn A fun F => someIn A fun D => someIn A fun G => someIn A fun E =>
      Cert X p v F D f ∧ Cert X p v G E g ∧ bitAt D b ∧
        ∀ l, below l k → ∀ j i e, bitAt E (assignment b l j i e) →
          ¬ t A l e (part (part v j) i)

def tests (X : Bits M) : Nat → Tests M
  | 0 => fun _ _ _ _ => False
  | h+1 => fun A k u p => tests X h A k u p ∨
      (k = number M h ∧ block X (tests X h) A k u p)

theorem someIn_iff {A : Bits M} {P : Bits M → Prop} :
    someIn (owns A) P ↔ ∃ i, P (part A i) :=
  ⟨by rintro ⟨_,⟨i,rfl⟩,p⟩; exact ⟨i,p⟩,fun ⟨i,p⟩ => ⟨_,⟨i,rfl⟩,p⟩⟩

variable {X : Bits M} {A : Domain M} {k u : Num M} {p : Bits M} {h : Nat}

theorem in_range (hm : Theory.Models M (theory n)) (a : tests X h A k u p) :
    below k (number M h) := by
  induction h with
  | zero => exact False.elim a
  | succ h ih =>
    apply (FiniteLabels.below_succ hm k (number M h)).mpr
    rw [tests] at a
    exact a.imp ih And.left

theorem restrict (hm : Theory.Models M (theory n)) (lt : below k (number M h)) :
    tests X (h+1) A k u p ↔ tests X h A k u p := by
  rw [tests]
  exact or_iff_left (fun a => FragmentPairing.below_irrefl hm k (a.1.symm ▸ lt))

theorem branch (hm : Theory.Models M (theory n)) :
    tests X (h+1) A (number M h) u p ↔
      block X (tests X h) A (number M h) u p := by
  rw [tests]
  exact (or_iff_right (fun e => FragmentPairing.below_irrefl hm _ (in_range hm e))).trans
    (and_iff_right rfl)

/-- Arithmeticity on *named* domains. In the following statements all
set variables occurring under a set-domain quantifier are columns. -/
def Reads (X : Bits M) (t : Tests M) :=
  ∀ {C : Context M} {k e p a}, C.V (fun _ => X) → C.Tm k → C.Tm e → C.V p → C.V a →
    C.Ar (fun z => t (owns (a z)) (k z) (e z) (p z))

theorem bitAr {C : Context M} {D q} (a : C.V D) (b : C.Tm q) :
    C.Ar (fun z => bitAt (D z) (q z)) :=
  graphAr (a.part (ColumnDescent.Context.Tm.zero C)) b (ColumnDescent.Context.Tm.zero C)

theorem assignmentAr {C : Context M} {b l j i e} (a : C.Tm b) (u : C.Tm l) (v : C.Tm j)
    (w : C.Tm i) (t : C.Tm e) :
    C.Tm (fun z => assignment (b z) (l z) (j z) (i z) (e z)) :=
  (((a.pair u).pair v).pair w).pair t

theorem someInAr {C : Context M} {Y : C.D → Bits M} {P : C.D → Bits M → Prop}
    (h : C.more.Ar (fun v => P v.1 (part (Y v.1) v.2))) :
    C.Ar (fun z => someIn (owns (Y z)) (P z)) :=
  (ColumnDescent.Context.Ar.ex (u := fun d i => P d (part (Y d) i)) h).congr
    (fun _ => someIn_iff.symm)

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4000 in
theorem blockAr {t : Tests M} (h : Reads X t) : Reads X (block X t) := by
  intro C k e p a x r y q w
  unfold Reads at h
  unfold block
  repeat' with_reducible (first
    | apply h
    | apply someInAr
    | apply certAr
    | apply bitAr
    | apply assignmentAr
    | col_atom)

theorem testsAr (X : Bits M) (h : Nat) : Reads X (tests X h) := by
  induction h with
  | zero => exact fun _ _ _ _ _ => ColumnDescent.Context.Ar.false _
  | succ h ih =>
    intro C k e p a x r y q w
    exact (ih x r y q w).or (((ColumnDescent.Context.Ar.eq r
      (ColumnDescent.Context.Tm.number C h))).and (blockAr ih x r y q w))

#print axioms testsAr

end BMSBounds.RelativeChains

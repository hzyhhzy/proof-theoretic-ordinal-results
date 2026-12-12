import ColumnDescent.Fibres

/-! A counterexample at a label a can be tested arithmetically in the
code of a and the fixed oracle X. In particular the test does not use
the outer enumeration U. Its witnesses for all labels below a are the
columns of a single tuple occurring in a. -/

namespace BMSBounds.ColumnDescent
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
variable {M : Structure.{0,0,0,0} sig}
open Context (Ar Tm V)
open OrdinalChart (Code)
open DiagramFormula (historyEntry)
open CodedLabelSequences (Level Appends)
variable {X U : Real M} {h n : Nat} {L : Language (bits X) h}
open GraphRow (Tuple EntryValue)
open FragmentTests (ReadsTable)
open Family (Mask)
open CertifiedPresentation (Rel canonical at₂ at₂_read)
open CertifiedPresentation.Raw (candidate tables)
open CertificateSyntax (Mark)
open CertificateRank (Rep)
open CodedLabelSequences (pack unpack)

def chosen (h : Nat) (x w e : Num M) :=
  Rel (canonical (candidate (tables h))) x (pair w e)

theorem chosenAr {C : Context M} (h : Nat) {x w e} (u : C.Tm x) (v : C.Tm w) (d : C.Tm e) :
    C.Ar (fun z => chosen h (x z) (w z) (e z)) := by
  obtain ⟨a,ha⟩ := u
  obtain ⟨b,hb⟩ := v.pair d
  let c := canonical (candidate (tables h))
  refine ⟨at₂ c a b,arithmeticWithParameters _ (arithmetic_subst _ _ (canonicalCandidateArith h)),?_⟩
  intro z
  unfold chosen
  rw [at₂_read,ha,hb]

theorem markAr {C : Context M} {e l i j} (u : C.Tm e) (v : C.Tm l) (y : C.Tm i) (z : C.Tm j) :
    C.Ar (fun t => Mark (e t) (l t) (i t) (j t)) := by
  obtain ⟨a,ha⟩ := u
  obtain ⟨b,hb⟩ := v.pair (y.pair z)
  obtain ⟨c,hc⟩ := (Context.Tm.zero C).succ
  refine ⟨DiagramFormula.entry a b c,arithmeticWithParameters _ (CertificateSyntax.beta_arithmetic ..),?_⟩
  intro t
  rw [DiagramFormula.entry_read,ha,hb,hc]
  exact Iff.rfl

namespace Language
variable (L : Language (bits X) h)

def fits (w e : Num M) (p : Bits M) :=
  (∀ i, below i w → L.good (part p i)) ∧
    ∀ i, below i w → ∀ j, below j w →
      (below i j → L.ordinary (part p i) (part p j)) ∧
      ∀ l, below l (number M h) → Mark e l i j → L.coloured l (part p i) (part p j)

/-- No set quantifier: j is a column number in a. -/
def danger (a : Bits M) :=
  L.good a ∧ ∃ x w e j, counter (bits X) x ∧ chosen h x w e ∧ L.fits w e (part a j)

/-- A query about a named code a. Its two occurrences of e are numerical
arguments to the first test. The query contains no reference to its own code. -/
def search (e : Num M) (a : Bits M) :=
  ∃ j, L.danger (part a j) ∧ L.test (zero M) (pair e e) (part a j) a

set_option maxHeartbeats 800000 in
theorem fitsAr {C : Context M} {w e p} (x : C.V (fun _ => bits X))
    (a : C.Tm w) (b : C.Tm e) (v : C.V p) :
    C.Ar (fun t => L.fits (w t) (e t) (p t)) := by
  unfold fits
  repeat' with_reducible (first | apply markAr | request_atom L)

theorem dangerAr {C : Context M} {a} (x : C.V (fun _ => bits X)) (b : C.V a) :
    C.Ar (fun t => L.danger (a t)) := by
  unfold danger counter
  repeat' with_reducible (first | apply L.fitsAr | apply chosenAr | request_atom L)

theorem searchAr {C : Context M} {e a} (x : C.V (fun _ => bits X)) (z : C.Tm e)
    (b : C.V a) : C.Ar (fun t => L.search (e t) (a t)) := by
  unfold search
  repeat' with_reducible (first | apply L.dangerAr | request_atom L)

theorem nameSearch (pos : below (zero M) (number M h)) :
    ∃ d, ∀ i b a, Present a → L.good a → owns a b →
      (L.test (zero M) (pair d i) b a ↔ ¬ L.search i b) :=
  L.nameArithmetic pos (fun i b => ¬L.search i b) (fun x z b => (L.searchAr x z b).neg)

#print axioms nameSearch
end Language
end BMSBounds.ColumnDescent

import PositiveTransfer

/-! Numerical counterpart of descent between coded models. The order on
labels need only be transitive. In particular it need not be linear.
The code of a putative counterexample can be chosen before the labels. -/

namespace BMSBounds.ColumnDescent
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below)
open CertifiedPresentation (Rel Holds canonical)
open CertifiedPresentation.Raw (candidate tables checker)
open OrdinalChart (Code)
open FormalEndpoint (number)
open CertificateRank (Rep)
variable {M : Structure.{0,0,0,0} sig}

/-- This interface concerns one height and one seed. Widths and
addresses inside a checked step range over the model's own numbers. -/
structure Space (M : Structure.{0,0,0,0} sig) (h t : Nat) where
  W : Code M
  E : Real M
  trans : ∀ {x y z}, W.lt x y → W.lt y z → W.lt x z
  rows : PositiveRows W E
  reflect : ReflectsLabelBlocks W E
  b : Num M
  ys : Fin (t+1) → Num M
  bf : member b W.field
  bounded : ∀ i, W.lt (ys i) b
  inc : ∀ i j, i < j → W.lt (ys i) (ys j)
  links : ∀ k, below k (number M h) → ∀ i j, i < j →
    DiagramFormula.historyEntry E k (ys i) (ys j)

namespace Space
variable {h t n : Nat} (S : Space M h t)

/-- Existence of a concrete representation of the canonical candidate
of x strictly below a. -/
def Represents (x a : Num M) : Prop :=
  ∃ w e f, Rel (canonical (candidate (tables h))) x (pair w e) ∧
    Rep S.W S.E (number M h) w e f a

/-- The only predicate that needs a minimal element. The root and the
counterexample P are fixed when the ambient model is chosen. -/
def Hit (P : Real M) (a : Num M) : Prop :=
  ∃ x, member x P ∧ S.Represents x a

theorem field {P : Real M} {a : Num M} (hit : S.Hit P a) : member a S.W.field := by
  obtain ⟨_,_,_,_,_,_,r⟩ := hit
  exact r.1

theorem initial (hm : Theory.Models M (theory (n+1)))
    (guard : (widthGuard h t).TrueIn M)
    (active : Holds (rowActive h) (number M (diagonalCode h t))) :
    S.Represents (number M (diagonalCode h t)) S.b := by
  obtain ⟨_,d,cd⟩ := (CertifiedPresentation.guardedActive_read _ _ _).mp active
  obtain ⟨e,eq,fw⟩ := fixedWidthCandidate guard
    ((CertifiedPresentation.canonical_read _ _ _).mp cd).1
  obtain ⟨f,seed⟩ := FiniteLabels.seed hm (FragmentPairing.facts hm).2
    S.W S.E _ _ S.ys S.b S.bf S.bounded S.inc S.links
  exact ⟨_,e,f,eq ▸ cd,seed e fw⟩

theorem decrease (hm : Theory.Models M (theory (n+1))) {x y a : Num M}
    (rx : S.Represents x a) (edge : Rel (rowStep h) y x) :
    ∃ b, S.W.lt b a ∧ S.Represents y b := by
  obtain ⟨w,e,f,cd,r⟩ := rx
  obtain ⟨_,dy,alt,yd,xa,checked⟩ := (CertifiedPresentation.guardedStep_read _ _ _ _ _).mp edge
  have facts := FragmentPairing.facts hm
  have same : pair w e = alt := by
    have u := (CertifiedPresentation.canonical_read _ _ _).mp cd
    have v := (CertifiedPresentation.canonical_read _ _ _).mp xa
    rcases facts.1 (pair w e) alt with low | eq | high
    · exact (v.2 _ low u.1).elim
    · exact eq
    · exact (u.2 _ high v.1).elim
  obtain ⟨w',e',u,v,rfl,eq,ok⟩ := (CertifiedPresentation.Raw.checker_read h dy alt).mp checked
  obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm (same.trans eq)
  obtain ⟨b,g,lt,r'⟩ :=
    PositiveTransfer.transferTransitive hm S.trans S.rows S.reflect r ok
  exact ⟨b,lt,u,v,g,yd,r'⟩

end Space
end BMSBounds.ColumnDescent

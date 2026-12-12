import ColumnDescent.Space

/-! A negative truth table with two number inputs is enough for
minimality for one fixed predicate. The proof works in arbitrary
number domains and does not assume a total or well-founded order. -/

namespace BMSBounds.ColumnDescent
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below)
open CertifiedPresentation (Rel Holds canonical)
open CertifiedPresentation.Raw (candidate tables checker)
open OrdinalChart (Code)
open FormalEndpoint (number)
open CertificateRank (Rep)
variable {M : Structure.{0,0,0,0} sig}

namespace Space
variable {h t n : Nat} (S : Space M h t)

/-- The non-label reals used for finite truth tables may have indices
in the ambient enumeration outside the field of W. -/
structure Evaluator (M : Structure.{0,0,0,0} sig) where
  has : Num M → Num M → Prop
  neg : Num M → Num M → Num M → Num M → Prop

def probe (P : Real M) (L : Evaluator M) (e a : Num M) : Prop :=
  ∃ b y, S.W.lt b a ∧ S.Hit P b ∧ L.has a y ∧ L.neg e e b y

/-- Formula naming for the displayed probe. The same number d codes the
entire formula at every label. We do not ask one submodel for a global
truth predicate. -/
def Named (P : Real M) (L : Evaluator M) : Prop :=
  ∃ d, ∀ a b, S.W.lt b a → ∀ i,
    ((∃ y, L.has a y ∧ L.neg d i b y) ↔ ¬ S.probe P L i b)

theorem diagonal {P : Real M} {L : Evaluator M} (name : S.Named P L) :
    ∃ d, ∀ a, (S.probe P L d a ↔
      ∃ b, S.W.lt b a ∧ S.Hit P b ∧ ¬ S.probe P L d b) := by
  obtain ⟨d,hd⟩ := name
  refine ⟨d,fun a => ⟨?_,?_⟩⟩
  · rintro ⟨b,y,ba,ok,ay,ev⟩
    exact ⟨b,ba,ok,(hd a b ba d).mp ⟨y,ay,ev⟩⟩
  · rintro ⟨b,ba,ok,no⟩
    obtain ⟨y,ay,ev⟩ := (hd a b ba d).mpr no
    exact ⟨b,y,ba,ok,ay,ev⟩

theorem minimal {P : Real M} {L : Evaluator M} (name : S.Named P L)
    {a : Num M} (hit : S.Hit P a) :
    ∃ b, S.Hit P b ∧ ∀ c, S.W.lt c b → ¬ S.Hit P c := by
  obtain ⟨d,eq⟩ := S.diagonal name
  have find : ∃ b, S.Hit P b ∧ ¬ S.probe P L d b := by
    by_cases u : S.probe P L d a
    · obtain ⟨b,_,yes,no⟩ := (eq a).mp u
      exact ⟨b,yes,no⟩
    · exact ⟨a,hit,u⟩
  obtain ⟨b,hb,no⟩ := find
  refine ⟨b,hb,?_⟩
  intro c cb hc
  have yes : S.probe P L d c := by
    apply Classical.byContradiction
    exact fun bad => no ((eq b).mpr ⟨c,cb,hc,bad⟩)
  obtain ⟨a',lt,ha,stop⟩ := (eq c).mp yes
  exact no ((eq b).mpr ⟨a',S.trans lt cb,ha,stop⟩)

theorem first (hm : Theory.Models M (theory (n+1)))
    (guard : (widthGuard h t).TrueIn M)
    (active : Holds (rowActive h) (number M (diagonalCode h t)))
    {P : Real M} (start : member (number M (diagonalCode h t)) P)
    {L : Evaluator M} (name : S.Named P L) :
    ∃ x, member x P ∧ ∀ y, Rel (rowStep h) y x → ¬member y P := by
  obtain ⟨a,⟨x,xp,rx⟩,least⟩ :=
    S.minimal name (a := S.b) ⟨_,start,S.initial hm guard active⟩
  refine ⟨x,xp,?_⟩
  intro y step yp
  obtain ⟨b,ba,ry⟩ := S.decrease hm rx step
  exact least b ba ⟨y,yp,ry⟩

end Space

/-- The supply may depend on the particular subset in the minimum
principle. This is essential when the labels contain that subset. -/
def LocalSupply (M : Structure.{0,0,0,0} sig) (h t : Nat) :=
  ∀ P : Real M, ∃ (S : Space M h t) (L : Space.Evaluator M), S.Named P L

theorem stops {n h t : Nat} (hm : Theory.Models M (theory (n+1)))
    (guard : (widthGuard h t).TrueIn M)
    (active : Holds (rowActive h) (number M (diagonalCode h t)))
    (supply : LocalSupply M h t) :
    StopsAt (rowStep h) (number M (diagonalCode h t)) := by
  intro P start
  obtain ⟨S,_,name⟩ := supply P
  exact S.first hm guard active start name

theorem rowLimit_le_pto_of_supply {n h : Nat}
    (supply : ∀ t (M : Structure.{0,0,0,0} sig), Theory.Models M (theory (n+1)) →
      LocalSupply M h t) : rowLimit h ≤ pto (n+1) := by
  rw [rowLimit_eq_iSup_diagonal]
  apply Ordinal.iSup_le
  intro t
  apply Order.succ_le_iff.mpr
  apply diagonalRank_lt_of_guard (widthGuard h t) (widthGuard_arithmetic h t)
    (widthGuard_standard h t)
  intro M hm guard
  apply cutMinimumOfStops hm (rowActive h) (rowStep h) (diagonalCode h t)
    (CertifiedPresentation.Raw.arithmetic h)
  exact fun active => stops hm guard active (supply t M hm)

#print axioms Space.decrease
#print axioms Space.minimal
#print axioms rowLimit_le_pto_of_supply
end BMSBounds.ColumnDescent

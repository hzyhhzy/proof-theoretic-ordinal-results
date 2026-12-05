import FiniteLabels
import FragmentPairing

/-! Finite tuples in a coded level. The outer Henkin model can collect an
entire internally finite tuple into an inner code using just the initial
code and single-entry extension operation. -/
namespace BMSBounds.CodedLabelSequences

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real below member column pair zero succ)
open CertificateInterpretation (Test Values V)
open GraphRow (EntryValue)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

/-- A numeric representative of an inner tuple, together with an external
table reading its indexed values. The universe of the code may be a
proper part of the outer model's number domain. -/
structure Level (M : Structure.{0,0,0,0} sig) where
  objects : Real M
  labels : Real M
  entries : Real M

def Level.entry (L : Level M) (q i x : Num M) := column L.entries q (pair i x)

structure Appends (L : Level M) : Prop where
  initial : ∃ q : Num M, member q L.objects
  extend : ∀ q i x : Num M, member q L.objects → member x L.labels → ∃ u, member u L.objects ∧
    (∀ j, below j i → ∀ z, L.entry u j z ↔ L.entry q j z) ∧ (∀ z, L.entry u i z ↔ z=x)

private def packing : Test :=
  let inputs := Test.all .ix <| .imp (.small V.ix V.width) <| .all .x <|
    .imp (.entry V.word V.ix V.x) (.mem .field V.x)
  let agree := Test.all .ix <| .imp (.small V.ix V.width) <| .all .x <|
    .iff (.col .table V.out (.pair V.ix V.x)) (.entry V.word V.ix V.x)
  .imp (.and (.tuple V.width V.word) inputs) (.ex .out (.and (.mem .extra V.out) agree))

def Accurate (L : Level M) (width w : Num M) :=
  ∃ q, member q L.objects ∧ ∀ i, below i width → ∀ x, L.entry q i x ↔ EntryValue w i x

/-- The inner object agrees with every entry of the supplied outer word,
including when its length and its values in the outer model are nonstandard. -/
theorem pack (hM : Theory.Models M (theory (n+1))) (L : Level M) (append : Appends L)
    (width word : Num M) (total : GraphRow.Tuple width word)
    (labels : ∀ i, below i width → ∀ x, EntryValue word i x → member x L.labels) : Accurate L width word := by
  let e : Values M := ⟨fun _ => word,fun slot => match slot with
    | .table => L.entries | .field => L.labels | _ => L.objects⟩
  let possible (m : Num M) := GraphRow.Tuple m word ∧
    ∀ i, below i m → ∀ x, EntryValue word i x → member x L.labels
  apply FragmentTests.induction hM (FragmentPairing.facts hM).2 packing e .width
    (fun m => possible m → Accurate L m word) (fun _ => Iff.rfl) ?_ ?_ width ⟨total,labels⟩
  · intro _
    obtain ⟨q,hq⟩ := append.initial
    exact ⟨q,hq,fun i hi => (FiniteLabels.below_zero hM i hi).elim⟩
  · intro m ih given
    have prev (i : Num M) (hi : below i m) : below i (succ m) := (FiniteLabels.below_succ hM ..).mpr (.inl hi)
    have own : below m (succ m) := (FiniteLabels.below_succ hM ..).mpr (.inr rfl)
    obtain ⟨q,hq,old⟩ := ih ⟨fun i hi => given.1 i (prev i hi),fun i hi => given.2 i (prev i hi)⟩
    obtain ⟨x,wx,uniq⟩ := given.1 m own
    obtain ⟨u,hu,keep,last⟩ := append.extend q m x hq (given.2 m own x wx)
    refine ⟨u,hu,?_⟩
    intro i hi z
    rcases (FiniteLabels.below_succ hM i m).mp hi with before|rfl
    · exact (keep i before z).trans (old i before z)
    · exact (last z).trans ⟨fun eq => eq.symm ▸ wx,uniq z⟩

/-- An inner tuple with a unique value at each index can conversely be
given to the outer checker as one numerical word. -/
theorem unpack (hM : Theory.Models M (theory (n+1))) (L : Level M) (q width : Num M)
    (defined : ∀ i, below i width → ∃ x, L.entry q i x ∧ ∀ y, L.entry q i y → y=x) :
    ∃ w, GraphRow.Tuple width w ∧ ∀ i, below i width → ∀ x, EntryValue w i x ↔ L.entry q i x := by
  let test : Test := .col .table V.out (.pair V.ix V.x)
  let e : Values M := ⟨fun _ => q, fun _ => L.entries⟩
  obtain ⟨G,hG⟩ := FragmentTests.graphOf hM (FragmentPairing.facts hM).2 test e .ix .x
  have read i x : column G i x ↔ L.entry q i x := hG i x
  have fn : FiniteDiagramCode.Functional G width := by
    intro i hi
    obtain ⟨x,hx,uniq⟩ := defined i hi
    exact ⟨x,(read i x).mpr hx,fun y hy => uniq y ((read i y).mp hy)⟩
  obtain ⟨w,bits⟩ := FiniteLabels.codeGraph hM (FragmentPairing.facts hM).2 G width fn
  have atIndex i (hi : below i width) x := (bits i x).trans ((and_iff_right hi).trans (read i x))
  refine ⟨w,?_,atIndex⟩
  intro i hi
  obtain ⟨x,hx,uniq⟩ := defined i hi
  exact ⟨x,(atIndex i hi x).mpr hx,fun y hy => uniq y ((atIndex i hi y).mp hy)⟩

#print axioms pack
#print axioms unpack

/-- A finite incidence mask in the outer model is itself available as an
inner parameter. This applies even when the tested predicate contains a
set or valuation that belongs only to the outer model. -/
theorem packMask (hM : Theory.Models M (theory (n+1))) (L : Level M) (append : Appends L)
    (bitsIn : member (zero M) L.labels ∧ member (succ (zero M)) L.labels)
    (P : Real M) (width : Num M) : ∃ q, member q L.objects ∧
      ∀ i, below i width → (L.entry q i (succ (zero M)) ↔ member i P) ∧
        (L.entry q i (zero M) ↔ ¬member i P) := by
  let bit : Test := .or (.and (.mem .table V.ix) (.eq V.x (.succ .zero)))
    (.and (.neg (.mem .table V.ix)) (.eq V.x .zero))
  let e : Values M := ⟨fun _ => zero M,fun _ => P⟩
  obtain ⟨G,hG⟩ := FragmentTests.graphOf hM (FragmentPairing.facts hM).2 bit e .ix .x
  have read i x : column G i x ↔ (member i P ∧ x=succ (zero M)) ∨ (¬member i P ∧ x=zero M) := hG i x
  have nz : succ (zero M) ≠ zero M := hM _ .nonzero _
  have fn : FiniteDiagramCode.Functional G width := by
    intro i hi
    by_cases pos : member i P
    · refine ⟨succ (zero M),(read _ _).mpr (.inl ⟨pos,rfl⟩),?_⟩
      intro x hx; simpa only [read,pos,true_and,not_true_eq_false,false_and,or_false] using hx
    · refine ⟨zero M,(read _ _).mpr (.inr ⟨pos,rfl⟩),?_⟩
      intro x hx; simpa only [read,pos,false_and,not_false_eq_true,true_and,false_or] using hx
  obtain ⟨w,look⟩ := FiniteLabels.codeGraph hM (FragmentPairing.facts hM).2 G width fn
  have factsAt i (hi : below i width) x := (look i x).trans ((and_iff_right hi).trans (read i x))
  have total : GraphRow.Tuple width w := by
    intro i hi
    obtain ⟨x,hx,unique⟩ := fn i hi
    exact ⟨x,(look i x).mpr ⟨hi,hx⟩,fun y hy => unique y ((look i y).mp hy).2⟩
  obtain ⟨q,hq,exactAt⟩ := pack hM L append width w total (by
    intro i hi x hx
    rcases (factsAt i hi x).mp hx with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact bitsIn.2
    · exact bitsIn.1)
  refine ⟨q,hq,fun i hi => ?_⟩
  constructor
  · apply (exactAt i hi _).trans ((factsAt i hi _).trans ?_)
    simp only [nz,and_true,and_false,or_false]
  · apply (exactAt i hi _).trans ((factsAt i hi _).trans ?_)
    simp only [Ne.symm nz,and_true,and_false,false_or]

#print axioms packMask
end BMSBounds.CodedLabelSequences

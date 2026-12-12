import Cofinality

/-! The provability threshold for every generated BM4 initial segment.
We keep its relation on canonical codes fixed in the standard model and
allow a true arithmetic sentence as a conjunct of the comparison. -/

namespace BMSBounds.MatrixCut
open YesMetaZFC.BMS StabilityFrame
open ConstructibleBridge.ArithmeticPresentation (code_l decode_l decode_code_l norm_code_l)
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramFormula (N NT)
open DiagramColumns (Num)
open CertifiedPresentation (Binary Rel Holds at₁ at₂ at₁_read at₂_read)
open Item1IntrinsicSevenChallenger (sentence)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open FormalEndpoint (number)
open Segment (raw minimum_iff)
variable {M : Structure.{0,0,0,0} sig} {n h t : ℕ} {a b : GeneratedArray} {r s : Binary}

/-- A strict initial segment on canonical codes. All other numbers
have no incident edges. The height h may include unused rows. -/
noncomputable def formula (h : ℕ) (a : GeneratedArray) : Binary :=
  let y : NT [] [N,N] := .fvar .here
  let x : NT [] [N,N] := .fvar (.there .here)
  let c := cutNumeral (B:=[]) (F:=[N,N]) (code_l a)
  .conj (at₁ (rowActive h) y) (.conj (at₁ (rowActive h) x)
    (.conj (at₂ (raw h) y c) (.conj (at₂ (raw h) x c) (raw h))))

theorem diagonal_eq (h t : ℕ) :
    formula h (diagonal h t) = Segment.segment h t := rfl

theorem arithmetic (h : ℕ) (a : GeneratedArray) : Arithmetic (formula h a) := by
  have ar := CertifiedPresentation.Raw.arithmetic h
  exact ⟨ar.1.1,ar.1.2.1,arithmetic_subst _ _ ar,arithmetic_subst _ _ ar,ar⟩

/-- Equality on *all* pairs of natural numbers, including isolated codes. -/
def Presents (a : GeneratedArray) (r : Binary) : Prop :=
  ∀ y x : ℕ, interprets r y x ↔ ∃ u v : GeneratedArray, code_l u = y ∧ code_l v = x ∧
    GeneratedStrictDescent u v ∧ GeneratedStrictDescent v a

theorem read (h : ℕ) (a : GeneratedArray) (y x : Num M) :
    let c := number M (code_l a)
    Rel (formula h a) y x ↔ Holds (rowActive h) y ∧ Holds (rowActive h) x ∧
      Rel (raw h) y c ∧ Rel (raw h) x c ∧ Rel (raw h) y x := by
  change (formula h a).satisfies _ ↔ _
  simp only [formula,Formula.satisfies,at₁_read,at₂_read,cutNumeral_model]
  rfl

theorem standard (h : ℕ) (a : GeneratedArray) (y x : ℕ) :
    interprets (formula h a) y x ↔
    Comparison.Active h y ∧ Comparison.Active h x ∧
      Comparison.Padded h y (code_l a) ∧ Comparison.Padded h x (code_l a) ∧
        Comparison.Padded h y x := by
  have e := read (M:=fullModel) h a y x
  simp only [Forest.Picture.number_std,Segment.active] at e
  exact e.trans (and_congr Iff.rfl (and_congr Iff.rfl (and_congr
    (CertifiedPresentation.Raw.standard _ _ _) (and_congr
    (CertifiedPresentation.Raw.standard _ _ _) (CertifiedPresentation.Raw.standard _ _ _)))))

theorem primitive (h : ℕ) (a : GeneratedArray) : PrimrecRel (interprets (formula h a)) := by
  open Primrec in
    have v := Primitive.active_pr h
    have p := Primitive.padded_pr h
    change PrimrecPred (fun z : ℕ × ℕ => interprets (formula h a) z.1 z.2)
    apply PrimrecPred.of_eq ((v.comp fst).and ((v.comp snd).and
      ((p.comp fst (const (code_l a))).and ((p.comp snd (const (code_l a))).and
        (p.comp fst snd)))))
    exact fun z => (standard h a z.1 z.2).symm

theorem canonical (ha : HeightDescent.height_l a.val ≤ h) :
    Comparison.Active h (code_l a) :=
  ⟨norm_code_l _,by rw [decode_code_l]; exact ha⟩

theorem on_active {x y : ℕ} (l : Comparison.Active h x) (v : Comparison.Active h y) :
    Comparison.Padded h x y ↔ GeneratedStrictDescent (decode_l x) (decode_l y) := by
  simp [Comparison.Padded,l,v]

theorem presents (ha : HeightDescent.height_l a.val ≤ h) : Presents a (formula h a) := by
  intro y x
  rw [standard]
  constructor
  · rintro ⟨l,v,_,vx,yx⟩
    refine ⟨decode_l y,decode_l x,l.1,v.1,(on_active l v).mp yx,?_⟩
    simpa only [decode_code_l] using (on_active v (canonical ha)).mp vx
  · rintro ⟨u,v,rfl,rfl,d,b⟩
    have cv := canonical ((height_le_of_descent b).trans ha)
    have cu := canonical ((height_le_of_descent (d.trans b)).trans ha)
    exact ⟨cu,cv,(on_active cu (canonical ha)).mpr (by rw [decode_code_l,decode_code_l]; exact d.trans b),
      (on_active cv (canonical ha)).mpr (by simpa only [decode_code_l] using b),
      (on_active cu cv).mpr (by simpa only [decode_code_l] using d)⟩

theorem diagonal_presents (h t : ℕ) : Presents (diagonal h t) (Segment.segment h t) :=
  presents (diagonal_height h t)

theorem Presents.subset (p : Presents a r) (q : Presents b s)
    (le : a = b ∨ GeneratedStrictDescent a b) (y x : ℕ) :
    interprets r y x → interprets s y x := by
  intro u
  obtain ⟨c,d,v,w,m,l⟩ := (p y x).mp u
  exact (q y x).mpr ⟨c,d,v,w,m,le.elim (fun e => e ▸ l) (fun e => l.trans e)⟩

#print axioms primitive
#print axioms presents

/-- A true arithmetic side condition can be included in the comparison.
It does not change its edges on the standard naturals. -/
def HasGuard (n : ℕ) (r : Binary) : Prop :=
  ∃ g : Sentence sig, Arithmetic g ∧ g.TrueIn fullModel ∧
    ∀ M : Structure.{0,0,0,0} sig, Theory.Models M (theory n) → g.TrueIn M →
      (sentence r).TrueIn M

theorem guard_iff (n h t : ℕ) :
    HasGuard n (Segment.segment h t) ↔ GuardedDiagonal n h t := by
  constructor
  · rintro ⟨g,p,q,b⟩
    exact ⟨g,p,q,fun M hm u => (Segment.padding hm _ _).mp (b M hm u)⟩
  · rintro ⟨g,p,q,b⟩
    exact ⟨g,p,q,fun M hm u => (Segment.padding hm _ _).mpr (b M hm u)⟩

/-- Close the implication between the two arithmetic comparisons. -/
def inclusion (r s : Binary) : Sentence sig :=
  .forallE N <| .forallE N <|
    let y : NT [N,N] [] := .bvar (.there .here)
    let x : NT [N,N] [] := .bvar .here
    .imp (at₂ r y x) (at₂ s y x)

theorem inclusion_arithmetic (ar : Arithmetic r) (as' : Arithmetic s) :
    Arithmetic (inclusion r s) :=
  ⟨rfl,rfl,arithmetic_subst _ _ ar,arithmetic_subst _ _ as'⟩

theorem inclusion_read : (inclusion r s).TrueIn M ↔
    ∀ y x : Num M, Rel r y x → Rel s y x := by
  change (inclusion r s).satisfies _ ↔ _
  simp only [inclusion,Formula.satisfies,at₂_read]
  rfl

theorem HasGuard.restrict (p : HasGuard n s) (ar : Arithmetic r) (as' : Arithmetic s)
    (sub : ∀ y x : ℕ, interprets r y x → interprets s y x) : HasGuard n r := by
  obtain ⟨g,u,v,e⟩ := p
  refine ⟨.conj g (inclusion r s),⟨u,inclusion_arithmetic ar as'⟩,
    ⟨v,inclusion_read.mpr sub⟩,?_⟩
  rintro M hm ⟨yes,inc⟩
  exact (minimum_iff _).mpr (Segment.restrict
    ((minimum_iff _).mp (e M hm yes)) (inclusion_read.mp inc))

theorem hasGuard_iff (ar : Arithmetic r) (p : Presents a r) (n : ℕ) :
    HasGuard n r ↔ HeightDescent.height_l a.val ≤ n+1 := by
  constructor
  · intro can
    by_contra large
    let b := diagonal (n+2) 1
    have le : a = b ∨ GeneratedStrictDescent b a := by
      rcases bm4WellOrdered.trichotomy a b with e | e | e
      · exact .inl e
      · rw [show b = _ from FragmentSeeds.diagonal_one (n+2)] at e
        exact (large ((rows_iff_below_seed _ _).mpr e)).elim
      · exact .inr e
    have less := can.restrict (Segment.arithmetic (n+2) 1) ar
      ((diagonal_presents _ _).subset p (le.imp_left Eq.symm))
    have bnd := (guarded_seed_iff n (n+1)).mp ((guard_iff _ _ _).mp less)
    omega
  · intro small
    obtain ⟨t,v⟩ := (below_seed_iff_diagonal a (n+1)).mp ((rows_iff_below_seed _ _).mp small)
    have ok := (guard_iff _ _ _).mpr (next_guarded_diagonal n t)
    exact ok.restrict ar (Segment.arithmetic _ _) (p.subset (diagonal_presents _ _) v)

#print axioms hasGuard_iff

/-- One fixed guarded comparison for all fragments. The displayed
threshold refers to finite derivations of this very sentence. -/
def Exact (a : GeneratedArray) (s : Sentence sig) : Prop :=
  (∀ n : ℕ, Nonempty (HilbertDerivation (theory n) [] s) ↔
    HeightDescent.height_l a.val ≤ n+1) ∧
  ∀ n : ℕ, Segment.Independent n s ↔ n+1 < HeightDescent.height_l a.val

theorem hasGuard_of_proof {g : Sentence sig} (u : Arithmetic g) (v : g.TrueIn fullModel)
    (d : HilbertDerivation (theory n) [] (sentence (guardFormula g r))) : HasGuard n r := by
  refine ⟨g,u,v,fun M hm h => (minimum_iff _).mpr ?_⟩
  exact Segment.restrict ((minimum_iff _).mp (d.sound hm Env.empty))
    (fun i j e => (guard_read _ _ i j).mpr ⟨h,e⟩)

theorem Presents.truth (p : Presents a r) (ar : Arithmetic r) :
    (sentence r).TrueIn fullModel := by
  obtain ⟨g,_,v,e⟩ := (hasGuard_iff ar p (HeightDescent.height_l a.val)).mpr (by omega)
  exact e fullModel (Segment.full_models _) v

/-- Without changing the formula, at or above the boundary there is
neither a proof of the minimum principle nor a proof of its negation. -/
theorem Presents.independent (p : Presents a r) (ar : Arithmetic r) (n : ℕ)
    (hi : n+1 < HeightDescent.height_l a.val) : Segment.Independent n (sentence r) := by
  refine ⟨?_,Segment.no_refutation (p.truth ar) _⟩
  rintro ⟨d⟩
  apply hi.not_ge
  apply (hasGuard_iff ar p n).mp
  exact ⟨.truth,trivial,trivial,fun _ hm _ => d.sound hm Env.empty⟩

theorem Presents.guard (p : Presents a r) (g : Sentence sig) (v : g.TrueIn fullModel) :
    Presents a (guardFormula g r) :=
  fun y x => (guard_read (M:=fullModel) g r y x).trans ((and_iff_right v).trans (p y x))

/-- The guard is chosen once, at the least possible index. Its proof
lifts to every stronger fragment. At lower indices even a different
true arithmetic guard could not establish the minimum principle. -/
theorem Presents.sharp (p : Presents a r) (ar : Arithmetic r) :
    ∃ g : Sentence sig, Arithmetic g ∧ g.TrueIn fullModel ∧
      Exact a (sentence (guardFormula g r)) := by
  let m := HeightDescent.height_l a.val - 1
  obtain ⟨g,u,v,e⟩ := (hasGuard_iff ar p m).mpr (by dsimp [m]; omega)
  let d := guardedProof g r e
  have iffProof (n : ℕ) : Nonempty (HilbertDerivation (theory n) [] (sentence (guardFormula g r))) ↔
      HeightDescent.height_l a.val ≤ n+1 := by
    constructor
    · rintro ⟨k⟩
      exact (hasGuard_iff ar p n).mp (hasGuard_of_proof u v k)
    · intro h
      have le : m ≤ n := by dsimp [m]; omega
      exact ⟨mapDerivation (Hierarchy.theory_le le) d⟩
  refine ⟨g,u,v,iffProof,fun n => ?_⟩
  constructor
  · exact fun ind => lt_of_not_ge (fun b => ind.1 ((iffProof n).mpr b))
  · exact (p.guard g v).independent ⟨arithmetic_subst _ _ u,ar⟩ n

/-- The canonical arithmetic cut works at the actual height or at any
larger bound. For a diagonal this reduces definitionally to Segment.segment. -/
theorem sharp (ha : HeightDescent.height_l a.val ≤ h) :
    ∃ g : Sentence sig, Arithmetic g ∧ g.TrueIn fullModel ∧
      Exact a (sentence (guardFormula g (formula h a))) :=
  (presents ha).sharp (arithmetic _ _)

theorem sharp_seed (n : ℕ) :
    ∃ g : Sentence sig, Arithmetic g ∧ g.TrueIn fullModel ∧
      Segment.Independent n (sentence (guardFormula g (Segment.segment (n+2) 1))) ∧
      Nonempty (HilbertDerivation (theory (n+1)) []
        (sentence (guardFormula g (Segment.segment (n+2) 1)))) := by
  obtain ⟨g,u,v,ok,no⟩ := sharp (diagonal_height (n+2) 1)
  have hi : n+1 < HeightDescent.height_l (diagonal (n+2) 1).val := by
    by_contra! small
    have t := (matrixRank_lt_pto_iff n _).mpr small
    rw [FragmentSeeds.rank_diagonal_one (n+1),pto_eq_rowLimit n] at t
    exact lt_irrefl _ t
  exact ⟨g,u,v,(no n).mpr hi,(ok (n+1)).mpr (diagonal_height _ _)⟩

#print axioms Presents.independent
#print axioms Presents.sharp
#print axioms sharp
#print axioms sharp_seed

/-- A single comparison formula for a given matrix works across the
entire hierarchy. Its standard relation is primitive recursive. -/
theorem exists_exact (a : GeneratedArray) :
    ∃ r : Binary, Arithmetic r ∧ PrimrecRel (interprets r) ∧ Presents a r ∧
      Exact a (sentence r) := by
  let h := HeightDescent.height_l a.val
  have p : Presents a (formula h a) := presents le_rfl
  obtain ⟨g,u,v,e⟩ := p.sharp (arithmetic h a)
  refine ⟨guardFormula g (formula h a),⟨arithmetic_subst _ _ u,arithmetic h a⟩,
    ?_,p.guard g v,e⟩
  exact (primitive h a).of_eq fun y x =>
    ((guard_read (M:=fullModel) _ _ y x).trans (and_iff_right v)).symm

/-- The existence quantifier ranges over formulas defining the exact
same relation on all standard pairs of natural numbers. -/
theorem provable_iff (n : ℕ) (a : GeneratedArray) :
    (∃ r : Binary, Arithmetic r ∧ PrimrecRel (interprets r) ∧ Presents a r ∧
      Nonempty (HilbertDerivation (theory n) [] (sentence r))) ↔ matrixRank a < pto n := by
  rw [matrixRank_lt_pto_iff]
  constructor
  · rintro ⟨r,ar,_,p,d⟩
    by_contra! hi
    exact (p.independent ar n hi).1 d
  · intro low
    obtain ⟨r,ar,m,p,e⟩ := exists_exact a
    exact ⟨r,ar,m,p,(e.1 n).mpr low⟩

/-- At the first excluded seed and above it, every arithmetic formula
for the specified coded relation gives an independent minimum principle. -/
theorem independent_iff (n : ℕ) (a : GeneratedArray) :
    (∀ r : Binary, Arithmetic r → Presents a r → Segment.Independent n (sentence r)) ↔
      pto n ≤ matrixRank a := by
  constructor
  · intro u
    by_contra! low
    obtain ⟨r,ar,_,p,d⟩ := (provable_iff n a).mpr low
    exact (u r ar p).1 d
  · intro h r ar p
    apply p.independent ar
    exact lt_of_not_ge (fun v => h.not_gt ((matrixRank_lt_pto_iff n a).mpr v))

#print axioms exists_exact
#print axioms provable_iff
#print axioms independent_iff

end BMSBounds.MatrixCut

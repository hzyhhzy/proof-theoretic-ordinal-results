import Lower
import Mathlib.SetTheory.Ordinal.Arithmetic

/-! Effective lexicographic products inside every finite comprehension fragment.
The proof uses only arithmetic comprehension with set parameters. The pair
decoder need only be total and unique in the standard model. The object proof
also works in Henkin models where a proposed numerical code has no decoding,
or several decodings. -/
namespace BMSBounds

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open Z2BM4.DiagramFormula (N S NT)
open Z2BM4.DiagramColumns (Num Real below member)
open Z2BM4.CertifiedPresentation (Binary Rel at₂ at₂_read)
open Z2BM4.CertifiedPresentation.Primitive (paired)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open Item1IntrinsicSevenChallenger (sentence)

private abbrev bv {B F : SortContext sig} (v : Variable B N) : NT B F := .bvar v
private abbrev fv {B F : SortContext sig} (v : Variable F N) : NT B F := .fvar v
private abbrev mm {B F : SortContext sig} (i : NT B F) (P : DiagramFormula.ST B F) : Formula sig B F :=
  .rel () (.cons i (.cons P .nil))

private def PairIn {M : Structure.{0,0,0,0} sig} (a b c : Num M) : Prop :=
  let plus (x y : Num M) : Num M := M.funcInterp .add (.cons x (.cons y .nil))
  let times (x y : Num M) : Num M := M.funcInterp .mul (.cons x (.cons y .nil))
  (below a b ∧ plus (times b b) a = c) ∨ (¬below a b ∧ plus (plus (times a a) a) b = c)

private theorem pairIn_read {M : Structure.{0,0,0,0} sig} (a b c : NT B F) (η : Env M B F) :
    (paired a b c).satisfies η ↔ PairIn (a.eval η) (b.eval η) (c.eval η) := by
  simp only [paired, Formula.satisfies, DiagramColumns.below_read]
  rfl

private theorem pairIn_std (a b c : Nat) : PairIn (M := fullModel) a b c ↔ Nat.pair a b = c := by
  change ((_ ∧ b*b+a=c) ∨ (_ ∧ a*a+a+b=c)) ↔ _
  rw [StandardCertificateTrace.below_iff]
  by_cases h : a<b <;> simp [Nat.pair,h,Nat.add_assoc]

private theorem pairArith (a b c : NT B F) : Arithmetic (paired a b c) :=
  ⟨⟨⟨rfl,rfl⟩,rfl⟩,⟨rfl,rfl⟩,rfl⟩

def productFormula (p q : Binary) : Binary :=
  .conj (.existsE N (.existsE N (paired (bv (.there .here)) (bv .here) (fv (.there .here)))))
    (.forallE N (.forallE N (.forallE N (.forallE N <|
      let a := bv (.there (.there (.there .here)))
      let b := bv (.there (.there .here))
      let c := bv (.there .here)
      let d := bv .here
      .imp (paired a b (fv .here)) (.imp (paired c d (fv (.there .here)))
        (.disj (at₂ p a c) (.conj (.equal a c) (at₂ q b d))))))))

theorem productFormula_arithmetic (p q : Binary) (hp : Arithmetic p) (hq : Arithmetic q) :
    Arithmetic (productFormula p q) :=
  ⟨⟨rfl,rfl,pairArith ..⟩,rfl,rfl,rfl,rfl,pairArith ..,pairArith ..,
    arithmetic_subst _ _ hp,rfl,arithmetic_subst _ _ hq⟩

private theorem product_read {M : Structure.{0,0,0,0} sig} (p q : Binary) (i j : Num M) :
    Rel (productFormula p q) i j ↔
      (∃ a b, PairIn a b j) ∧ ∀ a b c d, PairIn a b i → PairIn c d j →
        Rel p a c ∨ (a=c ∧ Rel q b d) := by
  change (productFormula p q).satisfies _ ↔ _
  simp only [productFormula,Formula.satisfies,pairIn_read,at₂_read]
  rfl

theorem product_standard (p q : Binary) (i j : Nat) :
    interprets (productFormula p q) i j ↔
      (interprets p i.unpair.1 j.unpair.1 ∨ (i.unpair.1=j.unpair.1 ∧ interprets q i.unpair.2 j.unpair.2)) := by
  rw [show interprets (productFormula p q) i j = Rel (M := fullModel) (productFormula p q) i j from rfl,
    product_read]
  simp only [pairIn_std]
  constructor
  · intro h
    exact h.2 _ _ _ _ (Nat.pair_unpair i) (Nat.pair_unpair j)
  · intro h
    refine ⟨⟨_,_,Nat.pair_unpair j⟩,?_⟩
    rintro a b c d rfl rfl
    change interprets p a c ∨ (a=c ∧ interprets q b d)
    simpa only [Nat.unpair_pair] using h

private def outerImage : OpenFormula sig [N,S] :=
  .existsE N <| .existsE N <| .conj (mm (bv (.there .here)) (.fvar (.there .here)))
    (paired (fv .here) (bv .here) (bv (.there .here)))

private def innerImage : OpenFormula sig [N,N,S] :=
  .existsE N <| .conj (mm (bv .here) (.fvar (.there (.there .here))))
    (paired (fv (.there .here)) (fv .here) (bv .here))

private theorem outer_image {M : Structure.{0,0,0,0} sig} {n}
    (hM : Theory.Models M (theory n)) (P : Real M) :
    ∃ Q : Real M, ∀ a, member a Q ↔ ∃ i b, member i P ∧ PairIn a b i := by
  have ar : ArithMatrix outerImage := ⟨rfl,rfl,trivial,⟨⟨rfl,rfl⟩,rfl⟩,⟨rfl,rfl⟩,rfl⟩
  obtain ⟨Q,hQ⟩ := DiagramColumns.comprehension_read outerImage
    (hM _ (.comprehension _ (.matrix ar))) ((Env.empty (M := M)).pushFree (sort := S) P)
  refine ⟨Q,fun a => (hQ a).trans ?_⟩
  simp only [outerImage,Formula.satisfies,pairIn_read]
  rfl

private theorem inner_image {M : Structure.{0,0,0,0} sig} {n}
    (hM : Theory.Models M (theory n)) (P : Real M) (a : Num M) :
    ∃ Q : Real M, ∀ b, member b Q ↔ ∃ i, member i P ∧ PairIn a b i := by
  have ar : ArithMatrix innerImage := ⟨rfl,trivial,⟨⟨rfl,rfl⟩,rfl⟩,⟨rfl,rfl⟩,rfl⟩
  obtain ⟨Q,hQ⟩ := DiagramColumns.comprehension_read innerImage
    (hM _ (.comprehension _ (.matrix ar))) (((Env.empty (M := M)).pushFree (sort := S) P).pushFree (sort := N) a)
  refine ⟨Q,fun b => (hQ b).trans ?_⟩
  simp only [innerImage,Formula.satisfies,pairIn_read]
  rfl

private theorem fragmentMinimum {M : Structure.{0,0,0,0} sig} {n}
    (hM : Theory.Models M (theory n)) (p : FragmentPresentation n) (P : Real M) (inh : ∃ i, member i P) :
    ∃ i, member i P ∧ ∀ j, Rel p.formula j i → ¬member j P :=
  (Item1CounterexampleSource.satisfies_iff_minimal language.toMembership _ M).mp
    ((Item1CounterexampleSource.satisfies_iff_minimumSentence language.toMembership _ M).mpr
      (p.proof.sound hM Env.empty)) P inh

noncomputable def productDerivation {n} (p q : FragmentPresentation n) :
    HilbertDerivation (theory n) [] (sentence (productFormula p.formula q.formula)) := fragmentDerive (by
  intro M hM
  apply (Item1CounterexampleSource.satisfies_iff_minimumSentence language.toMembership _ M).mp
  apply (Item1CounterexampleSource.satisfies_iff_minimal language.toMembership _ M).mpr
  intro P inh
  by_cases missing : ∃ i, member i P ∧ ¬∃ a b, PairIn a b i
  · obtain ⟨i,hi,bad⟩ := missing
    exact ⟨i,hi,fun j ji _ => bad ((product_read _ _ j i).mp ji).1⟩
  have total (i) (hi : member i P) : ∃ a b, PairIn a b i :=
    Classical.byContradiction (fun no => missing ⟨i,hi,no⟩)
  obtain ⟨i,hi⟩ := inh
  obtain ⟨a,b,ab⟩ := total i hi
  obtain ⟨A,hA⟩ := outer_image hM P
  obtain ⟨u,hu,minU⟩ := fragmentMinimum hM p A ⟨a,(hA a).mpr ⟨i,b,hi,ab⟩⟩
  obtain ⟨j,v,hj,uv⟩ := (hA u).mp hu
  obtain ⟨B,hB⟩ := inner_image hM P u
  obtain ⟨w,hw,minW⟩ := fragmentMinimum hM q B ⟨v,(hB v).mpr ⟨j,hj,uv⟩⟩
  obtain ⟨k,hk,uw⟩ := (hB w).mp hw
  refine ⟨k,hk,?_⟩
  intro l lk hl
  obtain ⟨a,b,h⟩ := total l hl
  rcases ((product_read _ _ l k).mp lk).2 _ _ _ _ h uw with smaller | ⟨rfl,smaller⟩
  · exact minU _ smaller ((hA _).mpr ⟨l,b,hl,h⟩)
  · exact minW _ smaller ((hB _).mpr ⟨l,hl,h⟩))

private theorem standard_lex (p q : Presentation) (i j : Nat) :
    interprets (productFormula p.formula q.formula) i j ↔ Prod.Lex p.lt q.lt i.unpair j.unpair :=
  (product_standard _ _ _ _).trans Prod.lex_iff.symm

private theorem product_recursive (p q : Presentation) :
    ComputablePred (fun z : Nat × Nat => interprets (productFormula p.formula q.formula) z.1 z.2) := by
  classical
  have u : Primrec (fun i : Nat => i.unpair.1) := Primrec.nat_iff.mpr Nat.Primrec.left
  have v : Primrec (fun i : Nat => i.unpair.2) := Primrec.nat_iff.mpr Nat.Primrec.right
  have baseP : Computable (fun z : Nat × Nat => decide (p.lt z.1 z.2)) := p.recursive.decide
  have baseQ : Computable (fun z : Nat × Nat => decide (q.lt z.1 z.2)) := q.recursive.decide
  have outer := baseP.comp ((u.comp Primrec.fst).pair (u.comp Primrec.snd)).to_comp
  have inner := baseQ.comp ((v.comp Primrec.fst).pair (v.comp Primrec.snd)).to_comp
  have same := (Primrec.eq.comp (u.comp Primrec.fst) (u.comp Primrec.snd)).decide.to_comp
  apply Computable.computablePred
  apply (outer.cond (Computable.const true) (same.cond inner (Computable.const false))).of_eq
  intro z
  rw [show interprets (productFormula p.formula q.formula) z.1 z.2 =
    (p.lt z.1.unpair.1 z.2.unpair.1 ∨ (z.1.unpair.1=z.2.unpair.1 ∧ q.lt z.1.unpair.2 z.2.unpair.2)) from
    propext (product_standard _ _ _ _)]
  by_cases h : p.lt z.1.unpair.1 z.2.unpair.1 <;> by_cases e : z.1.unpair.1=z.2.unpair.1 <;> simp [h,e]

/-- A presentation on all naturals, using the outer order p followed
by the inner order q at each point. -/
noncomputable def productPresentation {n} (p q : FragmentPresentation n) : FragmentPresentation n where
  formula := productFormula p.formula q.formula
  arithmetic := productFormula_arithmetic _ _ p.arithmetic q.arithmetic
  recursive := product_recursive p.toPresentation q.toPresentation
  transitive := fun {i j k} ij jk =>
    (standard_lex p.toPresentation q.toPresentation i k).mpr
      (_root_.trans ((standard_lex _ _ _ _).mp ij) ((standard_lex _ _ _ _).mp jk))
  comparable := fun i j => by
    rcases p.comparable i.unpair.1 j.unpair.1 with same|lt|gt
    · rcases q.comparable i.unpair.2 j.unpair.2 with same₂|lt|gt
      · exact .inl (Nat.pairEquiv.symm.injective (Prod.ext same same₂))
      · exact .inr (.inl ((product_standard _ _ _ _).mpr (.inr ⟨same,lt⟩)))
      · exact .inr (.inr ((product_standard _ _ _ _).mpr (.inr ⟨same.symm,gt⟩)))
    · exact .inr (.inl ((product_standard _ _ _ _).mpr (.inl lt)))
    · exact .inr (.inr ((product_standard _ _ _ _).mpr (.inl gt)))
  derivation := mapDerivation (theory_sub_z2 _) (productDerivation p q)
  proof := productDerivation p q

theorem productPresentation_type {n} (p q : FragmentPresentation n) :
    Ordinal.type (productPresentation p q).toPresentation.lt =
      Ordinal.type q.toPresentation.lt * Ordinal.type p.toPresentation.lt := by
  rw [← Ordinal.type_prod_lex]
  apply le_antisymm <;> apply Ordinal.type_le_iff'.mpr
  · exact ⟨RelEmbedding.ofMonotone Nat.unpair (fun i j ij => (standard_lex _ _ _ _).mp ij)⟩
  · refine ⟨RelEmbedding.ofMonotone (fun z : Nat × Nat => Nat.pair z.1 z.2) (fun u v uv => ?_)⟩
    apply (standard_lex p.toPresentation q.toPresentation _ _).mpr
    simpa only [Nat.unpair_pair,Prod.mk.eta] using uv

theorem naturalPresentation_type (n : Nat) :
    Ordinal.type (naturalPresentation n).toPresentation.lt = Ordinal.omega0 := by
  rw [← Ordinal.type_nat_lt]
  have read (i j : Nat) : (naturalPresentation n).toPresentation.lt i j ↔ i<j :=
    (DiagramColumns.below_read ..).trans (StandardCertificateTrace.below_iff _ _)
  apply le_antisymm <;> apply Ordinal.type_le_iff'.mpr
  · exact ⟨RelEmbedding.ofMonotone id (fun i j ij => (read i j).mp ij)⟩
  · exact ⟨RelEmbedding.ofMonotone id (fun i j ij => (read i j).mpr ij)⟩

noncomputable def finitePower (n : Nat) : Nat → FragmentPresentation n
  | 0 => naturalPresentation n
  | k+1 => productPresentation (naturalPresentation n) (finitePower n k)

theorem finitePower_type (n k : Nat) :
    Ordinal.type (finitePower n k).toPresentation.lt = Ordinal.omega0 ^ (k+1) := by
  induction k with
  | zero => simpa only [finitePower,Nat.zero_add,pow_one] using naturalPresentation_type n
  | succ k ih =>
    rw [finitePower,productPresentation_type,ih,naturalPresentation_type]
    exact (pow_succ Ordinal.omega0 (k+1)).symm

theorem finitePower_le_pto (n k : Nat) : Ordinal.omega0 ^ (k+1) ≤ pto n :=
  (finitePower_type n k).symm.trans_le (presentation_le_pto _)

open DiagramColumns (column columnAt zero succ)
open OrdinalChart (Code IsWellOrder)
open CertifiedPresentation (Unary Holds comparison comparison_read)

private def asPath (edge : Binary) : Binary := CertifiedPresentation.pathAt edge (fv .here) (fv (.there .here))
private def asActive (a : Unary) : Binary := CertifiedPresentation.at₁ a (fv .here)

private theorem pathReading {M : Structure.{0,0,0,0} sig} (edge : Binary) (y x : Num M) :
    Rel (asPath edge) y x ↔ DiagramRanking.Path (Rel edge) y x := CertifiedPresentation.path_read ..

private theorem activeReading {M : Structure.{0,0,0,0} sig} (a : Unary) (y x : Num M) :
    Rel (asActive a) y x ↔ Holds a y := CertifiedPresentation.at₁_read ..

/-- Peeling the final edge of an internally finite path uses only elementary
arithmetic. This includes paths of nonstandard length. -/
private theorem fragmentPeel {n} {M : Structure.{0,0,0,0} sig} (hM : Theory.Models M (theory n))
    {E : Num M → Num M → Prop} {y x} (p : DiagramRanking.Path E y x) :
    ∃ z, (y=z ∨ DiagramRanking.Path E y z) ∧ E z x := by
  let add (u v : Num M) : Num M := M.funcInterp .add (.cons u (.cons v .nil))
  have addZero : ∀ i : Num M, add i (zero M)=i := hM _ .addZero
  have addSucc : ∀ i j : Num M, add i (succ j)=succ (add i j) := hM _ .addSucc
  have next (i j : Num M) (earlier : below i j ∨ i=j) : below i (succ j) := by
    rcases earlier with ⟨d,hd⟩|rfl
    · exact ⟨succ d,(addSucc _ _).trans (congrArg (succ (M := M)) hd)⟩
    · exact ⟨zero M,(addSucc _ _).trans (congrArg (succ (M := M)) (addZero _))⟩
  obtain ⟨l,w,pos,fn,start,finish,step⟩ := p
  have pred : ∀ i : Num M, i = zero M ∨ ∃ k, i=succ k := hM _ .predecessor
  rcases pred l with eq | ⟨k,rfl⟩
  · exact (pos eq).elim
  obtain ⟨z,b,kz,kb,edge⟩ := step k (next k k (.inr rfl))
  refine ⟨z,?_,(fn _ _ _ kb finish) ▸ edge⟩
  by_cases kz0 : k = zero M
  · exact .inl (fn _ _ _ start (kz0 ▸ kz))
  · exact .inr ⟨k,w,kz0,fn,start,kz,fun i hi => step i (next i k (.inl hi))⟩

private def aboveFormula (paths : Binary) : OpenFormula sig [N,S] :=
  let P : DiagramFormula.ST [] [N,S] := .fvar (.there .here)
  .disj (mm (fv .here) P) (.existsE N (.conj (mm (bv .here) (.fvar (.there .here)))
    (at₂ paths (bv .here) (fv .here))))

private def attainedFormula : OpenFormula sig [N,S,S] :=
  .existsE N (.conj (mm (bv .here) (.fvar (.there .here)))
    (columnAt (.fvar (.there (.there .here))) (bv .here) (fv .here)))

/-- A pointed minimum principle for a single edge. No chart is required
until a set containing the root has been supplied. -/
def StopsAt {M : Structure.{0,0,0,0} sig} (edge : Binary) (root : Num M) : Prop :=
  ∀ Q : Real M, member root Q → ∃ x, member x Q ∧ ∀ z, Rel edge z x → ¬member z Q

theorem stopsAt_of_wellOrder {M : Structure.{0,0,0,0} sig} {n}
    (hM : Theory.Models M (theory n)) (edge : Binary)
    (W : Code M) (wo : IsWellOrder W) (G : Real M)
    (drop : DiagramRanking.Decreases W (Rel edge) G) (root : Num M)
    (start : ∃ a, member a W.field ∧ column G root a) : StopsAt edge root := by
  intro Q rootQ
  obtain ⟨a,af,ra⟩ := start
  have attAr : ArithMatrix attainedFormula := ⟨rfl,trivial,trivial⟩
  obtain ⟨A,hA⟩ := DiagramColumns.comprehension_read _ (hM _ (.comprehension _ (.matrix attAr)))
    (((Env.empty (M := M)).pushFree (sort := S) G).pushFree (sort := S) Q)
  have attained b : member b A ↔ ∃ x, member x Q ∧ column G x b := hA b
  obtain ⟨b,bf,hit,least⟩ := wo.minimum A ⟨a,af,(attained a).mpr ⟨root,rootQ,ra⟩⟩
  obtain ⟨x,xq,xb⟩ := (attained b).mp hit
  refine ⟨x,xq,?_⟩
  intro z zx zq
  obtain ⟨d,db,zd⟩ := drop x b bf xb z zx
  exact least d db ((attained d).mpr ⟨z,zq,zd⟩)

theorem pathMinimumOfStops {M : Structure.{0,0,0,0} sig} {n}
    (hM : Theory.Models M (theory n)) (edge : Binary) (ar : Arithmetic (asPath edge))
    (P : Real M) (root : Num M) (stop : StopsAt edge root)
    (belowRoot : ∃ y, member y P ∧ (y=root ∨ DiagramRanking.Path (Rel edge) y root)) :
    ∃ x, member x P ∧ ∀ y, DiagramRanking.Path (Rel edge) y x → ¬member y P := by
  have aboveAr : ArithMatrix (aboveFormula (asPath edge)) :=
    ⟨trivial,rfl,trivial,arithmeticWithParameters _ (arithmetic_subst _ _ ar)⟩
  obtain ⟨Q,hQ⟩ := DiagramColumns.comprehension_read _ (hM _ (.comprehension _ (.matrix aboveAr)))
    ((Env.empty (M := M)).pushFree (sort := S) P)
  have above x : member x Q ↔ member x P ∨ ∃ y, member y P ∧ DiagramRanking.Path (Rel edge) y x := by
    apply (hQ x).trans
    simp only [aboveFormula,Formula.satisfies,at₂_read,pathReading]
    rfl
  obtain ⟨y,yp,ry⟩ := belowRoot
  have rootQ : member root Q := (above root).mpr (ry.elim (fun eq => .inl (eq ▸ yp))
    (fun path => .inr ⟨y,yp,path⟩))
  obtain ⟨x,xq,frontier⟩ := stop Q rootQ
  have front (u : Num M) (path : DiagramRanking.Path (Rel edge) u x) (up : member u P) : False := by
    obtain ⟨z,uz,zx⟩ := fragmentPeel hM path
    have zq := (above z).mpr (uz.elim (fun eq => .inl (eq ▸ up)) (fun p => .inr ⟨u,up,p⟩))
    exact frontier z zx zq
  refine ⟨x,?_,front⟩
  rcases (above x).mp xq with xp | ⟨u,up,path⟩
  · exact xp
  · exact (front u path up).elim

/-- One initial bound at the given root suffices. The representing real may
assign multiple bounds to a state, and no totality on arbitrary codes or
path-length induction is used. -/
theorem pathMinimumFromRoot {M : Structure.{0,0,0,0} sig} {n}
    (hM : Theory.Models M (theory n)) (edge : Binary) (ar : Arithmetic (asPath edge))
    (W : Code M) (wo : IsWellOrder W) (G : Real M)
    (drop : DiagramRanking.Decreases W (Rel edge) G) (P : Real M) (root : Num M)
    (start : ∃ a, member a W.field ∧ column G root a)
    (belowRoot : ∃ y, member y P ∧ (y=root ∨ DiagramRanking.Path (Rel edge) y root)) :
    ∃ x, member x P ∧ ∀ y, DiagramRanking.Path (Rel edge) y x → ¬member y P :=
  pathMinimumOfStops hM edge ar P root (stopsAt_of_wellOrder hM edge W wo G drop root start) belowRoot

private def selected (p : Binary) : OpenFormula sig [N,N,S] :=
  .conj (mm (fv .here) (.fvar (.there (.there .here)))) (at₂ p (fv .here) (fv (.there .here)))

private theorem selectSet {M : Structure.{0,0,0,0} sig} {n} (hM : Theory.Models M (theory n))
    (p : Binary) (ar : Arithmetic p) (P : Real M) (c : Num M) :
    ∃ Q : Real M, ∀ x, member x Q ↔ member x P ∧ Rel p x c := by
  have ok : ArithMatrix (selected p) :=
    ⟨trivial,arithmeticWithParameters _ (arithmetic_subst _ _ ar)⟩
  obtain ⟨Q,hQ⟩ := DiagramColumns.comprehension_read _ (hM _ (.comprehension _ (.matrix ok)))
    (((Env.empty (M := M)).pushFree (sort := S) P).pushFree (sort := N) c)
  refine ⟨Q,fun x => (hQ x).trans ?_⟩
  simp only [selected,Formula.satisfies,at₂_read]
  rfl

private theorem cutModel_read {M : Structure.{0,0,0,0} sig} (p : Binary) (c : Nat) (x y : Num M) :
    let cap := FormalEndpoint.number M c
    Rel (cutFormula p c) x y ↔
      (Rel p x cap ∧ Rel p y cap ∧ Rel p x y) ∨
      (Rel p x cap ∧ ¬Rel p y cap) ∨ (¬Rel p x cap ∧ ¬Rel p y cap ∧ below x y) := by
  change (cutFormula p c).satisfies _ ↔ _
  simp only [cutFormula,Formula.satisfies,at₂_read,cutNumeral_model,DiagramColumns.below_read]
  rfl

theorem cutMinimumOfStops {n} {M : Structure.{0,0,0,0} sig} (hM : Theory.Models M (theory n))
    (active : Unary) (edge : Binary) (c : Nat) (arith : Arithmetic (comparison active edge))
    (supply : Holds active (FormalEndpoint.number M c) →
      StopsAt edge (FormalEndpoint.number M c)) :
    (sentence (cutFormula (comparison active edge) c)).TrueIn M := by
  let r := comparison active edge
  let cap := FormalEndpoint.number M c
  let keep (x : Num M) := Rel r x cap
  apply (Item1CounterexampleSource.satisfies_iff_minimumSentence language.toMembership _ M).mp
  apply (Item1CounterexampleSource.satisfies_iff_minimal language.toMembership _ M).mpr
  intro P inh
  obtain ⟨Q,hQ⟩ := selectSet hM r arith P cap
  by_cases occupied : ∃ x, member x Q
  · have aAr : Arithmetic (asActive active) := arith.1.1
    obtain ⟨Z,hZ⟩ := selectSet hM (.neg (asActive active)) aAr Q cap
    have inactive x : member x Z ↔ member x Q ∧ ¬Holds active x := by
      exact (hZ x).trans (and_congr_right fun _ => not_congr (activeReading active x cap))
    by_cases hasInactive : ∃ x, member x Z
    · obtain ⟨x,hx,minx⟩ := fragmentLeastNumber hM Z hasInactive
      obtain ⟨xq,xa⟩ := (inactive _).mp hx
      obtain ⟨xp,xk⟩ := (hQ _).mp xq
      refine ⟨x,xp,?_⟩
      intro y yx yp
      rcases (cutModel_read r c y x).mp yx with ⟨yk,_,rel⟩|⟨_,nx⟩|⟨_,nx,_⟩
      · rcases (comparison_read active edge y x).mp rel with ⟨na,_,lt⟩|⟨_,a⟩|⟨_,a,_⟩
        · exact minx _ lt ((inactive _).mpr ⟨(hQ _).mpr ⟨yp,yk⟩,na⟩)
        · exact xa a
        · exact xa a
      · exact nx xk
      · exact nx xk
    · have all (x : Num M) (xq : member x Q) : Holds active x :=
        Classical.byContradiction (fun xa => hasInactive ⟨x,(inactive _).mpr ⟨xq,xa⟩⟩)
      obtain ⟨u,uq⟩ := occupied
      have ua := all u uq
      have edgeToRoot := (comparison_read active edge u cap).mp ((hQ _).mp uq).2
      rcases edgeToRoot with ⟨na,_,_⟩|⟨na,_⟩|⟨_,rootActive,path⟩
      · exact (na ua).elim
      · exact (na ua).elim
      · have pathAr : Arithmetic (asPath edge) := arith.2.2.2.2
        obtain ⟨x,xq,minx⟩ := pathMinimumOfStops hM edge pathAr Q cap
          (supply rootActive) ⟨u,uq,.inr path⟩
        obtain ⟨xp,xk⟩ := (hQ _).mp xq
        refine ⟨x,xp,?_⟩
        intro y yx yp
        rcases (cutModel_read r c y x).mp yx with ⟨yk,_,rel⟩|⟨_,nx⟩|⟨_,nx,_⟩
        · have yq := (hQ _).mpr ⟨yp,yk⟩
          rcases (comparison_read active edge y x).mp rel with ⟨na,_,_⟩|⟨na,_⟩|⟨_,_,path⟩
          · exact na (all y yq)
          · exact na (all y yq)
          · exact minx y path yq
        · exact nx xk
        · exact nx xk
  · obtain ⟨x,xp,least⟩ := fragmentLeastNumber hM P inh
    refine ⟨x,xp,?_⟩
    intro y yx yp
    rcases (cutModel_read r c y x).mp yx with ⟨yk,_,_⟩|⟨yk,_⟩|⟨_,_,lt⟩
    · exact occupied ⟨y,(hQ _).mpr ⟨yp,yk⟩⟩
    · exact occupied ⟨y,(hQ _).mpr ⟨yp,yk⟩⟩
    · exact least _ lt yp

/-- Seed-local reduction for the literal arithmetic cut. A chart is needed
only if the root has an accepted certificate in the Henkin model. -/
theorem cutMinimumFromRoot {n} {M : Structure.{0,0,0,0} sig} (hM : Theory.Models M (theory n))
    (active : Unary) (edge : Binary) (c : Nat) (arith : Arithmetic (comparison active edge))
    (supply : Holds active (FormalEndpoint.number M c) →
      ∃ (W : Code M) (G : Real M) (a : Num M), IsWellOrder W ∧ member a W.field ∧
        column G (FormalEndpoint.number M c) a ∧ DiagramRanking.Decreases W (Rel edge) G) :
    (sentence (cutFormula (comparison active edge) c)).TrueIn M := by
  apply cutMinimumOfStops hM active edge c arith
  intro ha
  obtain ⟨W,G,a,wo,af,ranked,drop⟩ := supply ha
  exact stopsAt_of_wellOrder hM edge W wo G drop _ ⟨a,af,ranked⟩

open CertifiedPresentation (guardedActive guardedStep)
open CertifiedPresentation.Raw (tables good rawStep candidate checker)

noncomputable abbrev rowActive (h : Nat) := guardedActive (good (tables h)) (candidate (tables h))
noncomputable abbrev rowStep (h : Nat) := guardedStep (rawStep (tables h)) (candidate (tables h)) (checker h)

/-- This is a model-level chart on the *actual* guarded BM4 edges. The sole
initial label is for the concrete code of one diagonal. -/
def RootChart {h t : Nat} (M : Structure.{0,0,0,0} sig) : Prop :=
  let cap := FormalEndpoint.number M (diagonalCode h t)
  Holds (rowActive h) cap →
    ∃ (W : Code M) (G : Real M) (a : Num M), IsWellOrder W ∧ member a W.field ∧
      column G cap a ∧ DiagramRanking.Decreases W (Rel (rowStep h)) G

noncomputable def diagonalProofOfRootCharts {n h t : Nat}
    (supply : ∀ M : Structure.{0,0,0,0} sig, Theory.Models M (theory n) → RootChart (h:=h) (t:=t) M) :
    HilbertDerivation (theory n) [] (sentence (diagonalFormula h t)) :=
  fragmentDerive (fun M hM => cutMinimumFromRoot hM (rowActive h) (rowStep h)
    (diagonalCode h t) (CertifiedPresentation.Raw.arithmetic h) (supply M hM))

theorem rowLimit_le_pto_of_rootCharts {n h : Nat}
    (supply : ∀ t (M : Structure.{0,0,0,0} sig), Theory.Models M (theory n) → RootChart (h:=h) (t:=t) M) :
    rowLimit h ≤ pto n :=
  rowLimit_le_pto_of_diagonal_proofs (fun t => diagonalProofOfRootCharts (supply t))

private theorem arith_before_subst {B F B' F' : SortContext sig}
    (a : Formula sig B F) (s : Substitution sig B F B' F') (h : Arithmetic (a.substitute s)) :
    Arithmetic a := by
  cases s with
  | id => exact h
  | map b f =>
    change Arithmetic (Formula.substituteMapped b f a) at h
    induction a generalizing B' F' with
    | truth | falsum | rel | equal => exact h
    | neg _ ih => exact ih _ _ h
    | imp _ _ l r | iff _ _ l r | disj _ _ l r | conj _ _ l r =>
      exact ⟨l _ _ h.1,r _ _ h.2⟩
    | forallE _ _ ih | existsE _ _ ih => exact ⟨h.1,ih _ _ h.2⟩

private theorem original_unary (p : Unary) (x : NT B F)
    (h : Arithmetic (CertifiedPresentation.at₁ p x)) : Arithmetic p := by
  unfold CertifiedPresentation.at₁ at h
  exact arith_before_subst _ _ h

private theorem original_binary (p : Binary) (x y : NT B F) (h : Arithmetic (at₂ p x y)) :
    Arithmetic p := by
  unfold at₂ at h
  exact arith_before_subst _ _ h

theorem canonicalCandidateArith (h : Nat) :
    Arithmetic (CertifiedPresentation.canonical (candidate (tables h))) := by
  have full := CertifiedPresentation.Raw.arithmetic h
  have active := original_unary (rowActive h) _ (show Arithmetic (asActive (rowActive h)) from full.1.1)
  exact original_binary _ _ _ active.2.2

private theorem candidateArith (h : Nat) : Arithmetic (candidate (tables h)) :=
  original_binary _ _ _ (canonicalCandidateArith h).1

/-- The graph formulas used in the upstream certificate tables have an
explicit standard correctness theorem. A standard root must retain its
prescribed width in the models used for finite-chain initialization. This
arithmetic sentence states exactly that root-specific requirement. -/
noncomputable def widthGuard (h t : Nat) : Sentence sig :=
  .forallE N <| .forallE N <|
    let w := bv (.there .here)
    let e := bv .here
    .imp (at₂ (candidate (tables h)) (cutNumeral (diagonalCode h t)) (DiagramColumns.pairAt w e))
      (.equal w (cutNumeral (t+1)))

theorem widthGuard_arithmetic (h t : Nat) : Arithmetic (widthGuard h t) :=
  ⟨rfl,rfl,arithmetic_subst _ _ (candidateArith h),rfl⟩

theorem widthGuard_read {M : Structure.{0,0,0,0} sig} (h t : Nat) :
    (widthGuard h t).TrueIn M ↔ ∀ w e : Num M,
      Rel (candidate (tables h)) (FormalEndpoint.number M (diagonalCode h t)) (DiagramColumns.pair w e) →
      w=FormalEndpoint.number M (t+1) := by
  change (widthGuard h t).satisfies _ ↔ _
  simp only [widthGuard,Formula.satisfies,at₂_read,cutNumeral_model]
  rfl

theorem widthGuard_standard (h t : Nat) : (widthGuard h t).TrueIn fullModel := by
  apply (widthGuard_read h t).mpr
  have numeral (i : Nat) : FormalEndpoint.number fullModel i = i := by
    induction i with | zero => rfl | succ i ih => exact congrArg Nat.succ ih
  intro w e yes
  rw [numeral] at yes ⊢
  obtain ⟨f,eq,_⟩ := (CertifiedPresentation.Raw.candidate_standard (tables h) _ _).mp yes
  have width := (DiagramPairing.injective fullModel_models eq).1
  change w = (YesMetaZFC.BMS.ConstructibleBridge.ArithmeticPresentation.decode_l
    (diagonalCode h t)).val.raw.length at width
  rw [diagonalCode,YesMetaZFC.BMS.ConstructibleBridge.ArithmeticPresentation.decode_code_l] at width
  exact width.trans (by simpa only [diagonal,YesMetaZFC.BMS.SeedExpansion.expand_l] using
    YesMetaZFC.BMS.SeedExpansion.length_l h t)

/-- Under the literal guard *every* candidate assignment at the public root
has the correct width and a forward mask. This conclusion holds for each
Henkin model and each possible candidate, including nonstandard ones. -/
theorem fixedWidthCandidate {M : Structure.{0,0,0,0} sig} {h t : Nat} {d : Num M}
    (guard : (widthGuard h t).TrueIn M)
    (yes : Rel (candidate (tables h)) (FormalEndpoint.number M (diagonalCode h t)) d) :
    let w := FormalEndpoint.number M (t+1)
    ∃ e, d=DiagramColumns.pair w e ∧ CertificateRank.Forward (FormalEndpoint.number M h) w e := by
  obtain ⟨w,e,eq,forward⟩ := CertifiedPresentation.Raw.candidate_forward _ yes
  have size := (widthGuard_read h t).mp guard w e (eq ▸ yes)
  exact ⟨e,size ▸ eq,size ▸ forward⟩

def guardFormula (s : Sentence sig) (r : Binary) : Binary :=
  .conj (s.substitute (show Substitution sig [] [] [] [N,N] from
    .map (fun v => nomatch v) (fun v => nomatch v))) r

theorem guard_read {M : Structure.{0,0,0,0} sig} (s : Sentence sig) (r : Binary) (i j : Num M) :
    Rel (guardFormula s r) i j ↔ s.TrueIn M ∧ Rel r i j := by
  change (guardFormula s r).satisfies _ ↔ _
  simp only [guardFormula,Formula.satisfies,Formula.satisfies_substitute]
  apply and_congr_left
  intro _
  apply Iff.of_eq
  apply congrArg (fun e => s.satisfies e)
  apply Env.ext <;> intro k v <;> cases v

noncomputable def guardedProof {n} (s : Sentence sig) (r : Binary)
    (entails : ∀ M : Structure.{0,0,0,0} sig, Theory.Models M (theory n) → s.TrueIn M → (sentence r).TrueIn M) :
    HilbertDerivation (theory n) [] (sentence (guardFormula s r)) := fragmentDerive (by
  intro M hM
  apply (Item1CounterexampleSource.satisfies_iff_minimumSentence language.toMembership _ M).mp
  apply (Item1CounterexampleSource.satisfies_iff_minimal language.toMembership _ M).mpr
  intro P occupied
  by_cases hs : s.TrueIn M
  · have min := (Item1CounterexampleSource.satisfies_iff_minimal language.toMembership _ M).mp
      ((Item1CounterexampleSource.satisfies_iff_minimumSentence language.toMembership _ M).mpr (entails M hM hs))
    obtain ⟨i,hi,least⟩ := min _ occupied
    exact ⟨i,hi,fun j ji => least j ((guard_read s r j i).mp ji).2⟩
  · obtain ⟨i,hi⟩ := occupied
    exact ⟨i,hi,fun j ji _ => hs ((guard_read s r j i).mp ji).1⟩)

private theorem cut_standard_trans (p : Presentation) (c : Nat) {x y z} :
    CutLT p.lt c x y → CutLT p.lt c y z → CutLT p.lt c x z := by
  intro xy yz
  by_cases hx : p.lt x c <;> by_cases hy : p.lt y c <;> by_cases hz : p.lt z c <;>
    simp [CutLT,hx,hy,hz] at xy yz ⊢
  · exact p.transitive xy yz
  · exact xy.trans yz

private theorem cut_standard_total (p : Presentation) (c x y) :
    x=y ∨ CutLT p.lt c x y ∨ CutLT p.lt c y x := by
  by_cases hx : p.lt x c <;> by_cases hy : p.lt y c <;> simp [CutLT,hx,hy]
  · exact p.comparable x y
  · omega

theorem guardedCut_standard (p : Presentation) (c : Nat) (s : Sentence sig) (hs : s.TrueIn fullModel)
    (i j : Nat) : interprets (guardFormula s (cutFormula p.formula c)) i j ↔ CutLT p.lt c i j := by
  exact (guard_read (M:=fullModel) _ _ _ _).trans ((and_iff_right hs).trans (cutFormula_read _ _ _ _))

noncomputable def guardedCutPresentation {n} (p : Presentation) (c : Nat) (s : Sentence sig)
    (ar : Arithmetic s) (trueAtStd : s.TrueIn fullModel) (entails : ∀ M : Structure.{0,0,0,0} sig,
      Theory.Models M (theory n) → s.TrueIn M → (sentence (cutFormula p.formula c)).TrueIn M) :
    FragmentPresentation n where
  formula := guardFormula s (cutFormula p.formula c)
  arithmetic := ⟨arithmetic_subst _ _ ar,cutFormula_arithmetic _ _ p.arithmetic⟩
  recursive := (cutLT_computable _ p.recursive c).of_eq (fun _ => (guardedCut_standard p c s trueAtStd _ _).symm)
  transitive := fun ab bc => (guardedCut_standard p c s trueAtStd _ _).mpr
    (cut_standard_trans p c ((guardedCut_standard _ _ _ trueAtStd _ _).mp ab)
      ((guardedCut_standard _ _ _ trueAtStd _ _).mp bc))
  comparable := fun x y => (cut_standard_total p c x y).imp_right
    (Or.imp (guardedCut_standard p c s trueAtStd _ _).mpr (guardedCut_standard p c s trueAtStd _ _).mpr)
  derivation := mapDerivation (theory_sub_z2 _) (guardedProof _ _ entails)
  proof := guardedProof _ _ entails

open YesMetaZFC.BMS StabilityFrame
open ConstructibleBridge.ArithmeticPresentation (code_l decode_code_l norm_code_l)

local instance : IsWellOrder GeneratedArray GeneratedStrictDescent where
  wf := bm4WellOrdered.wellFounded
  trichotomous x y f g := (bm4WellOrdered.trichotomy x y).resolve_right (fun s => s.elim f g)

private theorem sourceCodeLess {h : Nat} {a b : GeneratedArray}
    (ha : HeightDescent.height_l a.val ≤ h) (hb : HeightDescent.height_l b.val ≤ h)
    (ab : GeneratedStrictDescent a b) : (fixedHeightPresentation h).lt (code_l a) (code_l b) := by
  apply (CertifiedPresentation.Raw.standard _ _ _).mpr
  apply Or.inr; apply Or.inr
  simpa only [Comparison.Active,decode_code_l,norm_code_l,true_and,eq_self] using And.intro ha (And.intro hb ab)

/-- A true arithmetic guard on a whole diagonal cut preserves its required
standard order type, although it may empty the comparison in other models. -/
theorem diagonalRank_lt_guardedCutType {n h t : Nat} (g : Sentence sig) (ag : Arithmetic g)
    (hg : g.TrueIn fullModel) (entails : ∀ M : Structure.{0,0,0,0} sig,
      Theory.Models M (theory n) → g.TrueIn M → (sentence (diagonalFormula h t)).TrueIn M) :
    matrixRank (diagonal h t) < Ordinal.type
      (guardedCutPresentation (fixedHeightPresentation h) (diagonalCode h t) g ag hg entails).toPresentation.lt := by
  let p := fixedHeightPresentation h
  let c := diagonalCode h t
  let f := guardedCutPresentation p c g ag hg entails
  have read (i j : Nat) : f.toPresentation.lt i j ↔ CutLT p.lt c i j := guardedCut_standard p c g hg i j
  have notc : ¬p.lt c c := p.wellFounded.irrefl.irrefl _
  have bounded : matrixRank (diagonal h t) ≤ Ordinal.typein f.toPresentation.lt c := by
    unfold matrixRank
    rw [← Ordinal.type_subrel,← Ordinal.type_subrel]
    apply Ordinal.type_le_iff'.mpr
    let A := {a : GeneratedArray // GeneratedStrictDescent a (diagonal h t)}
    have height (a : A) : HeightDescent.height_l a.val.val ≤ h := by
      have keep := (rows_iff_below_seed h a.val).mpr (a.property.trans
        ((rows_iff_below_seed h _).mp (diagonal_height h t)))
      exact keep
    have mem (a : A) : p.lt (code_l a.val) c := sourceCodeLess (height a) (diagonal_height h t) a.property
    let inject (a : A) : {i : Nat // f.toPresentation.lt i c} :=
      ⟨code_l a.val,(read _ _).mpr (.inr (.inl ⟨mem a,notc⟩))⟩
    refine ⟨RelEmbedding.ofMonotone inject (fun a b step => ?_)⟩
    exact (read _ _).mpr (.inl ⟨mem a,mem b,sourceCodeLess (height a) (height b) step⟩)
  exact bounded.trans_lt (Ordinal.typein_lt_type _ _)

theorem diagonalRank_lt_of_guard {n h t : Nat} (g : Sentence sig) (ag : Arithmetic g)
    (hg : g.TrueIn fullModel) (entails : ∀ M : Structure.{0,0,0,0} sig,
      Theory.Models M (theory n) → g.TrueIn M → (sentence (diagonalFormula h t)).TrueIn M) :
    matrixRank (diagonal h t) < pto n :=
  (diagonalRank_lt_guardedCutType g ag hg entails).trans_le (presentation_le_pto _)

/-- Existence of a true arithmetic guard that suffices for this
particular diagonal in every Henkin model of the fragment. -/
def GuardedDiagonal (n h t : ℕ) : Prop :=
  ∃ g : Sentence sig, Arithmetic g ∧ g.TrueIn fullModel ∧
    ∀ M : Structure.{0,0,0,0} sig, Theory.Models M (theory n) → g.TrueIn M →
      (sentence (diagonalFormula h t)).TrueIn M

theorem GuardedDiagonal.strict {n h t : ℕ} (p : GuardedDiagonal n h t) :
    matrixRank (diagonal h t) < pto n := by
  obtain ⟨g,ag,hg,e⟩ := p
  exact diagonalRank_lt_of_guard g ag hg e

theorem rowLimit_le_pto_of_widthGuardedCharts {n h : Nat}
    (supply : ∀ t (M : Structure.{0,0,0,0} sig), Theory.Models M (theory n) →
      (widthGuard h t).TrueIn M → RootChart (h:=h) (t:=t) M) : rowLimit h ≤ pto n := by
  rw [rowLimit_eq_iSup_diagonal]
  apply Ordinal.iSup_le
  intro t
  apply Order.succ_le_iff.mpr
  apply diagonalRank_lt_of_guard (widthGuard h t) (widthGuard_arithmetic h t) (widthGuard_standard h t)
  exact fun M hM f => cutMinimumFromRoot hM (rowActive h) (rowStep h) (diagonalCode h t)
    (CertifiedPresentation.Raw.arithmetic h) (supply t M hM f)

def numericalDiagramFacts : Sentence sig :=
  .conj (.forallE N (.forallE N <|
    let i := bv (.there .here)
    let j := bv .here
    .disj (DiagramColumns.belowAt i j) (.disj (.equal i j) (DiagramColumns.belowAt j i))))
    (.forallE N (.forallE N (.forallE N (.forallE N <|
      let i := bv (.there (.there (.there .here)))
      let j := bv (.there (.there .here))
      let k := bv (.there .here)
      let l := bv .here
      .imp (.equal (DiagramColumns.pairAt i j) (DiagramColumns.pairAt k l))
        (.conj (.equal i k) (.equal j l))))))

def Facts (M : Structure.{0,0,0,0} sig) :=
  (∀ i j : Num M, below i j ∨ i=j ∨ below j i) ∧
  ∀ i j k l : Num M, DiagramColumns.pair i j = DiagramColumns.pair k l → i=k ∧ j=l

theorem facts_read (M : Structure.{0,0,0,0} sig) : numericalDiagramFacts.TrueIn M ↔ Facts M := by
  change numericalDiagramFacts.satisfies _ ↔ _
  simp only [numericalDiagramFacts,Formula.satisfies,DiagramColumns.below_read]
  rfl

theorem facts_std : numericalDiagramFacts.TrueIn fullModel :=
  (facts_read _).mpr ⟨DiagramPairing.below_trichotomy fullModel_models,
    fun _ _ _ _ eq => DiagramPairing.injective fullModel_models eq⟩

theorem facts_arith : Arithmetic numericalDiagramFacts :=
  ⟨⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def pullbackFormula (r : Binary) : OpenFormula sig [N,S] :=
  .existsE N <| .existsE N <| .existsE N <|
    let x := bv (.there (.there .here))
    let a := bv (.there .here)
    let d := bv .here
    .conj (.equal (DiagramColumns.pairAt x a) (fv .here))
      (.conj (at₂ r x d) (columnAt (.fvar (.there .here)) d a))

private theorem fragmentPullback {M : Structure.{0,0,0,0} sig} {n} (hM : Theory.Models M (theory n))
    (facts : Facts M) (r : Binary) (ar : Arithmetic r) (D : Real M) :
    ∃ G : Real M, ∀ x a, column G x a ↔ ∃ d, Rel r x d ∧ column D d a := by
  have ok : ArithMatrix (pullbackFormula r) :=
    ⟨rfl,rfl,rfl,rfl,arithmeticWithParameters _ (arithmetic_subst _ _ ar),trivial⟩
  obtain ⟨G,hG⟩ := DiagramColumns.comprehension_read _ (hM _ (.comprehension _ (.matrix ok)))
    ((Env.empty (M := M)).pushFree (sort := S) D)
  refine ⟨G,fun x a => (hG (DiagramColumns.pair x a)).trans ?_⟩
  simp only [pullbackFormula,Formula.satisfies,at₂_read,DiagramColumns.column_read]
  change (∃ i b d, DiagramColumns.pair i b = DiagramColumns.pair x a ∧ Rel r i d ∧ column D d b) ↔ _
  constructor
  · rintro ⟨i,b,d,eq,good,db⟩
    obtain ⟨rfl,rfl⟩ := facts.2 _ _ _ _ eq
    exact ⟨d,good,db⟩
  · rintro ⟨d,good,db⟩
    exact ⟨x,a,d,rfl,good,db⟩

/-- The chart-side obligation separated from matrix code graphs. Its
initialization quantifies over forward masks of exactly the standard width
t+1. The edge condition is on Goucher's literal accepted certificate
checker, including certificates of nonstandard length. -/
def FixedWidthDiagramChart (h t : Nat) (M : Structure.{0,0,0,0} sig) : Prop :=
  let w := FormalEndpoint.number M (t+1)
  let rows := FormalEndpoint.number M h
  ∃ (W : Code M) (D : Real M), IsWellOrder W ∧
    (∀ e, CertificateRank.Forward rows w e → ∃ b, member b W.field ∧ column D (DiagramColumns.pair w e) b) ∧
    DiagramRanking.Decreases W (Rel (checker h)) D

theorem fixedDiagramToRoot {M : Structure.{0,0,0,0} sig} {n h t : Nat}
    (hM : Theory.Models M (theory n)) (facts : Facts M) (guard : (widthGuard h t).TrueIn M)
    (chart : FixedWidthDiagramChart h t M) : RootChart (h:=h) (t:=t) M := by
  intro rootActive
  obtain ⟨W,D,wo,init,drop⟩ := chart
  let can := CertifiedPresentation.canonical (candidate (tables h))
  have full := CertifiedPresentation.Raw.arithmetic h
  have active := original_unary (rowActive h) _ (show Arithmetic (asActive (rowActive h)) from full.1.1)
  have canAr : Arithmetic can := original_binary can _ _ active.2.2
  obtain ⟨G,hG⟩ := fragmentPullback hM facts can canAr D
  obtain ⟨_,d,cd⟩ := (CertifiedPresentation.guardedActive_read _ _ _).mp rootActive
  obtain ⟨e,eq,fw⟩ := fixedWidthCandidate guard ((CertifiedPresentation.canonical_read _ _ _).mp cd).1
  obtain ⟨a,af,da⟩ := init e fw
  refine ⟨W,G,a,wo,af,(hG _ _).mpr ⟨d,cd,eq ▸ da⟩,?_⟩
  intro x b bf xb y step
  obtain ⟨d,dx,db⟩ := (hG _ _).mp xb
  obtain ⟨_,dy,alt,yd,xa,checked⟩ := (CertifiedPresentation.guardedStep_read _ _ _ _ _).mp step
  have same : d=alt := by
    have u := (CertifiedPresentation.canonical_read _ _ _).mp dx
    have v := (CertifiedPresentation.canonical_read _ _ _).mp xa
    rcases facts.1 d alt with low | eq | high
    · exact (v.2 d low u.1).elim
    · exact eq
    · exact (u.2 alt high v.1).elim
  obtain ⟨b',lt,dyb⟩ := drop d b bf db dy (same ▸ checked)
  exact ⟨b',lt,(hG _ _).mpr ⟨dy,yd,dyb⟩⟩

/-- An obligation with an actual fixed width at the object level, for
every row height. Its source is chart copying and finite-chain
initialization, with no remaining code-correctness requirement. -/
theorem rowLimit_le_pto_of_guardedFixedWidthCharts {n h : Nat} (extra : Nat → Sentence sig)
    (arith : ∀ t, Arithmetic (extra t)) (standard : ∀ t, (extra t).TrueIn fullModel)
    (supply : ∀ t (M : Structure.{0,0,0,0} sig), Theory.Models M (theory n) → Facts M → (extra t).TrueIn M →
      FixedWidthDiagramChart h t M) : rowLimit h ≤ pto n := by
  rw [rowLimit_eq_iSup_diagonal]
  apply Ordinal.iSup_le
  intro t
  apply Order.succ_le_iff.mpr
  let g : Sentence sig := .conj numericalDiagramFacts (.conj (widthGuard h t) (extra t))
  apply diagonalRank_lt_of_guard g ⟨facts_arith,widthGuard_arithmetic h t,arith t⟩ ⟨facts_std,widthGuard_standard h t,standard t⟩
  intro M hM truth
  obtain ⟨facts,guard,more⟩ := truth
  have numeric := (facts_read _).mp facts
  exact cutMinimumFromRoot hM (rowActive h) (rowStep h) (diagonalCode h t)
    (CertifiedPresentation.Raw.arithmetic h) (fixedDiagramToRoot hM numeric guard (supply t M hM numeric more))

theorem rowLimit_le_pto_of_fixedWidthDiagramCharts {n h : Nat}
    (supply : ∀ t (M : Structure.{0,0,0,0} sig), Theory.Models M (theory n) →
      FixedWidthDiagramChart h t M) : rowLimit h ≤ pto n :=
  rowLimit_le_pto_of_guardedFixedWidthCharts (fun _ => .truth) (fun _ => trivial) (fun _ => trivial)
    (fun t M hM _ _ => supply t M hM)

/-- Goucher's internally coded charts satisfy this finite-width interface
in every full Z₂ model. The quantified row parameter of the certificate
transfer is the model's own numeral. -/
theorem fixedWidthDiagramChart_z2 (h t : Nat) (M : Structure.{0,0,0,0} sig)
    (hM : Theory.Models M Z2) : FixedWidthDiagramChart h t M := by
  obtain ⟨W,o,E,cap,wo,ord,rows,seed⟩ := CertificateRank.initial hM h
  obtain ⟨D,rank⟩ := CertificateRank.rankGraph hM W E (FormalEndpoint.number M h)
  refine ⟨W,D,wo,?_,?_⟩
  · intro e fw
    obtain ⟨f,rep⟩ := seed (FormalEndpoint.number M (t+1)) e fw
    exact ⟨cap,rep.inField,(rank _ _).mpr ⟨_,e,f,rfl,rep⟩⟩
  · intro x a _ xa y checked
    obtain ⟨w,e,f,rfl,rep⟩ := (rank x a).mp xa
    obtain ⟨w',e',u,v,rfl,eq,accepted⟩ := (CertifiedPresentation.Raw.checker_read h y _).mp checked
    obtain ⟨rfl,rfl⟩ := DiagramPairing.injective hM eq
    obtain ⟨b,f',lt,rep'⟩ := CertificateTraceSound.transfer hM wo ord rows rep accepted
    exact ⟨b,lt,(rank _ _).mpr ⟨u,v,f',rfl,rep'⟩⟩

private abbrev liftN {B F : SortContext sig} {s} (v : Term sig B F s) := v.weakenBound N
private abbrev v0 {B F : SortContext sig} : NT (N::B) F := bv .here
private abbrev v1 {B F : SortContext sig} : NT (N::N::B) F := bv (.there .here)
private abbrev v2 {B F : SortContext sig} : NT (N::N::N::B) F := bv (.there (.there .here))
private abbrev v3 {B F : SortContext sig} : NT (N::N::N::N::B) F := bv (.there (.there (.there .here)))
private abbrev SetTerm := DiagramFormula.ST

private def forwardAt (h t : Nat) (e : NT B F) : Formula sig B F :=
  .forallE N <| .forallE N <| .forallE N <|
    .imp (DiagramColumns.belowAt v2 (cutNumeral h))
      (.imp (DiagramColumns.belowAt v1 (cutNumeral (t+1))) <|
       .imp (DiagramColumns.belowAt v0 (cutNumeral (t+1))) <|
       .imp (CertificateSyntax.markAt (liftN (liftN (liftN e))) v2 v1 v0) (DiagramColumns.belowAt v1 v0))

private theorem forward_read {M : Structure.{0,0,0,0} sig} (h t : Nat) (e : NT B F) (η : Env M B F) :
    (forwardAt h t e).satisfies η ↔ CertificateRank.Forward (FormalEndpoint.number M h)
      (FormalEndpoint.number M (t+1)) (e.eval η) := by
  simp only [forwardAt,Formula.satisfies,DiagramColumns.below_read,cutNumeral_model,
    CertificateSyntax.mark_read,liftN,Term.eval_weakenBound]
  rfl

private def initializeAt (h t : Nat) (f d : SetTerm B F) : Formula sig B F :=
  .forallE N <| .imp (forwardAt h t v0) (.existsE N <|
    .conj (mm v0 (liftN (liftN f))) (columnAt (liftN (liftN d)) (DiagramColumns.pairAt (cutNumeral (t+1)) v1) v0))

private def decreasesAt (h : Nat) (f o d : SetTerm B F) : Formula sig B F :=
  .forallE N <| .forallE N <| .imp (mm v0 (liftN (liftN f))) <|
    .imp (columnAt (liftN (liftN d)) v1 v0) <| .forallE N <| .imp (at₂ (checker h) v0 v2) <| .existsE N <|
    .conj (OrdinalChart.ltAt (liftN (liftN (liftN (liftN f)))) (liftN (liftN (liftN (liftN o)))) v0 v2)
      (columnAt (liftN (liftN (liftN (liftN d)))) v1 v0)

private def minimumFor (f o p : SetTerm B F) : Formula sig B F :=
  .imp (.existsE N (.conj (mm v0 (liftN f)) (mm v0 (liftN p)))) (.existsE N <|
    .conj (mm v0 (liftN f)) <| .conj (mm v0 (liftN p)) <| .forallE N <|
    .imp (OrdinalChart.ltAt (liftN (liftN f)) (liftN (liftN o)) v0 v1) (.neg (mm v0 (liftN (liftN p)))))

private def linearAt (f o : SetTerm B F) : Formula sig B F :=
  let f1 := liftN f
  let o1 := liftN o
  let f2 := liftN f1
  let o2 := liftN o1
  let f3 := liftN f2
  let o3 := liftN o2
  .conj (.forallE N (.neg (OrdinalChart.ltAt f1 o1 v0 v0))) <|
    .conj (.forallE N (.forallE N (.forallE N (.imp (OrdinalChart.ltAt f3 o3 v2 v1)
      (.imp (OrdinalChart.ltAt f3 o3 v1 v0) (OrdinalChart.ltAt f3 o3 v2 v0)))))) <|
    .forallE N (.forallE N (.imp (mm v1 f2) (.imp (mm v0 f2)
      (.disj (.equal v1 v0) (.disj (OrdinalChart.ltAt f2 o2 v1 v0) (OrdinalChart.ltAt f2 o2 v0 v1))))))

private def finiteChartMatrix (h t : Nat) (f o d p : SetTerm B F) : Formula sig B F :=
  .conj (linearAt f o) (.conj (minimumFor f o p) (.conj (initializeAt h t f d) (decreasesAt h f o d)))

/-- One literal Σ¹₂ sentence at each fixed height and standard diagonal.
The existential variables are the field, relation and ranking real. The
universal variable tests minimality of the represented label order. -/
noncomputable def finiteChartSentence (h t : Nat) : Sentence sig :=
  .existsE S <| .existsE S <| .existsE S <| .forallE S <|
    finiteChartMatrix h t (.bvar (.there (.there (.there .here)))) (.bvar (.there (.there .here)))
      (.bvar (.there .here)) (.bvar .here)

private def SingleMinimum {M : Structure.{0,0,0,0} sig} (W : Code M) (p : Real M) : Prop :=
  (∃ x, member x W.field ∧ member x p) →
    ∃ x, member x W.field ∧ member x p ∧ ∀ y, W.lt y x → ¬member y p

private def LinearCoded {M : Structure.{0,0,0,0} sig} (W : Code M) : Prop :=
  (∀ x, ¬W.lt x x) ∧ (∀ x y z, W.lt x y → W.lt y z → W.lt x z) ∧
  ∀ x y, member x W.field → member y W.field → x=y ∨ W.lt x y ∨ W.lt y x

private theorem chartMatrix_read {M : Structure.{0,0,0,0} sig} (h t : Nat) (f o d p : SetTerm B F) (η : Env M B F) :
    let W : Code M := ⟨f.eval η,o.eval η⟩
    let width := FormalEndpoint.number M (t+1)
    (finiteChartMatrix h t f o d p).satisfies η ↔
      LinearCoded W ∧ SingleMinimum W (p.eval η) ∧
      (∀ e, CertificateRank.Forward (FormalEndpoint.number M h) width e →
        ∃ b, member b W.field ∧ column (d.eval η) (DiagramColumns.pair width e) b) ∧
      DiagramRanking.Decreases W (Rel (checker h)) (d.eval η) := by
  have pairRead {B' F'} (x y : NT B' F') (v : Env M B' F') :
      (DiagramColumns.pairAt x y).eval v = DiagramColumns.pair (x.eval v) (y.eval v) := rfl
  simp only [finiteChartMatrix,linearAt,minimumFor,initializeAt,decreasesAt,Formula.satisfies,
    OrdinalChart.lt_read,DiagramColumns.column_read,forward_read,at₂_read,pairRead,cutNumeral_model,
    Arguments.eval,liftN,Term.eval_weakenBound]
  rfl

theorem finiteChartSentence_read (h t : Nat) (M : Structure.{0,0,0,0} sig) :
    (finiteChartSentence h t).TrueIn M ↔ FixedWidthDiagramChart h t M := by
  change (finiteChartSentence h t).satisfies _ ↔ _
  simp only [finiteChartSentence,Formula.satisfies,chartMatrix_read]
  constructor
  · rintro ⟨f,o,d,test⟩
    obtain ⟨lin,_,ini,drop⟩ := test f
    exact ⟨⟨f,o⟩,d,⟨lin.1,fun {x y z} => lin.2.1 x y z,lin.2.2,fun p => (test p).2.1⟩,ini,drop⟩
  · rintro ⟨w,d,wo,ini,drop⟩
    exact ⟨w.field,w.order,d,fun p =>
      ⟨⟨wo.irrefl,fun _ _ _ => wo.trans,wo.compare⟩,wo.minimum p,ini,drop⟩⟩

private theorem checkerArith (h : Nat) : Arithmetic (checker h) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,CertificateSyntax.accepted_arithmetic ..⟩

private theorem finiteChartMatrix_arith (h t : Nat) (f o d p : SetTerm B F) :
    ArithMatrix (finiteChartMatrix h t f o d p) := by
  have marked {B' F'} (e k i j : NT B' F') : ArithMatrix (CertificateSyntax.markAt e k i j) :=
    arithmeticWithParameters _ (CertificateSyntax.beta_arithmetic ..)
  have edge {B' F'} (x y : NT B' F') : ArithMatrix (at₂ (checker h) x y) :=
    arithmeticWithParameters _ (arithmetic_subst _ _ (checkerArith h))
  have prec {B' F'} (f o : SetTerm B' F') (x y : NT B' F') : ArithMatrix (OrdinalChart.ltAt f o x y) :=
    ⟨trivial,trivial,trivial⟩
  have less {B' F'} (x y : NT B' F') : ArithMatrix (DiagramColumns.belowAt x y) := ⟨rfl,rfl⟩
  have lin : ArithMatrix (linearAt f o) :=
    ⟨⟨rfl,prec ..⟩,⟨rfl,rfl,rfl,prec ..,prec ..,prec ..⟩,rfl,rfl,trivial,trivial,rfl,prec ..,prec ..⟩
  have min : ArithMatrix (minimumFor f o p) :=
    ⟨⟨rfl,trivial,trivial⟩,rfl,trivial,trivial,rfl,prec ..,trivial⟩
  have fw {B' F'} (e : NT B' F') : ArithMatrix (forwardAt h t e) :=
    ⟨rfl,rfl,rfl,less ..,less ..,less ..,marked ..,less ..⟩
  have ini : ArithMatrix (initializeAt h t f d) := ⟨rfl,fw _,rfl,trivial,trivial⟩
  have drops : ArithMatrix (decreasesAt h f o d) := ⟨rfl,rfl,trivial,trivial,rfl,edge ..,rfl,prec ..,trivial⟩
  exact ⟨lin,min,ini,drops⟩

theorem finiteChartSentence_sigma12 (h t : Nat) : Prefix false 2 (finiteChartSentence h t) :=
  .ex (.ex (.ex (.next (.all (.matrix (finiteChartMatrix_arith ..))))))

/-- The condition on the three witnesses of a chart. -/
noncomputable def finiteChartTail (h t : Nat) : Formula sig [S,S,S] [] :=
  .forallE S <| finiteChartMatrix h t
    (.bvar (.there (.there (.there .here)))) (.bvar (.there (.there .here))) (.bvar (.there .here)) (.bvar .here)

theorem finiteChartTail_pi11 (h t : Nat) : Prefix true 1 (finiteChartTail h t) :=
  .all (.matrix (finiteChartMatrix_arith ..))

theorem finiteChartWitnesses (h t : Nat) (M : Structure.{0,0,0,0} sig) :
    (finiteChartSentence h t).TrueIn M ↔ ∃ f o d : Real M, (finiteChartTail h t).satisfies
      ((((Env.empty (M := M)).pushBound (sort := S) f).pushBound (sort := S) o).pushBound (sort := S) d) := Iff.rfl

theorem rowLimit_le_pto_of_finiteChartDerivations {n h : Nat}
    (derivations : ∀ t, HilbertDerivation (theory n) [] (finiteChartSentence h t)) :
    rowLimit h ≤ pto n :=
  rowLimit_le_pto_of_fixedWidthDiagramCharts (fun t M hM =>
    (finiteChartSentence_read h t M).mp ((derivations t).sound hM Env.empty))

noncomputable def finiteChartDerivationZ2 (h t : Nat) : HilbertDerivation Z2 [] (finiteChartSentence h t) :=
  NativeCompleteness.derive (fun M hM => (finiteChartSentence_read _ _ _).mpr (fixedWidthDiagramChart_z2 h t M hM))

end BMSBounds

import FragmentLower

/-! The first incorrect line argument for Goucher's numerical copy
    certificates in the parameterized comprehension fragments. -/
namespace BMSBounds.FragmentTrace

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real below member zero succ)
open DiagramFormula (N S NT)
open CertificateSyntax (Beta Trace Seen Rule)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}

/-- Induct on the number sort of a Henkin model using a comprehension
    instance for the actual predicate. -/
theorem formula_induction (hM : Theory.Models M (theory n)) (φ : OpenFormula sig (N::F))
    (pref : Prefix true n φ) (η : Env M [] F) (P : Num M → Prop)
    (reads : ∀ x, φ.satisfies (η.pushFree (sort := N) x) ↔ P x)
    (base : P (zero M)) (step : ∀ x, P x → P (succ x)) : ∀ x, P x := by
  obtain ⟨G,h⟩ := DiagramColumns.comprehension_read φ (hM _ (.comprehension _ pref)) η
  have eq x := (h x).trans (reads x)
  have inductionSet : ∀ X : Real M, (member (zero M) X ∧ (∀ i, member i X → member (succ i) X)) →
      ∀ i, member i X := hM _ .induction
  exact fun x => (eq x).mp (inductionSet G ⟨(eq _).mpr base,fun i hi => (eq _).mpr (step i ((eq _).mp hi))⟩ x)

private abbrev fv {B F : SortContext sig} {s} (x : Variable F s) : Term sig B F s := .fvar x
private abbrev plus (a b : NT B F) : NT B F := Term.app (σ := sig) .add (.cons a (.cons b .nil))
private abbrev add (a b : Num M) : Num M := M.funcInterp .add (.cons a (.cons b .nil))

theorem below_trans (hM : Theory.Models M (theory n)) {a b c : Num M} (ab : below a b) (bc : below b c) :
    below a c := by
  let env := ((Env.empty (M := M)).pushFree (sort := N) a).pushFree (sort := N) b
  let φ : OpenFormula sig [N,N,N] := DiagramColumns.belowAt (fv (.there (.there .here)))
    (plus (fv (.there .here)) (fv .here))
  have az : ∀ a : Num M, add a (zero M) = a := hM _ .addZero
  have asu : ∀ a b : Num M, add a (succ b) = succ (add a b) := hM _ .addSucc
  obtain ⟨e,rfl⟩ := bc
  apply formula_induction hM φ (.matrix ⟨rfl,rfl⟩) env (fun x => below a (add b x))
    (fun x => DiagramColumns.below_read ..) _ _ (succ e)
  · simpa only [az] using ab
  · rintro x ⟨d,hd⟩
    exact ⟨succ d,(asu a (succ d)).trans ((congrArg succ hd).trans (asu b x).symm)⟩

private def badLine : OpenFormula sig [N,N,N,S] :=
  let i := fv (.here : Variable [N,N,N,S] N)
  let len := fv (.there .here : Variable [N,N,N,S] N)
  let trace := fv (.there (.there .here) : Variable [N,N,N,S] N)
  let truth := fv (.there (.there (.there .here)) : Variable [N,N,N,S] S)
  let v : NT [N] [N,N,N,S] := .bvar .here
  .conj (DiagramColumns.belowAt i len) (.existsE N
    (.conj (DiagramFormula.entry (trace.weakenBound N) (i.weakenBound N) v)
      (.neg (.rel () (.cons v (.cons (truth.weakenBound N) .nil))))))

/-- The trace length, proof code and line positions range over all model
    numbers. Only arithmetic comprehension with a set parameter is used. -/
theorem traceInduction (hM : Theory.Models M (theory n)) {h w e len p : Num M} (G : Real M)
    (trace : Trace h w e len p)
    (step : ∀ i item, (∀ v, Seen p i v → member v G) → Rule h w e (Seen p i) item → member item G) :
    ∀ item, Seen p len item → member item G := by
  let η := (((Env.empty (M := M)).pushFree (sort := S) G).pushFree (sort := N) p).pushFree (sort := N) len
  have ar : ArithMatrix badLine :=
    ⟨⟨rfl,rfl⟩,rfl,arithmeticWithParameters _ (CertificateSyntax.beta_arithmetic ..),trivial⟩
  obtain ⟨B,hB⟩ := DiagramColumns.comprehension_read badLine (hM _ (.comprehension _ (.matrix ar))) η
  have atLine i : member i B ↔ below i len ∧ ∃ v, Beta p i v ∧ ¬member v G := by
    apply (hB i).trans
    simp only [badLine,Formula.satisfies,DiagramColumns.below_read,DiagramFormula.entry_read,Term.eval_weakenBound]
    rfl
  rintro item ⟨j,jlen,hj⟩
  by_contra bad
  obtain ⟨i,hi,least⟩ := fragmentLeastNumber hM B ⟨j,(atLine _).mpr ⟨jlen,item,hj,bad⟩⟩
  obtain ⟨ilen,v,iv,falseAt⟩ := (atLine _).mp hi
  apply falseAt (step i v _ (trace i ilen v iv))
  rintro v' ⟨t,ti,tv⟩
  by_contra earlier
  exact least t ti ((atLine _).mpr ⟨below_trans hM ti ilen,v',tv,earlier⟩)

#print axioms traceInduction
end BMSBounds.FragmentTrace

import FragmentTrace
import HenkinGateGraphs

/-! Arithmetical recursion in an internally well-founded field.
    The partial histories are reals of the given Henkin model. -/
namespace BMSBounds.FragmentRecursion

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramFormula (N S NT ST)
open DiagramColumns (Num Real member)
open OrdinalChart (Code Minimum ltAt)
open DiagramRecursion (Partial Local evalRule)
variable {M : Structure.{0,0,0,0} sig}

private abbrev mem (x : NT B F) (p : ST B F) : Formula sig B F := .rel () (.cons x (.cons p .nil))
private abbrev fv {s B F} (i : Variable F s) : Term sig B F s := .fvar i
private abbrev bv {s B F} (i : Variable B s) : Term sig B F s := .bvar i

/-- One analytical comprehension instance, followed by an arithmetical
    complement, collects the numbers with an existential set witness. -/
theorem analytic (hM : Theory.Models M (theory (n+1))) (a : Formula sig [S] (N::F))
    (ha : ArithMatrix a) (η : Env M [] F) :
    ∃ U : Real M, ∀ t : Num M, member t U ↔ ∃ H : Real M, a.satisfies ((η.pushFree t).pushBound H) := by
  obtain ⟨C,hC⟩ := DiagramColumns.comprehension_read (.forallE S (.neg a))
    (hM _ (.comprehension _ (.all (.matrix ha)))) η
  let negBit : OpenFormula sig [N,S] := .neg (mem (fv .here) (fv (.there .here)))
  obtain ⟨U,hU⟩ := DiagramColumns.comprehension_read negBit (hM _ (.comprehension _ (.matrix trivial)))
    ((Env.empty (M := M)).pushFree (sort := S) C)
  refine ⟨U,fun t => (hU t).trans ?_⟩
  change ¬member t C ↔ _
  rw [hC]
  change (¬∀ H : Real M, ¬a.satisfies ((η.pushFree t).pushBound H)) ↔ _
  push Not
  rfl

private def env (A : Code M) (η : Env M [] F) :=
  (η.pushFree (sort := S) A.order).pushFree (sort := S) A.field

private def wiring (F : SortContext sig) : Substitution sig [] (N::S::F) [N,S] (N::S::S::F) :=
  .map (fun v => nomatch v) (fun v => match v with
    | .here => .bvar .here
    | .there .here => .bvar (.there .here)
    | .there (.there j) => .fvar (.there (.there (.there j))))

private def checks (φ : OpenFormula sig (N::S::F)) : Formula sig [S] (N::S::S::F) :=
  let x : NT [N,S] (N::S::S::F) := bv .here
  let t := fv (.here : Variable (N::S::S::F) N)
  let f := fv (.there .here : Variable (N::S::S::F) S)
  let o := fv (.there (.there .here) : Variable (N::S::S::F) S)
  .forallE N <| .imp (.disj (.equal x t) (ltAt f o x t))
    (.iff (mem x (bv (.there .here))) (φ.substitute (wiring F)))

private theorem checks_arith (φ : OpenFormula sig (N::S::F)) (a : ArithMatrix φ) :
    ArithMatrix (checks φ) :=
  ⟨rfl,⟨rfl,trivial,trivial,trivial⟩,trivial,HenkinGateGraphs.substitute_arith φ a _⟩

private theorem checks_read (φ : OpenFormula sig (N::S::F)) (A : Code M) (η : Env M [] F)
    (t : Num M) (H : Real M) :
    (checks φ).satisfies (((env A η).pushFree t).pushBound H) ↔ Partial A (evalRule φ η) t H := by
  apply forall_congr'
  intro x
  change (x=t ∨ A.lt x t → (member x H ↔ _)) ↔ (x=t ∨ A.lt x t → (member x H ↔ _))
  apply imp_congr_right; intro _
  apply iff_congr Iff.rfl
  rw [Formula.satisfies_substitute]
  apply Iff.of_eq
  apply congrArg φ.satisfies
  apply Env.ext
  · intro _ i; cases i
  · intro s i
    cases i with
    | here => rfl
    | there j => cases j with | here => rfl | there v => cases s <;> rfl

private def disagreement : OpenFormula sig [N,N,S,S,S,S] :=
  let x := fv (.here : Variable [N,N,S,S,S,S] N)
  let t := fv (.there .here : Variable [N,N,S,S,S,S] N)
  .conj (.disj (.equal x t) (ltAt (fv (.there (.there .here))) (fv (.there (.there (.there .here)))) x t))
    (.neg (.iff (mem x (fv (.there (.there (.there (.there .here))))))
      (mem x (fv (.there (.there (.there (.there (.there .here)))))))))

theorem agreement (hM : Theory.Models M (theory n)) {A : Code M} (minA : Minimum A)
    (tr : ∀ {a b c}, A.lt a b → A.lt b c → A.lt a c) {f : Num M → Real M → Prop} (locality : Local A f)
    {t : Num M} (tf : member t A.field) {H K : Real M} (left : Partial A f t H) (right : Partial A f t K) :
    ∀ x, x=t ∨ A.lt x t → (member x H ↔ member x K) := by
  let η := (((((Env.empty (M := M)).pushFree K).pushFree H).pushFree A.order).pushFree A.field).pushFree t
  obtain ⟨D,hD⟩ := DiagramColumns.comprehension_read disagreement
    (hM _ (.comprehension _ (.matrix ⟨⟨rfl,trivial,trivial,trivial⟩,trivial,trivial⟩))) η
  change ∀ x, member x D ↔ (x=t ∨ A.lt x t) ∧ ¬(member x H ↔ member x K) at hD
  intro x hx
  by_contra bad
  have xf := hx.elim (fun e => e ▸ tf) (fun l => l.1)
  obtain ⟨y,yf,yD,first⟩ := minA D ⟨x,xf,(hD _).mpr ⟨hx,bad⟩⟩
  obtain ⟨yt,diff⟩ := (hD _).mp yD
  apply diff ((left y yt).trans ((locality y yf H K _).trans (right y yt).symm))
  intro z zy
  by_contra earlier
  exact first z zy ((hD _).mpr ⟨.inr (yt.elim (fun e => e ▸ zy) (tr zy)),earlier⟩)

private theorem bit (hM : Theory.Models M (theory n)) (U : Real M) (t : Num M) (P : Prop) :
    ∃ K : Real M, (member t K ↔ P) ∧ ∀ x, x ≠ t → (member x K ↔ member x U) := by
  let η := ((Env.empty (M := M)).pushFree (sort := S) U).pushFree (sort := N) t
  let eqn : OpenFormula sig [N,N,S] := .equal (fv .here) (fv (.there .here))
  let prev : OpenFormula sig [N,N,S] := mem (fv .here) (fv (.there (.there .here)))
  by_cases h : P
  · obtain ⟨K,hK⟩ := DiagramColumns.comprehension_read (.disj eqn prev)
      (hM _ (.comprehension _ (.matrix ⟨rfl,trivial⟩))) η
    change ∀ x, member x K ↔ x=t ∨ member x U at hK
    exact ⟨K,⟨fun _ => h,fun _ => (hK _).mpr (.inl rfl)⟩,fun x ne => (hK x).trans (or_iff_right ne)⟩
  · obtain ⟨K,hK⟩ := DiagramColumns.comprehension_read (.conj (.neg eqn) prev)
      (hM _ (.comprehension _ (.matrix ⟨rfl,trivial⟩))) η
    change ∀ x, member x K ↔ x≠t ∧ member x U at hK
    exact ⟨K,⟨fun yes => (((hK _).mp yes).1 rfl).elim,fun yes => (h yes).elim⟩,
      fun x ne => (hK _).trans (and_iff_right ne)⟩

/-- One existential search forms the union of compatible partial histories.
    A least point lacking a partial history would extend that very union. -/
theorem history (hM : Theory.Models M (theory (n+1))) (A : Code M) (minA : Minimum A)
    (tr : ∀ {a b c}, A.lt a b → A.lt b c → A.lt a c) (irr : ∀ a, ¬A.lt a a)
    (φ : OpenFormula sig (N::S::F)) (ar : ArithMatrix φ) (η : Env M [] F)
    (loc : Local A (evalRule φ η)) :
    ∃ U : Real M, ∀ t, member t A.field → (member t U ↔ evalRule φ η t U) := by
  let f := evalRule φ η
  let visible : Formula sig [S] (N::S::S::F) := .conj (checks φ) (mem (fv .here) (bv .here))
  obtain ⟨U,hu⟩ := analytic hM visible ⟨checks_arith φ ar,trivial⟩ (env A η)
  have union x : member x U ↔ ∃ H, Partial A f x H ∧ member x H :=
    (hu x).trans (exists_congr fun H => and_congr (checks_read φ A η x H) Iff.rfl)
  have fixed t (tf : member t A.field) (solved : ∃ H, Partial A f t H) : member t U ↔ f t U := by
    obtain ⟨H,sol⟩ := solved
    have agrees x (xt : x=t ∨ A.lt x t) : member x U ↔ member x H := by
      have partialX : Partial A f x H := fun y yx => sol y (yx.elim
        (fun e => e ▸ xt) (fun yx' => .inr (xt.elim (fun e => e ▸ yx') (tr yx'))))
      have xf := xt.elim (fun e => e ▸ tf) (fun l => l.1)
      refine ⟨fun yes => ?_,fun yes => (union x).mpr ⟨H,partialX,yes⟩⟩
      obtain ⟨K,hK,xK⟩ := (union _).mp yes
      exact (agreement hM minA tr loc xf hK partialX x (.inl rfl)).mp xK
    exact (agrees t (.inl rfl)).trans ((sol t (.inl rfl)).trans (loc t tf H U (fun x h => (agrees x (.inr h)).symm)))
  obtain ⟨D,hD⟩ := DiagramColumns.comprehension_read (.forallE S (.neg (checks φ)))
    (hM _ (.comprehension _ (.all (.matrix (checks_arith φ ar))))) (env A η)
  have missing x : member x D ↔ ¬∃ H, Partial A f x H := by
    apply (hD x).trans
    change (∀ H : Real M, ¬(checks φ).satisfies _) ↔ _
    rw [not_exists]
    exact forall_congr' fun H => not_congr (checks_read φ A η x H)
  refine ⟨U,fun t tf => fixed t tf ?_⟩
  by_contra bad
  obtain ⟨p,pf,pD,least⟩ := minA D ⟨t,tf,(missing t).mpr bad⟩
  obtain ⟨K,kp,rest⟩ := bit hM U p (f p U)
  have preserves {x} (xp : A.lt x p) := rest x (fun eq => irr p (eq ▸ xp))
  apply (missing p).mp pD
  refine ⟨K,fun x xle => ?_⟩
  rcases xle with rfl | xp
  · exact kp.trans (loc x pf U K (fun _ zx => (preserves zx).symm))
  · have existsX := Classical.byContradiction (fun absent => least x xp ((missing x).mpr absent))
    exact (preserves xp).trans ((fixed x xp.1 existsX).trans (loc x xp.1 U K
      (fun _ zx => (preserves (tr zx xp)).symm)))

#print axioms history
end BMSBounds.FragmentRecursion

import FragmentPairing
import HenkinGateGraphs

/-! Exact-level coding of projectively definable numerical relations. -/
namespace BMSBounds.ProjectiveGraphs
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open Item1StructuralExample (SortName)
open DiagramFormula (N S NT)
open DiagramColumns (Num Real member column pair pairAt)
private abbrev Model := Structure.{0,0,0,0} sig
private abbrev Form (B F : SortContext sig) := Formula sig B F
variable {M : Model}

private def dual : Form B F → Form B F
  | .existsE .set a => .forallE S (dual a)
  | .forallE .set a => .existsE S (dual a)
  | a => .neg a

private theorem dual_ar (a : Form B F) (ar : ArithMatrix a) : ArithMatrix (dual a) := by
  cases a <;> try exact ar
  all_goals rename_i s a; cases s with | num => exact ar | set => cases ar.1

private theorem dual_prefix {a : Form B F} (pr : Prefix u k a) : Prefix (!u) k (dual a) := by
  induction pr with
  | matrix ar => exact .matrix (dual_ar _ ar)
  | all _ ih => exact .ex ih
  | ex _ ih => exact .all ih
  | next _ ih => exact .next ih
  | weaken _ ih => exact .weaken ih

private theorem dual_read (a : Form B F) (e : Env M B F) : (dual a).satisfies e ↔ ¬a.satisfies e := by
  induction a with
  | forallE s a ih | existsE s a ih =>
    cases s with
    | num => rfl
    | set => simp only [dual,Formula.satisfies,ih,not_forall,not_exists]
  | _ => rfl

theorem sigma (hM : Theory.Models M (theory k)) (a : OpenFormula sig (N::F)) (level : Prefix false k a)
    (η : Env M [] F) : ∃ Q : Real M, ∀ i, member i Q ↔ a.satisfies (η.pushFree (sort:=N) i) := by
  obtain ⟨D,d⟩ := DiagramColumns.comprehension_read _ (hM _ (.comprehension _ (dual_prefix level))) η
  let opp : OpenFormula sig [N,S] := .neg (.rel () (.cons (.fvar .here) (.cons (.fvar (.there .here)) .nil)))
  obtain ⟨Q,q⟩ := DiagramColumns.comprehension_read opp (hM _ (.comprehension _ (.matrix trivial)))
    ((Env.empty (M:=M)).pushFree (sort:=S) D)
  refine ⟨Q,fun i => (q i).trans ?_⟩
  change ¬member i D ↔ _
  rw [d,dual_read,not_not]

private def bind (B F : SortContext sig) : Substitution sig B (N::N::F) (N::N::B) (N::F) :=
  .map (fun v => .bvar (.there (.there v))) (fun v => match v with
    | .here => .bvar .here | .there .here => .bvar (.there .here) | .there (.there j) => .fvar (.there j))

private def matrix (a : Form B (N::N::F)) : Form B (N::F) := .existsE N <| .existsE N <|
  .conj (.equal (.fvar .here) (pairAt (.bvar (.there .here)) (.bvar .here))) (a.substitute (bind B F))

private def pack : Form B (N::N::F) → Form B (N::F)
  | .existsE .set a => .existsE S (pack a)
  | .forallE .set a => .forallE S (pack a)
  | a => matrix a

private theorem matrix_ar (a : Form B (N::N::F)) (ar : ArithMatrix a) : ArithMatrix (matrix a) :=
  ⟨rfl,rfl,rfl,HenkinGateGraphs.substitute_arith _ ar _⟩

private theorem pack_ar (a : Form B (N::N::F)) (ar : ArithMatrix a) : ArithMatrix (pack a) := by
  cases a with
  | forallE s a | existsE s a =>
    cases s with | num => simp only [pack]; apply matrix_ar; exact ar | set => cases ar.1
  | _ => simp only [pack]; apply matrix_ar; exact ar

private theorem pack_prefix' {a : Form B G} (pr : Prefix u k a) : ∀ {F} (eq : G=N::N::F), Prefix u k (pack (eq ▸ a)) := by
  induction pr with
  | matrix ar => rintro F rfl; exact .matrix (pack_ar _ ar)
  | all _ ih => rintro F rfl; simp only [pack]; exact .all (ih rfl)
  | ex _ ih => rintro F rfl; simp only [pack]; exact .ex (ih rfl)
  | next _ ih => rintro F rfl; exact .next (ih rfl)
  | weaken _ ih => rintro F rfl; exact .weaken (ih rfl)

private theorem matrix_read (hM : Theory.Models M (theory k)) (a : Form B (N::N::F)) (e : Env M B F) (i j : Num M) :
    (matrix a).satisfies (e.pushFree (sort:=N) (pair i j)) ↔ a.satisfies ((e.pushFree (sort:=N) i).pushFree (sort:=N) j) := by
  simp only [matrix,Formula.satisfies,Formula.satisfies_substitute]
  change (∃ x y : Num M, pair i j=pair x y ∧ _) ↔ _
  have read (x y : Num M) : a.satisfies ((((e.pushFree (sort:=N) (pair i j)).pushBound (sort:=N) x).pushBound (sort:=N) y).pullback (bind B F)) ↔
      a.satisfies ((e.pushFree (sort:=N) x).pushFree (sort:=N) y) := by
    apply Iff.of_eq; apply congrArg a.satisfies
    apply Env.ext
    · intro _ _; rfl
    · intro s v
      cases v with
      | here => rfl
      | there v => cases v with | here => rfl | there j => cases s <;> rfl
  constructor
  · rintro ⟨x,y,eq,ok⟩
    obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hM eq
    exact (read ..).mp ok
  · exact fun ok => ⟨i,j,rfl,(read ..).mpr ok⟩

private theorem pack_read (hM : Theory.Models M (theory k)) (a : Form B G) : ∀ {F} (same : G=N::N::F)
    (e : Env M B F) (i j : Num M), (pack (same ▸ a)).satisfies (e.pushFree (sort:=N) (pair i j)) ↔
      (same ▸ a : Form B (N::N::F)).satisfies ((e.pushFree (sort:=N) i).pushFree (sort:=N) j) := by
  induction a with
  | forallE s a ih | existsE s a ih =>
    rintro F rfl e i j
    cases s with
    | num => simp only [pack]; exact matrix_read hM _ _ _ _
    | set =>
      have each (X : Real M) := ih rfl (e.pushBound (sort:=S) X) i j
      simp only [pack,Formula.satisfies]
      first | exact forall_congr' each | exact exists_congr each
  | _ => rintro F rfl e i j; simp only [pack]; apply matrix_read hM

theorem binary (hM : Theory.Models M (theory k)) (a : OpenFormula sig (N::N::F)) (level : Prefix false k a)
    (e : Env M [] F) : ∃ Q : Real M, ∀ i j, column Q i j ↔ a.satisfies ((e.pushFree (sort:=N) i).pushFree (sort:=N) j) := by
  obtain ⟨Q,q⟩ := sigma hM _ (pack_prefix' level rfl) e
  exact ⟨Q,fun i j => (q (pair i j)).trans (pack_read hM _ rfl _ _ _)⟩


private def conjoin (a d : Form B F) : Form B F :=
  match a with
  | .forallE .set b => .forallE S (conjoin b (d.weakenBound S))
  | .existsE .set b => .existsE S (conjoin b (d.weakenBound S))
  | other => .conj other d

private theorem conjoin_ar (a d : Form B F) (ar : ArithMatrix a) (dr : ArithMatrix d) : ArithMatrix (conjoin a d) := by
  cases a with
  | forallE s a | existsE s a =>
    cases s with | num => simp only [conjoin]; exact ⟨ar,dr⟩ | set => cases ar.1
  | _ => simp only [conjoin]; exact ⟨ar,dr⟩

private theorem weakened (d : Form B F) (ar : ArithMatrix d) (r : Renaming sig B F C G) : ArithMatrix (d.rename r) := by
  induction d generalizing C G with
  | truth | falsum | rel | equal => exact ar
  | neg _ ih => exact ih ar _
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh => exact ⟨ih ar.1 _,jh ar.2 _⟩
  | forallE s _ ih | existsE s _ ih => exact ⟨ar.1,ih ar.2 _⟩

private theorem conjoin_prefix {a : Form B F} (pr : Prefix u k a) (d : Form B F) (dr : ArithMatrix d) :
    Prefix u k (conjoin a d) := by
  induction pr with
  | matrix ar => exact .matrix (conjoin_ar _ _ ar dr)
  | all _ ih => simp only [conjoin]; exact .all (ih _ (weakened _ dr _))
  | ex _ ih => simp only [conjoin]; exact .ex (ih _ (weakened _ dr _))
  | next _ ih => exact .next (ih _ dr)
  | weaken _ ih => exact .weaken (ih _ dr)

private theorem conjoin_read (a d : Form B F) (e : Env M B F) : (conjoin a d).satisfies e ↔ a.satisfies e ∧ d.satisfies e := by
  induction a with
  | forallE s a ih | existsE s a ih =>
    cases s with
    | num => rfl
    | set =>
      simp only [conjoin,Formula.satisfies,ih,Formula.satisfies_weakenBound]
      first
      | exact ⟨fun h => ⟨fun x => (h x).1,(h (Classical.choice (M.nonempty S))).2⟩,fun ⟨h,d⟩ x => ⟨h x,d⟩⟩
      | exact exists_and_right
  | _ => rfl

private theorem sub {a : Form B F} (pr : Prefix u k a) (s : Substitution sig B F C G) : Prefix u k (a.substitute s) := by
  induction pr generalizing C G with
  | matrix ar => exact .matrix (HenkinGateGraphs.substitute_arith _ ar s)
  | all pa ih => cases s with | id => exact .all pa | map u v => exact .all (ih (Substitution.liftBound S (.map u v)))
  | ex pa ih => cases s with | id => exact .ex pa | map u v => exact .ex (ih (Substitution.liftBound S (.map u v)))
  | next _ ih => exact .next (ih _)
  | weaken _ ih => exact .weaken (ih _)

private def dropBit (F : SortContext sig) : Substitution sig [S] (N::F) [S] (N::N::F) :=
  .map (.bvar ·) (fun x => .fvar (.there x))
private def bit : Form [S] (N::N::F) := .rel () (.cons (.fvar .here) (.cons (.bvar .here) .nil))

/-- A partial projectively defined family whose values are unique has one
    table of membership bits in the same fragment. Undefined rows are empty. -/
theorem partial_choice (hM : Theory.Models M (theory (k+1))) (d : Form [S] (N::F))
    (pr : Prefix false (k+1) d) (e : Env M [] F)
    (unique : ∀ i (X Y : Real M), d.satisfies ((e.pushFree i).pushBound X) →
      d.satisfies ((e.pushFree i).pushBound Y) → X=Y) :
    ∃ Q : Real M, ∀ i, (∀ X : Real M, d.satisfies ((e.pushFree i).pushBound X) →
      ∀ j, column Q i j ↔ member j X) ∧ ((¬∃ X : Real M, d.satisfies ((e.pushFree i).pushBound X)) → ∀ j, ¬column Q i j) := by
  let a := conjoin (d.substitute (dropBit F)) bit
  obtain ⟨Q,q⟩ := binary hM (.existsE S a) (.ex (conjoin_prefix (sub pr _) _ trivial)) e
  have read (i j : Num M) : column Q i j ↔ ∃ X : Real M, d.satisfies ((e.pushFree i).pushBound X) ∧ member j X := by
    apply (q i j).trans
    apply exists_congr
    intro X
    rw [a,conjoin_read,Formula.satisfies_substitute]
    apply and_congr _ Iff.rfl
    apply Iff.of_eq; apply congrArg d.satisfies; apply Env.ext
    · intro s v; cases v with | here => rfl | there w => cases w
    · intro s v; cases s <;> rfl
  refine ⟨Q,fun i => ⟨fun X hx j => (read i j).trans ?_, fun miss j col => ?_⟩⟩
  · exact ⟨fun ⟨Y,hy,mem⟩ => unique i Y X hy hx ▸ mem, fun mem => ⟨X,hx,mem⟩⟩
  · obtain ⟨X,ok,_⟩ := (read i j).mp col
    exact miss ⟨X,ok⟩


#print axioms partial_choice
#print axioms binary
end BMSBounds.ProjectiveGraphs

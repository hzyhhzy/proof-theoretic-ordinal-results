import RelativeChains.Finite

/-! Pulling a unique, arithmetically determined number through a set
prefix. All equivalences hold in the original two-sorted semantics. -/

namespace BMSBounds.RelativeChains
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

namespace Prenex
variable {B D F : SortContext sig} {u : Bool} {k : Nat}

abbrev Wire (B D : SortContext sig) :=
  ∀ {s}, Variable B s → Variable D s

def ren (F : SortContext sig) (w : Wire B D) : Substitution sig B F D F :=
  .map (fun i => .bvar (w i)) (fun i => .fvar i)

def shift (D : SortContext sig) : Wire (N::D) (N::S::D)
  | _, .here => .here
  | _, .there j => .there (.there j)

def lift (w : Wire B (N::D)) : Wire (S::B) (N::S::D)
  | _, .here => .there .here
  | _, .there j => shift D (w j)

def One (a : Formula sig (N::D) F) :=
  ∀ (M : Structure.{0,0,0,0} sig) (e : Env M D F) (i j : Num M),
    a.satisfies (e.pushBound (sort:=N) i) → a.satisfies (e.pushBound (sort:=N) j) → i=j

theorem shifted (a : Formula sig (N::D) F) (e : Env M D F) (X : Real M) (i : Num M) :
    (a.substitute (ren F (shift D))).satisfies
      ((e.pushBound (sort:=S) X).pushBound (sort:=N) i) ↔
      a.satisfies (e.pushBound (sort:=N) i) := by
  rw [Formula.satisfies_substitute]
  apply Iff.of_eq; apply congrArg a.satisfies; apply Env.ext
  · intro _ v; cases v <;> rfl
  · intros; rfl

theorem lifted (w : Wire B (N::D)) (e : Env M D F) (X : Real M) (i : Num M) :
    ((e.pushBound (sort:=S) X).pushBound (sort:=N) i).pullback (ren F (lift w)) =
      ((e.pushBound (sort:=N) i).pullback (ren F w)).pushBound (sort:=S) X := by
  apply Env.ext
  · intro _ v
    cases v with
    | here => rfl
    | there j =>
      change (((e.pushBound (sort:=S) X).pushBound (sort:=N) i).boundVal
        (shift D (w j))) =
        (e.pushBound (sort:=N) i).boundVal (w j)
      cases w j <;> rfl
  · intros; rfl

theorem one_shift {a : Formula sig (N::D) F} (ha : One a) :
    One (a.substitute (ren F (shift D))) := by
  intro M e i j
  let b : Env M D F := ⟨fun t => e.boundVal (.there t),fun t => e.freeVal t⟩
  have eq : e = b.pushBound (sort:=S) (e.boundVal .here) := by
    apply Env.ext
    · intro _ v; cases v <;> rfl
    · intros; rfl
  conv => lhs; rw [eq]
  intro hi hj
  rw [eq] at hj
  exact ha _ b _ _ ((shifted ..).mp hi) ((shifted ..).mp hj)

private theorem swap {I T : Type} [Nonempty T] {P : I → Prop} {Q : I → T → Prop}
    (unique : ∀ i j, P i → P j → i=j) :
    (∀ x, ∃ i, P i ∧ Q i x) ↔ ∃ i, P i ∧ ∀ x, Q i x := by
  constructor
  · intro a
    obtain ⟨i,p,_⟩ := a (Classical.arbitrary T)
    refine ⟨i,p,fun x => ?_⟩
    obtain ⟨j,r,q⟩ := a x
    exact (unique j i r p) ▸ q
  · exact fun ⟨i,p,q⟩ x => ⟨i,p,q x⟩

/-- No change of the block count, even in front of a universal block.
The guard need only be single-valued, not necessarily total. -/
theorem pull {p : Formula sig B F} (pr : Prefix u k p)
    (w : Wire B (N::D)) (a : Formula sig (N::D) F) (ar : ArithMatrix a) (ha : One a) :
    ∃ q : Formula sig D F, Prefix u k q ∧
    ∀ (M : Structure.{0,0,0,0} sig) (e : Env M D F), q.satisfies e ↔
      ∃ i : Num M, a.satisfies (e.pushBound (sort:=N) i) ∧
        p.satisfies ((e.pushBound (sort:=N) i).pullback (ren F w)) := by
  induction pr generalizing D with
  | @matrix _ _ _ _ p hp =>
    refine ⟨.existsE N (.conj a (p.substitute (ren _ w))),
      .matrix ⟨rfl,ar,HenkinGateGraphs.substitute_arith _ hp _⟩,fun M e => ?_⟩
    simp only [Formula.satisfies,Formula.satisfies_substitute]
  | all _ ih | ex _ ih =>
    obtain ⟨q,hq,r⟩ := ih (lift w) _ (HenkinGateGraphs.substitute_arith _ ar _) (one_shift ha)
    first
    | refine ⟨.forallE S q,.all hq,fun M e => ?_⟩
    | refine ⟨.existsE S q,.ex hq,fun M e => ?_⟩
    simp only [Formula.satisfies,r,shifted,lifted]
    first
    | have : Nonempty (Real M) := M.nonempty S
      exact swap (ha M e)
    | exact ⟨fun ⟨X,i,h,b⟩ => ⟨i,h,X,b⟩,fun ⟨i,h,X,b⟩ => ⟨X,i,h,b⟩⟩
  | next _ ih =>
    obtain ⟨q,hq,r⟩ := ih w a ar ha
    exact ⟨q,.next hq,r⟩
  | weaken _ ih =>
    obtain ⟨q,hq,r⟩ := ih w a ar ha
    exact ⟨q,.weaken hq,r⟩

/-- Fold a side condition into the arithmetic matrix. -/
theorem guard {p a : Formula sig B F} (pr : Prefix u k p) (ar : ArithMatrix a) :
    ∃ q : Formula sig B F, Prefix u k q ∧ ∀ (M : Structure.{0,0,0,0} sig) (e : Env M B F),
      q.satisfies e ↔ a.satisfies e ∧ p.satisfies e := by
  let w : Wire B (N::B) := fun i => .there i
  let g : Formula sig (N::B) F := .conj (.equal (.bvar .here) (.app Func.zero .nil))
    (a.substitute (ren _ w))
  have one : One g := by
    intro M e i j hi hj
    exact Eq.trans (show i = zero M from hi.1) (show j = zero M from hj.1).symm
  obtain ⟨q,hq,r⟩ := pull pr w g ⟨rfl,HenkinGateGraphs.substitute_arith _ ar _⟩ one
  refine ⟨q,hq,fun M e => (r M e).trans ?_⟩
  have same (i : Num M) : (e.pushBound (sort:=N) i).pullback (ren F w) = e := by
    apply Env.ext <;> intros <;> rfl
  simp only [g,Formula.satisfies,Formula.satisfies_substitute,same]
  exact ⟨fun ⟨_,⟨_,b⟩,c⟩ => ⟨b,c⟩,fun ⟨b,c⟩ => ⟨zero M,⟨rfl,b⟩,c⟩⟩

/-- Use one additional set in the current existential block to name
the number. The side condition checks that it is a singleton. -/
theorem num {p : Formula sig (N::B) F} (pr : Prefix false (k+1) p) :
    ∃ q : Formula sig B F, Prefix false (k+1) q ∧ ∀ (M : Structure.{0,0,0,0} sig) (e : Env M B F),
      (∀ i : Num M, ∃ R : Real M, ∀ j, member j R ↔ j=i) →
      (q.satisfies e ↔ ∃ i : Num M, p.satisfies (e.pushBound (sort:=N) i)) := by
  let a : Formula sig (N::S::B) F := .forallE N (.iff
    (.rel () (.cons (.bvar .here) (.cons (.bvar (.there (.there .here))) .nil)))
    (.equal (.bvar .here) (.bvar (.there .here))))
  have one : One a := by
    intro M e i j ai aj
    change ∀ x, member x (e.boundVal .here) ↔ x=i at ai
    change ∀ x, member x (e.boundVal .here) ↔ x=j at aj
    exact (aj i).mp ((ai i).mpr rfl)
  obtain ⟨q,hq,r⟩ := pull pr (shift B) a ⟨rfl,trivial,rfl⟩ one
  refine ⟨.existsE S q,.ex hq,fun M e single => ?_⟩
  have same (X : Real M) (i : Num M) :
      ((e.pushBound (sort:=S) X).pushBound (sort:=N) i).pullback (ren F (shift B)) =
        e.pushBound (sort:=N) i := by
    apply Env.ext
    · intro _ v; cases v <;> rfl
    · intros; rfl
  simp only [Formula.satisfies,r,same]
  exact ⟨fun ⟨_,i,_,b⟩ => ⟨i,b⟩,fun ⟨i,b⟩ => ⟨_,i,(single i).choose_spec,b⟩⟩

theorem opposite {p : Formula sig B F} (pr : Prefix u k p) :
    ∃ q : Formula sig B F, Prefix (!u) k q ∧ ∀ (M : Structure.{0,0,0,0} sig) (e : Env M B F),
      q.satisfies e ↔ ¬p.satisfies e := by
  induction pr with
  | @matrix _ _ _ _ p ar => exact ⟨.neg p,.matrix ar,fun _ _ => Iff.rfl⟩
  | all _ ih =>
    obtain ⟨q,hq,r⟩ := ih
    refine ⟨.existsE S q,.ex hq,fun M e => ?_⟩
    simp only [Formula.satisfies,r,not_forall]
  | ex _ ih =>
    obtain ⟨q,hq,r⟩ := ih
    refine ⟨.forallE S q,.all hq,fun M e => ?_⟩
    simp only [Formula.satisfies,r,not_exists]
  | next _ ih =>
    obtain ⟨q,hq,r⟩ := ih
    exact ⟨q,.next hq,r⟩
  | weaken _ ih =>
    obtain ⟨q,hq,r⟩ := ih
    exact ⟨q,.weaken hq,r⟩

end Prenex

end BMSBounds.RelativeChains

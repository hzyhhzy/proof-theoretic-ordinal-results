import RelativeChains.Beta

/-! Closure of an exact fragment prefix under arithmetic substitutions,
conjunction and duality. Empty blocks are allowed throughout. -/

namespace BMSBounds.Ramified
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

namespace Logic
open RelativeChains.Prenex (guard opposite)
open HenkinGateGraphs (substitute_arith leftVar rightVar appendAssignment left_read right_read)
variable {B D F G : SortContext sig} {b : Bool} {k : Nat} {a p q : Formula sig B F}

theorem subst (ha : Prefix b k a) (s : Substitution sig B F D G) :
    Prefix b k (a.substitute s) := by
  induction ha generalizing D G with
  | matrix h => exact .matrix (substitute_arith _ h s)
  | all h ih =>
    cases s with
    | id => exact .all h
    | map f g =>
      have per := ih (Substitution.liftBound S (Substitution.map (σ:=sig) f g))
      exact .all per
  | ex h ih =>
    cases s with
    | id => exact .ex h
    | map f g =>
      have per := ih (Substitution.liftBound S (Substitution.map (σ:=sig) f g))
      exact .ex per
  | next _ ih => exact .next (ih s)
  | weaken _ ih => exact .weaken (ih s)

def push (a : Formula sig B F) : Formula sig (S::B) F :=
  a.substitute (show Substitution sig B F (S::B) F from
    .map (fun i => .bvar (.there i)) (fun i => .fvar i))

theorem read_push (a : Formula sig B F) (e : Env M B F) (Y : Real M) :
    (push a).satisfies (e.pushBound (sort:=S) Y) ↔ a.satisfies e := by
  rw [push,Formula.satisfies_substitute]
  apply Iff.of_eq; apply congrArg a.satisfies; apply Env.ext <;> intros <;> rfl

def depth : {B : SortContext sig} → Formula sig B F → Nat
  | _, .existsE .set a | _, .forallE .set a => depth a + 1
  | _, _ => 0

theorem depth_subst (a : Formula sig B F) (s : Substitution sig B F D G) :
    depth (a.substitute s) = depth a := by
  induction a generalizing D G with
  | forallE t a ih | existsE t a ih =>
    cases t <;> cases s <;> try rfl
    all_goals
      rename_i f g
      have per := ih (Substitution.liftBound S (Substitution.map (σ:=sig) f g))
      exact congrArg Nat.succ per
  | _ => cases s <;> rfl

theorem zero (h : Prefix b 0 p) : ArithMatrix p := by cases h; assumption

theorem view (h : Prefix b (k+1) p) :
    Prefix (!b) k p ∨ ∃ a : Formula sig (S::B) F, Prefix b (k+1) a ∧
      p = (if b then .forallE S a else .existsE S a) := by
  induction k with
  | zero =>
    cases h with
    | matrix ar => exact .inl (.matrix ar)
    | next h => exact .inl h
    | all h | ex h => exact .inr ⟨_,h,rfl⟩
    | weaken h => exact .inl (.matrix (zero h))
  | succ k ih =>
    cases h with
    | matrix ar => exact .inl (.matrix ar)
    | next h => exact .inl h
    | all h | ex h => exact .inr ⟨_,h,rfl⟩
    | weaken h =>
      rcases ih h with u | ⟨a,u,v⟩
      · exact .inl (.weaken u)
      · exact .inr ⟨_,.weaken u,v⟩

def Joint (b : Bool) (k : Nat) (p q : Formula sig B F) :=
  ∃ a : Formula sig B F, Prefix b k a ∧ ∀ (M : Structure.{0,0,0,0} sig) (e : Env M B F),
    a.satisfies e ↔ p.satisfies e ∧ q.satisfies e

theorem Joint.swap (r : Joint b k p q) : Joint b k q p := by
  obtain ⟨a,ha,t⟩ := r
  exact ⟨a,ha,fun M e => (t M e).trans and_comm⟩

theorem Joint.bind {a : Formula sig (S::B) F} (r : Joint b (k+1) a (push q)) :
    Joint b (k+1) (if b then .forallE S a else .existsE S a) q := by
  obtain ⟨u,hu,t⟩ := r
  cases b with
  | true =>
    refine ⟨.forallE S u,.all hu,fun M e => ?_⟩
    have : Nonempty (Real M) := M.nonempty S
    simp only [Formula.satisfies,t,read_push,if_true]
    exact ⟨fun f => ⟨fun Y => (f Y).1,(f (Classical.arbitrary (Real M))).2⟩,
      fun ⟨f,h⟩ Y => ⟨f Y,h⟩⟩
  | false =>
    refine ⟨.existsE S u,.ex hu,fun M e => ?_⟩
    simp only [Formula.satisfies,t,read_push,Bool.false_eq_true,if_false]
    exact ⟨fun ⟨Y,h,w⟩ => ⟨⟨Y,h⟩,w⟩,fun ⟨⟨Y,h⟩,w⟩ => ⟨Y,h,w⟩⟩

theorem combine (hp : Prefix b k p) (hq : Prefix b k q) : Joint b k p q := by
  suffices ∀ i, k + depth p + depth q < i → Joint b k p q from this _ (Nat.lt_succ_self _)
  intro i
  induction i generalizing B b k with
  | zero => intro; omega
  | succ i ih =>
    intro small
    cases k with
    | zero => exact guard hq (zero hp)
    | succ k =>
      rcases view hp with rp | ⟨a,pa,rfl⟩
      · rcases view hq with rq | ⟨a,qa,rfl⟩
        · obtain ⟨t,ht,h⟩ := ih rp rq (by omega)
          exact ⟨t,.next ht,h⟩
        · refine Joint.swap (Joint.bind (ih qa (show Prefix b (k+1) (push p) from subst hp _) ?_))
          simp only [push,depth_subst]
          cases b <;> simp only [Bool.false_eq_true,if_true,if_false,depth] at small <;> omega
      · refine Joint.bind (ih pa (show Prefix b (k+1) (push q) from subst hq _) ?_)
        simp only [push,depth_subst]
        cases b <;> simp only [Bool.false_eq_true,if_true,if_false,depth] at small <;> omega

end Logic

end BMSBounds.Ramified

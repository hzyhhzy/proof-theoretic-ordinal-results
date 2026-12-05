import TreeEquality

/-! A bounded set-theoretic formula on a tuple of nodes in one
    well-founded membership code has both existential and universal
    one-set definitions. Bounded quantifiers range over the children of
    the named node. No truth predicate for arbitrary set theory is used. -/
namespace BMSBounds.BoundedTreeTruth
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramFormula (N S NT)
open DiagramColumns (Num Real column member columnAt)
open CodedTreeQuotient (Graph Represents)
variable {M : Structure.{0,0,0,0} sig}

inductive Bounded : Nat → Type where
  | equal {k} (left right : Fin k) : Bounded k
  | mem {k} (left right : Fin k) : Bounded k
  | neg {k} (a : Bounded k) : Bounded k
  | and {k} (a b : Bounded k) : Bounded k
  | ball {k} (parent : Fin k) (a : Bounded (k+1)) : Bounded k

def holds (G : Graph M) (E : Real M) : {k : Nat} → Bounded k → (Fin k → Num M) → Prop
  | _, .equal i j, v => column E (v i) (v j)
  | _, .mem i j, v => ∃ w, member w G.domain ∧ column G.relation w (v j) ∧ column E (v i) w
  | _, .neg a, v => ¬ holds G E a v
  | _, .and a b, v => holds G E a v ∧ holds G E b v
  | _, .ball i a, v => ∀ w, member w G.domain → column G.relation w (v i) → holds G E a (Fin.cons w v)

private theorem holds_congr (G : Graph M) {E K : Real M} (agree : ∀ x y, column E x y ↔ column K x y)
    (a : Bounded k) (v : Fin k → Num M) : holds G E a v ↔ holds G K a v := by
  induction a with
  | equal => exact agree ..
  | mem => exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => agree ..
  | neg _ ih => exact not_congr (ih v)
  | and _ _ ih jh => exact and_congr (ih v) (jh v)
  | ball _ _ ih => exact forall_congr' fun w => imp_congr_right fun _ => imp_congr_right fun _ => ih (Fin.cons w v)

private abbrev SetTerm (B F : SortContext sig) := DiagramFormula.ST B F
private abbrev liftN (t : Term sig B F s) := t.weakenBound N
private abbrev liftS (t : Term sig B F s) := t.weakenBound S
private abbrev here {s B F} : Term sig (s::B) F s := .bvar .here
private abbrev mem (x : NT B F) (f : SetTerm B F) : Formula sig B F := .rel () (.cons x (.cons f .nil))

def body (a : Bounded k) (D R E : SetTerm B F) (v : Fin k → NT B F) : Formula sig B F :=
  match a with
  | .equal i j => columnAt E (v i) (v j)
  | .mem i j => .existsE N (.conj (mem here (liftN D)) (.conj (columnAt (liftN R) here (liftN (v j)))
      (columnAt (liftN E) (liftN (v i)) here)))
  | .neg a => .neg (body a D R E v)
  | .and a b => .conj (body a D R E v) (body b D R E v)
  | .ball i a => .forallE N (.imp (mem here (liftN D)) (.imp (columnAt (liftN R) here (liftN (v i)))
      (body a (liftN D) (liftN R) (liftN E) (Fin.cons here (fun j => liftN (v j))))))

theorem body_arith (a : Bounded k) (D R E : SetTerm B F) (v : Fin k → NT B F) : ArithMatrix (body a D R E v) := by
  induction a generalizing B with
  | equal => trivial
  | mem => exact ⟨rfl,trivial,trivial,trivial⟩
  | neg a ih => exact ih ..
  | and a b ih jh => exact ⟨ih ..,jh ..⟩
  | ball i a ih => exact ⟨rfl,trivial,trivial,ih ..⟩

theorem body_read (a : Bounded k) (D R E : SetTerm B F) (v : Fin k → NT B F) (e : Env M B F) :
    (body a D R E v).satisfies e ↔ holds ⟨D.eval e,R.eval e⟩ (E.eval e) a (fun i => (v i).eval e) := by
  induction a generalizing B with
  | equal => rfl
  | mem =>
    simp only [body,Formula.satisfies,mem,DiagramColumns.column_read,Arguments.eval,liftN,Term.eval_weakenBound]
    rfl
  | neg _ ih => exact not_congr (ih ..)
  | and _ _ ih jh => exact and_congr (ih ..) (jh ..)
  | ball i a ih =>
    apply forall_congr'; intro w
    simp only [Formula.satisfies,Arguments.eval,liftN,Term.eval_weakenBound,DiagramColumns.column_read]
    apply imp_congr_right; intro _
    apply imp_congr_right; intro _
    apply (ih ..).trans
    simp only [Term.eval_weakenBound]
    apply Iff.of_eq
    apply congrArg (holds _ _ a)
    funext j
    exact Fin.cases (by rfl) (fun z => Term.eval_weakenBound e w (v z)) j

def existential (a : Bounded k) (D R : SetTerm B F) (v : Fin k → NT B F) : Formula sig B F :=
  .existsE S (.conj (TreeEquality.test (liftS D) (liftS R) here) (body a (liftS D) (liftS R) here (fun i => liftS (v i))))

def universal (a : Bounded k) (D R : SetTerm B F) (v : Fin k → NT B F) : Formula sig B F :=
  .forallE S (.imp (TreeEquality.test (liftS D) (liftS R) here) (body a (liftS D) (liftS R) here (fun i => liftS (v i))))

theorem prefixes (a : Bounded k) (D R : SetTerm B F) (v : Fin k → NT B F) :
    Prefix false 1 (existential a D R v) ∧ Prefix true 1 (universal a D R v) :=
  ⟨.ex (.matrix ⟨TreeEquality.test_arith ..,body_arith ..⟩),.all (.matrix ⟨TreeEquality.test_arith ..,body_arith ..⟩)⟩

theorem truth (hm : Theory.Models M (theory (n+1))) (a : Bounded k) (D R : SetTerm B F) (v : Fin k → NT B F)
    (e : Env M B F) (wf : Graph.WF ⟨D.eval e,R.eval e⟩) :
    ∃ E : Real M, Represents ⟨D.eval e,R.eval e⟩ E ∧
      ((existential a D R v).satisfies e ↔ holds ⟨D.eval e,R.eval e⟩ E a (fun i => (v i).eval e)) ∧
      ((universal a D R v).satisfies e ↔ holds ⟨D.eval e,R.eval e⟩ E a (fun i => (v i).eval e)) := by
  obtain ⟨E,rep⟩ := CodedTreeQuotient.table hm ⟨D.eval e,R.eval e⟩
  have canonical := TreeEquality.solves hm rep
  refine ⟨E,rep,?_⟩
  simp only [existential,universal,Formula.satisfies,TreeEquality.test_read,body_read,liftS,Term.eval_weakenBound]
  have same (K : Real M) (sol : TreeEquality.Solves ⟨D.eval e,R.eval e⟩ K) :=
    holds_congr ⟨D.eval e,R.eval e⟩ (TreeEquality.unique hm wf sol canonical) a (fun i => (v i).eval e)
  exact ⟨⟨fun ⟨K,sol,h⟩ => (same K sol).mp h,fun h => ⟨E,canonical,h⟩⟩,
    ⟨fun h => h E canonical,fun h K sol => (same K sol).mpr h⟩⟩

#print axioms truth
end BMSBounds.BoundedTreeTruth

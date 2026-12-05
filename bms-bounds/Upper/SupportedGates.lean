import GateCompiler

/-! Every wire in a compiled source matrix is a genuine equality, set
    membership, or register. This applies to every intermediate gate. -/
namespace BMSBounds.SupportedGates

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open BM4GateProof.Arithmetic
open LiteralGates (Atom layout)

def SafeAtom : Atom F → Prop
  | .falsum => False
  | .equal .. | .member .. => True

def SafeWire : Wire (Atom F) k → Prop
  | .input a => SafeAtom a
  | .reg _ => True

def SafeGate : Gate (Atom F) k → Prop
  | .nand a b => SafeWire a ∧ SafeWire b
  | .allNeg w => SafeWire w

private def SafeExpr : Expr (Atom F) → Prop
  | .atom a => SafeAtom a
  | .nand a b => SafeExpr a ∧ SafeExpr b
  | .all a => SafeExpr a

private def SafeProgram : {i j : Nat} → Program (Atom F) i j → Prop
  | _,_,.skip => True
  | _,_,.step g => SafeGate g
  | _,_,.seq p q => SafeProgram p ∧ SafeProgram q

private theorem membership_safe (env : GateCompiler.Names B F E) :
    (xs : Arguments sig B F [BM4UpperIntrinsicQuantified.N,BM4UpperIntrinsicQuantified.S]) →
    SafeExpr (GateCompiler.expression (.rel () xs) env)
  | .cons _ (.cons _ .nil) => trivial

private theorem expression_safe (a : Formula sig B F) (env : GateCompiler.Names B F E) :
    SafeExpr (GateCompiler.expression a env) := by
  induction a with
  | falsum | truth => repeat' constructor
  | rel r ts => cases r; exact membership_safe env ts
  | @equal _ _ s l r => cases s <;> repeat' constructor
  | neg a ih => exact ⟨ih env,ih env⟩
  | conj a b l r => exact ⟨⟨l env,r env⟩,⟨l env,r env⟩⟩
  | disj a b l r => exact ⟨⟨l env,l env⟩,⟨r env,r env⟩⟩
  | imp a b l r => exact ⟨l env, r env, r env⟩
  | iff a b l r => exact ⟨⟨⟨l env,r env,r env⟩,r env,l env,l env⟩,⟨l env,r env,r env⟩,r env,l env,l env⟩
  | forallE s a ih => cases s with | num => exact ih _ | set => exact ⟨trivial,trivial⟩
  | existsE s a ih => cases s with | num => exact ⟨⟨ih _, ih _⟩,ih _,ih _⟩ | set => exact ⟨trivial,trivial⟩

private theorem retain_safe (p : Program (Atom F) i j) (w : Wire (Atom F) i) (h : SafeWire w) :
    SafeWire (p.retain w) := by
  induction p with
  | skip => exact h
  | step g => cases w <;> exact h
  | seq p q hp hq => exact hq _ (hp w h)

private theorem compile_safe (e : Expr (Atom F)) (h : SafeExpr e) (k : Nat) :
    SafeProgram (compile e k).program ∧ SafeWire (compile e k).output := by
  induction e generalizing k with
  | atom a => exact ⟨trivial,h⟩
  | nand a b l r =>
    obtain ⟨p,op⟩ := l h.1 k
    obtain ⟨q,oq⟩ := r h.2 (compile a k).size
    exact ⟨⟨p,q,retain_safe _ _ op,oq⟩,trivial⟩
  | all a ih =>
    obtain ⟨p,out⟩ := ih h k
    exact ⟨⟨p,⟨out,out⟩,trivial⟩,trivial⟩

private theorem layout_safe (p : Program (Atom F) k j) (h : SafeProgram p) (d : Fin k → Gate (Atom F) k)
    (prev : ∀ i, SafeGate (d i)) (i : Fin j) : SafeGate (layout p d i) := by
  induction p with
  | skip => exact prev i
  | seq p q hp hq => exact hq h.2 _ (hp h.1 d prev) _
  | step g =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [layout,Fin.cases_zero]
      cases g with
      | nand a b => cases a <;> cases b <;> exact h
      | allNeg a => cases a <;> exact h
    · simp only [layout,Fin.cases_succ]
      have good := prev j
      generalize eq : d j = u at good ⊢
      cases u with
      | nand a b => cases a <;> cases b <;> exact good
      | allNeg a => cases a <;> exact good

theorem gates (a : Formula sig B F) (env : GateCompiler.Names B F E) :
    let result := compile (GateCompiler.expression a env) 0
    ∀ i, SafeGate (layout result.program Fin.elim0 i) :=
  layout_safe _ (compile_safe _ (expression_safe a env) _).1 _ (fun i => Fin.elim0 i)

theorem output (a : Formula sig B F) (env : GateCompiler.Names B F E) :
    SafeWire (compile (GateCompiler.expression a env) 0).output :=
  (compile_safe _ (expression_safe a env) _).2

#print axioms gates
#print axioms output
end BMSBounds.SupportedGates

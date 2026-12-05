import DeclarationSearch

/-! Inspect a rank-one numerical gate at an existing declaration marker.
The true branch specializes at an arbitrary old numerical term. The false
branch gets a fresh numerical witness. Both are real machine steps. -/
namespace BMSBounds.ArithmeticSearch

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open ProofSearch InductionSearch DeclarationSearch
open BM4UpperIntrinsicQuantified (N S RowFormula Ty mem eqv clash)
open BM4UpperIntrinsicDescriptor (Tag)
open BM4FixedCap (B K Seq structural)
open Item1IntrinsicCode (Var Vars)

inductive Address (F : SortContext sig) where
  | atNumber
  | witness
  | param (v : Variable F N)
  | literal (n : Nat)
  | pair (l r : Address F)
  | index (code : Nat) (input : Address F)

inductive Atom (F : SortContext sig) where
  | equals (l r : Address F)
  | bit (name : Variable F S) (x : Address F)

def numParam : {F : SortContext sig} → Params F → Variable F N → NumericTerm
  | _, .nil, v => nomatch v
  | _, .num t _, .here => t
  | _, .num _ p, .there i | _, .set _ p, .there i => numParam p i

def setParam : {F : SortContext sig} → Params F → Variable F S → Nat
  | _, .nil, v => nomatch v
  | _, .set a _, .here => a
  | _, .num _ p, .there i | _, .set _ p, .there i => setParam p i

def Address.symbol (p : Params F) (t u : NumericTerm) : Address F → NumericTerm
  | .atNumber => t
  | .witness => u
  | .param v => numParam p v
  | .literal n => .numeral n
  | .pair a b => .pair (a.symbol p t u) (b.symbol p t u)
  | .index k a => .apply k (a.symbol p t u)

def Atom.fact (p : Params F) (t u : NumericTerm) : Atom F → Literal
  | .equals a b => .equal (a.symbol p t u) (b.symbol p t u)
  | .bit i a => .member (setParam p i) (a.symbol p t u)

def Address.term : Address F → Term sig [N] (N::F) N
  | .atNumber => .fvar .here
  | .witness => .bvar .here
  | .param v => .fvar (.there v)
  | .literal n => LiteralGates.numeral n
  | .pair a b => LiteralGates.pairTerm a.term b.term
  | .index k a => LiteralGates.indexTerm k a.term

def Atom.form : Atom F → Formula sig [N] (N::F)
  | .equals a b => .equal a.term b.term
  | .bit i a => .rel () (.cons a.term (.cons (.fvar (.there i)) .nil))

def recipe (p : Params F) (l r : Atom F) : Family :=
  ⟨F,.clash N (.raw l.form) (.raw r.form),p⟩

variable [ops : BM4Numeric.Palette]
local notation "M" => BM4Numeric.model

theorem num_read (v s) (p : Params F) (i : Variable F N) :
    (numParam p i).eval v = (p.env v s).freeVal i := by
  induction p with
  | nil => cases i
  | num t p ih => cases i with | here => rfl | there i => exact ih i
  | set k p ih => cases i with | there i => exact ih i

theorem set_read (v s) (p : Params F) (i : Variable F S) :
    s (setParam p i) = (p.env v s).freeVal i := by
  induction p with
  | nil => cases i
  | num t p ih => cases i with | there i => exact ih i
  | set k p ih => cases i with | here => rfl | there i => exact ih i

def point (e : Env M [] F) (t u : Nat) : Env M [N] (N::F) :=
  (e.pushFree (sort := N) t).pushBound (sort := N) u

theorem addr_read (p : Params F) (t u : NumericTerm) (v s) (a : Address F) :
    (a.symbol p t u).eval v = a.term.eval (point (p.env v s) (t.eval v) (u.eval v)) := by
  induction a with
  | atNumber | witness => rfl
  | param i => exact num_read ..
  | literal n => exact (LiteralGates.eval_numeral _ _).symm
  | pair l r ih jh => exact congrArg₂ ops.pairCode ih jh
  | index k x ih =>
    change ops.applyIndex k _ = ops.applyIndex ((LiteralGates.numeral k).eval (point (p.env v s) (t.eval v) (u.eval v))) _
    rw [LiteralGates.eval_numeral,ih]

def Atom.ty (a : Atom F) (e : Env M [] F) (t u : Nat) : Ty M 0 :=
  match a with
  | .equals x y => .eqv (x.term.eval (point e t u)) (y.term.eval (point e t u))
  | .bit i x => .mem (x.term.eval (point e t u)) (e.freeVal i)

theorem atom_tag (p : Params F) (a : Atom F) (v s) (t u : NumericTerm) :
    (a.fact p t u).tag v s = B ⟨0,a.ty (p.env v s) (t.eval v) (u.eval v)⟩ ∧
    (a.fact p t u).opposite.tag v s = K ⟨0,a.ty (p.env v s) (t.eval v) (u.eval v)⟩ := by
  cases a with
  | equals x y =>
    simp only [Atom.fact,Literal.opposite,Literal.tag,Atom.ty,addr_read p t u v s x,addr_read p t u v s y,eqv,and_self]
  | bit i x =>
    simp only [Atom.fact,Literal.opposite,Literal.tag,Atom.ty,addr_read p t u v s x,set_read v s p i,mem,and_self]

def gate (p : Params F) (l r : Atom F) (v : Nat → Nat) (s : Nat → BM4Numeric.model.Carrier S)
    (t : Nat) : Ty M 1 :=
  .clash (r := 0) (s := 0) N (l.ty (p.env v s) t) (r.ty (p.env v s) t)

theorem marker_eq (p : Params F) (l r : Atom F) (i : Nat) (v s) :
    (Entry.mk i (recipe p l r)).tag v s = .marker (s i) 1 (gate p l r v s) := by
  cases l <;> cases r <;> rfl

/-- One signed numerical specialization of a declared gate. -/
theorem inspect {base : Base} {m : List Entry} {D : List Literal}
    (wide : 2 ≤ V) (finite : FiniteNames base) (p : Params F) (l r : Atom F) (name : Nat)
    (present : ⟨name,recipe p l r⟩ ∈ m) (t z : NumericTerm)
    (op : ¬ClosedAt V (withMarkers m base) D) :
    ∃ E, (∀ q ∈ D, q ∈ E) ∧ ¬ClosedAt V (withMarkers m base) E ∧
      ((Literal.member name t ∈ E ∧ ((l.fact p t z).opposite ∈ E ∨ (r.fact p t z).opposite ∈ E)) ∨
        (Literal.absent name t ∈ E ∧ ∃ u, l.fact p t u ∈ E ∧ r.fact p t u ∈ E)) := by
  classical
  obtain ⟨b,supp⟩ := marker_num_support base finite m
  let k := max (max b (listBound D)) (max p.numBound (bound t))
  let u := NumericTerm.var k
  let L := (l.fact p t z).opposite
  let R := (r.fact p t z).opposite
  let yes := Literal.member name t
  let no := Literal.absent name t
  by_cases left : ClosedAt V (withMarkers m base) (L::yes::D)
  · by_cases right : ClosedAt V (withMarkers m base) (R::yes::D)
    · let E := l.fact p t u :: r.fact p t u :: no :: D
      refine ⟨E,fun _ h => .tail _ (.tail _ (.tail _ h)),?_,
        Or.inr ⟨.tail _ (.tail _ (.head _)),u,.head _,.tail _ (.head _)⟩⟩
      intro failed
      apply op
      obtain ⟨g,⟨pg⟩⟩ := left
      obtain ⟨h,⟨ph⟩⟩ := right
      obtain ⟨d,⟨pd⟩⟩ := failed
      let grade := max g (h+1)+1
      refine ⟨max (grade+1) d + 3,⟨fun v s => ?_⟩⟩
      let C := D.map (Literal.tag v s) ++ withMarkers m base v s
      let Y := s name
      let T := t.eval v
      have inC : Tag.marker Y 1 (gate p l r v s) ∈ C := by
        rw [← marker_eq]
        exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem present))
      let slot := (selectSlots [Tag.marker Y 1 (gate p l r v s)] (target := C) (by simpa using inC)).get .newest
      apply BM4PassiveProof.inspectFocused (g := grade) (h := d) Y (gate p l r v s) T slot trivial (by omega) (by omega)
      · have leftProg : Seq M V (K ⟨0,l.ty (p.env v s) T (z.eval v)⟩::B (mem T Y)::C) g := by
          intro Δ e room vars
          apply pg v s room
          change Vars Δ ((l.fact p t z).opposite.tag v s :: B (mem T Y) :: C)
          rw [(atom_tag p l v s t z).2]
          exact vars
        have rightProg : Seq M V (K ⟨0,r.ty (p.env v s) T (z.eval v)⟩::B (mem T Y)::C) h := by
          intro Δ e room vars
          apply ph v s room
          change Vars Δ ((r.fact p t z).opposite.tag v s :: B (mem T Y) :: C)
          rw [(atom_tag p r v s t z).2]
          exact vars
        intro Γ e fuel refs
        cases refs with | cons ySlot tail =>
          cases tail with | cons gateSlot ctx =>
            exact BM4PassiveRules.clashLeft (q := N) (a := l.ty (p.env v s) T) (b := r.ty (p.env v s) T)
              (by omega) (z.eval v) leftProg rightProg fuel (.cons gateSlot (.cons ySlot ctx))
      · intro y
        let w := Function.update v k y
        have uval : u.eval w = y := Function.update_self ..
        have tv : t.eval w = T := eval_update t v (show bound t ≤ k from le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) y
        have par : p.env w s = p.env v s :=
          p.num_update v s (le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) y
        have ctx : D.map (Literal.tag w s) ++ withMarkers m base w s = C :=
          congrArg₂ List.append (diagram_update D v s (le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)) y)
            (supp k (le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)) v s y)
        have same : E.map (Literal.tag w s) ++ withMarkers m base w s =
            B ⟨0,l.ty (p.env v s) T y⟩ :: B ⟨0,r.ty (p.env v s) T y⟩ :: K (mem T Y) :: C := by
          change (l.fact p t u).tag w s :: (r.fact p t u).tag w s :: K (mem (t.eval w) Y) ::
            (D.map (Literal.tag w s) ++ withMarkers m base w s) = _
          rw [(atom_tag p l w s t u).1,(atom_tag p r w s t u).1,ctx,par,tv,uval]
        intro Γ e fuel refs
        exact pd w s fuel (same.symm ▸ refs)
    · exact ⟨_,fun _ h => .tail _ (.tail _ h),right,.inl ⟨.tail _ (.head _),.inr (.head _)⟩⟩
  · exact ⟨_,fun _ h => .tail _ (.tail _ h),left,.inl ⟨.tail _ (.head _),.inl (.head _)⟩⟩

#print axioms inspect

/-- The defining equation for each ground-parameter gate, evaluated on
all quotient elements through their numerical term representatives. -/
def Equations (b : AtomicBranch) : Prop :=
  ∀ {F} (p : Params F) (l r : Atom F), ∃ i : Nat, ∀ t : NumericTerm,
    b.facts (.member i t) ↔ ∀ u : NumericTerm, ¬(b.facts (l.fact p t u) ∧ b.facts (r.fact p t u))

end BMSBounds.ArithmeticSearch

import Forest.Uniform

/-! The standard natural-number pairing convention for product inputs.
Its arithmetic definition gives a function on every number domain. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open CertifiedPresentation (Binary Unary Rel Holds at₁ at₂ at₁_read at₂_read)

namespace Uniform


open Scene
variable {M : Model} {C : Scene} {x y z : C.Arguments}

def plus (x y : Num M) : Num M := M.funcInterp .add (.cons x (.cons y .nil))
def times (x y : Num M) : Num M := M.funcInterp .mul (.cons x (.cons y .nil))

noncomputable def pack (x y : Num M) : Num M := by
  classical
  exact if below x y then plus (times y y) x else plus (plus (times x x) x) y

theorem pack_std (x y : ℕ) : pack (M:=fullModel) x y = Nat.pair x y := by
  classical
  unfold pack
  split
  · rename_i lt
    change y*y+x = _
    simp [Nat.pair,(StandardCertificateTrace.below_iff ..).mp lt]
  · rename_i no
    change x*x+x+y = _
    rw [Nat.pair,if_neg (mt (StandardCertificateTrace.below_iff ..).mpr no)]

theorem packed (u : C.Tm x) (v : C.Tm y) (w : C.Tm z) :
    C.Ar (fun M p => pack (x M p) (y M p) = z M p) := by
  classical
  obtain ⟨a,sa⟩ := u
  obtain ⟨b,sb⟩ := v
  obtain ⟨d,sd⟩ := w
  refine ⟨CertifiedPresentation.Primitive.paired a b d,
    ⟨⟨⟨rfl,rfl⟩,rfl⟩,⟨rfl,rfl⟩,rfl⟩,fun M p => ?_⟩
  dsimp only
  rw [← sa,← sb,← sd]
  simp only [CertifiedPresentation.Primitive.paired, Formula.satisfies, DiagramColumns.below_read]
  let i := a.eval (C.env M p)
  let j := b.eval (C.env M p)
  let k := d.eval (C.env M p)
  change (below i j ∧ plus (times j j) i = k ∨
    ¬below i j ∧ plus (plus (times i i) i) j = k) ↔ pack i j = k
  by_cases b : below i j <;> simp [pack,b]

theorem pack_val (u : C.Val x) (v : C.Val y) :
    C.Val (fun M p => pack (x M p) (y M p)) :=
  u.wk.bind (fun M p i => pack i (y M p.1) = p.2)
    (v.wk.wk.bind (fun _ p j => pack p.2 j = p.1.2)
      (packed (Tm.last _).wk (Tm.last _) (Tm.last _).wk.wk))

/-- A numerical context supplies no variable of set sort. -/
def NoSets (B : SortContext sig) : Prop := ∀ s, Variable B s → s = N

theorem noSets_cons {B} (h : NoSets B) : NoSets (N::B) := by
  rintro s v
  cases v with
  | here => rfl
  | there i => exact h _ i

theorem only_number {B F : SortContext sig} (hb : NoSets B) (hf : NoSets F)
    {s} (t : Term sig B F s) : s = N := by
  cases t with
  | bvar i => exact hb _ i
  | fvar i => exact hf _ i
  | app f _ => cases f <;> rfl

theorem from_numerical {B F : SortContext sig} {p : Formula sig B F}
    (hb : NoSets B) (hf : NoSets F) (n : DiagramFormula.numberQuantifiers p = true) :
    Arithmetic p := by
  induction p with
  | truth | falsum => trivial
  | equal t _ => exact only_number hb hf t
  | rel _ v =>
    match v with
    | .cons _ (.cons t .nil) => cases only_number hb hf t
  | neg _ ih => exact ih hb hf n
  | conj _ _ ih jh | disj _ _ ih jh | iff _ _ ih jh | imp _ _ ih jh =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp n
    exact ⟨ih hb hf u,jh hb hf v⟩
  | forallE k _ ih | existsE k _ ih =>
    cases k with
    | num => exact ⟨rfl,ih (noSets_cons hb) hf n⟩
    | set => cases n

theorem binary_pure {p : Binary} (n : DiagramFormula.numberQuantifiers p = true) :
    Arithmetic p :=
  from_numerical (fun _ i => nomatch i)
    (noSets_cons (noSets_cons (fun _ i => nomatch i))) n

end Uniform

end BMSBounds.Forest

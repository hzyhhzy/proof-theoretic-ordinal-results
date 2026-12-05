import FiniteLexPowers

/-! Finite supports ordered by their last difference along a provably well-ordered
    set of indices. Each coefficient is an ordinary natural number. -/
namespace BMSBounds.OrdinalPowerLower

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramFormula (N S NT ST EntryValue)
open DiagramColumns (Num Real member below succ zero)
open CertifiedPresentation (Binary Rel at₂ at₂_read)
open CertificateSyntax.Language (Expr)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
private abbrev Model := Structure.{0,0,0,0} sig
variable {M : Model}

private inductive Test
  | eq (x y : Expr) | lt (x y : Expr) | beta (x i a : Expr) | idx (x y : Expr)
  | yes
  | both (s t : Test) | either (s t : Test) | neg (s : Test) | imp (s t : Test)
  | all (i : Nat) (s : Test) | ex (i : Nat) (s : Test)

private def enter (f : Nat→NT B F) (i : Nat) (j : Nat) : NT (N::B) F :=
  if j=i then .bvar .here else (f j).weakenBound N

private def Test.write (w : Binary) (f : Nat→NT B F) : Test→Formula sig B F
  | .eq x y => .equal (x.write f) (y.write f)
  | .lt x y => DiagramColumns.belowAt (x.write f) (y.write f)
  | .beta x i a => DiagramFormula.entry (x.write f) (i.write f) (a.write f)
  | .idx x y => at₂ w (x.write f) (y.write f)
  | .yes => .truth
  | .both s t => .conj (s.write w f) (t.write w f)
  | .either s t => .disj (s.write w f) (t.write w f)
  | .neg s => .neg (s.write w f)
  | .imp s t => .imp (s.write w f) (t.write w f)
  | .all i s => .forallE N (s.write w (enter f i))
  | .ex i s => .existsE N (s.write w (enter f i))

private def Test.eval (w : Num M→Num M→Prop) (f : Nat→Num M) : Test→Prop
  | .eq x y => x.val f=y.val f
  | .lt x y => DiagramColumns.below (x.val f) (y.val f)
  | .beta x i a => EntryValue (x.val f) (i.val f) (a.val f)
  | .idx x y => w (x.val f) (y.val f)
  | .yes => True
  | .both s t => s.eval w f ∧ t.eval w f
  | .either s t => s.eval w f ∨ t.eval w f
  | .neg s => ¬s.eval w f
  | .imp s t => s.eval w f → t.eval w f
  | .all i s => ∀ x, s.eval w (fun j => if j=i then x else f j)
  | .ex i s => ∃ x, s.eval w (fun j => if j=i then x else f j)

private theorem enter_read (f : Nat→NT B F) (η : Env M B F) (i) (x : Num M) :
    (fun j => (enter f i j).eval (η.pushBound x)) = fun j => if j=i then x else (f j).eval η := by
  funext j
  by_cases h : j=i
  · subst j; simp only [enter,if_true]; rfl
  · simp only [enter,if_neg h,Term.eval_weakenBound]

private theorem Test.read (s : Test) (w : Binary) (f : Nat→NT B F) (η : Env M B F) :
    (s.write w f).satisfies η ↔ s.eval (Rel w) (fun j => (f j).eval η) := by
  induction s generalizing B with
  | eq | lt | beta | idx | yes =>
    simp only [Test.write,Test.eval,Formula.satisfies,Expr.read,DiagramColumns.below_read,DiagramFormula.entry_read,at₂_read]
  | both _ _ a b => exact and_congr (a _ _) (b _ _)
  | either _ _ a b => exact or_congr (a _ _) (b _ _)
  | neg _ a => exact not_congr (a _ _)
  | imp _ _ a b => exact imp_congr (a _ _) (b _ _)
  | all i s a => exact forall_congr' fun v => (a _ _).trans (by rw [enter_read])
  | ex i s a => exact exists_congr fun v => (a _ _).trans (by rw [enter_read])

private theorem Test.arithmetic (s : Test) {w : Binary} (ar : Arithmetic w) (f : Nat→NT B F) :
    Arithmetic (s.write w f) := by
  induction s generalizing B with
  | eq => rfl
  | yes => trivial
  | lt => exact ⟨rfl,rfl⟩
  | beta => exact CertificateSyntax.beta_arithmetic ..
  | idx => simp only [Test.write,at₂]; exact arithmetic_subst _ _ ar
  | both _ _ a b | either _ _ a b | imp _ _ a b => exact ⟨a _,b _⟩
  | neg _ a => exact a _
  | all _ _ a | ex _ _ a => exact ⟨rfl,a _⟩

private abbrev T := Nat → Test
private def ex (s : Expr→T) : T := fun i => .ex i (s (.var i) (i+1))
private def all (s : Expr→T) : T := fun i => .all i (s (.var i) (i+1))
private def both (s t : T) : T := fun i => .both (s i) (t i)
private def either (s t : T) : T := fun i => .either (s i) (t i)
private def imp (s t : T) : T := fun i => .imp (s i) (t i)
private def notT (s : T) : T := fun i => .neg (s i)
private def eq (x y : Expr) : T := fun _ => .eq x y
private def lt (x y : Expr) : T := fun _ => .lt x y
private def beta (x i a : Expr) : T := fun _ => .beta x i a
private def idx (x y : Expr) : T := fun _ => .idx x y

/-- Index zero of the beta array contains the length. Missing coefficients are zero. -/
private def co (x i a : Expr) := ex fun n => both (beta x .zero n) <| either
  (both (lt i n) (beta x (.succ i) a)) (both (notT (lt i n)) (eq a .zero))

private def within (cap : Option Expr) (i : Expr) : T :=
  match cap with | none => fun _ => .yes | some a => idx i a

private def same (x y i : Expr) := ex fun v => both (co x i v) (co y i v)
private def less (x y i : Expr) := ex fun u => ex fun v => both (co x i u) (both (co y i v) (lt u v))
private def lext (cap : Option Expr) (x y : Expr) := either
  (both (all fun j => imp (within cap j) (same x y j)) (lt x y))
  (ex fun i => both (within cap i) <| both (less x y i)
    (all fun j => imp (idx i j) (imp (within cap j) (same x y j))))
private def empty (cap : Option Expr) (x : Expr) :=
  all fun j => imp (within cap j) (co x j .zero)
private def head (cap : Option Expr) (x i : Expr) := both (within cap i) <| both
  (notT (co x i .zero)) (all fun j => imp (idx i j) (imp (within cap j) (co x j .zero)))

private def Co (x i a : Num M) := ∃ n, EntryValue x (zero M) n ∧
  ((below i n ∧ EntryValue x (succ i) a) ∨ (¬below i n ∧ a=zero M))
private def Cut (w : Num M→Num M→Prop) (cap : Option (Num M)) (i : Num M) : Prop :=
  match cap with | none => True | some a => w i a
private def Same (x y i : Num M) := ∃ v, Co x i v ∧ Co y i v
private def Less (x y i : Num M) := ∃ u v, Co x i u ∧ Co y i v ∧ below u v
private def Lex (w : Num M→Num M→Prop) (cap : Option (Num M)) (x y : Num M) : Prop :=
  ((∀ j, Cut w cap j → Same x y j) ∧ below x y) ∨
    ∃ i, Cut w cap i ∧ Less x y i ∧ ∀ j, w i j → Cut w cap j → Same x y j
private def EmptyAt (w : Num M→Num M→Prop) (cap : Option (Num M)) (x : Num M) := ∀ j, Cut w cap j → Co x j (zero M)
private def HeadAt (w : Num M→Num M→Prop) (cap : Option (Num M)) (x i : Num M) := Cut w cap i ∧
  ¬Co x i (zero M) ∧ ∀ j,w i j → Cut w cap j → Co x j (zero M)


private def sector (c : Option Expr) : T :=
  both (all fun x => either (empty c x) (ex fun i => head c x i)) <| both
    (all fun x => all fun y => imp (empty c y) (imp (lext c x y) (both (empty c x) (lt x y))))
    (all fun x => all fun y => all fun i => all fun j => all fun m => all fun n =>
      imp (head c x i) (imp (head c y j) (imp (co x i m) (imp (co y j n) (imp (lext c x y)
        (either (idx i j) (both (eq i j) (either (lt m n) (both (eq m n) (lext (some j) x y))))))))))

private def Sector (w : Num M→Num M→Prop) (c : Option (Num M)) : Prop :=
  (∀ x, EmptyAt w c x ∨ ∃ i, HeadAt w c x i) ∧
  (∀ x y, EmptyAt w c y → Lex w c x y → EmptyAt w c x ∧ below x y) ∧
  (∀ x y i j m n, HeadAt w c x i → HeadAt w c y j → Co x i m → Co y j n → Lex w c x y →
       w i j ∨ i=j ∧ (below m n ∨ m=n ∧ Lex w (some j) x y))

private def guard : T := both (all fun x => all fun i => ex fun v => co x i v)
  (both (sector none) (all fun a => sector (some a)))

private def Guard (w : Num M→Num M→Prop) := (∀ x i : Num M, ∃ v, Co x i v) ∧
  Sector w none ∧ ∀ a, Sector w (some a)

private abbrev zterm {B F : SortContext sig} : NT B F := .app Func.zero .nil
private abbrev fv {B F : SortContext sig} (v : Variable F N) : NT B F := .fvar v
private abbrev bv {B F : SortContext sig} (v : Variable B N) : NT B F := .bvar v
private abbrev mm (x : NT B F) (p : ST B F) : Formula sig B F := .rel () (.cons x (.cons p .nil))

private def key {α : Type} (x y a b c : α) : Nat→α
  | 0 => x | 1 => y | 2 => a | 3 => b | _ => c

private theorem key_read (x y a b c : NT B F) (η : Env M B F) :
    (fun i => (key x y a b c i).eval η) = key (x.eval η) (y.eval η) (a.eval η) (b.eval η) (c.eval η) := by
  funext i; rcases i with _|_|_|_|i <;> rfl

private def guardAt (w : Binary) : Formula sig B F := (guard 0).write w (fun _ => zterm)

private theorem guard_read (w : Binary) (η : Env M B F) : (guardAt w).satisfies η ↔ Guard (M:=M) (Rel w) := by
  rw [guardAt,Test.read]; rfl

private def lexAt (w : Binary) (cap : Option (NT B F)) (x y : NT B F) : Formula sig B F :=
  (lext (cap.map (fun _ => .var 2)) (.var 0) (.var 1) 5).write w (key x y (cap.getD zterm) zterm zterm)

private theorem lex_read (w : Binary) (cap : Option (NT B F)) (x y : NT B F) (η : Env M B F) :
    (lexAt w cap x y).satisfies η ↔ Lex (Rel w) (cap.map (Term.eval η)) (x.eval η) (y.eval η) := by
  rw [lexAt,Test.read,key_read]; cases cap <;> rfl

def formula (w : Binary) : Binary := .disj
  (.conj (guardAt w) (lexAt w none (fv .here) (fv (.there .here))))
  (.conj (.neg (guardAt w)) (DiagramColumns.belowAt (fv .here) (fv (.there .here))))

private theorem formula_read (w : Binary) (x y : Num M) : Rel (formula w) x y ↔
    (Guard (M:=M) (Rel w) ∧ Lex (Rel w) none x y) ∨ (¬Guard (M:=M) (Rel w) ∧ below x y) := by
  change ((formula w).satisfies _) ↔ _
  simp only [formula,Formula.satisfies,guard_read,lex_read,DiagramColumns.below_read]
  rfl

theorem formula_arithmetic {w : Binary} (ar : Arithmetic w) : Arithmetic (formula w) :=
  ⟨⟨Test.arithmetic _ ar _,Test.arithmetic _ ar _⟩,Test.arithmetic _ ar _,rfl,rfl⟩

private def imageForm (w : Binary) (t : T) : OpenFormula sig [N,N,N,N,S] := .existsE N <|
  .conj (mm (bv .here) (.fvar (.there (.there (.there (.there .here)))))) <|
    (t 5).write w (key (fv .here) (bv .here) (fv (.there .here)) (fv (.there (.there .here))) (fv (.there (.there (.there .here)))))

private theorem image_set {n} (hM : Theory.Models M (theory n)) (w : Binary) (ar : Arithmetic w)
    (t : T) (P : Real M) (a b c : Num M) : ∃ Q : Real M, ∀ y, member y Q ↔
      ∃ x, member x P ∧ (t 5).eval (Rel w) (key y x a b c) := by
  have ok : ArithMatrix (imageForm w t) := ⟨rfl,trivial,arithmeticWithParameters _ (Test.arithmetic _ ar _)⟩
  obtain ⟨Q,q⟩ := DiagramColumns.comprehension_read _ (hM _ (.comprehension _ (.matrix ok)))
    ((((Env.empty (M:=M)).pushFree (sort:=S) P).pushFree (sort:=N) c).pushFree (sort:=N) b |>.pushFree (sort:=N) a)
  refine ⟨Q,fun y => (q y).trans ?_⟩
  simp only [imageForm,Formula.satisfies,Test.read,key_read]; rfl

private def capSyntax (c : Option α) : Option Expr := c.map fun _ => .var 2

private theorem empty_set {n} (hM : Theory.Models M (theory n)) (w : Binary) (ar : Arithmetic w)
    (P : Real M) (c : Option (Num M)) : ∃ Q : Real M, ∀ y, member y Q ↔ member y P ∧ EmptyAt (Rel w) c y := by
  obtain ⟨Q,q⟩ := image_set hM w ar (both (eq (.var 0) (.var 1)) (empty (capSyntax c) (.var 0)))
    P (c.getD (zero M)) (zero M) (zero M)
  refine ⟨Q,fun y => (q y).trans ?_⟩
  have h : (∃ x, member x P ∧ y=x ∧ EmptyAt (Rel w) c y) ↔ member y P ∧ EmptyAt (Rel w) c y := by simp
  apply Iff.trans _ h; cases c <;> rfl

private theorem head_image {n} (hM : Theory.Models M (theory n)) (w : Binary) (ar : Arithmetic w)
    (P : Real M) (c : Option (Num M)) : ∃ Q : Real M, ∀ i, member i Q ↔ ∃ x, member x P ∧ HeadAt (Rel w) c x i := by
  obtain ⟨Q,q⟩ := image_set hM w ar (head (capSyntax c) (.var 1) (.var 0))
    P (c.getD (zero M)) (zero M) (zero M)
  refine ⟨Q,fun y => (q y).trans ?_⟩; cases c <;> rfl

private theorem head_fiber {n} (hM : Theory.Models M (theory n)) (w : Binary) (ar : Arithmetic w)
    (P : Real M) (c : Option (Num M)) (i : Num M) : ∃ Q : Real M, ∀ x, member x Q ↔ member x P ∧ HeadAt (Rel w) c x i := by
  obtain ⟨Q,q⟩ := image_set hM w ar (both (eq (.var 0) (.var 1)) (head (capSyntax c) (.var 0) (.var 3)))
    P (c.getD (zero M)) i (zero M)
  refine ⟨Q,fun y => (q y).trans ?_⟩
  have h : (∃ x, member x P ∧ y=x ∧ HeadAt (Rel w) c y i) ↔ member y P ∧ HeadAt (Rel w) c y i := by simp
  apply Iff.trans _ h; cases c <;> rfl

private theorem coeff_image {n} (hM : Theory.Models M (theory n)) (w : Binary) (ar : Arithmetic w)
    (P : Real M) (i : Num M) : ∃ Q : Real M, ∀ v, member v Q ↔ ∃ x, member x P ∧ Co x i v := by
  obtain ⟨Q,q⟩ := image_set hM w ar (co (.var 1) (.var 3) (.var 0)) P (zero M) i (zero M)
  exact ⟨Q,q⟩

private theorem coeff_fiber {n} (hM : Theory.Models M (theory n)) (w : Binary) (ar : Arithmetic w)
    (P : Real M) (i v : Num M) : ∃ Q : Real M, ∀ x, member x Q ↔ member x P ∧ Co x i v := by
  obtain ⟨Q,q⟩ := image_set hM w ar (both (eq (.var 0) (.var 1)) (co (.var 0) (.var 3) (.var 4))) P (zero M) i v
  refine ⟨Q,fun y => (q y).trans ?_⟩
  change (∃ x, member x P ∧ y=x ∧ Co y i v) ↔ _; simp



private def Minimum (r : Num M→Num M→Prop) := ∀ P : Real M, (∃ x, member x P) →
   ∃ x, member x P ∧ ∀ y, r y x → ¬member y P

private theorem base_minimum (hM : Theory.Models M (theory 1)) (p : FragmentPresentation 1) :
    Minimum (M:=M) (Rel p.formula) :=
  (Item1CounterexampleSource.satisfies_iff_minimal language.toMembership _ M).mp
    ((Item1CounterexampleSource.satisfies_iff_minimumSentence language.toMembership _ M).mpr
      (p.proof.sound hM Env.empty))

private theorem leading_step (hM : Theory.Models M (theory 1)) (p : FragmentPresentation 1)
    (total : ∀ x i : Num M, ∃ v, Co x i v) (c : Option (Num M)) (sector : Sector (Rel p.formula) c)
    (ih : ∀ i, Cut (Rel p.formula) c i → Minimum (Lex (Rel p.formula) (some i))) :
    Minimum (Lex (Rel p.formula) c) := by
  intro P inhabited
  by_cases zeroCase : ∃ x, member x P ∧ EmptyAt (Rel p.formula) c x
  · obtain ⟨x,hx⟩ := zeroCase
    obtain ⟨Z,hZ⟩ := empty_set hM p.formula p.arithmetic P c
    obtain ⟨u,hu,minU⟩ := fragmentLeastNumber hM Z ⟨x,(hZ x).mpr hx⟩
    obtain ⟨up,uz⟩ := (hZ u).mp hu
    refine ⟨u,up,fun y yu yp => ?_⟩
    obtain ⟨yz,lt⟩ := sector.2.1 y u uz yu
    exact minU y lt ((hZ y).mpr ⟨yp,yz⟩)
  have hasHead (x) (xp : member x P) : ∃ i, HeadAt (Rel p.formula) c x i :=
    (sector.1 x).resolve_left fun h => zeroCase ⟨x,xp,h⟩
  obtain ⟨x,xp⟩ := inhabited
  obtain ⟨i,xi⟩ := hasHead x xp
  obtain ⟨A,hA⟩ := head_image hM p.formula p.arithmetic P c
  obtain ⟨b,hb,minB⟩ := base_minimum hM p A ⟨i,(hA _).mpr ⟨x,xp,xi⟩⟩
  obtain ⟨z,zp,zb⟩ := (hA b).mp hb
  obtain ⟨B,hB⟩ := head_fiber hM p.formula p.arithmetic P c b
  obtain ⟨m,zm⟩ := total z b
  obtain ⟨C,hC⟩ := coeff_image hM p.formula p.arithmetic B b
  obtain ⟨n,nn,minN⟩ := fragmentLeastNumber hM C ⟨m,(hC m).mpr ⟨z,(hB _).mpr ⟨zp,zb⟩,zm⟩⟩
  obtain ⟨v,vb,vn⟩ := (hC n).mp nn
  obtain ⟨D,hD⟩ := coeff_fiber hM p.formula p.arithmetic B b n
  obtain ⟨u,hu,minU⟩ := ih b zb.1 D ⟨v,(hD _).mpr ⟨vb,vn⟩⟩
  obtain ⟨ub,un⟩ := (hD u).mp hu
  obtain ⟨up,headU⟩ := (hB u).mp ub
  refine ⟨u,up,fun y yu yp => ?_⟩
  obtain ⟨a,ya⟩ := hasHead y yp
  obtain ⟨m,ym⟩ := total y a
  rcases sector.2.2 y u a b m n ya headU ym un yu with earlier | ⟨rfl,rest⟩
  · exact minB a earlier ((hA a).mpr ⟨y,yp,ya⟩)
  · have yb := (hB y).mpr ⟨yp,ya⟩
    rcases rest with earlier|⟨rfl,lt⟩
    · exact minN m earlier ((hC m).mpr ⟨y,yb,ym⟩)
    · exact minU y lt ((hD y).mpr ⟨yb,ym⟩)

private def localGood (w : Binary) : OpenFormula sig [N] := .forallE S <|
  .imp (.existsE N (mm (bv .here) (.bvar (.there .here)))) <| .existsE N <|
    .conj (mm (bv .here) (.bvar (.there .here))) (.forallE N <|
      .imp (lexAt w (some (fv .here)) (bv .here) (bv (.there .here)))
        (.neg (mm (bv .here) (.bvar (.there (.there .here))))))

private theorem local_read (w : Binary) (a : Num M) : (localGood w).satisfies ((Env.empty (M:=M)).pushFree a) ↔
    Minimum (Lex (Rel w) (some a)) := by
  simp only [localGood,Formula.satisfies,lex_read]; rfl

private theorem local_prefix {w : Binary} (ar : Arithmetic w) : Prefix true 1 (localGood w) :=
  .all (.matrix ⟨⟨rfl,trivial⟩,rfl,trivial,rfl,arithmeticWithParameters _ (Test.arithmetic _ ar _),trivial⟩)

private def complementAt : OpenFormula sig [N,S] := .neg (mm (fv .here) (.fvar (.there .here)))

private theorem minimum (hM : Theory.Models M (theory 1)) (p : FragmentPresentation 1) :
    Minimum (M:=M) (Rel (formula p.formula)) := by
  by_cases g : Guard (M:=M) (Rel p.formula)
  · obtain ⟨G,hG⟩ := DiagramColumns.comprehension_read _ (hM _ (.comprehension _ (local_prefix p.arithmetic))) (Env.empty (M:=M))
    have good (a : Num M) : member a G ↔ Minimum (Lex (Rel p.formula) (some a)) := (hG a).trans (local_read ..)
    obtain ⟨Z,hZ⟩ := DiagramColumns.comprehension_read _ (hM _ (.comprehension complementAt (.matrix trivial)))
      ((Env.empty (M:=M)).pushFree (sort:=S) G)
    have bad (a : Num M) : member a Z ↔ ¬member a G := hZ a
    have allGood (a : Num M) : member a G := by
      by_contra no
      obtain ⟨b,bz,minB⟩ := base_minimum hM p Z ⟨a,(bad a).mpr no⟩
      apply (bad b).mp bz
      apply (good b).mpr
      exact leading_step hM p g.1 (some b) (g.2.2 b) fun i ib =>
        (good i).mp (Classical.byContradiction (fun miss => minB i ib ((bad i).mpr miss)))
    have whole := leading_step hM p g.1 none g.2.1 (fun i _ => (good i).mp (allGood i))
    intro P inh
    obtain ⟨x,hx,minX⟩ := whole P inh
    refine ⟨x,hx,fun y yx => minX y ?_⟩
    rcases (formula_read ..).mp yx with h|h
    · exact h.2
    · exact (h.1 g).elim
  · intro P inh
    obtain ⟨x,hx,minX⟩ := fragmentLeastNumber hM P inh
    refine ⟨x,hx,fun y yx => minX y ?_⟩
    exact ((formula_read ..).mp yx).elim (fun h => (g h.1).elim) And.right

noncomputable def derivation (p : FragmentPresentation 1) :
    HilbertDerivation (theory 1) [] (Item1IntrinsicSevenChallenger.sentence (formula p.formula)) := fragmentDerive (by
  intro M hM
  apply (Item1CounterexampleSource.satisfies_iff_minimumSentence language.toMembership _ M).mp
  exact (Item1CounterexampleSource.satisfies_iff_minimal language.toMembership _ M).mpr (minimum hM p))


def coefficient (x i : Nat) : Nat := if i<x.beta 0 then x.beta (i+1) else 0

private theorem coeff_standard (x i v : Nat) : Co (M:=fullModel) x i v ↔ coefficient x i=v := by
  simp only [Co,StandardCertificateTrace.betaEntry,StandardCertificateTrace.below_iff]
  change (∃ n, x.beta 0=n ∧ (i<n ∧ x.beta (i+1)=v ∨ ¬i<n ∧ v=0)) ↔ _
  by_cases h : i<x.beta 0 <;> simp [coefficient,h,eq_comm]

private abbrev Cuts (p : Presentation) (c : Option Nat) := Cut (M:=fullModel) p.lt c

private def StdLex (p : Presentation) (c : Option Nat) (x y : Nat) : Prop :=
  ((∀ j, Cuts p c j → coefficient x j=coefficient y j) ∧ x<y) ∨
    ∃ i, Cuts p c i ∧ coefficient x i<coefficient y i ∧
      ∀ j, p.lt i j → Cuts p c j → coefficient x j=coefficient y j

private def NoHead (p : Presentation) (c : Option Nat) (x : Nat) := ∀ j, Cuts p c j → coefficient x j=0
private def IsHead (p : Presentation) (c : Option Nat) (x i : Nat) := Cuts p c i ∧ coefficient x i≠0 ∧
  ∀ j, p.lt i j → Cuts p c j → coefficient x j=0

private theorem lex_std (p : Presentation) (c : Option Nat) (x y : Nat) :
    Lex (M:=fullModel) (Rel p.formula) c x y ↔ StdLex p c x y := by
  simp only [Lex,Same,Less,coeff_standard,StandardCertificateTrace.below_iff,StdLex,Cuts]
  simp [eq_comm,Presentation.lt]; rfl

private theorem noHead_std (p : Presentation) (c : Option Nat) (x : Nat) :
    EmptyAt (M:=fullModel) (Rel p.formula) c x ↔ NoHead p c x := by
  simp only [EmptyAt,NoHead,coeff_standard]; rfl

private theorem head_std (p : Presentation) (c : Option Nat) (x i : Nat) :
    HeadAt (M:=fullModel) (Rel p.formula) c x i ↔ IsHead p c x i := by
  simp only [HeadAt,IsHead,coeff_standard]; rfl

private theorem max_bounded (p : Presentation) (pred : Nat→Prop) (n : Nat)
    (bound : ∀ i, pred i → i<n) (inh : ∃ i,pred i) :
    ∃ b, pred b ∧ ∀ i,pred i → ¬p.lt b i := by
  classical
  let A := (Finset.range n).filter pred
  have mem (i) : i∈A ↔ pred i := by
    simp only [A,Finset.mem_filter,Finset.mem_range]; exact ⟨And.right,fun h => ⟨bound i h,h⟩⟩
  obtain ⟨i,hi⟩ := inh
  obtain ⟨b,hb,hmax⟩ := A.exists_max_image (Ordinal.typein p.lt) ⟨i,(mem i).mpr hi⟩
  exact ⟨b,(mem b).mp hb,fun j hj bj => ((Ordinal.typein_lt_typein p.lt).mpr bj).not_ge (hmax j ((mem j).mpr hj))⟩

private theorem has_head (p : Presentation) (c : Option Nat) (x : Nat) :
    NoHead p c x ∨ ∃ b, IsHead p c x b := by
  classical
  by_cases h : ∃ i, Cuts p c i ∧ coefficient x i≠0
  · obtain ⟨b,hb,m⟩ := max_bounded p _ (x.beta 0) (fun i h => by
      by_contra hi; exact h.2 (by simp [coefficient,hi])) h
    exact .inr ⟨b,hb.1,hb.2,fun j bj cj => Classical.byContradiction (fun bad => m j ⟨cj,bad⟩ bj)⟩
  · exact .inl (fun j hj => Classical.byContradiction (fun ne => h ⟨j,hj,ne⟩))

private theorem to_empty (p : Presentation) (c : Option Nat) (x y : Nat)
    (hy : NoHead p c y) (xy : StdLex p c x y) : NoHead p c x ∧ x<y := by
  rcases xy with ⟨agree,lt⟩|⟨i,ci,lt,_⟩
  · exact ⟨fun j hj => (agree j hj).trans (hy j hj),lt⟩
  · exact (Nat.not_lt_zero _ (lt.trans_eq (hy i ci))).elim

private theorem cut_down (p : Presentation) (c : Option Nat) {i j : Nat} (ji : p.lt j i) (ci : Cuts p c i) :
    Cuts p c j := by
  cases c with
  | none => trivial
  | some a => exact p.transitive ji ci

private theorem head_step (p : Presentation) (c : Option Nat) (x y a b : Nat) (ha : IsHead p c x a)
    (hb : IsHead p c y b) (xy : StdLex p c x y) :
    p.lt a b ∨ a=b ∧ (coefficient x a<coefficient y b ∨ coefficient x a=coefficient y b ∧ StdLex p (some b) x y) := by
  rcases p.comparable a b with rfl|smaller|larger
  · right; refine ⟨rfl,?_⟩
    rcases xy with ⟨same,lt⟩|⟨i,ci,lt,same⟩
    · exact .inr ⟨same _ hb.1,.inl ⟨fun j jb => same j (cut_down p c jb hb.1),lt⟩⟩
    · rcases p.comparable i a with rfl|ia|ai
      · exact .inl lt
      · exact .inr ⟨same a ia hb.1,.inr ⟨i,ia,lt,fun j ij ja => same j ij (cut_down p c ja hb.1)⟩⟩
      · exact (Nat.not_lt_zero _ (lt.trans_eq (hb.2.2 i ai ci))).elim
  · exact .inl smaller
  · exfalso
    rcases xy with ⟨same,_⟩|⟨i,ci,lt,same⟩
    · exact ha.2.1 ((same a ha.1).trans (hb.2.2 a larger ha.1))
    · rcases p.comparable i b with rfl|ib|bi
      · exact ha.2.1 ((same a larger ha.1).trans (hb.2.2 a larger ha.1))
      · exact ha.2.1 ((same a (p.transitive ib larger) ha.1).trans (hb.2.2 a larger ha.1))
      · exact Nat.not_lt_zero _ (lt.trans_eq (hb.2.2 i bi ci))

private theorem standard_sector (p : Presentation) (c : Option Nat) : Sector (M:=fullModel) (Rel p.formula) c := by
  simp only [Sector,noHead_std,head_std,lex_std,coeff_standard,StandardCertificateTrace.below_iff]
  refine ⟨has_head p c,to_empty p c,?_⟩
  rintro x y i j _ _ hx hy rfl rfl
  exact head_step p c x y i j hx hy

private theorem std_guard (p : Presentation) : Guard (M:=fullModel) (Rel p.formula) :=
  ⟨fun x i => ⟨coefficient x i,(coeff_standard ..).mpr rfl⟩,standard_sector p none,fun a => standard_sector p (some a)⟩

theorem standard (p : Presentation) (x y : Nat) : interprets (formula p.formula) x y ↔
    ((∀ j, coefficient x j=coefficient y j) ∧ x<y) ∨
    ∃ i, coefficient x i<coefficient y i ∧ ∀ j,p.lt i j → coefficient x j=coefficient y j := by
  change Rel (M:=fullModel) (formula p.formula) x y ↔ _
  rw [formula_read]
  simp only [std_guard,true_and,not_true_eq_false,false_and,or_false,lex_std,StdLex,Cuts,Cut,forall_const]



private def width (x y : Nat) := x.beta 0 + y.beta 0

private theorem outside (x y j : Nat) (h : ¬j<width x y) : coefficient x j=coefficient y j := by
  have hx : ¬ j<x.beta 0 := by unfold width at h; omega
  have hy : ¬ j<y.beta 0 := by unfold width at h; omega
  simp only [coefficient,if_neg hx,if_neg hy]

private theorem bounded (p : Presentation) (x y : Nat) : interprets (formula p.formula) x y ↔
    ((∀ j<width x y, coefficient x j=coefficient y j) ∧ x<y) ∨
    ∃ i<width x y, coefficient x i<coefficient y i ∧
      ∀ j<width x y,p.lt i j → coefficient x j=coefficient y j := by
  rw [standard]
  constructor
  · rintro (⟨allEq,lt⟩|⟨i,lt,rest⟩)
    · exact .inl ⟨fun j _ => allEq j,lt⟩
    · exact .inr ⟨i,Classical.byContradiction (fun h => lt.ne (outside x y i h)),lt,fun j _ => rest j⟩
  · rintro (⟨allEq,lt⟩|⟨i,_,lt,rest⟩)
    · exact .inl ⟨fun j => if h : j<width x y then allEq j h else outside x y j h,lt⟩
    · exact .inr ⟨i,lt,fun j ij => if h : j<width x y then rest j h ij else outside x y j h⟩

private theorem both_comp {α} [Primcodable α] {P Q : α→Prop} (a : ComputablePred P) (b : ComputablePred Q) :
    ComputablePred (fun t => P t ∧ Q t) := by
  classical
  apply Computable.computablePred
  exact (Primrec.and.to_comp.comp a.decide b.decide).of_eq (by simp)

private theorem either_comp {α} [Primcodable α] {P Q : α→Prop} (a : ComputablePred P) (b : ComputablePred Q) :
    ComputablePred (fun t => P t ∨ Q t) := by
  classical
  apply Computable.computablePred
  exact (Primrec.or.to_comp.comp a.decide b.decide).of_eq (by simp)

private theorem prec_comp {α β} [Primcodable α] [Primcodable β] {P : β→Prop} (p : ComputablePred P) {f : α→β}
    (h : Computable f) : ComputablePred (fun t => P (f t)) := by
  classical
  exact Computable.computablePred (p.decide.comp h)

private def accum (f : Nat→Bool) (n : Nat) : Bool := n.rec (motive:=fun _ => Bool) true (fun j prior => prior && f j)

private theorem accum_read (f : Nat→Bool) (n : Nat) : accum f n=true ↔ ∀ j<n, f j=true := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    change (accum f n && f n)=true ↔ _
    rw [Bool.and_eq_true,ih]
    exact ⟨fun ⟨a,b⟩ j jn => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ jn)).elim (a j) (fun eq => eq ▸ b),
      fun a => ⟨fun j jn => a j (by omega),a n (by omega)⟩⟩

private theorem all_comp {α} [Primcodable α] {P : α×Nat→Prop} (p : ComputablePred P) {n : α→Nat}
    (h : Computable n) : ComputablePred (fun a => ∀ j<n a, P (a,j)) := by
  classical
  let f (a : α) (i : Nat) := decide (P (a,i))
  have run : Computable fun a => accum (f a) (n a) := by
    have bit : Computable (fun s : α × (Nat×Bool) => f s.1 s.2.1) :=
      p.decide.comp (Computable.fst.pair (Computable.fst.comp Computable.snd))
    have prior : Computable (fun s : α × (Nat×Bool) => s.2.2) := Computable.snd.comp Computable.snd
    exact Computable.nat_rec h (Computable.const true) (h := fun a s => s.2 && f a s.1) (Primrec.and.to_comp.comp prior bit)
  apply Computable.computablePred; apply run.of_eq; intro a
  apply Bool.eq_iff_iff.mpr; simp [accum_read,f]

private theorem ex_comp {α} [Primcodable α] {P : α×Nat→Prop} (p : ComputablePred P) {n : α→Nat} (h : Computable n) :
    ComputablePred (fun a => ∃ j<n a, P (a,j)) :=
  (all_comp p.not h).not.of_eq fun _ => by simp

private theorem beta_rec : Primrec₂ Nat.beta := by
  have a : Primrec (fun i : Nat => i.unpair.1) := Primrec.nat_iff.mpr Nat.Primrec.left
  have b : Primrec (fun i : Nat => i.unpair.2) := Primrec.nat_iff.mpr Nat.Primrec.right
  exact Primrec.nat_mod.comp (a.comp Primrec.fst) (Primrec.succ.comp
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) (b.comp Primrec.fst)))

private theorem width_rec : Primrec₂ width :=
  Primrec.nat_add.comp (beta_rec.comp Primrec.fst (Primrec.const 0)) (beta_rec.comp Primrec.snd (Primrec.const 0))

private theorem coeff_rec : Primrec₂ coefficient := by
  exact Primrec.ite (Primrec.nat_lt.comp Primrec.snd (beta_rec.comp Primrec.fst (Primrec.const 0)))
    (beta_rec.comp Primrec.fst (Primrec.succ.comp Primrec.snd)) (Primrec.const 0)

private theorem equal_coeff {α} [Primcodable α] {x y i : α→Nat} (xc : Primrec x) (yc : Primrec y) (ic : Primrec i) :
    ComputablePred (fun a => coefficient (x a) (i a) = coefficient (y a) (i a)) := by
  classical
  apply Computable.computablePred
  exact (Primrec.eq.comp (coeff_rec.comp xc ic) (coeff_rec.comp yc ic)).decide.to_comp

private theorem recursive (p : Presentation) : ComputablePred (fun t : Nat × Nat => interprets (formula p.formula) t.1 t.2) := by
  classical
  let A := Nat×Nat
  let J := A×Nat
  let K := J×Nat
  have xc : Primrec (fun z : J => z.1.1) := Primrec.fst.comp Primrec.fst
  have yc : Primrec (fun z : J => z.1.2) := Primrec.snd.comp Primrec.fst
  have ic : Primrec (fun z : J => z.2) := Primrec.snd
  have outer := all_comp (equal_coeff xc yc ic) width_rec.to_comp
  have numeric : ComputablePred (fun z : A => z.1<z.2) :=
    Computable.computablePred (Primrec.nat_lt.comp Primrec.fst Primrec.snd).decide.to_comp
  have innerLess : ComputablePred (fun z : J => coefficient z.1.1 z.2 < coefficient z.1.2 z.2) :=
    Computable.computablePred (Primrec.nat_lt.comp (coeff_rec.comp xc ic) (coeff_rec.comp yc ic)).decide.to_comp
  have ij : ComputablePred (fun z : K => p.lt z.1.2 z.2) :=
    prec_comp p.recursive ((ic.comp Primrec.fst).pair Primrec.snd).to_comp
  have eq := equal_coeff (xc.comp Primrec.fst) (yc.comp Primrec.fst) (Primrec.snd (α:=J) (β:=Nat))
  have impl : ComputablePred (fun z : K => p.lt z.1.2 z.2 → coefficient z.1.1.1 z.2=coefficient z.1.1.2 z.2) :=
    (either_comp ij.not eq).of_eq (fun _ => or_iff_not_imp_left.trans (by simp))
  have inner := all_comp impl (width_rec.comp xc yc).to_comp
  have algorithm := either_comp (both_comp outer numeric) (ex_comp (both_comp innerLess inner) width_rec.to_comp)
  exact algorithm.of_eq fun z => (bounded p z.1 z.2).symm



private theorem transitive (p : Presentation) (x y z : Nat) (xy : interprets (formula p.formula) x y)
    (yz : interprets (formula p.formula) y z) : interprets (formula p.formula) x z := by
  apply (standard ..).mpr
  rcases (standard ..).mp xy with ⟨eqXY,ltXY⟩ | ⟨i,xi,aboveI⟩ <;>
    rcases (standard ..).mp yz with ⟨eqYZ,ltYZ⟩ | ⟨j,yj,aboveJ⟩
  · exact .inl ⟨fun j => (eqXY j).trans (eqYZ j),Nat.lt_trans ltXY ltYZ⟩
  · exact .inr ⟨j,(eqXY j).trans_lt yj,fun k jk => (eqXY k).trans (aboveJ k jk)⟩
  · exact .inr ⟨i,xi.trans_eq (eqYZ i),fun k ik => (aboveI k ik).trans (eqYZ k)⟩
  · rcases p.comparable i j with rfl|ij|ji
    · exact .inr ⟨i,Nat.lt_trans xi yj,fun k ik => (aboveI k ik).trans (aboveJ k ik)⟩
    · exact .inr ⟨j,(aboveI j ij).trans_lt yj,fun k jk => (aboveI k (p.transitive ij jk)).trans (aboveJ k jk)⟩
    · exact .inr ⟨i,xi.trans_eq (aboveJ i ji),fun k ik => (aboveI k ik).trans (aboveJ k (p.transitive ji ik))⟩

private theorem comparable (p : Presentation) (x y : Nat) :
    x=y ∨ interprets (formula p.formula) x y ∨ interprets (formula p.formula) y x := by
  by_cases diff : ∃ i,coefficient x i≠coefficient y i
  · obtain ⟨b,ne,maximal⟩ := max_bounded p _ (width x y) (fun i h => Classical.byContradiction (fun n => h (outside x y i n))) diff
    have higher (j) (bj : p.lt b j) : coefficient x j=coefficient y j := Classical.byContradiction (fun h => maximal j h bj)
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact .inr (.inl ((standard ..).mpr (.inr ⟨b,lt,higher⟩)))
    · exact .inr (.inr ((standard ..).mpr (.inr ⟨b,gt,fun j h => (higher j h).symm⟩)))
  · have eq (j) : coefficient x j=coefficient y j := Classical.byContradiction (fun h => diff ⟨j,h⟩)
    rcases lt_trichotomy x y with lt|same|gt
    · exact .inr (.inl ((standard ..).mpr (.inl ⟨eq,lt⟩)))
    · exact .inl same
    · exact .inr (.inr ((standard ..).mpr (.inl ⟨fun j => (eq j).symm,gt⟩)))

/-- A recursive presentation, proved well-ordered in the same Π¹₁ fragment,
    with finite natural coefficients indexed by the input well-order. -/
noncomputable def power (p : FragmentPresentation 1) : FragmentPresentation 1 where
  formula := formula p.formula
  arithmetic := formula_arithmetic p.arithmetic
  recursive := recursive p.toPresentation
  transitive := transitive p.toPresentation _ _ _
  comparable := comparable p.toPresentation
  derivation := mapDerivation (theory_sub_z2 _) (derivation p)
  proof := derivation p


#print axioms power


end BMSBounds.OrdinalPowerLower

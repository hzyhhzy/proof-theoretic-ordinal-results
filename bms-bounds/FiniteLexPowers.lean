import FragmentLower
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Computability.Primrec.List

/-! A uniform numerical comparison of lexicographic vectors of all internally
    finite lengths. A single projective comprehension instance supports
    induction on their length inside each Henkin model. -/
namespace BMSBounds.FiniteLexPowers

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramFormula (N S NT ST EntryValue)
open DiagramColumns (Num Real member below succ zero)
open CertifiedPresentation (Binary Rel)
open CertificateSyntax.Language (Expr Test existsN allN beta or and implies equal less)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
private abbrev Model := Structure.{0,0,0,0} sig
variable {M : Model}

private def sameD (x y i : Expr) := existsN (fun v => and (beta x (.succ i) v) (beta y (.succ i) v))
private def lessD (x y i : Expr) := existsN (fun a => existsN (fun b =>
  and (beta x (.succ i) a) (and (beta y (.succ i) b) (less a b))))
private def lex (k x y : Expr) : Test :=
  or (and (allN (fun j => implies (less j k) (sameD x y j))) (less x y))
    (existsN (fun i => and (less i k) (and (lessD x y i) (allN (fun j => implies (less i j) (implies (less j k) (sameD x y j)))))))

private def Same (x y i : Num M) := ∃ v, EntryValue x (succ i) v ∧ EntryValue y (succ i) v
private def Less (x y i : Num M) := ∃ a b, EntryValue x (succ i) a ∧ EntryValue y (succ i) b ∧ below a b
def Row (k x y : Num M) : Prop :=
  ((∀ j, below j k → Same x y j) ∧ below x y) ∨
  ∃ i, below i k ∧ Less x y i ∧ ∀ j, below i j → below j k → Same x y j

private def assign (k x y : NT B F) : Nat → NT B F
  | 0 => k | 1 => x | _ => y

def rowAt (k x y : NT B F) : Formula sig B F := (lex (.var 0) (.var 1) (.var 2) 3).write (assign k x y)

private theorem row_read (k x y : NT B F) (η : Env M B F) :
    (rowAt k x y).satisfies η ↔ Row (k.eval η) (x.eval η) (y.eval η) := by
  rw [rowAt,CertificateSyntax.Language.Pred.read]; rfl

private def guard : Test := and (allN (fun x => allN (fun i => existsN (fun a => beta x i a)))) <|
  and (allN (fun x => allN (fun y => implies (lex .zero x y) (less x y)))) <|
  allN (fun k => allN (fun x => allN (fun y => allN (fun a => allN (fun b =>
    implies (beta x (.succ k) a) (implies (beta y (.succ k) b) (implies (lex (.succ k) x y)
      (or (less a b) (and (equal a b) (lex k x y))))))))))

private def Guard (M : Model) : Prop := (∀ x i : Num M, ∃ a, EntryValue x i a) ∧
  (∀ x y : Num M, Row (zero M) x y → below x y) ∧
  (∀ k x y a b : Num M, EntryValue x (succ k) a → EntryValue y (succ k) b →
    Row (succ k) x y → below a b ∨ a=b ∧ Row k x y)

private def zeroT {B F : SortContext sig} : NT B F := .app Func.zero .nil
private def guardAt {B F : SortContext sig} : Formula sig B F := (guard 0).write (fun _ => zeroT)

private theorem guard_read (η : Env M B F) : guardAt.satisfies η ↔ Guard M := by
  rw [guardAt,CertificateSyntax.Language.Pred.read]; rfl

private def strip (x y : Expr) := allN (fun a => allN (fun b => implies (beta x .zero a)
  (implies (beta y .zero b) (or (less a b) (and (equal a b) (lex a x y))))))

private def Strip (x y : Num M) := ∀ a b, EntryValue x (zero M) a → EntryValue y (zero M) b →
    below a b ∨ a=b ∧ Row a x y

def formula : Binary :=
  let x : NT [] [N,N] := .fvar .here
  let y : NT [] [N,N] := .fvar (.there .here)
  .disj (.conj guardAt ((strip (.var 1) (.var 2) 3).write (assign zeroT x y)))
    (.conj (.neg guardAt) (DiagramColumns.belowAt x y))

theorem formula_read (x y : Num M) : Rel formula x y ↔ (Guard M ∧ Strip x y) ∨ (¬Guard M ∧ below x y) := by
  change (formula.satisfies _) ↔ _
  simp only [formula,Formula.satisfies,guard_read,CertificateSyntax.Language.Pred.read,DiagramColumns.below_read]
  rfl

private theorem test_arith (p : CertificateSyntax.Language.Pred) (env : Nat → NT B F) : Arithmetic (p.write env) := by
  induction p generalizing B with
  | eq => rfl
  | lt => exact ⟨rfl,rfl⟩
  | beta => exact CertificateSyntax.beta_arithmetic ..
  | conj p q hp hq | disj p q hp hq | imp p q hp hq => exact ⟨hp _,hq _⟩
  | all i p ih | ex i p ih => exact ⟨rfl,ih _⟩

theorem arithmetic : Arithmetic formula := ⟨⟨test_arith ..,test_arith ..⟩,test_arith ..,rfl,rfl⟩

private abbrev fv (v : Variable F N) : NT B F := .fvar v
private abbrev bv (v : Variable B N) : NT B F := .bvar v
private abbrev memAt (x : NT B F) (P : ST B F) : Formula sig B F := .rel () (.cons x (.cons P .nil))

private def image : OpenFormula sig [N,N,S] := .existsE N <|
  .conj (memAt (bv .here) (.fvar (.there (.there .here))))
    (DiagramFormula.entry (bv .here) (fv (.there .here)) (fv .here))

private def fiber : OpenFormula sig [N,N,N,S] :=
  .conj (memAt (fv .here) (.fvar (.there (.there (.there .here)))))
    (DiagramFormula.entry (fv .here) (fv (.there (.there .here))) (fv (.there .here)))

private def Minimum (r : Num M → Num M → Prop) := ∀ P : Real M, (∃ x, member x P) →
    ∃ x, member x P ∧ ∀ y, r y x → ¬member y P

private def localGood : OpenFormula sig [N] := .forallE S <|
  .imp (.existsE N (memAt (bv .here) (.bvar (.there .here)))) <| .existsE N <|
    .conj (memAt (bv .here) (.bvar (.there .here))) (.forallE N <|
      .imp (rowAt (fv .here) (bv .here) (bv (.there .here))) (.neg (memAt (bv .here) (.bvar (.there (.there .here))))))

private theorem local_read (k : Num M) : localGood.satisfies ((Env.empty (M := M)).pushFree k) ↔ Minimum (Row k) := by
  simp only [localGood,Formula.satisfies,row_read]; rfl

private theorem local_prefix : Prefix true 1 localGood :=
  .all (.matrix ⟨⟨rfl,trivial⟩,rfl,trivial,rfl,arithmeticWithParameters _ (test_arith ..),trivial⟩)

private theorem refine_leading {n : Nat} (hM : Theory.Models M (theory n)) (index : Num M)
    (total : ∀ x : Num M, ∃ a, EntryValue x index a)
    (r : Num M → Num M → Prop) (remaining : Num M → Num M → Num M → Prop)
    (retains : ∀ x y a b : Num M, EntryValue x index a → EntryValue y index b → r x y →
      below a b ∨ a=b ∧ remaining b x y) (min : ∀ b, Minimum (remaining b)) : Minimum r := by
  intro P inh
  have ar1 : ArithMatrix image := ⟨rfl,trivial,arithmeticWithParameters _ (CertificateSyntax.beta_arithmetic ..)⟩
  obtain ⟨A,readA⟩ := DiagramColumns.comprehension_read _ (hM _ (.comprehension _ (.matrix ar1)))
    (((Env.empty (M := M)).pushFree (sort := S) P).pushFree (sort := N) index)
  have imageA (a : Num M) : member a A ↔ ∃ x, member x P ∧ EntryValue x index a := by
    apply (readA a).trans
    simp only [image,Formula.satisfies,DiagramFormula.entry_read]; rfl
  obtain ⟨x,xp⟩ := inh
  obtain ⟨a,ax⟩ := total x
  obtain ⟨b,hb,leastB⟩ := fragmentLeastNumber hM A ⟨a,(imageA _).mpr ⟨x,xp,ax⟩⟩
  have ar2 : ArithMatrix fiber := ⟨trivial,arithmeticWithParameters _ (CertificateSyntax.beta_arithmetic ..)⟩
  obtain ⟨Q,readQ⟩ := DiagramColumns.comprehension_read _ (hM _ (.comprehension _ (.matrix ar2)))
    ((((Env.empty (M := M)).pushFree (sort := S) P).pushFree (sort := N) index).pushFree (sort := N) b)
  have fiberQ (y : Num M) : member y Q ↔ member y P ∧ EntryValue y index b := by
    apply (readQ y).trans
    simp only [fiber,Formula.satisfies,DiagramFormula.entry_read]; rfl
  obtain ⟨z,hz⟩ := (imageA b).mp hb
  obtain ⟨u,hu,leastU⟩ := min b Q ⟨z,(fiberQ _).mpr hz⟩
  obtain ⟨up,ub⟩ := (fiberQ _).mp hu
  refine ⟨u,up,fun y yu yp => ?_⟩
  obtain ⟨a,ya⟩ := total y
  rcases retains y u a b ya ub yu with earlier | ⟨rfl,less⟩
  · exact leastB _ earlier ((imageA _).mpr ⟨y,yp,ya⟩)
  · exact leastU _ less ((fiberQ _).mpr ⟨yp,ya⟩)

theorem minimum (hM : Theory.Models M (theory 1)) : Minimum (M := M) (Rel formula) := by
  by_cases good : Guard M
  · obtain ⟨W,hw⟩ := DiagramColumns.comprehension_read _ (hM _ (.comprehension localGood local_prefix))
      (Env.empty (M := M))
    have read (k : Num M) : member k W ↔ Minimum (Row k) := (hw k).trans (local_read k)
    have first : member (zero M) W := (read _).mpr fun P hP => by
      obtain ⟨x,hx,least⟩ := fragmentLeastNumber hM P hP
      exact ⟨x,hx,fun y hy => least y (good.2.1 _ _ hy)⟩
    have step (k) (mem : member k W) : member (succ k) W := (read _).mpr <|
      refine_leading hM (succ k) (fun x => good.1 x _) _ (fun _ => Row k) (good.2.2 k) (fun _ => (read _).mp mem)
    have inductionOnSets : ∀ P : Real M, (member (zero M) P ∧ (∀ k, member k P → member (succ k) P)) → ∀ k, member k P :=
      hM _ .induction
    have all (k) := (read k).mp (inductionOnSets W ⟨first,step⟩ k)
    apply refine_leading hM (zero M) (fun x => good.1 x _) _ Row _ all
    intro x y a b ax by' xy
    rcases (formula_read x y).mp xy with yes | no
    · rcases yes.2 a b ax by' with lt | ⟨rfl,same⟩
      · exact .inl lt
      · exact .inr ⟨rfl,same⟩
    · exact (no.1 good).elim
  · intro P nonempty
    obtain ⟨x,hx,least⟩ := fragmentLeastNumber hM P nonempty
    refine ⟨x,hx,fun y hy => least y ?_⟩
    exact ((formula_read y x).mp hy).elim (fun yes => (good yes.1).elim) And.right

noncomputable def derivation : HilbertDerivation (theory 1) [] (Item1IntrinsicSevenChallenger.sentence formula) := fragmentDerive (by
  intro M hM
  apply (Item1CounterexampleSource.satisfies_iff_minimumSentence language.toMembership _ M).mp
  exact (Item1CounterexampleSource.satisfies_iff_minimal language.toMembership _ M).mpr (minimum hM))


private def digit (x i : Nat) := x.beta (i+1)
private def StdRow (k x y : Nat) : Prop :=
  ((∀ j, j<k → digit x j=digit y j) ∧ x<y) ∨
    ∃ i, i<k ∧ digit x i<digit y i ∧ ∀ j, i<j → j<k → digit x j=digit y j

private theorem row_std (k x y : Nat) : Row (M:=fullModel) k x y ↔ StdRow k x y := by
  simp only [Row,Same,Less,StandardCertificateTrace.betaEntry,StandardCertificateTrace.below_iff]
  simp [StdRow,digit,succ,fullModel,eq_comm]

private theorem std_zero (x y : Nat) : StdRow 0 x y ↔ x<y := by simp [StdRow]

private theorem std_succ (k x y : Nat) : StdRow (k+1) x y ↔
    digit x k<digit y k ∨ digit x k=digit y k ∧ StdRow k x y := by
  constructor
  · rintro (⟨eq,xy⟩|⟨i,hi,xy,eq⟩)
    · exact .inr ⟨eq k (by omega),.inl ⟨fun j hj => eq j (by omega),xy⟩⟩
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · exact .inr ⟨eq k lt (by omega),.inr ⟨i,lt,xy,fun j ij jk => eq j ij (by omega)⟩⟩
      · exact .inl xy
  · rintro (xy|⟨eq,h⟩)
    · exact .inr ⟨k,by omega,xy,fun j ij jk => by omega⟩
    · rcases h with ⟨same,xy⟩ | ⟨i,hi,xy,same⟩
      · exact .inl ⟨fun j hj => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim (same j) (fun e => e ▸ eq),xy⟩
      · exact .inr ⟨i,by omega,xy,fun j ij jk => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ jk)).elim (same j ij) (fun e => e ▸ eq)⟩

private theorem standardGuard : Guard fullModel := by
  refine ⟨fun x i => ⟨x.beta i,(StandardCertificateTrace.betaEntry ..).mpr rfl⟩,?_,?_⟩
  · intro x y h
    exact (StandardCertificateTrace.below_iff ..).mpr ((std_zero ..).mp ((row_std ..).mp h))
  · intro k x y a b xa yb h
    have ha := (StandardCertificateTrace.betaEntry ..).mp xa
    have hb := (StandardCertificateTrace.betaEntry ..).mp yb
    change digit x k=a at ha
    change digit y k=b at hb
    subst a; subst b
    rcases (std_succ ..).mp ((row_std ..).mp h) with lt | ⟨eq,smaller⟩
    · exact .inl ((StandardCertificateTrace.below_iff ..).mpr lt)
    · exact .inr ⟨eq,(row_std ..).mpr smaller⟩

private def level (x : Nat) := x.beta 0
private theorem standard (x y : Nat) : interprets formula x y ↔
    level x<level y ∨ level x=level y ∧ StdRow (level x) x y := by
  change Rel (M:=fullModel) formula x y ↔ _
  rw [formula_read]
  simp only [standardGuard,true_and,not_true_eq_false,false_and,or_false]
  constructor
  · intro h
    simpa only [StandardCertificateTrace.below_iff,row_std] using
      h (level x) (level y) ((StandardCertificateTrace.betaEntry ..).mpr rfl) ((StandardCertificateTrace.betaEntry ..).mpr rfl)
  · intro h a b ha hb
    have ax := (StandardCertificateTrace.betaEntry ..).mp ha
    have by' := (StandardCertificateTrace.betaEntry ..).mp hb
    change level x=a at ax
    change level y=b at by'
    subst a; subst b
    simpa only [StandardCertificateTrace.below_iff,row_std] using h



private def cmp (p : Nat × Nat) (k : Nat) : Bool :=
  k.rec (motive:=fun _ => Bool) (decide (p.1<p.2)) (fun i prev =>
    if digit p.1 i=digit p.2 i then prev else decide (digit p.1 i<digit p.2 i))

private theorem cmp_iff (k x y : Nat) : cmp (x,y) k=true ↔ StdRow k x y := by
  induction k with
  | zero => simp [cmp,std_zero]
  | succ k ih =>
    rw [std_succ]
    change (if digit x k=digit y k then cmp (x,y) k else decide (digit x k<digit y k)) = true ↔ _
    by_cases e : digit x k=digit y k
    · simp [e,ih]
    · simp [e]

private theorem beta_rec : Primrec₂ Nat.beta := by
  have a : Primrec (fun i : Nat => i.unpair.1) := Primrec.nat_iff.mpr Nat.Primrec.left
  have b : Primrec (fun i : Nat => i.unpair.2) := Primrec.nat_iff.mpr Nat.Primrec.right
  exact Primrec.nat_mod.comp (a.comp Primrec.fst) (Primrec.succ.comp
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) (b.comp Primrec.fst)))

private theorem digit_rec : Primrec₂ digit :=
  beta_rec.comp Primrec.fst (Primrec.succ.comp Primrec.snd)

private theorem cmp_rec : Primrec₂ cmp := by
  let A := (Nat×Nat) × (Nat×Bool)
  have x : Primrec (fun z : A => digit z.1.1 z.2.1) :=
    digit_rec.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have y : Primrec (fun z : A => digit z.1.2 z.2.1) :=
    digit_rec.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have step := Primrec.ite (Primrec.eq.comp x y) (Primrec.snd (α:=Nat) (β:=Bool) |>.comp Primrec.snd)
    (Primrec.nat_lt.comp x y).decide
  have base : Primrec (fun p : Nat×Nat => decide (p.1<p.2)) :=
    (Primrec.nat_lt.comp Primrec.fst Primrec.snd).decide
  exact Primrec.nat_rec base (g := fun (p : Nat×Nat) (w : Nat×Bool) =>
    if digit p.1 w.1=digit p.2 w.1 then w.2 else decide (digit p.1 w.1<digit p.2 w.1)) step

private theorem recursive : ComputablePred (fun p : Nat×Nat => interprets formula p.1 p.2) := by
  classical
  have lv : Primrec level := beta_rec.comp Primrec.id (Primrec.const 0)
  have l := lv.comp (Primrec.fst (α:=Nat) (β:=Nat))
  have r := lv.comp (Primrec.snd (α:=Nat) (β:=Nat))
  have h := (Primrec.eq.comp l r).decide.cond (cmp_rec.comp Primrec.id l) (Primrec.nat_lt.comp l r).decide
  apply Computable.computablePred
  apply h.to_comp.of_eq
  intro p
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,standard]
  by_cases he : level p.1=level p.2
  · simp [he]; exact cmp_iff _ _ _
  · simp [he]

private theorem row_trans (k x y z : Nat) (xy : StdRow k x y) (yz : StdRow k y z) : StdRow k x z := by
  induction k with
  | zero => exact (std_zero ..).mpr (Nat.lt_trans ((std_zero ..).mp xy) ((std_zero ..).mp yz))
  | succ k ih =>
    apply (std_succ ..).mpr
    rcases (std_succ ..).mp xy with lt|⟨eq,h⟩ <;> rcases (std_succ ..).mp yz with lt'|⟨eq',h'⟩
    · exact .inl (Nat.lt_trans lt lt')
    · exact .inl (lt.trans_eq eq')
    · exact .inl (eq.trans_lt lt')
    · exact .inr ⟨eq.trans eq',ih h h'⟩

private theorem row_compare (k x y : Nat) : x=y ∨ StdRow k x y ∨ StdRow k y x := by
  induction k with
  | zero => simp only [std_zero]; omega
  | succ k ih =>
    rcases lt_trichotomy (digit x k) (digit y k) with h|h|h
    · exact .inr (.inl ((std_succ ..).mpr (.inl h)))
    · rcases ih with same|lt|gt
      · exact .inl same
      · exact .inr (.inl ((std_succ ..).mpr (.inr ⟨h,lt⟩)))
      · exact .inr (.inr ((std_succ ..).mpr (.inr ⟨h.symm,gt⟩)))
    · exact .inr (.inr ((std_succ ..).mpr (.inl h)))

noncomputable def presentation : FragmentPresentation 1 where
  formula := formula
  arithmetic := arithmetic
  recursive := recursive
  transitive := by
    intro x y z xy yz
    apply (standard ..).mpr
    rcases (standard ..).mp xy with lt|⟨eq,h⟩ <;> rcases (standard ..).mp yz with lt'|⟨eq',h'⟩
    · exact .inl (Nat.lt_trans lt lt')
    · exact .inl (lt.trans_eq eq')
    · exact .inl (eq.trans_lt lt')
    · exact .inr ⟨eq.trans eq',row_trans _ _ _ _ h (eq.symm ▸ h')⟩
  comparable := by
    intro x y
    rcases lt_trichotomy (level x) (level y) with lt|eq|gt
    · exact .inr (.inl ((standard ..).mpr (.inl lt)))
    · rcases row_compare (level x) x y with same|lt|gt
      · exact .inl same
      · exact .inr (.inl ((standard ..).mpr (.inr ⟨eq,lt⟩)))
      · exact .inr (.inr ((standard ..).mpr (.inr ⟨eq.symm,eq ▸ gt⟩)))
    · exact .inr (.inr ((standard ..).mpr (.inl gt)))
  derivation := mapDerivation (theory_sub_z2 _) derivation
  proof := derivation



private def digits : Nat → Nat → Nat → Nat
  | 0,x,_ => x
  | k+1,x,i => if i=k+1 then x.unpair.1 else digits k x.unpair.2 i

private theorem nat_read (x y : Nat) : interprets (naturalPresentation 1).formula x y ↔ x<y :=
  (DiagramColumns.below_read ..).trans (StandardCertificateTrace.below_iff _ _)

private theorem difference (k x y : Nat) (xy : (finitePower 1 k).toPresentation.lt x y) :
    ∃ i, i<k+1 ∧ digits k x i<digits k y i ∧ ∀ j, i<j → j<k+1 → digits k x j=digits k y j := by
  induction k generalizing x y with
  | zero => exact ⟨0,by omega,(nat_read ..).mp xy,fun j ij jk => by omega⟩
  | succ k ih =>
    rcases (product_standard (naturalPresentation 1).formula (finitePower 1 k).formula x y).mp xy with lt|⟨eq,same⟩
    · exact ⟨k+1,by omega,by simpa [digits] using (nat_read ..).mp lt,fun j ij jk => by omega⟩
    · obtain ⟨i,hi,less,later⟩ := ih _ _ same
      refine ⟨i,by omega,?_,?_⟩
      · simpa [digits,show i≠k+1 by omega] using less
      · intro j ij jk
        by_cases h : j=k+1
        · simpa [digits,h] using eq
        · simpa [digits,h] using later j ij (by omega)

private def pattern (k x : Nat) (j : Fin (k+2)) : Nat :=
  if j.val=0 then k+1 else digits k x (j.val-1)
private def encode (k x : Nat) : Nat := StandardCertificateTrace.vector (pattern k x)

private theorem code_entry (k x : Nat) (j : Fin (k+2)) :
    (encode k x).beta j = pattern k x j :=
  (StandardCertificateTrace.betaEntry ..).mp ((StandardCertificateTrace.vectorEntry _ j _).mpr rfl)

private theorem code_level (k x : Nat) : level (encode k x)=k+1 :=
  code_entry k x ⟨0,by omega⟩

private theorem code_digit (k x i : Nat) (hi : i<k+1) : digit (encode k x) i=digits k x i := by
  simpa only [pattern,digit,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel] using
    code_entry k x ⟨i+1,by omega⟩

theorem finite_le_type (k : Nat) : Ordinal.omega0 ^ (k+1) ≤ Ordinal.type presentation.toPresentation.lt := by
  rw [← finitePower_type 1 k]
  apply Ordinal.type_le_iff'.mpr
  refine ⟨RelEmbedding.ofMonotone (encode k) (fun x y xy => ?_)⟩
  apply (standard ..).mpr
  rw [code_level,code_level]
  refine .inr ⟨rfl,.inr ?_⟩
  obtain ⟨i,hi,less,later⟩ := difference k x y xy
  exact ⟨i,hi,by simpa only [code_digit _ _ _ hi] using less,
    fun j ij jk => by simpa only [code_digit _ _ _ jk] using later j ij jk⟩

theorem omega_omega_le_type : Ordinal.omega0 ^ Ordinal.omega0 ≤ Ordinal.type presentation.toPresentation.lt := by
  rw [← Ordinal.iSup_pow_natCast Ordinal.omega0_pos]
  apply Ordinal.iSup_le
  rintro (_|k)
  · simpa only [pow_zero] using (show (1 : Ordinal) ≤ _ from
      Ordinal.one_lt_omega0.le.trans (by simpa only [Nat.zero_add,pow_one] using finite_le_type 0))
  · exact finite_le_type k



private noncomputable def repeated : Nat → FragmentPresentation 1
  | 0 => presentation
  | n+1 => productPresentation presentation (repeated n)

private theorem repeated_type (k : Nat) : Ordinal.type (repeated k).toPresentation.lt =
    Ordinal.type presentation.toPresentation.lt ^ (k+1) := by
  induction k with
  | zero => simp [repeated]
  | succ k ih =>
    rw [repeated,productPresentation_type,ih]
    exact (pow_succ _ (k+1)).symm

/-- A single provable order contains each standard finite power. Iterating the
    ordinary product on that order raises the uniform fragment lower bound. -/
theorem omega_omega_square_le_pto (n : Nat) (hn : 1 ≤ n) :
    Ordinal.omega0 ^ (Ordinal.omega0 * Ordinal.omega0) ≤ pto n := by
  apply le_trans _ (pto_mono hn)
  rw [Ordinal.opow_mul,← Ordinal.iSup_pow_natCast (Ordinal.opow_pos _ Ordinal.omega0_pos)]
  apply Ordinal.iSup_le
  rintro (_|k)
  · simpa only [pow_zero] using (Ordinal.one_lt_omega0.le.trans
      (by simpa only [Nat.zero_add,pow_one] using finitePower_le_pto 1 0))
  · have h := (repeated_type k).symm.trans_le (presentation_le_pto (repeated k))
    exact (by gcongr <;> first | exact omega_omega_le_type | exact bot_le : (Ordinal.omega0 ^ Ordinal.omega0) ^ (k+1) ≤ _).trans h

theorem omega_omega_lt_pto (n : Nat) (hn : 1 ≤ n) : Ordinal.omega0 ^ Ordinal.omega0 < pto n := by
  apply lt_of_lt_of_le _ (omega_omega_square_le_pto n hn)
  apply (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
  simpa only [mul_one] using (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono Ordinal.one_lt_omega0


#print axioms omega_omega_square_le_pto

end BMSBounds.FiniteLexPowers

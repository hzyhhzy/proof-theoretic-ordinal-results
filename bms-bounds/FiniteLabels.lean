import FragmentTests

/-! Numerical representation of a fixed finite list of arbitrary labels in a
Henkin model. The labels need not lie in the standard cut. We use the literal
set-trace decoder of the certificate checker. -/
namespace BMSBounds.FiniteLabels

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair zero succ below)
open FormalEndpoint (number)
open FiniteDiagramCode (Reads cons)
open GraphRow (EntryValue)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

abbrev PairInjective := FragmentTests.PairInjective

theorem below_zero (hM : Theory.Models M (theory n)) (i : Num M) : ¬below i (zero M) := by
  have nz : ∀ z : Num M, succ z ≠ zero M := hM _ .nonzero
  have plus : ∀ x y : Num M, DiagramPairing.add x (succ y) = succ (DiagramPairing.add x y) := hM _ .addSucc
  rintro ⟨d,hd⟩
  exact nz _ ((plus i d).symm.trans hd)

theorem below_succ (hM : Theory.Models M (theory n)) (i j : Num M) :
    below i (succ j) ↔ below i j ∨ i = j := by
  have inj : ∀ x y : Num M, succ x = succ y → x=y := hM _ .injective
  have pred : ∀ x : Num M, x = zero M ∨ ∃ d, x = succ d := hM _ .predecessor
  have z : ∀ x : Num M, DiagramPairing.add x (zero M) = x := hM _ .addZero
  have s : ∀ x y : Num M, DiagramPairing.add x (succ y) = succ (DiagramPairing.add x y) := hM _ .addSucc
  constructor
  · rintro ⟨d,h⟩
    have eq := inj _ _ ((s i d).symm.trans h)
    rcases pred d with rfl | ⟨d,rfl⟩
    · exact .inr ((z i).symm.trans eq)
    · exact .inl ⟨d,eq⟩
  · rintro (⟨d,h⟩ | rfl)
    · exact ⟨succ d,(s _ _).trans (congrArg (succ (M := M)) h)⟩
    · exact ⟨zero M,(s _ _).trans (congrArg (succ (M := M)) (z _))⟩

theorem below_number (hM : Theory.Models M (theory n)) (i : Num M) (m : Nat) :
    below i (number M m) ↔ ∃ j : Fin m, i = number M j.val := by
  induction m with
  | zero => exact ⟨fun h => (below_zero hM i h).elim,fun ⟨j,_⟩ => Fin.elim0 j⟩
  | succ m ih =>
    rw [number,below_succ hM,ih]
    constructor
    · rintro (⟨j,h⟩|h)
      · exact ⟨j.castSucc,h⟩
      · exact ⟨Fin.last m,h⟩
    · rintro ⟨j,h⟩
      exact Fin.lastCases (fun h => Or.inr h) (fun u h => Or.inl ⟨u,h⟩) j h

theorem number_injective (hM : Theory.Models M (theory n)) : Function.Injective (number M) := by
  have nz : ∀ z : Num M, succ z ≠ zero M := hM _ .nonzero
  have inj : ∀ x y : Num M, succ x = succ y → x=y := hM _ .injective
  intro i; induction i with
  | zero => intro j; cases j with | zero => simp | succ j => exact fun h => (nz _ h.symm).elim
  | succ i ih =>
    intro j; cases j with
    | zero => exact fun h => (nz _ h).elim
    | succ j => exact fun h => congrArg Nat.succ (ih (inj _ _ h))

theorem number_lt (hM : Theory.Models M (theory n)) (i j : Nat) : below (number M i) (number M j) ↔ i<j := by
  rw [below_number hM]
  exact ⟨fun ⟨u,eq⟩ => (number_injective hM eq).symm ▸ u.isLt,fun ij => ⟨⟨i,ij⟩,rfl⟩⟩

private theorem emptyReads (hM : Theory.Models M (theory n)) (key : Num M) : ¬Reads (zero M) key := by
  rintro ⟨T,j,root,valid⟩
  obtain ⟨a,t,eq,_⟩ := valid _ _ root
  have nz : ∀ z : Num M, succ z ≠ zero M := hM _ .nonzero
  exact nz _ eq.symm

private theorem prepend (hM : Theory.Models M (theory n)) (inj : PairInjective M) (head tail key : Num M) :
    Reads (cons head tail) key ↔ head = key ∨ Reads tail key := by
  have append (T : Real M) (j w : Num M) : ∃ Q : Real M, ∀ i v, column Q i v ↔ column T i v ∨ (i=j ∧ v=w) := by
    obtain ⟨Q,h⟩ := DiagramColumns.insertSet (hM _ (.comprehension _ (.matrix ⟨trivial,rfl⟩))) T (pair j w)
    exact ⟨Q,fun i v => (h _).trans (or_congr Iff.rfl ⟨inj _ _ _ _,fun ⟨rfl,rfl⟩ => rfl⟩)⟩
  have extend (T : Real M) (j : Num M)
      (v : ∀ i w, column T i w → ∃ a d, w=cons a d ∧ (a=key ∨ ∃ k, i=succ k ∧ column T k d))
      (hit : head=key ∨ ∃ k, j=succ k ∧ column T k tail) : Reads (cons head tail) key := by
    obtain ⟨Q,hQ⟩ := append T j (cons head tail)
    refine ⟨Q,j,(hQ _ _).mpr (.inr ⟨rfl,rfl⟩),?_⟩
    intro i w h
    rcases (hQ _ _).mp h with old | ⟨rfl,rfl⟩
    · obtain ⟨a,d,eq,step⟩ := v i w old
      exact ⟨a,d,eq,step.imp_right (fun ⟨k,ik,hd⟩ => ⟨k,ik,(hQ _ _).mpr (.inl hd)⟩)⟩
    · exact ⟨head,tail,rfl,hit.imp_right (fun ⟨k,ik,hd⟩ => ⟨k,ik,(hQ _ _).mpr (.inl hd)⟩)⟩
  constructor
  · rintro ⟨T,j,root,valid⟩
    obtain ⟨a,d,eq,step⟩ := valid _ _ root
    have cancel : ∀ x y : Num M, succ x = succ y → x = y := hM _ .injective
    obtain ⟨rfl,rfl⟩ := inj _ _ _ _ (cancel _ _ eq)
    exact step.imp_right (fun ⟨k,_,start⟩ => ⟨T,k,start,valid⟩)
  · rintro (hit | ⟨T,j,root,valid⟩)
    · obtain ⟨T,empty⟩ := DiagramColumns.emptySet (hM _ (.comprehension _ (.matrix trivial)))
      exact extend T (zero M) (fun _ _ h => (empty _ h).elim) (.inl hit)
    · exact extend T (succ j) valid (.inr ⟨j,rfl,root⟩)

/-- Encode arbitrary values, including nonstandard numbers, on an externally
fixed finite interval. Decoding is exact even at indices outside the interval. -/
theorem word (hM : Theory.Models M (theory n)) (inj : PairInjective M) (m : Nat) (ys : Fin m → Num M) :
    ∃ w : Num M, ∀ i x, EntryValue w i x ↔ ∃ j : Fin m, i=number M j.val ∧ x=ys j := by
  induction m with
  | zero => exact ⟨zero M,fun i x => ⟨fun yes => (emptyReads hM _ yes).elim,fun ⟨j,_⟩ => Fin.elim0 j⟩⟩
  | succ m ih =>
    obtain ⟨w,old⟩ := ih (fun j => ys j.castSucc)
    refine ⟨cons (pair (number M m) (ys (Fin.last m))) w,?_⟩
    intro i x
    change Reads _ _ ↔ _
    rw [prepend hM inj]
    constructor
    · rintro (eq | earlier)
      · obtain ⟨e,f⟩ := inj _ _ _ _ eq
        exact ⟨Fin.last m,e.symm,f.symm⟩
      · obtain ⟨j,e,f⟩ := (old i x).mp earlier
        exact ⟨j.castSucc,e,f⟩
    · rintro ⟨j,entry⟩
      induction j using Fin.lastCases with
      | last => obtain ⟨rfl,rfl⟩ := entry; exact .inl rfl
      | cast u => exact .inr ((old i x).mpr ⟨u,entry.1,entry.2⟩)

theorem tuple (hM : Theory.Models M (theory n)) (inj : PairInjective M) (m : Nat) (ys : Fin m → Num M) :
    ∃ w : Num M, GraphRow.Tuple (number M m) w ∧
      ∀ (j : Fin m) x, EntryValue w (number M j.val) x ↔ x = ys j := by
  obtain ⟨w,read⟩ := word hM inj m ys
  have on (j : Fin m) (x : Num M) : EntryValue w (number M j.val) x ↔ x=ys j := by
    rw [read]
    constructor
    · rintro ⟨v,cmp,value⟩
      have eq : j=v := Fin.ext (number_injective hM cmp)
      exact eq.symm ▸ value
    · exact fun eq => ⟨j,rfl,eq⟩
  refine ⟨w,?_,on⟩
  intro i hi
  obtain ⟨j,rfl⟩ := (below_number hM i m).mp hi
  exact ⟨ys j,(on _ _).mpr rfl,fun x => (on j x).mp⟩

/-- A fixed external chain in a model initializes the genuine upstream
representation for every forward incidence mask of the stated width. -/
theorem seed (hM : Theory.Models M (theory n)) (inj : PairInjective M)
    (W : OrdinalChart.Code M) (E : Real M) (h : Num M) (m : Nat)
    (ys : Fin m → Num M) (b : Num M) (field : member b W.field) (bounded : ∀ i, W.lt (ys i) b)
    (increasing : ∀ i j, i<j → W.lt (ys i) (ys j))
    (rows : ∀ k, below k h → ∀ i j, i<j → DiagramFormula.historyEntry E k (ys i) (ys j)) :
    ∃ f : Num M, ∀ bits, CertificateRank.Forward h (number M m) bits →
      CertificateRank.Rep W E h (number M m) bits f b := by
  obtain ⟨f,total,lookup⟩ := tuple hM inj m ys
  refine ⟨f,fun bits forward => ⟨field,total,?_,?_⟩⟩
  · intro pos small x found
    obtain ⟨i,rfl⟩ := (below_number hM pos m).mp small
    exact (lookup i x).mp found ▸ bounded i
  · intro pos small x found next small' y found'
    obtain ⟨i,rfl⟩ := (below_number hM pos m).mp small
    obtain ⟨j,rfl⟩ := (below_number hM next m).mp small'
    obtain rfl := (lookup i x).mp found
    obtain rfl := (lookup j y).mp found'
    exact ⟨fun lt => increasing i j ((number_lt hM i.val j.val).mp lt),fun k kh mark =>
      rows k kh i j ((number_lt hM i.val j.val).mp (forward k _ _ kh small small' mark))⟩

/-- Convert pointwise finite copying in a model's label structure to an
actual numerical word witnessing the upstream row-copy formula. The input
word, its labels, and all row and endpoint arguments may be nonstandard. -/
theorem copy (hM : Theory.Models M (theory n)) (inj : PairInjective M)
    (lt : Num M → Num M → Prop) (edge : Num M → Num M → Num M → Prop)
    (h k a b : Num M) (m : Nat) (f : Num M) (source : GraphRow.TupleBelow lt (number M m) f b)
    (reflects : ∀ xs : Fin m → Num M, (∀ i, lt (xs i) b) → ∃ ys : Fin m → Num M, ∀ i,
      lt (ys i) a ∧ (lt (xs i) a → ys i=xs i) ∧
      (∀ l, below l k → edge l (xs i) b → edge l (ys i) a) ∧
      ∀ j, (lt (xs i) (xs j) → lt (ys i) (ys j)) ∧
        ∀ l, below l h → edge l (xs i) (xs j) → edge l (ys i) (ys j)) :
    ∃ g, GraphRow.Copies lt edge h k a b (number M m) f g := by
  have small (j : Fin m) : below (number M j.val) (number M m) := (number_lt hM _ _).mpr j.isLt
  choose xs occur unique using fun j : Fin m => source.1 _ (small j)
  obtain ⟨ys,move⟩ := reflects xs (fun j => source.2 _ (small j) _ (occur j))
  obtain ⟨g,total,output⟩ := tuple hM inj m ys
  refine ⟨g,total,?_⟩
  intro pos hp x hx y hy
  obtain ⟨i,rfl⟩ := (below_number hM _ m).mp hp
  obtain rfl := unique i x hx
  obtain rfl := (output i y).mp hy
  refine ⟨(move i).1,(move i).2.1,(move i).2.2.1,?_⟩
  intro pos hp x hx y hy
  obtain ⟨j,rfl⟩ := (below_number hM _ m).mp hp
  obtain rfl := unique j x hx
  obtain rfl := (output j y).mp hy
  exact (move i).2.2.2 j

#print axioms seed
#print axioms copy

open CertificateInterpretation (V Test Values)

private def exactGraph : Test :=
  let functional := Test.all .ix <| .imp (.small V.ix V.width) <| .ex .x <| .and (.col .table V.ix V.x) <|
    .all .y <| .imp (.col .table V.ix V.y) (.eq V.y V.x)
  let exactWord := Test.all .ix <| .all .x <| .iff (.entry V.word V.ix V.x) <| .and (.small V.ix V.width) (.col .table V.ix V.x)
  .imp functional (.ex .word exactWord)

/-- In a fragment with Π¹₁ comprehension one arithmetically indexed table
of all reads suffices to represent a total graph at *any internal width*.
Values have no numerical bound. -/
theorem codeGraph (hM : Theory.Models M (theory (n+1))) (inj : PairInjective M) (T : Real M)
    (width : Num M) (fn : FiniteDiagramCode.Functional T width) :
    ∃ w : Num M, ∀ i x, EntryValue w i x ↔ below i width ∧ column T i x := by
  let e : Values M := ⟨fun _ => zero M,fun _ => T⟩
  apply FragmentTests.induction hM inj exactGraph e .width (fun u => FiniteDiagramCode.Functional T u →
      ∃ w : Num M, ∀ i x, EntryValue w i x ↔ below i u ∧ column T i x) (fun _ => Iff.rfl) ?_ ?_ width fn
  · exact fun _ => ⟨zero M,fun i x => ⟨fun h => (emptyReads hM _ h).elim,fun h => (below_zero hM i h.1).elim⟩⟩
  · intro m ih supplied
    obtain ⟨w,old⟩ := ih (fun i hi => supplied i ((below_succ hM _ _).mpr (.inl hi)))
    obtain ⟨x,found,unique⟩ := supplied m ((below_succ hM _ _).mpr (.inr rfl))
    refine ⟨cons (pair m x) w,fun i y => ?_⟩
    change Reads _ _ ↔ _
    rw [prepend hM inj,below_succ hM]
    constructor
    · rintro (eq|previous)
      · obtain ⟨rfl,rfl⟩ := inj _ _ _ _ eq
        exact ⟨.inr rfl,found⟩
      · exact ⟨.inl ((old i y).mp previous).1,((old i y).mp previous).2⟩
    · rintro ⟨hi|rfl,yes⟩
      · exact .inr ((old i y).mpr ⟨hi,yes⟩)
      · exact .inl (congrArg (pair i) (unique _ yes).symm)

/-- A copied graph in the model is sufficient. The input word may have
internally nonstandard length. The resulting witness is exactly the one
required by `GraphRow.Copies`. -/
theorem copyInternal (hM : Theory.Models M (theory (n+1))) (inj : PairInjective M)
    (lt : Num M → Num M → Prop) (edge : Num M → Num M → Num M → Prop)
    (h k a b width f : Num M) (T : Real M) (fn : FiniteDiagramCode.Functional T width)
    (copyRows : ∀ i, below i width → ∀ x, EntryValue f i x → ∀ y, column T i y →
      lt y a ∧ (lt x a → y=x) ∧ (∀ l, below l k → edge l x b → edge l y a) ∧
      ∀ j, below j width → ∀ u, EntryValue f j u → ∀ v, column T j v →
        (lt x u → lt y v) ∧ ∀ l, below l h → edge l x u → edge l y v) :
    ∃ g, GraphRow.Copies lt edge h k a b width f g := by
  obtain ⟨g,read⟩ := codeGraph hM inj T width fn
  refine ⟨g,?_,?_⟩
  · intro i hi
    obtain ⟨y,present,unique⟩ := fn i hi
    exact ⟨y,(read i y).mpr ⟨hi,present⟩,fun x hx => unique _ ((read i x).mp hx).2⟩
  · intro i hi x hx y hy
    obtain ⟨lower,pinned,bdy,inside⟩ := copyRows i hi x hx y ((read i y).mp hy).2
    exact ⟨lower,pinned,bdy,fun j hj u hu v hv => inside j hj u hu v ((read j v).mp hv).2⟩

#print axioms codeGraph
#print axioms copyInternal
end BMSBounds.FiniteLabels

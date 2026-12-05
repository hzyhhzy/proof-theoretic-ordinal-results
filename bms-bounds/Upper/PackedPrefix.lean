import PrefixSchedule
import ProjectiveBlocks
import HenkinTranslation
import HenkinSource

/-! Turn every literal instance of the fragment prefix into a single ranked
machine formula. Each simultaneous set block occupies one machine binder. -/
namespace BMSBounds.PackedPrefix

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Item1StructuralExample (SortName)
open BM4UpperIntrinsicQuantified (N S RowFormula)
open PrefixSchedule (Schedule)
open ProjectiveBlocks (Blocks)
open HenkinColumns (Columns)
open HenkinGates (Sets)

private abbrev Model := Structure.{0,0,0,0} sig

variable {J : Model}

private def Slot (E : SortContext sig) : SortName → Type
  | .num => Variable E N
  | .set => Variable E S × Option Nat

private structure Map (B F E : SortContext sig) where
  bound : {s : SortName} → Variable B s → Slot E s
  free : {s : SortName} → Variable F s → Slot E s

private def shift : {s : SortName} → Slot E s → Slot (S::E) s
  | .num, v => Variable.there v
  | .set, (v,i) => (Variable.there v,i)

private def weaken (m : Map B F E) : Map B F (S::E) :=
  ⟨fun {s} v => shift (s := s) (m.bound v), fun {s} v => shift (s := s) (m.free v)⟩

private def add (m : Map B F (S::E)) (j : Nat) : Map (S::B) F (S::E) where
  bound := fun {_} v => match v with
    | .here => (Variable.here,some j)
    | .there i => m.bound i
  free := m.free

private def addMany : (j : Nat) → {B : SortContext sig} →
    Map B F (S::E) → Map (PrefixSchedule.context j B) F (S::E)
  | 0, _, m => m
  | j+1, _, m => addMany j (add m j)

private def val (cols : Columns J) (v : Assignment J E) : {s : SortName} → Slot E s → J.Carrier s
  | .num, i => v i
  | .set, (i, none) => v i
  | .set, (i, some j) => cols.slice (v i) j

private def env (cols : Columns J) (m : Map B F E) (v : Assignment J E) : Env J B F :=
  ⟨fun {s} i => val cols v (s := s) (m.bound i), fun {s} i => val cols v (s := s) (m.free i)⟩

private theorem val_shift (cols : Columns J) (v : Assignment J E) (x : Sets J) {s} (i : Slot E s) :
    val cols (Assignment.push (sort := S) x v) (s := s) (shift (s := s) i) = val cols v (s := s) i := by
  cases s with
  | num => rfl
  | set => obtain ⟨i,tag⟩ := i; cases tag <;> rfl

private theorem env_weaken (cols : Columns J) (m : Map B F E) (v : Assignment J E) (x : Sets J) :
    env cols (weaken m) (Assignment.push (sort := S) x v) = env cols m v :=
  Env.ext (fun {_} i => val_shift cols v x (m.bound i)) (fun {_} i => val_shift cols v x (m.free i))

private theorem env_add (cols : Columns J) (m : Map B F (S::E)) (v : Assignment J (S::E)) (j) :
    env cols (add m j) v = (env cols m v).pushBound (sort := S) (cols.slice (v .here) j) := by
  apply Env.ext
  · intro _ i; cases i <;> rfl
  · intro _ i; rfl

private theorem env_addMany (cols : Columns J) (m : Map B F (S::E)) (v : Assignment J (S::E)) (j) :
    env cols (addMany j m) v = PrefixSchedule.fill (cols.slice (v .here)) j (env cols m v) := by
  induction j generalizing B with
  | zero => rfl
  | succ j ih => exact (ih (add m j)).trans (congrArg (PrefixSchedule.fill _ j) (env_add cols m v j))

private def targetTerm : {s : SortName} → Variable (S::E) s → Term sig [S] E s
  | _, .here => .bvar .here
  | _, .there v => .fvar v

private def target : {s : SortName} → Slot (S::E) s → ColumnMatrix.Value [S] E s
  | .num, v => targetTerm v
  | .set, (v,j) => ⟨targetTerm v,j⟩

private def translation (m : Map B F (S::E)) : ColumnMatrix.Translation B F [S] E :=
  ⟨fun {s} v => target (s := s) (m.bound v),fun {s} v => target (s := s) (m.free v)⟩

private def enter (v : Assignment J E) (x : Sets J) : Env J [S] E :=
  (⟨Assignment.empty,@v⟩ : Env J [] E).pushBound x

private theorem targetTerm_read (v : Assignment J E) (x : Sets J) {s}
    (i : Variable (S::E) s) :
    (targetTerm i).eval (enter v x) = (Assignment.push (sort := S) x v) i := by cases i <;> rfl

private theorem translation_read (cols : Columns J) (m : Map B F (S::E)) (v : Assignment J E) (x : Sets J) :
    HenkinTranslation.readEnv cols (translation m) (enter v x) = env cols m (Assignment.push (sort := S) x v) := by
  have hv {s} (i : Slot (S::E) s) :
      HenkinTranslation.value cols (enter v x) (s := s) (target (s := s) i) =
        val cols (Assignment.push (sort := S) x v) (s := s) i := by
    cases s with
    | num => exact targetTerm_read ..
    | set =>
      obtain ⟨i,j⟩ := i
      cases j with
      | none => exact targetTerm_read ..
      | some j => exact congrArg (fun z => cols.slice z j) (targetTerm_read v x i)
  exact Env.ext (fun {_} i => hv (m.bound i)) (fun {_} i => hv (m.free i))

private def signed (u : Bool) (P : Prop) : Prop := if u then P else ¬P

private theorem pack_fill (cols : Columns J) (j : Nat) (v : Nat → Sets J) (η : Env J B F) :
    ∃ X, PrefixSchedule.fill (cols.slice X) j η = PrefixSchedule.fill v j η := by
  obtain ⟨X,h⟩ := cols.packs j (fun i => v i)
  exact ⟨X,PrefixSchedule.fill_congr _ _ _ _ (fun i hi => h ⟨i,hi⟩)⟩

private theorem allPacked (cols : Columns J) (j) (test : Env J (PrefixSchedule.context j B) F → Prop)
    (η : Env J B F) :
    (∀ x : Sets J, test (PrefixSchedule.fill (cols.slice x) j η)) ↔ PrefixSchedule.quantify true j test η := by
  rw [PrefixSchedule.quantify_all]
  refine ⟨fun h v => ?_,fun h x => h _⟩
  obtain ⟨X,same⟩ := pack_fill cols j v η
  exact same ▸ h X

private theorem exPacked (cols : Columns J) (j) (test : Env J (PrefixSchedule.context j B) F → Prop)
    (η : Env J B F) :
    (∃ x : Sets J, test (PrefixSchedule.fill (cols.slice x) j η)) ↔ PrefixSchedule.quantify false j test η := by
  rw [PrefixSchedule.quantify_ex]
  refine ⟨fun ⟨_,h⟩ => ⟨_,h⟩,fun ⟨v,h⟩ => ?_⟩
  obtain ⟨X,same⟩ := pack_fill cols j v η
  exact ⟨X,same.symm ▸ h⟩

def meaning : {F : SortContext sig} → {n : Nat} → Blocks F n → Assignment J F → Prop
  | _, _, .last a _, v => ∀ x : Sets J, ¬a.satisfies (enter v x)
  | _, _, .more d, v => ∀ x : Sets J, ¬meaning d (Assignment.push (sort := S) x v)

private theorem pack_schedule {F B : SortContext sig} (k : Nat) (s : Schedule F (k+1) B)
    {E} (m : Map B F E) (u : Bool) : ∃ d : Blocks E (k+1),
    ∀ {J : Model} (cols : Columns J) (v : Assignment J E), meaning d v ↔ signed u (s.read u (env cols m v)) := by
  classical
  induction k generalizing B E u with
  | zero =>
    cases s; rename_i j rest
    cases rest with
    | matrix a ha =>
      let m' := addMany j (weaken m)
      let σ := translation m'
      let a' := ColumnMatrix.translate σ a
      have ar : ArithMatrix a' := ColumnMatrix.preserves_arith σ a ha
      have read {J : Model} (cols : Columns J) (v : Assignment J E) (x : Sets J) :
          a'.satisfies (enter v x) ↔ a.satisfies (PrefixSchedule.fill (cols.slice x) j (env cols m v)) := by
        apply (HenkinTranslation.translate_read cols σ a ha (enter v x)).trans
        rw [show HenkinTranslation.readEnv cols σ (enter v x) = _ from translation_read cols m' v x,
          env_addMany,env_weaken]
        rfl
      cases u with
      | true =>
        refine ⟨.last (.neg a') ar,fun {J} cols v => ?_⟩
        change (∀ x, ¬¬a'.satisfies (enter v x)) ↔ PrefixSchedule.quantify true j _ (env cols m v)
        simp only [not_not,read cols]
        exact allPacked cols j (fun e => a.satisfies e) (env cols m v)
      | false =>
        refine ⟨.last a' ar,fun {J} cols v => ?_⟩
        change (∀ x, ¬a'.satisfies (enter v x)) ↔ ¬PrefixSchedule.quantify false j _ (env cols m v)
        simp only [read cols, ← not_exists]
        exact not_congr (exPacked cols j (fun e => a.satisfies e) (env cols m v))
  | succ k ih =>
    cases s; rename_i j rest
    obtain ⟨d,hd⟩ := ih rest (addMany j (weaken m)) (!u)
    refine ⟨.more d, fun {J} cols v => ?_⟩
    change (∀ x : Sets J, ¬meaning d (Assignment.push (sort := S) x v)) ↔ _
    have step (x : Sets J) : meaning d (Assignment.push (sort := S) x v) ↔
        signed (!u) (rest.read (!u) (PrefixSchedule.fill (cols.slice x) j (env cols m v))) := by
      apply (hd cols _).trans
      have eqn := env_addMany cols (weaken m) (Assignment.push (sort := S) x v) j
      exact Iff.of_eq (congrArg (fun e => signed (!u) (rest.read (!u) e)) (eqn.trans
        (congrArg (PrefixSchedule.fill (cols.slice x) j) (env_weaken cols m v x))))
    simp only [step]
    cases u with
    | true =>
      change (∀ x, ¬¬rest.read false (PrefixSchedule.fill (cols.slice x) j (env cols m v))) ↔ _
      simp only [not_not]
      exact allPacked cols j (rest.read false) (env cols m v)
    | false =>
      change (∀ x, ¬rest.read true (PrefixSchedule.fill (cols.slice x) j (env cols m v))) ↔ _
      rw [← not_exists]
      exact not_congr (exPacked cols j (rest.read true) (env cols m v))

private def ident (F : SortContext sig) : Map [] F F where
  bound := fun i => nomatch i
  free := fun {s} i => match s,i with
    | .num,v => v
    | .set,v => (v,none)

/-- One syntactic normal form works for every Henkin interpretation with
the finite column operations. Its set domain can be countable. -/
theorem normalize_prefix {a : OpenFormula sig F} (h : Prefix true (k+1) a) :
    ∃ d : Blocks F (k+1), ∀ {J : Model} (_cols : Columns J) (v : Assignment J F),
      meaning d v ↔ a.satisfies (⟨Assignment.empty,@v⟩ : Env J [] F) := by
  obtain ⟨s,hs⟩ := PrefixSchedule.of_prefix h
  obtain ⟨d,hd⟩ := pack_schedule k s (ident F) true
  refine ⟨d,fun {J} cols v => (hd cols v).trans ((hs _).trans ?_)⟩
  have eqn : env cols (ident F) v = (⟨Assignment.empty,@v⟩ : Env J [] F) := by
    apply Env.ext
    · intro _ i; cases i
    · intro sort i; cases sort <;> rfl
  rw [eqn]

def named (ex : HenkinSource.Expansion J) (η : Env ex.machine B G)
    (v : VariableSubstitution sig F B G) : Assignment J F :=
  fun i => (v i).eval η

private theorem named_push (ex : HenkinSource.Expansion J) (η : Env ex.machine B G)
    (v : VariableSubstitution sig F B G) (x : Sets J) :
    @named _ _ _ _ ex (η.pushBound (sort := S) x) (ProjectiveBlocks.bindSet v) =
      @Assignment.push sig J F S x (named ex η v) := by
  funext s i
  cases i with
  | here => rfl
  | there i => exact Term.eval_weakenBound (introduced := S) η x (v i)

theorem machine_read (ex : HenkinSource.Expansion J) (ops : HenkinSource.Operations ex)
    (closed : HenkinGates.GateClosure ex.machine) (d : Blocks F n)
    (v : VariableSubstitution sig F B G) (η : Env ex.machine B G) :
    HenkinGates.holds ((d.compile v).value η) ↔ meaning d (named ex η v) := by
  induction d generalizing B with
  | last a ar =>
    let g := LiteralGates.spec (B := []) 0 (GateCompiler.expression a (GateCompiler.initial _))
    let σ := Substitution.map VariableSubstitution.empty v
    change HenkinGates.holds ((RowFormula.gates (ProjectiveBlocks.specSub g σ)).value η) ↔ _
    have same : (RowFormula.gates (ProjectiveBlocks.specSub g σ)).value η =
        (RowFormula.gates g).value (η.pullback σ) := by
      unfold RowFormula.value
      congr 1
      · exact funext (fun p => funext (fun i => ProjectiveBlocks.body_substitute g σ η p i))
      · exact funext (fun p => ProjectiveBlocks.root_substitute g σ η p)
    rw [same]
    exact HenkinSource.source_binder_iff ex ops closed a ar _ 0
  | more d ih =>
    change (∀ x : Sets J, ¬ (HenkinGates.holds ((d.compile _).value (η.pushBound x)) ∧
      HenkinGates.holds ((d.compile _).value (η.pushBound x)))) ↔ _
    simp only [and_self,ih,named_push,meaning]

/-- The same rank-(n+1) machine formula represents the input in all
Henkin source structures with finite columns and literal gate realizations. -/
theorem compile_henkin {a : OpenFormula sig F} (h : Prefix true (k+1) a) :
    ∃ r : RowFormula F [], r.weight = (k+1)+1 ∧ ∀ {J : Model}
      (ex : HenkinSource.Expansion J), HenkinSource.Operations ex → HenkinGates.GateClosure ex.machine →
      Columns J → ∀ η : Env ex.machine [] F, HenkinGates.holds (r.value η) ↔
        a.satisfies (⟨Assignment.empty,@η.freeVal⟩ : Env J [] F) := by
  obtain ⟨d,hd⟩ := normalize_prefix h
  exact ⟨d.compile VariableSubstitution.freeId,d.weight _,fun ex op closed cols η =>
    (machine_read ex op closed d _ η).trans (hd cols η.freeVal)⟩

private noncomputable def fullColumns : Columns fullModel where
  slice := ColumnMatrix.slice
  reads X j t := by
    have num : Z2BM4.FormalEndpoint.number fullModel j = j := by
      induction j with
      | zero => rfl
      | succ j ih => exact congrArg Nat.succ ih
    change X (ColumnMatrix.code j t) ↔ X (HenkinColumns.address fullModel j t)
    unfold HenkinColumns.address; rw [num]; rfl
  packs k v := ⟨ColumnMatrix.pack v,ColumnMatrix.slice_pack v⟩

theorem compile_prefix [ops : BM4Numeric.Palette] {a : OpenFormula sig F} (h : Prefix true (k+1) a)
    (arith : GateCompiler.ArithmeticOperations ops) :
    ∃ r : RowFormula F [], r.weight = (k+1)+1 ∧ ∀ η : Env BM4Numeric.model [] F,
      LiteralGates.holds (r.value η) ↔ a.satisfies (⟨Assignment.empty,@η.freeVal⟩ : Env fullModel [] F) := by
  have reads {E n} (d : Blocks E n) (v : Assignment BM4Numeric.model E) :
      d.read v ↔ meaning (J := fullModel) d v := by
    induction d with
    | last => rfl
    | more d ih => exact forall_congr' (fun x => not_congr (ih _))
  obtain ⟨d,hd⟩ := normalize_prefix h
  exact ⟨d.compile VariableSubstitution.freeId,d.weight _,fun η =>
    (d.correct arith _ η).trans ((reads d η.freeVal).trans (hd fullColumns η.freeVal))⟩

#print axioms compile_henkin
#print axioms compile_prefix

end BMSBounds.PackedPrefix

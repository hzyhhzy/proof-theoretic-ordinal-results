import GateSaturation
import ProjectiveBlocks

/-! Reading the terminal set binder through its genuine declaration. Each
machine tuple is installed in consecutive fresh name slots before a uniform
finite subprogram is called. This permits aliases, including aliases with
old external names, and never inspects an external set value. -/
namespace BMSBounds.GateBinderSearch

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open BM4UpperIntrinsicQuantified (N S Ty RowFormula GateSpec GateNames mem)
open BM4UpperIntrinsicDescriptor (Tag args)
open BM4FixedCap (B K Seq)
open Item1IntrinsicCode (Var Vars)
open ProofSearch InductionSearch DeclarationSearch GrowingSearch
variable [ops : BM4Numeric.Palette]
local notation "M" => BM4Numeric.model
abbrev SetValue := BM4Numeric.model.Carrier S
abbrev Names := Nat → SetValue

def overlay (first : Nat) (s : Names) : {n : Nat} → (Fin n → SetValue) → Names
  | 0, _ => s
  | n+1, p => Function.update (overlay (first+1) s (fun i : Fin n => p i.succ)) first (p 0)

theorem overlay_at {n} (first : Nat) (s : Names) (p : Fin n → SetValue) (j : Fin n) :
    overlay first s p (first+j.val) = p j := by
  induction n generalizing first with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [overlay]
    · change Function.update (overlay (first+1) s (fun j : Fin n => p j.succ)) first (p 0) (first+(i.val+1)) = p i.succ
      rw [Function.update_of_ne (show first+(i.val+1) ≠ first by omega)]
      simpa only [Nat.add_right_comm first 1 i.val,Nat.add_assoc] using ih (first+1) (fun i => p i.succ) i

theorem overlay_before {n} (first : Nat) (s : Names) (p : Fin n → SetValue) {j : Nat} (below : j < first) :
    overlay first s p j = s j := by
  induction n generalizing first with
  | zero => rfl
  | succ n ih =>
    change Function.update (overlay (first+1) s (fun j : Fin n => p j.succ)) first (p 0) j = _
    rw [Function.update_of_ne (Nat.ne_of_lt below)]
    exact ih (first+1) _ (by omega)

theorem overlay_preserves {α : Type} (f : Names → α) (first : Nat) (s : Names)
    (stable : ∀ i ≥ first, ∀ w Y, f (Function.update w i Y) = f w)
    {n} (p : Fin n → SetValue) : f (overlay first s p) = f s := by
  induction n generalizing first with
  | zero => rfl
  | succ n ih =>
    change f (Function.update _ first (p 0)) = _
    rw [stable first (Nat.le_refl _)]
    exact ih (first+1) (fun i hi => stable i (by omega)) _

/-- Only the finite compiler's representation of the register and root
syntax is required here. The equations concern the exact machine tags,
including the full dependent payload of each genuine declaration. -/
structure Encoding {F : SortContext sig} (k : Nat) (g : GateSpec (N::F) [] k) (params : Params F)
    (arg : NumericTerm) where
  register : (Fin (k+1) → Nat) → Fin k → Family
  root : (Fin (k+1) → Nat) → Literal
  tag_register : ∀ names i v s,
    (Entry.mk (names i.succ) (register names i)).tag v s =
      Tag.marker (s (names i.succ)) 1
        (g.body ((params.env v s).pushFree (sort := N) (arg.eval v)) (fun j => s (names j)) i)
  tag_pos : ∀ names v s, (root names).tag v s =
    B ⟨0,g.root ((params.env v s).pushFree (sort := N) (arg.eval v)) (fun j => s (names j))⟩
  tag_neg : ∀ names v s, (root names).opposite.tag v s =
    K ⟨0,g.root ((params.env v s).pushFree (sort := N) (arg.eval v)) (fun j => s (names j))⟩

def Encoding.batch {F k g params arg} (e : @Encoding _ F k g params arg)
    (names : Fin (k+1) → Nat) : List Entry :=
  List.ofFn (fun i => ⟨names i.succ,e.register names i⟩)

private theorem batch_tags {F k g params arg} (e : @Encoding _ F k g params arg) (names : Fin (k+1) → Nat)
    (v s) : (e.batch names).map (fun d => d.tag v s) =
      List.ofFn (fun i => Tag.marker (s (names i.succ)) 1
        (g.body ((params.env v s).pushFree (sort := N) (arg.eval v)) (fun j => s (names j)) i)) := by
  simp only [Encoding.batch,List.map_ofFn,Function.comp_def,e.tag_register]

def binderFamily (g : GateSpec (N::F) [] k) (p : Params F) : Family := ⟨F,.gates g,p⟩

omit ops in
private theorem memVar {l : List α} {x} (v : Var l x) : x ∈ l :=
  List.mem_iff_getElem?.mpr ⟨v.index,v.slot⟩

private noncomputable def refFromMem {l : List α} {x} (h : x ∈ l) : Var l x :=
  (selectSlots [x] (fun _ ht => (List.mem_singleton.mp ht) ▸ h)).get .newest

/-- The open successor on the positive side retains a whole fresh register
tuple for an arbitrary chosen old set. On the negative side both the chosen
set and all registers are fresh. The genuine rank-two marker is inspected
at width two, so no rank-three continuation for the whole binder is needed. -/
theorem inspect {F k V base d} (g : GateSpec (N::F) [] k) (params : Params F) (arg : NumericTerm)
    (e : Encoding k g params arg) (outer selected : Nat) (wide : 2 ≤ V)
    (causal : ∀ v s, LiteralGates.Causal g ((params.env v s).pushFree (sort := N) (arg.eval v)))
    (baseBound : Nat) (finite : SetSupport base baseBound) (present : Entry.mk outer (binderFamily g params) ∈ d.marks)
    (opened : Open V base d) :
    ∃ d' : Diagram, d.Extends d' ∧ Open V base d' ∧
      ((Literal.member outer arg ∈ d'.atoms ∧ ∃ names : Fin (k+1) → Nat, names 0 = selected ∧
        (∀ i, (Entry.mk (names i.succ) (e.register names i)) ∈ d'.marks) ∧
        (e.root names).opposite ∈ d'.atoms) ∨
       (Literal.absent outer arg ∈ d'.atoms ∧ ∃ names : Fin (k+1) → Nat,
        (∀ i, (Entry.mk (names i.succ) (e.register names i)) ∈ d'.marks) ∧ e.root names ∈ d'.atoms)) := by
  classical
  let k₀ := max (max (max baseBound (maxBound Entry.setBound d.marks)) (maxBound literalSet d.atoms))
    (max params.setBound (max (outer+1) (selected+1)))
  let pos : Fin (k+1) → Nat := Fin.cases selected (fun i => k₀+i.val)
  let neg : Fin (k+1) → Nat := fun i => k₀+i.val
  let yes := Literal.member outer arg
  let no := Literal.absent outer arg
  let positive : Diagram := ⟨e.batch pos ++ d.marks,(e.root pos).opposite :: yes :: d.atoms⟩
  let negative : Diagram := ⟨e.batch neg ++ d.marks,e.root neg :: no :: d.atoms⟩
  have marked (ns : Fin (k+1) → Nat) (i : Fin k) :
      Entry.mk (ns i.succ) (e.register ns i) ∈ (e.batch ns ++ d.marks) :=
    List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  by_cases possible : Open V base positive
  · exact ⟨positive,⟨fun _ hm => List.mem_append_right _ hm,fun _ h => .tail _ (.tail _ h)⟩,possible,
      .inl ⟨.tail _ (.head _),pos,rfl,marked pos,.head _⟩⟩
  · refine ⟨negative,⟨fun _ hm => List.mem_append_right _ hm,fun _ h => .tail _ (.tail _ h)⟩,?_,
      .inr ⟨.tail _ (.head _),neg,marked neg,.head _⟩⟩
    intro closedNo
    have closedYes : ClosedAt V (withMarkers positive.marks base) positive.atoms := Classical.not_not.mp possible
    obtain ⟨cost,⟨py⟩⟩ := closedYes
    obtain ⟨h,⟨pn⟩⟩ := closedNo
    apply opened
    let c := cost+1+k
    refine ⟨max (c+1) h+3,⟨fun v s => ?_⟩⟩
    let P := params.env v s
    let T := arg.eval v
    let eta := P.pushFree (sort := N) T
    let C := d.atoms.map (Literal.tag v s) ++ withMarkers d.marks base v s
    let gate := fun t => (RowFormula.gates g).value (P.pushFree (sort := N) t)
    have rootMarker : Tag.marker (s outer) 2 gate ∈ C := List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem (f := fun en : Entry => en.tag v s) present))
    let slot : Var C (Tag.marker (s outer) 2 gate) :=
      (selectSlots [Tag.marker (s outer) 2 gate] (by simpa using rootMarker)).get .newest
    have ceiling := diagram_set_support (withMarkers d.marks base) _
      (marker_set_support base baseBound finite d.marks) d.atoms
    have restore {n : Nat} (tuple : Fin n → SetValue) :
        diagramBase d.atoms (withMarkers d.marks base) v (overlay k₀ s tuple) = C :=
      overlay_preserves _ _ _ (fun i big w => ceiling i (Nat.le_trans (Nat.le_max_left ..) big) v w) tuple
    have paramsRestored {n : Nat} (tuple : Fin n → SetValue) : params.env v (overlay k₀ s tuple) = P :=
      overlay_preserves (fun w => params.env v w) k₀ s (fun i big w => params.set_update v w (by
        dsimp [k₀] at big
        omega)) tuple
    have oldOuter : outer < k₀ := by dsimp [k₀]; omega
    have oldSelected : selected < k₀ := by dsimp [k₀]; omega
    apply BM4PassiveProof.inspectFocused (I := M) (r := 2) (g := c) (h := h)
      (s outer) gate T slot trivial wide (by omega)
    · let A := B (mem T (s outer)) :: B ⟨2,gate T⟩ :: C
      apply LiteralGates.introduceAll g eta (causal v s) (s selected) (by omega)
      intro Δ p chosen keep marks
      apply BM4GateProof.gateLeft wide (keep.get (.weaken .newest)) p marks
      intro Γ grade enough refs
      let regs := fun j : Fin k => p j.succ
      let ns := overlay k₀ s regs
      have agree : (fun i => ns (pos i)) = p := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact (overlay_before k₀ s regs oldSelected).trans chosen.symm
        · exact overlay_at k₀ s regs j
      have listed := batch_tags e pos v ns
      rw [show params.env v ns = P from paramsRestored regs,agree] at listed
      simp only [show ∀ i : Fin k, ns (pos i.succ) = p i.succ from fun i => congrFun agree i.succ] at listed
      have root := e.tag_neg pos v ns
      rw [show params.env v ns = P from paramsRestored regs,agree] at root
      have outerEq : ns outer = s outer := overlay_before k₀ s regs oldOuter
      have old := restore regs
      apply py v ns enough
      apply refs.bind
      apply selectSlots
      intro tag ht
      change tag ∈ (e.root pos).opposite.tag v ns :: yes.tag v ns ::
        (d.atoms.map (Literal.tag v ns) ++ withMarkers (e.batch pos ++ d.marks) base v ns) at ht
      rcases List.mem_cons.mp ht with atRoot | t₁
      · exact List.mem_cons.mpr (.inl (atRoot.trans root))
      rcases List.mem_cons.mp t₁ with atOuter | other
      · apply List.mem_cons_of_mem
        change tag = B (mem (I := M) T (ns outer)) at atOuter
        rw [outerEq] at atOuter
        exact atOuter ▸ memVar (keep.get (.newest : Var A (B (mem T (s outer)))))
      · apply List.mem_cons_of_mem
        have oldOrNew : tag ∈ C ∨ tag ∈ (e.batch pos).map (fun en => en.tag v ns) := by
          change tag ∈ d.atoms.map (Literal.tag v ns) ++
            (((e.batch pos ++ d.marks).map (fun en => en.tag v ns)) ++ base v ns) at other
          simp only [List.map_append,List.mem_append] at other
          change _ = C at old
          rcases other with input | (gate | mark) | home
          · exact .inl (old ▸ List.mem_append_left _ input)
          · exact .inr gate
          · exact .inl (old ▸ List.mem_append_right _ (List.mem_append_left _ mark))
          · exact .inl (old ▸ List.mem_append_right _ (List.mem_append_right _ home))
        rcases oldOrNew with prior | new
        · exact memVar (keep.get (refFromMem (l := A) (.tail _ (.tail _ prior))))
        · rw [listed] at new
          exact memVar (marks.get (refFromMem new))
    · intro p
      let ns := overlay k₀ s p
      have agree : (fun i => ns (neg i)) = p := funext (overlay_at k₀ s p)
      have listed := batch_tags e neg v ns
      rw [show params.env v ns = P from paramsRestored p,agree] at listed
      simp only [show ∀ i : Fin k, ns (neg i.succ) = p i.succ from fun i => congrFun agree i.succ] at listed
      have root := e.tag_pos neg v ns
      rw [show params.env v ns = P from paramsRestored p,agree] at root
      have outerEq : ns outer = s outer := overlay_before k₀ s p oldOuter
      have old := restore p
      intro Γ grade enough refs
      apply pn v ns enough
      apply refs.bind
      apply selectSlots
      intro tag ht
      change tag ∈ (e.root neg).tag v ns :: no.tag v ns ::
        (d.atoms.map (Literal.tag v ns) ++ withMarkers (e.batch neg ++ d.marks) base v ns) at ht
      change tag ∈ (List.ofFn (fun i => Tag.marker (p i.succ) 1 (g.body eta p i)) ++ [B ⟨0,g.root eta p⟩]) ++
        K (mem T (s outer)) :: C
      rcases List.mem_cons.mp ht with atRoot | t₁
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr (atRoot.trans root)))
      rcases List.mem_cons.mp t₁ with atOuter | other
      · change tag = K (mem (I := M) T (ns outer)) at atOuter
        rw [outerEq] at atOuter
        exact List.mem_append_right _ (List.mem_cons.mpr (.inl atOuter))
      · change tag ∈ d.atoms.map (Literal.tag v ns) ++
          (((e.batch neg ++ d.marks).map (fun en => en.tag v ns)) ++ base v ns) at other
        simp only [List.map_append,List.mem_append] at other
        rcases other with input | (gate | mark) | home
        · exact List.mem_append_right _ (.tail _ (old ▸ List.mem_append_left _ input))
        · exact List.mem_append_left _ (List.mem_append_left _ (listed ▸ gate))
        · exact List.mem_append_right _ (.tail _ (old ▸ List.mem_append_right _ (List.mem_append_left _ mark)))
        · exact List.mem_append_right _ (.tail _ (old ▸ List.mem_append_right _ (List.mem_append_right _ home)))

/-- A fixed template at one numerical argument. Search schedules are indexed
by any countable syntax of such templates; they never enumerate functions
or proofs in the `Encoding` itself. -/
structure Binder where
  free : SortContext sig
  count : Nat
  spec : GateSpec (N :: free) [] count
  params : Params free
  arg : NumericTerm
  encoding : Encoding count spec params arg
  causal : ∀ v s, LiteralGates.Causal spec ((params.env v s).pushFree (sort := N) (arg.eval v))

def Binder.family (b : Binder) : Family := binderFamily b.spec b.params

def Registered (j : Binder) (registry : Entry → Prop) (ns : Fin (j.count+1) → Nat) : Prop :=
  ∀ i : Fin j.count, registry ⟨ns i.succ,j.encoding.register ns i⟩

def Hit (j : Binder) (outer selected : Nat) (registry : Entry → Prop) (L : Literal → Prop) : Prop :=
  (L (.member outer j.arg) ∧ ∃ ns, ns 0 = selected ∧ Registered j registry ns ∧ L (j.encoding.root ns).opposite) ∨
  (L (.absent outer j.arg) ∧ ∃ ns, Registered j registry ns ∧ L (j.encoding.root ns))

def task (templates : α → Binder) : GrowingSearch.Task (α × Nat × Nat) where
  marks r := [⟨r.2.1,(templates r.1).family⟩]
  atoms _ := []
  done r := Hit (templates r.1) r.2.1 r.2.2
  mono := fun _ {_ _ _ _} incM incL =>
    Or.imp (And.imp (incL _) (fun ⟨ns,p,h,v⟩ => ⟨ns,p,fun i => incM _ (h i),incL _ v⟩))
      (And.imp (incL _) (fun ⟨ns,h,v⟩ => ⟨ns,fun i => incM _ (h i),incL _ v⟩))

theorem rules {V base} (templates : α → Binder) (wide : 2 ≤ V) (baseBound : Nat)
    (finite : SetSupport base baseBound) : GrowingSearch.Rules V base (task templates) := by
  intro r d opened ready
  let j := templates r.1
  exact inspect j.spec j.params j.arg j.encoding r.2.1 r.2.2 wide j.causal baseBound finite
    (ready.1 _ (.head _)) opened

private theorem excludes (b : AtomicBranch) (l : Literal) (neg : b.facts l.opposite) :
    ¬ b.facts l := by
  intro yes
  obtain ⟨v,s,ok⟩ := b.locallyRealizable [l,l.opposite] (by simpa using And.intro yes neg)
  exact (l.holds_opposite v s).mp (ok _ (.tail _ (.head _))) (ok _ (.head _))

/-- Each actual root witness occurs in the global marker registry. A valid
tuple for the same selected set must have the same output; this is the
uniqueness normally supplied by the finite acyclic circuit equations. -/
theorem excludes_valid_root (b : AtomicBranch) (registry : Entry → Prop) (j : Binder) (outer : Nat)
    (visited : ∀ selected, Hit j outer selected registry b.facts)
    (unique : ∀ p q, p 0 = q 0 → Registered j registry p → Registered j registry q →
      (b.facts (j.encoding.root p) ↔ b.facts (j.encoding.root q))) :
    b.facts (.member outer j.arg) ↔
      ∀ ns, Registered j registry ns → ¬b.facts (j.encoding.root ns) := by
  constructor
  · intro member ns old root
    rcases visited (ns 0) with ⟨_,w,selected,reg,negative⟩ | ⟨absent,_⟩
    · exact excludes b _ negative ((unique w ns selected reg old).mpr root)
    · exact GrowingSearch.incompatible absent member
  · intro no
    rcases visited 0 with ⟨member,_⟩ | ⟨_,ns,reg,root⟩
    · exact member
    · exact (no ns reg root).elim

/-- A compiler proof identifying the registered output with a predicate of
the chosen set gives exactly the terminal negative universal. No independent
assumption that each chosen set admits a solution tuple is required. -/
theorem terminal_iff (b : AtomicBranch) (registry : Entry → Prop) (j : Binder) (outer : Nat)
    (visited : ∀ selected, Hit j outer selected registry b.facts) (source : Nat → Prop)
    (read : ∀ ns, Registered j registry ns → (b.facts (j.encoding.root ns) ↔ source (ns 0))) :
    b.extension outer (Quotient.mk _ j.arg) ↔ ∀ selected, ¬source selected := by
  constructor
  · intro member selected positive
    rcases visited selected with ⟨_,ns,picked,reg,no⟩ | ⟨absent,_⟩
    · exact excludes b _ no ((read ns reg).mpr (picked ▸ positive))
    · exact GrowingSearch.incompatible absent member
  · intro all
    rcases visited 0 with ⟨member,_⟩ | ⟨_,ns,reg,root⟩
    · exact member
    · exact (all _ ((read ns reg).mp root)).elim

theorem task_visits {templates : α → Binder} (b : AtomicBranch) (registry : Entry → Prop)
    (fair : ∀ r, Triggered (task templates) r registry b.facts → (task templates).done r registry b.facts)
    (i : α) (outer : Nat) (outerMark : registry ⟨outer,(templates i).family⟩) :
    ∀ selected, Hit (templates i) outer selected registry b.facts := by
  intro selected
  exact fair (i,outer,selected) ⟨fun m hm => (List.mem_singleton.mp hm) ▸ outerMark,fun _ h => nomatch h⟩

end BMSBounds.GateBinderSearch

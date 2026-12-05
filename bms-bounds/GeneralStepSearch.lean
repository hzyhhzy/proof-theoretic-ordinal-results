import GrowingSearch
import ProjectiveMarkers
import NodeFamily

/-! Symbolic inspection of a marked set clash, on a growing branch. The
    negative case extends both the atom list and the real declaration list. -/
namespace BMSBounds.GeneralStepSearch

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open BM4UpperIntrinsicQuantified (N S RowFormula mem)
open BM4UpperIntrinsicDescriptor (Tag Ordinary)
open Item1IntrinsicCode (Var Vars)
open BM4FixedCap (B K Seq)
open ProofSearch InductionSearch DeclarationSearch GrowingSearch

variable [ops : BM4Numeric.Palette]
local notation "Model" => BM4Numeric.model

/-- The only matching test needed between the parent and its freshly
    reparameterized child is equality of actual machine marker payloads. -/
structure Step (F : SortContext sig) where
  outer : RowFormula (N::F) []
  inner : RowFormula (N::S::F) []
  agree : ∀ (p : Params F) (i : Nat) (v : Nat → Nat) (s : Nat → BM4Numeric.model.Carrier S),
    Tag.marker (s i) outer.weight (fun t => outer.value ((p.env v s).pushFree t)) =
    Tag.marker (s i) (max inner.weight inner.weight+1) (ProjectiveMarkers.parent inner (fun X => (p.env v s).pushFree X))
  ordinary : ∀ (η : Env Model [] F) (X : BM4Numeric.model.Carrier S) (t : Nat),
    Ordinary (B ⟨inner.weight, ProjectiveMarkers.child inner (fun U => η.pushFree U) X t⟩)

def outerFamily (s : Step F) (p : Params F) : Family := ⟨F,s.outer,p⟩
def innerFamily (s : Step F) (p : Params F) (x : Nat) : Family := ⟨S::F,s.inner,.set x p⟩

structure Request (F : SortContext sig) where
  params : Params F
  outer : Nat
  chosen : Nat
  inner : Nat
  test : NumericTerm

def task (step : Step F) : GrowingSearch.Task (Request F) where
  marks r := [⟨r.outer,outerFamily step r.params⟩,⟨r.inner,innerFamily step r.params r.chosen⟩]
  atoms _ := []
  done r M L :=
    (L (.absent r.inner r.test) ∧ L (.member r.outer r.test)) ∨
      ∃ x y, M ⟨y,innerFamily step r.params x⟩ ∧ L (.member y r.test) ∧ L (.absent r.outer r.test)
  mono := fun _ {_ _ _ _} incM incL => Or.imp (And.imp (incL _) (incL _))
    (fun ⟨x,y,m,a,b⟩ => ⟨x,y,incM _ m,incL _ a,incL _ b⟩)

omit ops in
private theorem move_mark {A : Type} {left right mark : A} {a b : List A} {u : A}
    (hu : u ∈ left::right::(a ++ mark::b)) : u ∈ left::right::mark::(a++b) := by
  simp only [List.mem_cons,List.mem_append] at *
  tauto

theorem rules {V base} (k : Nat) (support : SetSupport base k) (step : Step F)
    (cap : step.inner.weight+1 ≤ V) : Rules V base (task step) := by
  classical
  intro r d unresolved ready
  let p := r.params
  let t := r.test
  let out := r.outer
  let inner := r.inner
  let chosen := r.chosen
  let old := withMarkers d.marks base
  let left := Literal.absent inner t :: Literal.member out t :: d.atoms
  by_cases closed : ClosedAt V old left
  · let oldBound := max (max k (maxBound Entry.setBound d.marks)) (maxBound literalSet d.atoms)
    let x := max oldBound (max p.setBound (out+1))
    let y := x+1
    let fresh : Entry := ⟨y,innerFamily step p x⟩
    let right := Literal.member y t :: Literal.absent out t :: d.atoms
    refine ⟨⟨fresh::d.marks,right⟩,⟨fun _ h => .tail _ h,fun _ h => .tail _ (.tail _ h)⟩,?_,
      .inr ⟨x,y,.head _,.head _,.tail _ (.head _)⟩⟩
    rintro ⟨h,⟨no⟩⟩
    obtain ⟨g,⟨yes⟩⟩ := closed
    apply unresolved
    refine ⟨ProjectiveMarkers.parentGrade g h,⟨fun v names => ?_⟩⟩
    let C := d.atoms.map (Literal.tag v names) ++ old v names
    let env := p.env v names
    let en (X : BM4Numeric.model.Carrier S) := env.pushFree (sort := S) X
    let slot {e : Entry} (present : e ∈ d.marks) : Var C (e.tag v names) :=
      (selectSlots [e.tag v names] (target := C) (by
        intro z hz; obtain rfl := List.mem_singleton.mp hz
        exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem present)))).get .newest
    have outerSlot : Var C (.marker (names out) (max step.inner.weight step.inner.weight+1)
        (ProjectiveMarkers.parent step.inner en)) := by
      rw [← step.agree p out v names]
      exact slot (e := ⟨out,outerFamily step p⟩) (ready.1 _ (.head _))
    have innerSlot : Var C (.marker (names inner) step.inner.weight (ProjectiveMarkers.child step.inner en (names chosen))) :=
      slot (e := ⟨inner,innerFamily step p chosen⟩) (ready.1 _ (.tail _ (.head _)))
    apply ProjectiveMarkers.inspectParent step.inner en (t.eval v) (names chosen) (names out) (names inner)
      cap (step.ordinary env ..) outerSlot innerSlot (yes v names)
    intro X Z
    let s1 := Function.update names x X
    let s2 := Function.update s1 y Z
    have xb : oldBound ≤ x := Nat.le_max_left ..
    have px : p.setBound ≤ x := le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
    have ox : out < x := Nat.lt_of_succ_le (le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
    have xy : x ≠ y := Nat.ne_of_lt (Nat.lt_succ_self x)
    have oldSup := diagram_set_support (withMarkers d.marks base) _ (marker_set_support base k support d.marks) d.atoms
    have oldEq : d.atoms.map (Literal.tag v s2) ++ old v s2 = C :=
      (oldSup y (Nat.le_succ_of_le xb) v s1 Z).trans (oldSup x xb v names X)
    have pe : p.env v s2 = env :=
      (p.set_update v s1 (Nat.le_succ_of_le px) Z).trans (p.set_update v names px X)
    have xe : s2 x = X := by simp [s2,s1,Function.update_of_ne xy]
    have ye : s2 y = Z := Function.update_self ..
    have oe : s2 out = names out := by
      have a : s2 out = s1 out := Function.update_of_ne (show out ≠ y by omega) Z s1
      exact a.trans (Function.update_of_ne (Nat.ne_of_lt ox) X names)
    have me : fresh.tag v s2 = Tag.marker Z step.inner.weight (ProjectiveMarkers.child step.inner en X) := by
      change Tag.marker (s2 y) _ (fun n => step.inner.value (((p.env v s2).pushFree (s2 x)).pushFree n)) = _
      rw [xe,ye,pe]
    intro Γ grade room refs
    apply no v s2 room
    apply refs.bind (selectSlots _ ?_)
    intro z hz
    change z ∈ B (mem (t.eval v) (s2 y)) :: K (mem (t.eval v) (s2 out)) ::
      (d.atoms.map (Literal.tag v s2) ++ fresh.tag v s2 :: old v s2) at hz
    rw [me,ye,oe] at hz
    exact oldEq ▸ move_mark hz
  · exact ⟨⟨d.marks,left⟩,⟨fun _ h => h,fun _ h => .tail _ (.tail _ h)⟩,closed,.inl ⟨.head _,.tail _ (.head _)⟩⟩

#print axioms rules

/-- Each registered parent names the negative universal of all its
    registered children on this *same* branch. No choice of a preferred
    marker for a witness set occurs in this equivalence. -/
theorem equation (step : Step F) (b : AtomicBranch) (M : Entry → Prop)
    (met : ∀ r, Triggered (task step) r M b.facts → (task step).done r M b.facts)
    (p : Params F) (out : Nat) (registered : M ⟨out,outerFamily step p⟩)
    (oneChild : ∃ x i, M ⟨i,innerFamily step p x⟩) (t : NumericTerm) :
    b.facts (.member out t) ↔ ∀ x i, M ⟨i,innerFamily step p x⟩ → ¬ b.facts (.member i t) := by
  have query (x i : Nat) (child : M ⟨i,innerFamily step p x⟩) := met ⟨p,out,x,i,t⟩ (by
    constructor
    · exact List.forall_mem_cons.mpr ⟨registered, List.forall_mem_singleton.mpr child⟩
    · simp [task])
  constructor
  · intro on x i child yes
    rcases query x i child with ⟨no,_⟩ | ⟨_,_,_,_,no⟩
    · exact incompatible no yes
    · exact incompatible no on
  · intro all
    obtain ⟨x,i,child⟩ := oneChild
    rcases query x i child with ⟨_,yes⟩ | ⟨z,j,mark,bit,_⟩
    · exact yes
    · exact (all z j mark bit).elim

private def groundCodes : {F : SortContext sig} → Params F → List Nat
  | _, .nil => []
  | _, .num n p => n.code :: groundCodes p
  | _, .set i p => i :: groundCodes p

omit ops in
theorem groundCodes_injective {F} : Function.Injective (@groundCodes F) := by
  intro p
  induction p with
  | nil => intro q _; cases q; rfl
  | num t p ih =>
    intro q same; cases q with | num s q =>
      obtain ⟨tq,pq⟩ := List.cons.inj same
      cases NumericTerm.code_injective tq; cases ih pq; rfl
  | set i p ih =>
    intro q same; cases q with | set j q =>
      obtain ⟨rfl,pq⟩ := List.cons.inj same
      cases ih pq; rfl

instance countableParams {F} : Countable (Params F) := groundCodes_injective.countable

instance {F} : Countable (Request F) := by
  letI : Countable NumericTerm := NumericTerm.code_injective.countable
  let encode (v : Request F) := (v.params,v.outer,v.chosen,v.inner,v.test)
  apply Function.Injective.countable (f := encode)
  rintro ⟨p,a,b,c,t⟩ ⟨q,i,j,k,u⟩ eq
  cases eq; rfl

#print axioms equation

/-- Each actual nonterminal in a compiled source prefix supplies a symbolic
    search task, with its distinguished numeric argument moved past k sets. -/
def node (k : Nat) (d : ProjectiveBlocks.Blocks (NodeFamily.source (k+1) F) n) : Step (NodeFamily.extras k F) where
  outer := (ProjectiveBlocks.Blocks.more d).compile (NodeFamily.reorder k F)
  inner := d.compile (NodeFamily.reorder (k+1) F)
  agree := NodeFamily.more_marker k d
  ordinary η X t := NodeFamily.ordinary d (NodeFamily.reorder (k+1) F) ((η.pushFree X).pushFree (sort := N) t)

theorem node_rules {V base} (b : Nat) (support : SetSupport base b) (k : Nat)
    (d : ProjectiveBlocks.Blocks (NodeFamily.source (k+1) F) n) (width : n+2 ≤ V) :
    Rules V base (task (node k d)) := by
  apply rules b support
  change (d.compile (NodeFamily.reorder (k+1) F)).weight+1 ≤ V
  rw [d.weight]
  exact width

#print axioms node_rules
end BMSBounds.GeneralStepSearch

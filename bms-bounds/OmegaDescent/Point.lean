import OmegaDescent.Array

/-! The present counterexample predicate quantifies over finite lists
    of column numbers in M. In particular the real X coding the
    infinite path is not a free parameter of bad. -/
namespace BMSBounds.OmegaDescent
open YesMetaZFC.BMS StabilityFrame

structure Tape where
  state : Real → Nat → ValidArray
  choice : Real → Nat → Nat

def Tape.Follows (u : Tape) (X : Real) : Prop :=
  ∀ i, (u.state X i).raw.length > 0 ∧
    u.state X (i+1) = (u.state X i).expand (u.choice X i)

namespace Table
variable (t : Table) {H : Nat} {X : Real} {a : ValidArray}

def field (M : Real) {l : Nat} (endpt : Fin l) (v : Fin l → Nat)
    (i : Fin l) : Real :=
  if i = endpt then M else t.col M (v i)

def check (H : Nat) (X : Real) (a : ValidArray) (f : Fin a.raw.length → Real) : Prop :=
  (∀ i, t.node X (f i)) ∧
  (∀ i j, i < j → t.owns (f j) (f i)) ∧
  ∀ i j k, isAncestor a.raw k i.val j.val = true →
      k < H ∧ t.row k (f i) (f j)

def bad (H : Nat) (u : Tape) (M : Real) : Prop :=
  t.good M ∧ ∃ x, let X := t.col M x
    u.Follows X ∧ ∃ time, let b := u.state X time
    ∃ endpt : Fin b.raw.length, endpt.val+1 = b.raw.length ∧
      ∃ v : Fin b.raw.length → Nat, t.check H X b (t.field M endpt v)

theorem encode (u : Tape) (path : u.Follows X) (time : Nat)
    (w : StableRepresentation (t.frame H X) (u.state X time))
    (endpt : Fin (u.state X time).raw.length)
    (last : endpt.val + 1 = (u.state X time).raw.length) :
    t.bad H u (w.label endpt).val := by
  let M := (w.label endpt).val
  have colNum (i : Fin (u.state X time).raw.length) :
      ∃ j, (if i = endpt then M else t.col M j) = (w.label i).val := by
    by_cases eq : i = endpt
    · exact ⟨0, by subst i; simp [M]⟩
    · have lt : i < endpt := by omega
      obtain ⟨j, hj⟩ := w.strictlyIncreasing lt
      exact ⟨j,by rw [if_neg eq]; exact hj.symm⟩
  let v i := Classical.choose (colNum i)
  have correct : t.field M endpt v = fun i => (w.label i).val :=
    funext (fun i => Classical.choose_spec (colNum i))
  obtain ⟨x,hx⟩ := (w.label endpt).property.2
  refine ⟨(w.label endpt).property.1,x,?_⟩
  dsimp only
  rw [← hx]
  refine ⟨path,time,endpt,last,v,?_⟩
  change t.check H X (u.state X time) (t.field M endpt v)
  rw [correct]
  exact ⟨fun i => (w.label i).property, fun _ _ lt => w.strictlyIncreasing lt,
    fun _ _ _ anc => w.preservesAncestor anc⟩

theorem oneMore (p : t.Projects) (names : t.Names H) (u : Tape) {M : Real}
    (present : t.bad H u M) : ∃ N, t.owns M N ∧ t.bad H u N := by
  obtain ⟨_,x,path,i,j,hj,v,nodes,lt,edges⟩ := present
  let X := t.col M x
  let w : StableRepresentation (t.frame H X) (u.state X i) := {
    label := fun k => ⟨t.field M j v k,nodes k⟩
    strictlyIncreasing := fun ij => lt _ _ ij
    preservesAncestor := fun e => edges _ _ _ e }
  have last : (w.label j).val = M := if_pos rfl
  obtain ⟨w',bound⟩ := t.under p names w (u.choice X i) j hj
  have smaller : ∃ z : StableRepresentation (t.frame H X) (u.state X (i+1)),
      ∀ k, t.owns M (z.label k).val := by
    rw [(path i).2]
    refine ⟨w', fun k => ?_⟩
    have h : t.owns (w.label j).val (w'.label k).val := bound k
    rw [last] at h
    exact h
  obtain ⟨z,all⟩ := smaller
  have pos : (u.state X (i+1)).raw.length > 0 := (path (i+1)).1
  let k : Fin (u.state X (i+1)).raw.length := ⟨_, Nat.sub_lt pos (by decide : 0 < 1)⟩
  exact ⟨_, all k, t.encode u path (i+1) z k (Nat.sub_add_cancel pos)⟩

#print axioms oneMore
end Table
end BMSBounds.OmegaDescent

import Fragment

/-! Read the fragment's actual syntactic predicate as exactly n alternating
blocks. Same-polarity binders stay in one block. Vacuous blocks take no moves. -/
namespace BMSBounds.PrefixSchedule

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramFormula (S)

def context : Nat → SortContext sig → SortContext sig
  | 0, B => B
  | j+1, B => context j (S::B)

inductive Schedule (F : SortContext sig) : Nat → SortContext sig → Type where
  | matrix {B} (a : Formula sig B F) (arithmetic : ArithMatrix a) : Schedule F 0 B
  | block {n B} (arity : Nat) (rest : Schedule F n (context arity B)) : Schedule F (n+1) B

def quantify {M : Structure sig} {F : SortContext sig} (u : Bool) :
    (j : Nat) → {B : SortContext sig} →
    (Env M (context j B) F → Prop) → Env M B F → Prop
  | 0, _, test, η => test η
  | j+1, _, test, η => if u then ∀ x : M.Carrier S, quantify u j test (η.pushBound x)
      else ∃ x : M.Carrier S, quantify u j test (η.pushBound x)

private theorem quantify_congr {M : Structure sig} {F B} (u) (j)
    (l r : Env M (context j B) F → Prop) (eqn : ∀ e, l e ↔ r e) (η : Env M B F) :
    quantify u j l η ↔ quantify u j r η := by
  rw [show l = r from funext fun e => propext (eqn e)]

def Schedule.read {M : Structure sig} : {n : Nat} → {B : SortContext sig} →
    Schedule F n B → Bool → Env M B F → Prop
  | _, _, .matrix a _, _, η => a.satisfies η
  | _, _, .block j rest, u, η => quantify u j (rest.read (!u)) η

private def pad (n : Nat) (a : Formula sig B F) (h : ArithMatrix a) : Schedule F n B :=
  match n with
  | 0 => .matrix a h
  | n+1 => .block 0 (pad n a h)

private theorem pad_read {M : Structure sig} (n) (a : Formula sig B F) (h : ArithMatrix a)
    (u : Bool) (η : Env M B F) : (pad n a h).read u η ↔ a.satisfies η := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => exact ih (!u)

private def padLast : {n : Nat} → {B : SortContext sig} → Schedule F n B → Schedule F (n+1) B
  | _, _, .matrix a h => .block 0 (.matrix a h)
  | _, _, .block j rest => .block j (padLast rest)

private theorem padLast_read {M : Structure sig} (s : Schedule F n B) (u : Bool) (η : Env M B F) :
    (padLast s).read u η ↔ s.read u η := by
  induction s generalizing u with
  | matrix => rfl
  | block j rest ih => exact quantify_congr u j _ _ (fun e => ih _ e) η

private def addFirst : Schedule F (n+1) (S::B) → Schedule F (n+1) B
  | .block j rest => .block (j+1) rest

private theorem addFirst_all {M : Structure sig} (s : Schedule F (n+1) (S::B)) (η : Env M B F) :
    (addFirst s).read true η ↔ ∀ x : M.Carrier S, s.read true (η.pushBound x) := by cases s; rfl

private theorem addFirst_ex {M : Structure sig} (s : Schedule F (n+1) (S::B)) (η : Env M B F) :
    (addFirst s).read false η ↔ ∃ x : M.Carrier S, s.read false (η.pushBound x) := by cases s; rfl

/-- There is one finite schedule for all models and assignments. -/
theorem of_prefix {a : Formula sig B F} (h : Prefix u n a) :
    ∃ s : Schedule F n B, ∀ {M : Structure.{0,0,0,0} sig} (η : Env M B F),
      s.read u η ↔ a.satisfies η := by
  induction h with
  | matrix ok => exact ⟨pad _ _ ok, fun _ => pad_read ..⟩
  | all _ ih =>
    obtain ⟨s,hs⟩ := ih
    exact ⟨addFirst s, fun η => (addFirst_all s η).trans (forall_congr' fun x => hs _)⟩
  | ex _ ih =>
    obtain ⟨s,hs⟩ := ih
    exact ⟨addFirst s, fun η => (addFirst_ex s η).trans (exists_congr fun x => hs _)⟩
  | next _ ih =>
    obtain ⟨s,hs⟩ := ih
    exact ⟨.block 0 s, fun η => hs η⟩
  | weaken _ ih =>
    obtain ⟨s,hs⟩ := ih
    exact ⟨padLast s, fun η => (padLast_read s _ η).trans (hs η)⟩

/-- Column j-1 fills the outermost binder. Columns outside [0,j) are unused. -/
def fill {M : Structure sig} {F : SortContext sig} (v : Nat → M.Carrier S) :
    (j : Nat) → {B : SortContext sig} → Env M B F → Env M (context j B) F
  | 0, _, η => η
  | j+1, _, η => fill v j (η.pushBound (v j))

theorem fill_congr {M : Structure sig} (v w : Nat → M.Carrier S)
    (j : Nat) {B F} (η : Env M B F) (eqn : ∀ i < j, v i = w i) :
    fill v j η = fill w j η := by
  induction j generalizing B with
  | zero => rfl
  | succ j ih =>
    simp only [fill, eqn j (Nat.lt_succ_self j)]
    exact ih _ (fun i hi => eqn i (Nat.lt_succ_of_lt hi))

theorem quantify_all {M : Structure sig} {F B} (j : Nat)
    (test : Env M (context j B) F → Prop) (η : Env M B F) :
    quantify true j test η ↔ ∀ v : Nat → M.Carrier S, test (fill v j η) := by
  classical
  induction j generalizing B with
  | zero =>
    refine ⟨fun h _ => h, fun h => h (fun _ => Classical.choice (M.nonempty S))⟩
  | succ j ih =>
    change (∀ x : M.Carrier S, quantify true j test (η.pushBound x)) ↔ _
    constructor
    · intro h v; exact (ih _ _).mp (h (v j)) v
    · intro h x; apply (ih _ _).mpr; intro w
      let v := Function.update w j x
      have e : v j = x := Function.update_self ..
      have hr := h v
      change test (fill v j (η.pushBound (v j))) at hr
      rw [e, fill_congr v w j _ (fun i hi => Function.update_of_ne (Nat.ne_of_lt hi) ..)] at hr
      exact hr

theorem quantify_ex {M : Structure sig} {F B} (j : Nat)
    (test : Env M (context j B) F → Prop) (η : Env M B F) :
    quantify false j test η ↔ ∃ v : Nat → M.Carrier S, test (fill v j η) := by
  classical
  induction j generalizing B with
  | zero =>
    exact ⟨fun h => ⟨fun _ => Classical.choice (M.nonempty S), h⟩, fun ⟨_,h⟩ => h⟩
  | succ j ih =>
    change (∃ x : M.Carrier S, quantify false j test (η.pushBound x)) ↔ _
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨w,hw⟩ := (ih _ _).mp h
      let v := Function.update w j x
      refine ⟨v,?_⟩
      change test (fill v j (η.pushBound (v j)))
      rw [show v j = x from Function.update_self ..,
        fill_congr v w j _ (fun i hi => Function.update_of_ne (Nat.ne_of_lt hi) ..)]
      exact hw
    · rintro ⟨v,h⟩; exact ⟨v j,(ih _ _).mpr ⟨v,h⟩⟩

end BMSBounds.PrefixSchedule

import Ramified.Witnesses

/-! Factor a request into its arithmetic part and possible appeals.
Every appeal is itself one request at the preceding depth. -/

namespace BMSBounds.Ramified
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

variable {X x y w : Bits M} {A : Domain M} {h : Nat} {b k u j : Num M}

def query (k u j : Num M) := slot 3 (pair k (pair u j))

def script (X : Bits M) (h : Nat) (x y : Bits M) (b : Num M) (w : Bits M) :=
  (b=slot 0 (zero M) → w=mix x y) ∧
  (∀ i, b=slot 1 i → w=part x i) ∧
  (∀ u, b=slot 2 u → request X u x w) ∧
  (∀ k u j, b=query k u j → below k (number M h) → checkBody X (arg x j) w u)

def issue (h : Nat) (b : Num M) (w : Bits M) (r : Num M) :=
  ∃ k u t l j i e, b=query k u t ∧ below k (number M h) ∧ marked w k u l j i e ∧
    r=query l e (slot 2 (pair j i))

theorem Task.at_query (hm : Theory.Models M (theory n)) (lt : below k (number M h)) :
    Task X h A x y (query k u j) w ↔ accept X (probe X A (h-1)) k u (arg x j) w := by
  refine ⟨fun a => a.2.2.2 k u j rfl lt,fun a => ?_⟩
  unfold query
  refine ⟨fun e => ?_,fun _ e => ?_,fun _ e => ?_,?_⟩
  all_goals try cases (disjoint hm e).1
  intro l r i e _
  obtain ⟨rfl,t⟩ := FragmentPairing.injective hm (disjoint hm e).2
  obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm t
  exact a

theorem probe_query (hm : Theory.Models M (theory n)) (lt : below k (number M h)) :
    probe X A h k u (arg x j) ↔ ∃ w, A w ∧ Task X h A x x (query k u j) w := by
  cases h with
  | zero => exact (FiniteLabels.below_zero hm k lt).elim
  | succ h =>
    simp only [Task.at_query hm lt,probe,lt,true_and,Nat.add_sub_cancel]

theorem base_task (hm : Theory.Models M (theory n)) :
    Task X 1 A x y b w ↔ script X 1 x y b w := by
  constructor
  · exact fun t => ⟨t.1,t.2.1,t.2.2.1,fun k u j e lt => (t.2.2.2 k u j e lt).1⟩
  · intro t
    refine ⟨t.1,t.2.1,t.2.2.1,fun k u j e lt => ⟨t.2.2.2 k u j e lt,?_⟩⟩
    rintro ⟨l,_,_,_,m,_⟩
    exact FiniteLabels.below_zero hm _ (sub_level hm (d:=0) lt m.1)

theorem decompose (hm : Theory.Models M (theory n)) :
    Task X (h+1) A x y b w ↔ script X (h+1) x y b w ∧
      ¬∃ r, issue (h+1) b w r ∧ ∃ z, A z ∧ Task X h A w w r z := by
  constructor
  · intro t
    refine ⟨⟨t.1,t.2.1,t.2.2.1,fun k u j e lt => (t.2.2.2 k u j e lt).1⟩,?_⟩
    rintro ⟨_,⟨k,u,q,l,j,i,e,rfl,lt,m,rfl⟩,a⟩
    have f := (probe_query hm (sub_level hm lt m.1)).mpr a
    rw [arg_input hm] at f
    exact (t.2.2.2 k u q rfl lt).2 ⟨l,j,i,e,m,f⟩
  · rintro ⟨t,no⟩
    refine ⟨t.1,t.2.1,t.2.2.1,fun k u q eq lt => ⟨t.2.2.2 k u q eq lt,?_⟩⟩
    rintro ⟨l,j,i,e,m,p⟩
    rw [←arg_input hm] at p
    exact no ⟨_,⟨k,u,q,l,j,i,e,eq,lt,m,rfl⟩,(probe_query hm (sub_level hm lt m.1)).mp p⟩

variable {C : ColumnDescent.Context M}

theorem requestRelative {X q p y} (h : C.V X) (u : C.Tm q) (w : C.V p) (v : C.V y) :
    C.Ar (fun z => request (X z) (q z) (p z) (y z)) := by
  unfold request fst snd
  repeat' with_reducible (first | apply RelativeChains.certAr | apply RelativeChains.bitAr | col_atom)

set_option maxHeartbeats 1100000 in
theorem scriptAr (h : Nat) {X x y b w} (cx : C.V X) (u : C.V x) (v : C.V y)
    (t : C.Tm b) (r : C.V w) :
    C.Ar (fun z => script (X z) h (x z) (y z) (b z) (w z)) := by
  unfold script query slot
  repeat' with_reducible (first
    | apply checkBodyAr | apply argAr | apply requestRelative | apply mixAr | col_atom)

set_option maxHeartbeats 2200000 in
theorem issueAr (h : Nat) {b w r} (u : C.Tm b) (v : C.V w) (t : C.Tm r) :
    C.Ar (fun z => issue h (b z) (w z) (r z)) := by
  unfold issue query slot
  repeat' with_reducible (first | apply markedAr | col_atom)

#print axioms decompose

end BMSBounds.Ramified

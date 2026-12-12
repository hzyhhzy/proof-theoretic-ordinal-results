import Ramified.Master

/-! A domain closed under pairing and the master operation is closed
under arithmetic choice, including the finite basis used for the tests. -/

namespace BMSBounds.Ramified
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open RelativeChains
open ColumnDescent (ArithmeticMatrix Matrix)

structure Rich (X : Bits M) (A : Domain M) : Prop where
  seed : A X
  real : ∀ {x}, A x → Present x
  join : ∀ {u v}, A u → A v → A (mix u v)
  choose : ∀ {p}, A p → ∀ {F : Matrix M}, ArithmeticMatrix X F → ∀ b,
    (∃ v, Present v ∧ F b p v) → ∃ v, A v ∧ F b p v

variable {X : Bits M} {A : Domain M} {a : Program}

theorem Master.rich (hm : Theory.Models M (theory n)) (m : Master X a)
    (base : A X) (real : ∀ {u}, A u → Present u)
    (join : ∀ {u v}, A u → A v → A (mix u v))
    (pick : ∀ p, A p → ∀ q, ∃ v s, Present v ∧ Search.Pick a ⟨X,p,q⟩ v s ∧ A (fst v)) :
    Rich X A := by
  refine ⟨base,real,join,?_⟩
  intro p r F ar b yes
  obtain ⟨q,h⟩ := m.solve hm (real base) (real r) ar b
  obtain ⟨v,s,pv,k,t⟩ := pick p r q
  exact ⟨_,t,h v s pv k yes⟩

theorem present_rich (hm : Theory.Models M (theory n)) (cx : Present X) :
    Rich X Present :=
  ⟨cx,fun h => h,present_mix hm,fun _ _ _ _ yes => yes⟩

namespace Rich
variable (h : Rich X A)
include h

theorem project (hm : Theory.Models M (theory n)) {x} (u : A x) (i) : A (part x i) := by
  let F : Matrix M := fun i p v => part p i=v
  have ar : ArithmeticMatrix X F := fun _ t p v => (p.part t).eq v
  obtain ⟨v,hv,rfl⟩ := h.choose u ar i ⟨_,(h.real u).part hm i,rfl⟩
  exact hv

theorem append (hm : Theory.Models M (theory n)) {x y} (u : A x) (w : A y) (i) :
    ∃ z, A z ∧ (∀ j, below j i → part z j=part x j) ∧ part z i=y := by
  let F : Matrix M := fun i p z => (∀ j, below j i → part z j=part (fst p) j) ∧ part z i=snd p
  have ar : ArithmeticMatrix X F := by
    intro C a p z _ t r s
    unfold F fst snd
    col_arith
  have e (v) : F i (mix x y) v ↔ (∀ j, below j i → part v j=part x j) ∧ part v i=y := by
    simp only [F,fst_mix hm,snd_mix hm]
  obtain ⟨v,pv,b⟩ := RelativeChains.join hm (h.real u) (h.real w) i
  obtain ⟨z,m,c⟩ := h.choose (h.join u w) ar i ⟨v,pv,(e _).mpr b⟩
  exact ⟨z,m,(e _).mp c⟩

theorem single (hm : Theory.Models M (theory n)) (i) :
    ∃ z, A z ∧ ∀ j, z j ↔ j=i := by
  let F : Matrix M := fun i _ z => ∀ j, z j ↔ j=i
  have ar : ArithmeticMatrix X F := by
    intro C a p z _ t _ s
    unfold F; col_arith
  obtain ⟨v,r⟩ := singles hm i
  exact h.choose h.seed ar i ⟨_,⟨v,rfl⟩,r⟩

theorem identity (hm : Theory.Models M (theory n)) :
    ∃ z, A z ∧ ∀ q y, graph (part z (zero M)) q y ↔ q=y := by
  let F : Matrix M := fun _ _ z => ∀ q y, graph (part z (zero M)) q y ↔ q=y
  have ar : ArithmeticMatrix X F := by
    intro C a p z _ _ _ s
    unfold F graph; col_arith
  exact h.choose h.seed ar (zero M) (ident hm)

theorem stack (hm : Theory.Models M (theory n)) {r x y} (u : A r) (w : A x) (t : A y) :
    ∃ z, A z ∧ Stack r x y z := by
  let F : Matrix M := fun _ p z => Stack (fst p) (fst (snd p)) (snd (snd p)) z
  have ar : ArithmeticMatrix X F := by
    intro C a p z _ _ e f
    unfold F fst snd
    apply stackAr; all_goals col_arith
  have e (v) : F (zero M) (mix r (mix x y)) v ↔ Stack r x y v := by
    simp only [F,fst_mix hm,snd_mix hm]
  obtain ⟨v,pv,b⟩ := RelativeChains.stack hm (h.real u) (h.real w) (h.real t)
  obtain ⟨z,m,c⟩ := h.choose (h.join u (h.join w t)) ar (zero M) ⟨v,pv,(e _).mpr b⟩
  exact ⟨z,m,(e _).mp c⟩

set_option maxHeartbeats 1100000 in
theorem step (hm : Theory.Models M (theory n)) (g : Op) {x p v a b}
    (u : A x) (w : A p) (t : A v) (r : A a) (s : A b) :
    ∃ z, A z ∧ ∀ i j, graph z i j ↔ g.eval x p v (graph a) (graph b) i j := by
  let F : Matrix M := fun _ q z => ∀ i j, graph z i j ↔ g.eval
    (fst (fst q)) (snd (fst q)) (fst (snd q))
    (graph (fst (snd (snd q)))) (graph (snd (snd (snd q)))) i j
  have ar : ArithmeticMatrix X F := by
    intro C a q z _ _ e f
    unfold F fst snd
    repeat' with_reducible (first | apply graphAr | apply Op.evalAr | col_atom)
  have e (z) : F (zero M) (mix (mix x p) (mix v (mix a b))) z ↔
      ∀ i j, graph z i j ↔ g.eval x p v (graph a) (graph b) i j := by
    simp only [F,fst_mix hm,snd_mix hm]
  obtain ⟨z,pz,hz⟩ := operate hm g (h.real u) (h.real w) (h.real t) (h.real r) (h.real s)
  obtain ⟨d,m,c⟩ := h.choose (h.join (h.join u w) (h.join t (h.join r s))) ar
    (zero M) ⟨z,pz,(e _).mpr hz⟩
  exact ⟨d,m,(e _).mp c⟩

end Rich

theorem rich_closed (hm : Theory.Models M (theory n)) {s : Bits M} (h : Rich X (owns s)) :
    Closed s := by
  have u (i) : owns s (part s i) := ⟨i,rfl⟩
  refine ⟨fun i j => h.project hm (u i) j,?_,?_,?_,?_,?_⟩
  · intro i j k
    obtain ⟨_,⟨z,rfl⟩,v⟩ := h.append hm (u i) (u j) k
    exact ⟨z,v⟩
  · intro i
    obtain ⟨_,⟨z,rfl⟩,v⟩ := h.single hm i
    exact ⟨z,v⟩
  · obtain ⟨_,⟨z,rfl⟩,v⟩ := h.identity hm
    exact ⟨z,v⟩
  · intro i j k
    obtain ⟨_,⟨z,rfl⟩,v⟩ := h.stack hm (u i) (u j) (u k)
    exact ⟨z,v⟩
  · intro g x p v a b
    obtain ⟨_,⟨z,rfl⟩,t⟩ := h.step hm g (u x) (u p) (u v) (u a) (u b)
    exact ⟨z,t⟩

#print axioms Master.rich
#print axioms rich_closed

end BMSBounds.Ramified

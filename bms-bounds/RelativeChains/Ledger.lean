import RelativeChains.Closure

/-! Evaluation tables for arbitrary numerical program codes. A row gives
the truth graph of one expression, and may point to two other rows.
For a standard program, soundness will be proved by external induction. -/

namespace BMSBounds.RelativeChains
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

namespace Stack

variable (hm : Theory.Models M (theory n)) {r a b d : Bits M}
include hm

theorem decode (c : Stack r a b d) :
    part d (zero M) = r ∧ (∀ i, part d (left i) = part a i) ∧
      ∀ i, part d (right i) = part b i := by
  have nz : ∀ z : Num M, succ z ≠ zero M := hm _ .nonzero
  have inj : ∀ i j : Num M, succ i = succ j → i = j := hm _ .injective
  have diff {i j : Num M} (e : left i = right j) : False :=
    nz _ (FragmentPairing.injective hm (inj _ _ e)).1.symm
  refine ⟨funext (fun x => propext ((c _ _).trans ?_)),
    fun i => funext (fun x => propext ((c _ _).trans ?_)),
    fun i => funext (fun x => propext ((c _ _).trans ?_))⟩
  · constructor
    · rintro (⟨_,h⟩ | ⟨_,e,_⟩ | ⟨_,e,_⟩)
      · exact h
      · exact (nz _ e.symm).elim
      · exact (nz _ e.symm).elim
    · exact fun h => .inl ⟨rfl,h⟩
  · constructor
    · rintro (⟨e,_⟩ | ⟨j,e,h⟩ | ⟨_,e,_⟩)
      · exact (nz _ e).elim
      · exact (FragmentPairing.injective hm (inj _ _ e)).2.symm ▸ h
      · exact (diff e).elim
    · exact fun h => .inr (.inl ⟨_,rfl,h⟩)
  · constructor
    · rintro (⟨e,_⟩ | ⟨_,e,_⟩ | ⟨j,e,h⟩)
      · exact (nz _ e).elim
      · exact (diff e.symm).elim
      · exact (FragmentPairing.injective hm (inj _ _ e)).2.symm ▸ h
    · exact fun h => .inr (.inr ⟨_,rfl,h⟩)

end Stack

def Line (X p v F D : Bits M) (i c : Num M) :=
  (c = zero M ∧ ∀ q y, graph (part D i) q y ↔ q=y) ∨
  ∃ g : Op, ∃ l r j k, c = g.node l r ∧ part F j l ∧ part F k r ∧
    ∀ q y, graph (part D i) q y ↔
      g.eval X p v (graph (part D j)) (graph (part D k)) q y

def Checked (X p v F D : Bits M) := ∀ i c, part F i c → Line X p v F D i c

def Cert (X p v F D : Bits M) (c : Num M) :=
  Checked X p v F D ∧ part F (zero M) c

set_option maxHeartbeats 1000000 in
theorem lineAr {C : Context M} {X p v F D i c} (x : C.V X) (a : C.V p) (b : C.V v)
    (f : C.V F) (d : C.V D) (u : C.Tm i) (w : C.Tm c) :
    C.Ar (fun t => Line (X t) (p t) (v t) (F t) (D t) (i t) (c t)) := by
  unfold Line
  repeat' with_reducible (first
    | apply Op.exAr; intro g
    | apply Op.nodeAr
    | apply graphAr
    | apply columnAr
    | apply Op.evalAr
    | col_atom)

theorem certAr {C : Context M} {X p v F D c} (x : C.V X) (a : C.V p) (b : C.V v)
    (f : C.V F) (d : C.V D) (w : C.Tm c) :
    C.Ar (fun t => Cert (X t) (p t) (v t) (F t) (D t) (c t)) := by
  unfold Cert Checked
  repeat' with_reducible (first | apply lineAr | apply columnAr | col_atom)

theorem Line.lift {X p v F D G E : Bits M} {i c} (line : Line X p v F D i c)
    (u : Num M → Num M) (f : ∀ j, part G (u j) = part F j)
    (d : ∀ j, part E (u j) = part D j) : Line X p v G E (u i) c := by
  rcases line with ⟨rfl,eq⟩ | ⟨g,l,r,j,k,eq,hj,hk,z⟩
  · exact .inl ⟨rfl,by rw [d]; exact eq⟩
  · right
    refine ⟨g,l,r,u j,u k,eq,?_,?_,?_⟩
    · rw [f]; exact hj
    · rw [f]; exact hk
    · rw [d,d,d]; exact z

/-- The leaf reads the original assignment. -/
theorem base (hm : Theory.Models M (theory n)) {A : Bits M} (h : Closed A) (X p v : Bits M) :
    ∃ F D, owns A F ∧ owns A D ∧ Cert X p v F D (zero M) := by
  obtain ⟨F,f,m⟩ := h.single (pair (zero M) (zero M))
  obtain ⟨D,d,r⟩ := h.identity
  refine ⟨F,D,f,d,?_,(m _).mpr rfl⟩
  intro i c ic
  obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm ((m _).mp ic)
  exact .inl ⟨rfl,r⟩

set_option maxHeartbeats 500000 in
theorem assemble (hm : Theory.Models M (theory n)) {A X p v : Bits M}
    (h : Closed A) (cx : owns A X) (cp : owns A p) (cv : owns A v)
    (g : Op) {l r : Num M} {F D G E : Bits M}
    (af : owns A F) (ad : owns A D) (x : Cert X p v F D l)
    (ag : owns A G) (ae : owns A E) (y : Cert X p v G E r) :
    ∃ H T, owns A H ∧ owns A T ∧ Cert X p v H T (g.node l r) := by
  obtain ⟨bit,ab,s⟩ := h.single (g.node l r)
  obtain ⟨root,ar,w⟩ := h.step g cx cp cv (h.proj ad (zero M)) (h.proj ae (zero M))
  obtain ⟨H,ah,c⟩ := h.stack ab af ag
  obtain ⟨T,at',t⟩ := h.stack ar ad ae
  obtain ⟨f0,fl,fr⟩ := Stack.decode hm c
  obtain ⟨d0,dl,dr⟩ := Stack.decode hm t
  refine ⟨H,T,ah,at',?_,by rw [f0]; exact (s _).mpr rfl⟩
  intro i a ia
  rcases (c _ _).mp ia with ⟨rfl,b⟩ | ⟨j,rfl,b⟩ | ⟨j,rfl,b⟩
  · refine .inr ⟨g,l,r,left (zero M),right (zero M),(s _).mp b,?_,?_,?_⟩
    · rw [fl]; exact x.2
    · rw [fr]; exact y.2
    · rw [d0,dl,dr]; exact w
  · exact (x.1 _ _ b).lift left fl dl
  · exact (y.1 _ _ b).lift right fr dr

#print axioms assemble

end BMSBounds.RelativeChains

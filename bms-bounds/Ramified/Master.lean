import Ramified.Uniformization

/-! A universal arithmetic search kernel. All program numbers receive
a total answer. For each standard arithmetic relation the answer satisfies
the relation whenever it has a witness in the ambient model. -/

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
open ColumnDescent.Context (parameters)
theorem baseActual (hm : Theory.Models M (theory n)) (X p v : Bits M) :
    ∃ F D, Present F ∧ Present D ∧ Cert X p v F D (zero M) := by
  obtain ⟨R,m⟩ := singles hm (pair (zero M) (zero M))
  let F := bits R
  have f : Present F := ⟨R,rfl⟩
  obtain ⟨D,d,r⟩ := ident hm
  refine ⟨F,D,f,d,?_,(m _).mpr rfl⟩
  intro i c ic
  obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm ((m _).mp ic)
  exact .inl ⟨rfl,r⟩

set_option maxHeartbeats 500000 in
theorem assembleActual (hm : Theory.Models M (theory n)) {X p v : Bits M}
    (cx : Present X) (cp : Present p) (cv : Present v)
    (g : Op) {l r : Num M} {F D G E : Bits M}
    (af : Present F) (ad : Present D) (x : Cert X p v F D l)
    (ag : Present G) (ae : Present E) (y : Cert X p v G E r) :
    ∃ H T, Present H ∧ Present T ∧ Cert X p v H T (g.node l r) := by
  obtain ⟨R,s⟩ := singles hm (g.node l r)
  let bit := bits R
  have ab : Present bit := ⟨R,rfl⟩
  obtain ⟨root,ar,w⟩ := operate hm g cx cp cv (ad.part hm (zero M)) (ae.part hm (zero M))
  obtain ⟨H,ah,c⟩ := stack hm ab af ag
  obtain ⟨T,at',t⟩ := stack hm ar ad ae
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

theorem available (hm : Theory.Models M (theory n)) {X p v : Bits M}
    (cx : Present X) (cp : Present p) (cv : Present v) (a : Program) :
    ∃ F D, Present F ∧ Present D ∧ Cert X p v F D (a.code M) := by
  induction a with
  | input => exact baseActual hm X p v
  | op g a b ih jh =>
    obtain ⟨F,D,af,ad,x⟩ := ih
    obtain ⟨G,E,ag,ae,y⟩ := jh
    exact assembleActual hm cx cp cv g af ad x ag ae y

/-- A canonical binary joining operation with no unspecified padding. -/
def mix (x y : Bits M) : Bits M := fun z =>
  (∃ i, z=slot 0 i ∧ x i) ∨ ∃ i, z=slot 1 i ∧ y i

theorem mixAr {C : ColumnDescent.Context M} {x y} (u : C.V x) (w : C.V y) :
    C.V (fun t => mix (x t) (y t)) := by
  unfold ColumnDescent.Context.V mix slot
  col_arith

theorem present_mix (hm : Theory.Models M (theory n)) {x y : Bits M}
    (u : Present x) (w : Present y) : Present (mix x y) := by
  obtain ⟨X,rfl⟩ := u
  obtain ⟨Y,rfl⟩ := w
  obtain ⟨C,⟨z⟩,r,s,_⟩ := parameters X Y (zero M) (zero M) (zero M) (zero M)
  exact (mixAr r s).realize hm z

def fst (x : Bits M) := part x (number M 0)
def snd (x : Bits M) := part x (number M 1)

theorem fst_mix (hm : Theory.Models M (theory n)) (x y : Bits M) : fst (mix x y)=x := by
  funext i
  change ((∃ j, slot 0 i=slot 0 j ∧ x j) ∨ ∃ j, slot 0 i=slot 1 j ∧ y j) = x i
  apply propext
  refine ⟨?_,fun h => .inl ⟨i,rfl,h⟩⟩
  rintro (⟨j,e,h⟩|⟨j,e,_⟩)
  · exact (disjoint hm e).2.symm ▸ h
  · cases (disjoint hm e).1

theorem snd_mix (hm : Theory.Models M (theory n)) (x y : Bits M) : snd (mix x y)=y := by
  funext i
  change ((∃ j, slot 1 i=slot 0 j ∧ x j) ∨ ∃ j, slot 1 i=slot 1 j ∧ y j) = y i
  apply propext
  refine ⟨?_,fun h => .inr ⟨i,rfl,h⟩⟩
  rintro (⟨j,e,_⟩|⟨j,e,h⟩)
  · cases (disjoint hm e).1
  · exact (disjoint hm e).2.symm ▸ h

def request (X : Bits M) : Matrix M := fun q p y =>
  ∃ f u, q = pair f u ∧ Cert X p (fst y) (fst (snd y)) (snd (snd y)) f ∧
    bitAt (snd (snd y)) u

theorem requestAr (X : Bits M) : ArithmeticMatrix X (request X) := by
  intro C q p y h u w v
  unfold request fst snd
  repeat' with_reducible (first | apply certAr | apply bitAr | col_atom)

/-- One fixed standard program, independent of the chosen queries. -/
def Master (X : Bits M) (a : Program) :=
  ∀ q p v, Present p → Present v → (Search.valid a ⟨X,p,q⟩ v ↔ request X q p v)

theorem master (hm : Theory.Models M (theory n)) {X : Bits M} (cx : Present X) :
    ∃ a, Master X a := by
  obtain ⟨X,rfl⟩ := cx
  obtain ⟨a,r⟩ := matrixCode hm (requestAr (bits X))
  exact ⟨a,fun q p v u w => r q p v u w (zero M)⟩

variable {X p : Bits M} {a : Program}

theorem Master.solve (hm : Theory.Models M (theory n)) (m : Master X a)
    (cx : Present X) (cp : Present p) {F : Matrix M} (ar : ArithmeticMatrix X F) (b : Num M) :
    ∃ q, ∀ v s, Present v → Search.Pick a ⟨X,p,q⟩ v s →
      (∃ w, Present w ∧ F b p w) → F b p (fst v) := by
  obtain ⟨X,rfl⟩ := cx
  obtain ⟨f,hf⟩ := matrixCode hm ar
  refine ⟨pair (f.code M) b,fun v s pv r possible => ?_⟩
  have yes : ∃ w, Present w ∧ Search.valid a ⟨bits X,p,pair (f.code M) b⟩ w := by
    obtain ⟨y,py,ok⟩ := possible
    obtain ⟨G,D,pg,pd,t⟩ := available hm ⟨X,rfl⟩ cp py f
    have full := present_mix hm py (present_mix hm pg pd)
    refine ⟨_,full,(m _ _ _ cp full).mpr ?_⟩
    simp only [request,fst_mix hm,snd_mix hm]
    refine ⟨_,_,rfl,t,?_⟩
    unfold bitAt
    rw [f.sound hm t]
    exact (hf _ _ _ cp py _).mpr ok
  obtain ⟨i,j,e,t,read⟩ := (m _ _ _ cp pv).mp (r.hit yes)
  obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm e
  unfold bitAt at read
  rw [f.sound hm t] at read
  exact (hf b p _ cp (pv.part hm _) _).mp read

#print axioms Master.solve

end BMSBounds.Ramified

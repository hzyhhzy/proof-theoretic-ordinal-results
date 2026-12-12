import Ramified.Chart.Slice

/-! Codes for finite applications of the operations, interpreted inside the ambient number model. -/

namespace BMSBounds.Ramified.Chart
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V parameters)
open RelativeChains (graph Graph Domain someIn graphAr extend newest termExt valueExt)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}
variable {C : ColumnDescent.Context M}

def branch (i j k t : Num M) := succ (pair i (pair j (pair k t)))

theorem children (hm : Theory.Models M (theory n)) (i j k t : Num M) :
    below i (branch i j k t) ∧ below j (branch i j k t) ∧ below k (branch i j k t) := by
  have s := before_of hm (le_pair_right hm i (pair j (pair k t))) (at_succ hm _)
  exact ⟨Path.code_lt hm i _,before_of hm (le_pair_left hm j _) s,
    before_of hm (le_pair_left hm k t) (before_of hm (le_pair_right hm j _) s)⟩

theorem branch_inj (hm : Theory.Models M (theory n)) {i j k t a b c d : Num M}
    (e : branch i j k t=branch a b c d) : i=a ∧ j=b ∧ k=c ∧ t=d := by
  obtain ⟨e₁,e₂⟩ := FragmentPairing.injective hm (inject hm e)
  obtain ⟨e₃,e₄⟩ := FragmentPairing.injective hm e₂
  exact ⟨e₁,e₃,FragmentPairing.injective hm e₄⟩

/-- The graph is in the positive part of the recursion clause. -/
def Step (X : Bits M) (h : Nat) (L : Frame M) (a : Num M) (T : Bits M) (r x : Num M) :=
  (r=zero M ∧ x=a) ∨
  ∃ i j k t u v w, r=branch i j k t ∧ graph T i u ∧ graph T j v ∧ graph T k w ∧
    Act X h L u v w t x

def Supported (X : Bits M) (h : Nat) (L : Frame M) (a : Num M) (T : Bits M) :=
  ∀ r x, graph T r x → Step X h L a T r x

def Derives (X : Bits M) (h : Nat) (L : Frame M) (a r x : Num M) :=
  ∃ T, Present T ∧ Supported X h L a T ∧ graph T r x

def Solves (X : Bits M) (h : Nat) (L : Frame M) (a : Num M) (T : Bits M) :=
  ∀ r x, graph T r x ↔ Step X h L a T r x

set_option maxHeartbeats 1800000 in
theorem stepAr (h : Nat) {X L a T r x} (u : C.V X) (p : Symbols C L)
    (i : C.Tm a) (v : C.V T) (j : C.Tm r) (k : C.Tm x) :
    C.Ar (fun z => Step (X z) h (L z) (a z) (T z) (r z) (x z)) := by
  unfold Step branch
  repeat' with_reducible (first | apply actAr | frame_atom)

theorem supportedAr (h : Nat) {X L a T} (u : C.V X) (p : Symbols C L)
    (i : C.Tm a) (v : C.V T) :
    C.Ar (fun z => Supported (X z) h (L z) (a z) (T z)) := by
  unfold Supported
  repeat' with_reducible (first | apply stepAr | frame_atom)

theorem solvesAr (h : Nat) {X L a T} (u : C.V X) (p : Symbols C L)
    (i : C.Tm a) (v : C.V T) :
    C.Ar (fun z => Solves (X z) h (L z) (a z) (T z)) := by
  unfold Solves
  repeat' with_reducible (first | apply stepAr | frame_atom)

theorem derivesSigma (h : Nat) {X L a r x} (u : C.V X) (p : Symbols C L)
    (i : C.Tm a) (j : C.Tm r) (k : C.Tm x) :
    Exist C 1 (fun z => Derives (X z) h (L z) (a z) (r z) (x z)) := by
  unfold Derives
  apply Proj.set
  exact Proj.ar ((supportedAr h (valueExt u) p.ext (termExt i) (newest _)).and
    (graphAr (newest _) (termExt j) (termExt k)))

variable {X T U : Bits M} {h : Nat} {L : Frame M} {a r x : Num M}

theorem Step.mono (p : Step X h L a T r x)
    (s : ∀ i j, graph T i j → graph U i j) : Step X h L a U r x := by
  rcases p with b|⟨i,j,k,t,u,v,w,e,p,q,f,c⟩
  · exact .inl b
  · exact .inr ⟨i,j,k,t,u,v,w,e,s _ _ p,s _ _ q,s _ _ f,c⟩

/-- Comprehension of the union of all internal supported graphs gives a solution.
To prove closure we need to append only one more pair to this union. -/
theorem solves_of_derives (hm : Theory.Models M (theory n))
    (p : Present T) (v : ∀ r x, graph T r x ↔ Derives X h L a r x) :
    Solves X h L a T := by
  have s : Supported X h L a T := by
    intro i j ij
    obtain ⟨P,f,g,hp⟩ := (v _ _).mp ij
    exact (g _ _ hp).mono fun _ _ y => (v _ _).mpr ⟨P,f,g,y⟩
  intro i j
  refine ⟨s i j,fun b => (v i j).mpr ?_⟩
  obtain ⟨U,u,e⟩ := Small.add hm (R:=graph T) ⟨T,p,rfl⟩ i j
  have inc (l k) (q : graph T l k) : graph U l k := by rw [e]; exact .inl q
  refine ⟨U,u,?_,by rw [e]; exact .inr ⟨rfl,rfl⟩⟩
  intro l k f
  rw [e] at f
  rcases f with q|⟨rfl,rfl⟩
  · exact (s l k q).mono inc
  · exact b.mono inc

theorem solution (hm : Theory.Models M (theory n)) (hn : 1 ≤ n)
    (cx : Present X) (l : L.Internal) (h : Nat) :
    ∃ T, Present T ∧ ∀ a, Solves X h L a (part T a) := by
  obtain ⟨C,⟨x⟩,p,u,_⟩ := oneExtra hm l cx (zero M) (zero M) (zero M) (zero M)
  obtain ⟨T,t,b⟩ := Proj.tab₃ (C:=C) hm x (Derives X h L)
    (by apply derivesSigma; all_goals frame_arith) hn
  exact ⟨T,t,fun a => solves_of_derives hm (t.part hm a) (b a)⟩

#print axioms solution

end BMSBounds.Ramified.Chart

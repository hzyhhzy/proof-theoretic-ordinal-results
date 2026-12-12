import Ramified.Chart.Local

/-! Partial operations on positions. The two model searches are bounded by the first argument. -/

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

def requestKey (i j q : Num M) := slot 4 (pair i (pair j q))

def Last (L : Frame M) (a d : Num M) := ∀ e, L.lt e a → ¬L.lt d e

def Candidate (X : Bits M) (h : Nat) (L : Frame M) (a b c t d : Num M) :=
  L.lt d a ∧
  (t=slot 1 (zero M) → Last L a d) ∧
  (t=slot 2 (zero M) → L.lt b d) ∧
  (∀ r, t=slot 3 r → ∃ i, Ready X h r (L.domain a) (L.entry d i)) ∧
  (∀ i j q, t=requestKey i j q → L.lt b a ∧ L.lt c a ∧
    ∃ k, Task X h (L.domain a) (L.entry b i) (L.entry c j) q (L.entry d k))

def Act (X : Bits M) (h : Nat) (L : Frame M) (a b c t : Num M) :=
  FirstAt L (Candidate X h L a b c t)

set_option maxHeartbeats 1800000 in
theorem candidateAr (h : Nat) {X L a b c t d} (u : C.V X) (p : Symbols C L)
    (i : C.Tm a) (j : C.Tm b) (k : C.Tm c) (v : C.Tm t) (w : C.Tm d) :
    C.Ar (fun z => Candidate (X z) h (L z) (a z) (b z) (c z) (t z) (d z)) := by
  unfold Candidate Last requestKey
  repeat' with_reducible (first | apply readyAr | apply taskAr | frame_atom)

theorem actAr (h : Nat) {X L a b c t d} (u : C.V X) (p : Symbols C L)
    (i : C.Tm a) (j : C.Tm b) (k : C.Tm c) (v : C.Tm t) (w : C.Tm d) :
    C.Ar (fun z => Act (X z) h (L z) (a z) (b z) (c z) (t z) (d z)) := by
  apply minAr p _ w
  exact candidateAr h u.wk p.wk i.wk j.wk k.wk v.wk (ColumnDescent.Context.Tm.last _)

variable {L : Frame M} {a b c t d e : Num M} {X : Bits M} {h : Nat}

theorem Act.lt (p : Act X h L a b c t d) : L.lt d a := p.2.1.1

theorem Act.unique (o : Order L) (p : Act X h L a b c t d) (q : Act X h L a b c t e) : d=e :=
  FirstAt.unique o p q

theorem oneExtra (hm : Theory.Models M (theory n)) (l : L.Internal) (x : Present X)
    (a b c d : Num M) : ∃ C : ColumnDescent.Context M, Nonempty C.D ∧
      Symbols C (fun _ => L) ∧ C.V (fun _ => X) ∧ C.Tm (fun _ => a) ∧
      C.Tm (fun _ => b) ∧ C.Tm (fun _ => c) ∧ C.Tm (fun _ => d) := by
  obtain ⟨F,r⟩ := l.dump hm
  obtain ⟨Y,s⟩ := x
  obtain ⟨C,z,u,v,i⟩ := parameters F Y a b c d
  rw [r] at u
  rw [s] at v
  exact ⟨C,z,Symbols.ofDump hm u,v,i⟩

theorem select (hm : Theory.Models M (theory n)) (o : Order L) (cx : Present X)
    (s : ∃ d, Candidate X h L a b c t d) : ∃ d, Act X h L a b c t d := by
  obtain ⟨C,⟨x⟩,l,u,i,j,k,v⟩ := oneExtra hm o.internal cx a b c t
  obtain ⟨d,m⟩ := s
  exact o.least (C:=C) hm x (Candidate X h L a b c t)
    (by unfold ColumnDescent.Context.V; apply candidateAr; all_goals frame_arith) ⟨d,m.1.1,m⟩

theorem lastCandidate (hm : Theory.Models M (theory n)) (lt : L.lt d a)
    (m : Last L a d) (X : Bits M) (h : Nat) :
    Candidate X h L a a a (slot 1 (zero M)) d := by
  refine ⟨lt,fun _ => m,fun e => ?_,fun _ e => ?_,fun _ _ _ e => ?_⟩
  all_goals cases (disjoint hm e).1

theorem afterCandidate (hm : Theory.Models M (theory n)) (lt : L.lt d a)
    (m : L.lt b d) (X : Bits M) (h : Nat) :
    Candidate X h L a b b (slot 2 (zero M)) d := by
  refine ⟨lt,fun e => ?_,fun _ => m,fun _ e => ?_,fun _ _ _ e => ?_⟩
  all_goals cases (disjoint hm e).1

theorem readyCandidate (hm : Theory.Models M (theory n)) (lt : L.lt d a)
    {i r} (m : Ready X h r (L.domain a) (L.entry d i)) :
    Candidate X h L a a a (slot 3 r) d := by
  refine ⟨lt,fun e => ?_,fun e => ?_,fun q e => ⟨i,(disjoint hm e).2 ▸ m⟩,fun _ _ _ e => ?_⟩
  all_goals cases (disjoint hm e).1

theorem taskCandidate (hm : Theory.Models M (theory n)) (lt : L.lt d a)
    (u : L.lt b a) (v : L.lt c a) {i j q k}
    (m : Task X h (L.domain a) (L.entry b i) (L.entry c j) q (L.entry d k)) :
    Candidate X h L a b c (requestKey i j q) d := by
  unfold requestKey
  refine ⟨lt,fun e => ?_,fun e => ?_,fun _ e => ?_,?_⟩
  all_goals try cases (disjoint hm e).1
  intro x y z e
  obtain ⟨rfl,w⟩ := FragmentPairing.injective hm (disjoint hm e).2
  obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm w
  exact ⟨u,v,k,m⟩

#print axioms actAr

end BMSBounds.Ramified.Chart

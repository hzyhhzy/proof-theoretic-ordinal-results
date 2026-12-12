import Ramified.Chart.Transport

/-! Enumerating the entries at proper predecessors reachable from a given root. -/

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

def Locates (L : Frame M) (a : Num M) (T : Bits M) (z d i : Num M) :=
  ∃ r, z=succ (pair r i) ∧ graph T r d ∧ L.lt d a

def stack (X : Bits M) (L : Frame M) (a : Num M) (T : Bits M) (z : Num M) : Bits M :=
  fun k => (∃ d i, Locates L a T z d i ∧ L.entry d i k) ∨
    ((¬∃ d i, Locates L a T z d i) ∧ X k)

def deck (X : Bits M) (L : Frame M) (a : Num M) (T : Bits M) : Bits M := tab (stack X L a T)

theorem locatesAr {L a T z d i} (l : Symbols C L) (b : C.Tm a) (u : C.V T)
    (v : C.Tm z) (w : C.Tm d) (q : C.Tm i) :
    C.Ar (fun t => Locates (L t) (a t) (T t) (z t) (d t) (i t)) := by
  unfold Locates; frame_arith

theorem stackV {X L a T z} (x : C.V X) (l : Symbols C L) (b : C.Tm a) (u : C.V T)
    (v : C.Tm z) :
    C.V (fun t => stack (X t) (L t) (a t) (T t) (z t)) := by
  unfold ColumnDescent.Context.V stack
  repeat' with_reducible (first | apply locatesAr | frame_atom)

theorem deckV {X L a T} (x : C.V X) (l : Symbols C L) (b : C.Tm a) (u : C.V T) :
    C.V (fun t => deck (X t) (L t) (a t) (T t)) := by
  unfold deck
  apply tabV
  exact (stackV x.wk.wk.wk l.wk.wk.wk b.wk.wk.wk u.wk.wk.wk
    (ColumnDescent.Context.Tm.last C.more).wk).atTm (ColumnDescent.Context.Tm.last _)

variable {X T U : Bits M} {L K : Frame M} {R : Graph M} {a b i d z : Num M} {h : Nat}

theorem deckPresent (hm : Theory.Models M (theory n)) (cx : Present X)
    (l : L.Internal) (a : Num M) (p : Present T) : Present (deck X L a T) := by
  obtain ⟨C,⟨w⟩,f,s,t,_,u,_⟩ := oneFrame hm l cx p p a a a
  exact actual hm w (deckV s f u t)

theorem missing (hm : Theory.Models M (theory n)) (X : Bits M)
    (e : ¬∃ d i, Locates L a T z d i) : part (deck X L a T) z = X := by
  rw [deck,part_tab hm]
  funext k
  exact propext ⟨fun p => p.elim (fun ⟨d,i,w,_⟩ => (e ⟨d,i,w⟩).elim) And.right,
    fun p => .inr ⟨e,p⟩⟩

theorem found (hm : Theory.Models M (theory n)) (o : Order L)
    (v : Value X h L a T) (e : Locates L a T z d i) :
    part (deck X L a T) z = L.entry d i := by
  rw [deck,part_tab hm]
  funext k
  apply propext
  refine ⟨?_,fun p => .inl ⟨d,i,e,p⟩⟩
  rintro (⟨c,j,⟨s,g,b,_⟩,w⟩|⟨p,_⟩)
  · obtain ⟨r,f,t,_⟩ := e
    obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm (inject hm (g.symm.trans f))
    exact v.fn hm o b t ▸ w
  · exact (p ⟨d,i,e⟩).elim

theorem hasX (hm : Theory.Models M (theory n)) (X : Bits M) (L : Frame M)
    (a : Num M) (T : Bits M) : owns (deck X L a T) X :=
  ⟨zero M,missing hm X fun ⟨_,_,_,e,_⟩ => nonzero hm _ e.symm⟩

theorem Value.has (hm : Theory.Models M (theory n)) (o : Order L)
    (v : Value X h L a T) (r : Reached T d) (da : L.lt d a) (i : Num M) :
    owns (deck X L a T) (L.entry d i) := by
  obtain ⟨t,s⟩ := r
  exact ⟨_,found hm o v (z:=succ (pair t i)) ⟨t,rfl,s,da⟩⟩

theorem Value.unpack (hm : Theory.Models M (theory n)) (o : Order L)
    (v : Value X h L a T) {Y} (r : owns (deck X L a T) Y) :
    Y=X ∨ ∃ d i, Reached T d ∧ L.lt d a ∧ L.entry d i=Y := by
  obtain ⟨z,rfl⟩ := r
  by_cases e : ∃ d i, Locates L a T z d i
  · obtain ⟨d,i,w⟩ := e
    have q := found hm o v w
    obtain ⟨t,_,s,l⟩ := w
    exact .inr ⟨d,i,⟨t,s⟩,l,q.symm⟩
  exact .inl (missing hm X e)

#print axioms Value.unpack

end BMSBounds.Ramified.Chart

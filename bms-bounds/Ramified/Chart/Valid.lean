import Ramified.Chart.Emit

/-! Local laws, expressed universally over the internal solutions of the term recursion. -/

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

open RelativeChains (Program)

def Law (X : Bits M) (p : Program) (E : Bits M) (g : Num M → Bits M) :=
  Advice X p E (g (slot 2 (zero M))) ∧
    ∀ i, g i=emit X E (g (slot 2 (zero M))) i

def Follows (X : Bits M) (h : Nat) (p : Program) (L : Frame M) (a : Num M) :=
  ∀ T, Present T → Solves X h L a T → Law X p (deck X L a T) (L.entry a)

structure Valid (X : Bits M) (h : Nat) (p : Program) (L : Frame M) : Prop extends Order L where
  follows : ∀ a, L.field a → Follows X h p L a

theorem lawPi (hm : Theory.Models M (theory n)) (p : Program)
    {X E L a} (x : C.V X) (e : C.V E) (l : Symbols C L) (v : C.Tm a) :
    Univ C 1 (fun z => Law (X z) p (E z) ((L z).entry (a z))) := by
  unfold Law
  apply Proj.both
  · apply advicePi hm; all_goals frame_arith
  · apply Proj.ar
    repeat' with_reducible (first | apply emitV | frame_atom)

theorem followsPi (hm : Theory.Models M (theory n)) (h : Nat) (p : Program)
    {X L a} (x : C.V X) (l : Symbols C L) (v : C.Tm a) :
    Univ C 1 (fun z => Follows (X z) h p (L z) (a z)) := by
  unfold Follows
  apply Proj.every
  apply Proj.imp (Proj.ar (solvesAr h (valueExt x) l.ext (termExt v) (newest _)))
  exact lawPi hm p (valueExt x) (deckV (valueExt x) l.ext (termExt v) (newest _))
    l.ext (termExt v)

def Checks (X : Bits M) (h : Nat) (p : Program) (L : Frame M) :=
  Linear L ∧ Founded L ∧ ∀ a, L.field a → Follows X h p L a

theorem checksPi (hm : Theory.Models M (theory n)) (h : Nat) (p : Program)
    {X L} (x : C.V X) (l : Symbols C L) :
    Univ C 1 (fun z => Checks (X z) h p (L z)) := by
  unfold Checks
  apply Proj.both (Proj.ar (linearAr l))
  apply Proj.both (foundedPi l)
  apply Proj.all hm
  exact Proj.imp (Proj.ar (l.wk.on (ColumnDescent.Context.Tm.last _)))
    (followsPi hm h p x.wk l.wk (ColumnDescent.Context.Tm.last _))

variable {L K : Frame M} {X T U E A : Bits M} {h : Nat} {p : Program} {R : Graph M}
variable {a b i j : Num M}

theorem Law.unique (hm : Theory.Models M (theory n)) {f g : Num M → Bits M}
    (u : Law X p E f) (v : Law X p E g)
    (a : Present (f (slot 2 (zero M)))) (b : Present (g (slot 2 (zero M)))) : f=g := by
  funext i
  rw [u.2 i,v.2 i,advice_unique hm a b u.1 v.1]

theorem check_iff (l : L.Internal) : Checks X h p L ↔ Valid X h p L :=
  ⟨fun c => ⟨⟨l,c.1,c.2.1⟩,c.2.2⟩,fun v => ⟨v.linear,v.founded,v.follows⟩⟩

theorem evalAt (hm : Theory.Models M (theory n)) (hn : 1 ≤ n)
    (cx : Present X) (l : L.Internal) (h : Nat) (a : Num M) :
    ∃ T, Value X h L a T := by
  obtain ⟨G,u,v⟩ := solution hm hn cx l h
  exact ⟨_,u.part hm a,v a⟩

theorem Follows.law (f : Follows X h p L a) (v : Value X h L a T) :
    Law X p (deck X L a T) (L.entry a) := f _ v.present v.solves

theorem Slice.preserve (hm : Theory.Models M (theory n)) (hn : 1 ≤ n)
    (cx : Present X) (q : Order L) (o : Order K)
    (s : Slice X h L K R) (g : Small R) (m : R a b)
    (e : L.entry a=K.entry b) (f : Follows X h p K b) : Follows X h p L a := by
  intro T t r
  obtain ⟨U,z⟩ := evalAt hm hn cx o.internal h b
  rw [e,s.deck_eq hm q o cx g m ⟨t,r⟩ z]
  exact f.law z

namespace Valid

theorem seed (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (cx : Present X)
    (v : Valid X h p L) (f : L.field a) : L.entry a (slot 0 (zero M))=X := by
  obtain ⟨T,t⟩ := evalAt hm hn cx v.internal h a
  exact (((v.follows a f).law t).2 _).trans (emit_seed hm _ _ _)

theorem has_deck (hm : Theory.Models M (theory n))
    (v : Valid X h p L) (f : L.field a) (t : Value X h L a T) :
    L.all (deck X L a T) :=
  ⟨_,_,f,(((v.follows a f).law t).2 _).trans (emit_deck hm _ _ _)⟩

theorem has_join (hm : Theory.Models M (theory n))
    (v : Valid X h p L) (f : L.field a) (t : Value X h L a T) {x y}
    (u : owns (deck X L a T) x) (w : owns (deck X L a T) y) :
    L.all (mix x y) := by
  obtain ⟨i,rfl⟩ := u
  obtain ⟨j,rfl⟩ := w
  exact ⟨_,_,f,(((v.follows a f).law t).2 _).trans (emit_join hm _ _ _ i j)⟩

theorem has_pick (hm : Theory.Models M (theory n))
    (v : Valid X h p L) (f : L.field a) (t : Value X h L a T) {y}
    (u : owns (deck X L a T) y) (q : Num M) :
    ∃ w s, Present w ∧ Search.Pick p ⟨X,y,q⟩ w s ∧ L.all (fst w) := by
  obtain ⟨i,rfl⟩ := u
  have k := (v.follows a f).law t
  refine ⟨_,_,?_,k.1.2 i q,_,_,f,(k.2 _).trans (emit_pick hm _ _ _ i q)⟩
  exact (((v.internal.entry hm a _).part hm i).part hm q).part hm _

end Valid

#print axioms checksPi
#print axioms Slice.preserve

end BMSBounds.Ramified.Chart

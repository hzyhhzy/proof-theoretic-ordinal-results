import ColumnDescent.Principle
import ColumnDescent.Family

/-! Present the columns of a fixed enumeration by their least indices.
All tables in this file are obtained by comprehension in the Henkin
model. A real can have several indices in the original enumeration. -/

namespace BMSBounds.ColumnDescent
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
variable {M : Structure.{0,0,0,0} sig}
open Context (Ar Tm V)
open OrdinalChart (Code)
open DiagramFormula (historyEntry)
open CodedLabelSequences (Level Appends)
variable {X U : Real M} {h n : Nat} {L : Language (bits X) h}

def valAt (U : Real M) (i : Num M) := part (bits U) i

def First (U : Real M) (i : Num M) :=
  ∀ j, below j i → ¬ valAt U j = valAt U i

def Node (L : Language (bits X) h) (U : Real M) (i : Num M) :=
  First U i ∧ L.good (valAt U i)

theorem valueAr {C : Context M} {i} (u : C.V (fun _ => bits U)) (a : C.Tm i) :
    C.V (fun v => valAt U (i v)) := u.part a

theorem firstAr {C : Context M} {i} (u : C.V (fun _ => bits U)) (a : C.Tm i) :
    C.Ar (fun v => First U (i v)) := by
  unfold First
  apply Context.Ar.all
  exact (Context.Ar.below (Context.Tm.last _) a.wk).imp
    (((valueAr u.wk (Context.Tm.last _)).eq (valueAr u.wk a.wk)).neg)

theorem nodeAr {C : Context M} {i} (L : Language (bits X) h)
    (x : C.V (fun _ => bits X)) (u : C.V (fun _ => bits U)) (a : C.Tm i) :
    C.Ar (fun v => Node L U (i v)) :=
  (firstAr u a).and (L.goodAr x (valueAr u a))

theorem uniqueIndex (hm : Theory.Models M (theory n)) {a b} (fa : First U a) (fb : First U b)
    (e : valAt U a = valAt U b) : a = b := by
  rcases FragmentPairing.below_trichotomy hm a b with h | h | h
  · exact (fb _ h e).elim
  · exact h
  · exact (fa _ h e.symm).elim

theorem indexOf (hm : Theory.Models M (theory n)) {Y}
    (hY : owns (bits U) Y) : ∃ i, First U i ∧ valAt U i = Y := by
  obtain ⟨j,rfl⟩ := hY
  obtain ⟨C,⟨v⟩,u,_,t,_⟩ := Context.parameters U U j j j j
  obtain ⟨i,eq,least⟩ := Context.least (C := C) hm v (fun i => valAt U i = valAt U j)
    ((valueAr u.wk (Context.Tm.last _)).eq (valueAr u.wk t.wk)) ⟨j,rfl⟩
  exact ⟨i,fun a lt e => least _ lt (e.trans eq),eq⟩

/-- `atLevel a` describes the subdomain enumerated by column a,
retaining the names of the outer enumeration. -/
structure Book (L : Language (bits X) h) (U : Real M) where
  top : L.good (bits U)
  W : Code M
  E : Real M
  atLevel : Num M → Level M
  field : ∀ a, member a W.field ↔ Node L U a
  order : ∀ a b, column W.order a b ↔ owns (valAt U b) (valAt U a)
  rows : ∀ k a b, historyEntry E k a b ↔
    Node L U a ∧ Node L U b ∧ L.link k (valAt U a) (valAt U b)
  objects : ∀ a p, member p (atLevel a).objects ↔
    First U p ∧ owns (valAt U a) (valAt U p)
  labels : ∀ a p, member p (atLevel a).labels ↔
    Node L U p ∧ owns (valAt U a) (valAt U p)
  entry : ∀ a p i y, (atLevel a).entry p i y ↔
    First U y ∧ valAt U y = part (valAt U p) i

namespace Book

theorem existsBook (hm : Theory.Models M (theory n)) (g : L.good (bits U)) :
    Nonempty (Book L U) := by
  obtain ⟨C,⟨v⟩,x,u,_⟩ := Context.parameters X U (zero M) (zero M) (zero M) (zero M)
  obtain ⟨field,hf⟩ := Context.line (C := C) hm v (Node L U)
    (nodeAr L x.wk u.wk (Context.Tm.last _))
  obtain ⟨order,ho⟩ := Context.tab₂ (C := C) hm v (fun a b => owns (valAt U b) (valAt U a))
    ((valueAr u.wk.wk.wk (Context.Tm.last _)).owns
      (valueAr u.wk.wk.wk (Context.Tm.last _).wk))
  obtain ⟨E,he⟩ := Context.tab₃ (C := C) hm v (fun k a b =>
    Node L U a ∧ Node L U b ∧ L.link k (valAt U a) (valAt U b)) (by
      have a := (Context.Tm.last C.more.more).wk
      have b := Context.Tm.last C.more.more.more
      have uu := u.wk.wk.wk.wk
      have xx := x.wk.wk.wk.wk
      exact (nodeAr L xx uu a).and ((nodeAr L xx uu b).and
        (L.linkAr xx (Context.Tm.last C.more).wk.wk (valueAr uu a) (valueAr uu b))))
  obtain ⟨entries,read⟩ := Context.tab₃ (C := C) hm v (fun p i y =>
    First U y ∧ valAt U y = part (valAt U p) i) (by
      have uu := u.wk.wk.wk.wk
      exact (firstAr uu (Context.Tm.last _)).and ((valueAr uu (Context.Tm.last _)).eq
        ((valueAr uu (Context.Tm.last C.more).wk.wk).part (Context.Tm.last _).wk)))
  have localTables (a : Num M) : ∃ O D : Real M,
      (∀ p, member p O ↔ First U p ∧ owns (valAt U a) (valAt U p)) ∧
      ∀ p, member p D ↔ Node L U p ∧ owns (valAt U a) (valAt U p) := by
    obtain ⟨F,⟨w⟩,xx,uu,t,_⟩ := Context.parameters X U a a a a
    have value := (valueAr uu.wk t.wk).owns (valueAr uu.wk (Context.Tm.last _))
    obtain ⟨O,c⟩ := Context.line (C := F) hm w (fun p =>
      First U p ∧ owns (valAt U a) (valAt U p)) ((firstAr uu.wk (Context.Tm.last _)).and value)
    obtain ⟨D,d⟩ := Context.line (C := F) hm w (fun p =>
      Node L U p ∧ owns (valAt U a) (valAt U p)) ((nodeAr L xx.wk uu.wk (Context.Tm.last _)).and value)
    exact ⟨O,D,c,d⟩
  choose O D obj lab using localTables
  exact ⟨⟨g,⟨field,order⟩,E,fun a => ⟨O a,D a,entries⟩,hf,ho,he,obj,lab,fun _ => read⟩⟩

variable (B : Book L U)

theorem sub {a p} (pa : B.W.lt p a) : owns (valAt U a) (valAt U p) :=
  (B.order _ _).mp pa.2.2

theorem good {a} (fa : member a B.W.field) : L.good (valAt U a) :=
  ((B.field _).mp fa).2

theorem present {a} (hm : Theory.Models M (theory n)) (U : Real M) :
    Present (valAt U a) := Present.part hm ⟨U,rfl⟩ a

theorem object (hm : Theory.Models M (theory n)) {a v}
    (av : owns (valAt U a) v) :
    ∃ p, member p (B.atLevel a).objects ∧ valAt U p = v := by
  obtain ⟨p,fp,rfl⟩ := indexOf hm (L.down B.top av ⟨a,rfl⟩)
  exact ⟨p,(B.objects _ _).mpr ⟨fp,av⟩,rfl⟩

end Book
end BMSBounds.ColumnDescent

import Ramified.First.Limit
import Ramified.First.Update

/-! Minimality ensures that every solvable task on two output
columns gets a witness among the output columns. -/

namespace BMSBounds.Ramified.First
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open RelativeChains (Program)
open ColumnDescent.Context (tab₂)
variable {a : Program} {X Y R s : Bits M} {i k b : Num M}
variable (hm : Theory.Models M (theory n))
include hm

theorem entry_present (p : Present R) (j : Num M) : Present (entry R j) :=
  (p.part hm _).part hm _

theorem out_present (p : Present R) (j : Num M) : Present (out R j) :=
  (entry_present hm p j).part hm _

theorem activate (t : testsTask X a) (h : (agenda X Y a).Stream s) (r : Decode s R)
    (yes : ∃ w, Present w ∧ Task X 1 Present (out R i) (out R k) b w) : flag R (pos i k b) := by
  obtain ⟨w,pw,ok⟩ := yes
  let j := pos i k b
  let D := mix w (mix (out R i) (out R k))
  have pd : Present D :=
    present_mix hm pw (present_mix hm (out_present hm r.real i) (out_present hm r.real k))
  have validD : Search.valid a ⟨X,X,b⟩ D := by
    apply (t _ _ pd).mpr
    simp only [D,fst_mix hm,snd_mix hm]
    exact ok
  obtain ⟨W,p⟩ := update hm r.real pd j
  have v : valid X Y a W := p.valid hm (limit_valid hm h r)
    (by simp only [D,snd_mix hm,fst_mix hm]) (by simp only [D,snd_mix hm]) validD
  obtain ⟨d,m,_⟩ := h.full (flagTime j)
  have matchW : (agenda X Y a).matchesTo s W (flagTime j) :=
    fun x l y g => p.keeps hm l (limit_fit hm h r x y g)
  have min := h.minimal W p.real v _ matchW _ (zero M) m (p.active hm)
  have eq : d=zero M := (le_of_trichotomy hm min).resolve_left (FiniteLabels.below_zero hm d)
  exact ((limit_fit hm h r _ _ m).1 j rfl).mp eq

theorem solved (t : testsTask X a) (h : (agenda X Y a).Stream s) (r : Decode s R)
    (yes : ∃ w, Present w ∧ Task X 1 Present (out R i) (out R k) b w) :
    Task X 1 Present (out R i) (out R k) b (out R (pos i k b)) := by
  obtain ⟨x,y,ok⟩ := (limit_valid hm h r).2.2 _ _ _ (activate hm t h r yes)
  have q := (t _ _ (entry_present hm r.real _)).mp ok
  rw [x,y] at q
  exact q

theorem enumerate (p : Present R) :
    ∃ U, Present U ∧ ∀ j, part U j = out R j := by
  obtain ⟨C,⟨z⟩,u,_⟩ := room (zero M) (zero M) (zero M) p p p p
  obtain ⟨U,f⟩ := tab₂ (C:=C) hm z (out R) (by unfold out entry fst snd; col_arith)
  exact ⟨_,⟨U,rfl⟩,fun j => funext fun k => propext (f j k)⟩

theorem saturated (hn : 1 ≤ n) (cx : Present X) (cy : Present Y) :
    ∃ U, Present U ∧ owns U X ∧ owns U Y ∧ Saturates X 1 (owns U) Present := by
  obtain ⟨a,t⟩ := program hm cx
  obtain ⟨_,v⟩ := lookup hm hn cx cy a
  obtain ⟨s,h⟩ := v.stream hm hn
  obtain ⟨R,r⟩ := decode hm h.real
  obtain ⟨U,p,e⟩ := enumerate hm r.real
  have m := limit_valid hm h r
  refine ⟨U,p,⟨_,(e _).trans m.1⟩,⟨_,(e _).trans m.2.1⟩,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact p.part hm i
  · rintro _ ⟨i,rfl⟩ _ ⟨k,rfl⟩ b yes
    rw [e,e] at yes ⊢
    exact ⟨_,⟨pos i k b,e _⟩,solved hm t h r yes⟩

#print axioms saturated

end BMSBounds.Ramified.First

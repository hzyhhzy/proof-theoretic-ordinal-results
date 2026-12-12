import Ramified.First.Agenda

/-! When a task can be solved, activate its switch and supply the
solution. All switches of higher index can be cleared at the same time. -/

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
open ColumnDescent.Context (line tab₂)
variable {a : Program} {X Y R W D : Bits M} {i j k b : Num M}

structure Update (R W : Bits M) (j : Num M) (D : Bits M) : Prop where
  real : Present W
  switches : ∀ x, flag W x ↔ (below x j ∧ flag R x) ∨ x=j
  before : ∀ x, below x j → entry W x = entry R x
  now : entry W j = D

theorem update (hm : Theory.Models M (theory n)) (p : Present R) (d : Present D) (j : Num M) :
    ∃ W, Update R W j D := by
  obtain ⟨C,⟨z⟩,u,v,_,_,r,_⟩ := room j j j p d d p
  obtain ⟨F,f⟩ := line (C:=C) hm z (fun x => (below x j ∧ flag R x) ∨ x=j)
    (by unfold flag fst; col_arith)
  obtain ⟨E,e⟩ := tab₂ (C:=C) hm z
    (fun x y => (below x j ∧ entry R x y) ∨ (x=j ∧ D y))
    (by unfold entry snd; col_arith)
  have pf : Present (bits F) := ⟨F,rfl⟩
  have pe : Present (bits E) := ⟨E,rfl⟩
  refine ⟨_,present_mix hm pf pe,?_,?_,?_⟩
  · unfold flag
    rw [fst_mix hm]
    exact f
  · intro x lt
    have ne : x ≠ j := fun eq => FragmentPairing.below_irrefl hm _ (eq ▸ lt)
    unfold entry
    rw [snd_mix hm]
    funext y
    apply propext
    apply (e x y).trans
    simp only [lt,ne,true_and,false_and,or_false,entry]
  · unfold entry
    rw [snd_mix hm]
    funext y
    apply propext
    apply (e j y).trans
    simp only [FragmentPairing.below_irrefl hm j,false_and,true_and,false_or]

theorem Update.out_eq (p : Update R W j D) {x : Num M} (l : below x j) :
    out W x=out R x := congrArg fst (p.before _ l)

theorem Update.keeps (hm : Theory.Models M (theory n)) (p : Update R W j D)
    {t d : Num M} (lt : below t (flagTime j)) (h : fit X a R t d) : fit X a W t d := by
  constructor
  · rintro x rfl
    have l := by_flag hm lt
    have ne : x ≠ j := fun e => FragmentPairing.below_irrefl hm _ (e ▸ l)
    simp only [p.switches,l,ne,true_and,or_false]
    exact h.1 x rfl
  · rintro x y rfl
    have l := by_flag hm (FragmentPairing.below_trans hm (flag_first hm _ _) lt)
    rw [p.before x l]
    exact h.2 x y rfl

theorem Update.active (hm : Theory.Models M (theory n)) (p : Update R W j D) :
    fit X a W (flagTime j) (zero M) := by
  refine ⟨?_,fun _ _ e => (disjointTime hm _ _ _ e).elim⟩
  intro x e
  obtain rfl := (FragmentPairing.injective hm e).1
  exact iff_of_true rfl ((p.switches _).mpr (.inr rfl))

theorem Update.valid (hm : Theory.Models M (theory n)) (p : Update R W (pos i k b) D)
    (v : valid X Y a R) (left : fst (snd D) = out R i) (right : snd (snd D) = out R k)
    (ok : Search.valid a ⟨X,X,b⟩ D) : valid X Y a W := by
  have h₀ := before_of hm (le_of_trichotomy hm (FiniteLabels.below_zero hm i))
    (earlier hm i k b).1
  have h₁ : below (succ (zero M)) (pos i k b) := by
    have l := before_of hm (le_of_trichotomy hm (FiniteLabels.below_zero hm _))
      (at_succ hm (pair i (pair k b)))
    exact before_of hm (succ_le hm l) (at_succ hm _)
  refine ⟨(p.out_eq h₀).trans v.1,(p.out_eq h₁).trans v.2.1,?_⟩
  intro x y q on'
  rcases (p.switches _).mp on' with ⟨lt,m⟩ | e
  · obtain ⟨u,w⟩ := earlier hm x y q
    rw [p.before _ lt,p.out_eq (FragmentPairing.below_trans hm u lt),
      p.out_eq (FragmentPairing.below_trans hm w lt)]
    exact v.2.2 x y q m
  · obtain ⟨rfl,rfl,rfl⟩ := pos_unique hm e
    obtain ⟨u,w⟩ := earlier hm x y q
    rw [p.now,p.out_eq u,p.out_eq w]
    exact ⟨left,right,ok⟩

end BMSBounds.Ramified.First

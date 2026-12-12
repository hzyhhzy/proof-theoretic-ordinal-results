import Forest.Root
import RelativeChains.Finite

/-! Successively introduce the roots of one externally fixed spine. The
bottom label is a dummy, so no insertion has to be undone at the end. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (eligible Closed)
variable {M : Structure.{0,0,0,0} sig} {n h : Nat}

variable {X : Real M} {D : Ops M} [Readable D] {P : Calls M} {L : Language (bits X) h}
  {U : Real M} {N : Nat}

def spine (D : Ops M) (tag : Nat → Num M) : Nat → Nat → Num M
  | _, 0 => D.nil
  | j, k+1 => D.node (number M j) (tag j) (spine D tag (j+1) k)

structure Ladder (L : Language (bits X) h) (A : Nat → Bits M) (N : Nat) : Prop where
  here : ∀ j, j ≤ N → Present (A j)
  good : ∀ j, j ≤ N → L.good (A j)
  above : ∀ i j, i < j → j ≤ N → owns (A j) (A i)
  link : ∀ i j, i < j → j ≤ N → ∀ k, below k (number M h) → L.link k (A i) (A j)

theorem ladder (hm : Theory.Models M (theory h)) (C : L.Chain U N) :
    ∃ A, Ladder L A N := by
  let pos (i : Nat) : Fin (N+1) := if lt : i < N+1 then ⟨i,lt⟩ else 0
  have grow (i j : Nat) (ij : i < j) (jn : j ≤ N) : pos i < pos j := by
    simp only [pos, dif_pos (show i < N+1 by omega), dif_pos (show j < N+1 by omega)]
    exact ij
  refine ⟨fun j => C.level (pos j), fun j _ =>
    Present.project hm ⟨U,rfl⟩ (C.inside (pos j)), fun j _ => C.valid (pos j),
    fun i j ij jn => C.nested _ _ (grow i j ij jn), ?_⟩
  intro i j ij jn k kh
  have sub := C.nested _ _ (grow i j ij jn)
  refine ⟨kh,sub,?_⟩
  intro e r yes
  exact (C.correct (pos i) k kh e _ ⟨r,rfl⟩).mpr
    ((C.correct (pos j) k kh e _ (L.project (C.valid _) sub r)).mp yes)

theorem walk (E : System D L P) {A} (b : Ladder L A N)
    (tag : Nat → Num M) (sc : ∀ j, j + 2 ≤ N → Scoped D h (number M j) (tag j))
    (j k : Nat) (top : j+k+1 ≤ N) (p : Num M)
    (s : Stack L (A j) (number M j) p)
    (eq : ∀ i, i ≤ j → label (A j) (number M j) p (number M i) = A i) :
    W D L P (A (j+1)) (A j) (number M j) p (spine D tag j k) := by
  have hm := E.model
  induction k generalizing j p with
  | zero => exact W.nil E s
  | succ k ih =>
    obtain ⟨w,sw,tip,cut,keep⟩ := s.up hm (b.here j (by omega))
      (b.here (j+1) (by omega)) (b.good (j+1) (by omega))
      (b.above j (j+1) (by omega) (by omega))
    have next := ih (j+1) (by omega) w sw (by
      intro i li
      rcases Nat.lt_or_eq_of_le li with lt | rfl
      · exact (keep (number M i) ((FiniteLabels.number_lt hm i (j+1)).mpr lt)).trans
          (eq i (by omega))
      · exact label_top ..)
    apply root E (b.here (j+2) (by omega)) (b.good (j+2) (by omega))
      (b.above (j+1) (j+2) (by omega) (by omega)) ⟨sw,tip,cut⟩ _ next
    intro r i edge
    obtain ⟨rh,small⟩ := sc j (by omega) r i edge
    refine ⟨small,?_⟩
    obtain ⟨l,rfl⟩ := (FiniteLabels.below_number hm i j).mp small
    have le := Nat.succ_le_of_lt l.isLt
    rw [show succ (number M l.val) = number M (l.val+1) from rfl,eq _ le]
    exact b.link _ _ (by omega) (by omega) r rh

def base (X : Bits M) : Family M := fun d _ f => d = zero M → X f

/-- The set tested at the bottom can be chosen before the chain and
before the self-referential predicate is constructed. -/
theorem run (hm : Theory.Models M (theory h)) (pos : 0 < h)
    (laws : Rules D h) (ref : RelativeChains.Reflection M h)
    (tag : Nat → Num M) (l : Nat) (sc : ∀ j, j < l → Scoped D h (number M j) (tag j))
    (X : Real M)
    (closed : ∀ f, D.valid (zero M) f → (∀ z, D.step (zero M) f z → bits X z) → bits X f) :
    bits X (spine D tag 0 l) := by
  let L := RelativeChains.language hm X h
  obtain ⟨P,ar,sol⟩ := diagonal hm X D ((FiniteLabels.number_lt hm 0 h).mpr pos)
  have E : System D L P := ⟨hm,laws,fun g => g,ar,sol⟩
  obtain ⟨U,chain⟩ := ref X (l+1)
  obtain ⟨C⟩ := RelativeChains.decode hm chain
  obtain ⟨A,b⟩ := ladder (L:=L) hm C
  have s : Stack L (A 0) (zero M) (zero M) := by
    refine ⟨b.good 0 (by omega),fun i l => (FiniteLabels.below_zero hm i l).elim,?_⟩
    intro j j0 i ij
    rcases (FiniteLabels.below_succ hm ..).mp j0 with w|rfl
    · exact (FiniteLabels.below_zero hm _ w).elim
    · exact (FiniteLabels.below_zero hm _ ij).elim
  have w := walk E b tag (fun j l => sc j (by omega)) 0 l (by omega) (zero M) s (by
    intro i hi
    obtain rfl : i = 0 := by omega
    exact label_top ..)
  have gx := b.good 1 (by omega)
  have ax := L.contains gx
  have name : Named (A 1) (base (bits X)) := by
    apply collect hm (b.here 1 (by omega)) (E.knows gx) _ _ ax ax (fun a _ => base a)
    intro C a y d p f _ v _ i _ k
    exact (Ar.eq i (Tm.zero _)).imp (v.atTm k)
  refine W.test E s w name ?_ rfl
  rintro _ p f st vf ready rfl
  apply closed f vf
  intro z step
  obtain ⟨t,along,fixed⟩ := Along.refl laws.maps (A 0) (zero M) p
  exact ready _ _ _ f st along (fixed f) z (.inl step) rfl

#print axioms run

end BMSBounds.Forest

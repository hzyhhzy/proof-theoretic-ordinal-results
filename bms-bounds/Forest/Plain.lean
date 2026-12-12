import Forest.Seed

/-! At zero pointer rows, induction needs only a finite iteration of
arithmetic predicates. This includes nonstandard numbers of copies. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (eligible Closed)
variable {M : Structure.{0,0,0,0} sig} {n h : Nat}

namespace Plain

/-- These two further laws are true of concatenation of concrete words. -/
def MonoidLaws (D : Ops M) :=
  (∀ g, D.join D.nil g = g) ∧
  ∀ f g z, D.join (D.join f g) z = D.join f (D.join g z)

/-- No external substitution is available at the current last point for
a header scoped at zero colours. This need not persist after a deletion. -/
def Quiet (D : Ops M) (d g : Num M) :=
  ∀ i e b z, below i d → Scoped D 0 i e → ¬D.hole g i e b z

def Progressive (D : Ops M) (d : Num M) (X : Bits M) :=
  ∀ g, D.valid d g → Quiet D d g → (∀ z, D.step d g z → X z) → X g

/-- Appending g to any accepted forest preserves acceptance. -/
def Preserves (D : Ops M) (d : Num M) (X : Bits M) (g : Num M) :=
  ∀ p, D.valid d p → X p → X (D.join p g)

variable {X : Bits M} {D : Ops M} {d e f g z : Num M}

theorem Progressive.empty (laws : Rules D 0) (h : Progressive D d X) : X D.nil :=
  h _ (laws.hor.empty _) (fun _ _ _ _ _ _ => laws.hor.stopHole _ _ _ _)
    fun _ s => (laws.hor.stop _ _ s).elim

theorem Progressive.preserves (laws : Rules D 0) (h : Progressive D d X) :
    Progressive D d (Preserves D d X) := by
  intro g vg quiet ih p vp ok
  by_cases no : g=D.nil
  · rw [no,laws.hor.right]
    exact ok
  apply h _ (laws.hor.join vp vg)
  · intro i e b z id sc plug
    obtain ⟨_,s,_⟩ := laws.hor.hole vp vg no id plug
    exact quiet _ _ _ _ id sc s
  · intro z st
    obtain ⟨_,s,_,rfl⟩ := laws.hor.step vp vg no st
    exact ih _ s p vp ok

theorem Preserves.use (laws : Rules D 0) (ml : MonoidLaws D)
    (h : Progressive D d X) (p : Preserves D d X g) : X g := by
  have k := p _ (laws.hor.empty _) (h.empty laws)
  rw [ml.1] at k
  exact k

theorem Preserves.join (laws : Rules D 0) (ml : MonoidLaws D)
    (vf : D.valid d f) (a : Preserves D d X f) (b : Preserves D d X g) :
    Preserves D d X (D.join f g) := by
  intro p vp xp
  rw [←ml.2]
  exact b _ (laws.hor.join vp vf) (a _ vp xp)

variable [Readable D]

theorem preservesAr {C : Context M} {d x g} (t : C.Tm d) (u : C.V x) (w : C.Tm g) :
    C.Ar (fun v => Preserves D (d v) (x v) (g v)) := by
  have q : C.Ar (fun v => ∀ p, D.valid (d v) p → x v p →
      ∀ z, D.join p (g v) = z → x v z) := by frame_arith
  exact q.congr fun _ => ⟨fun h _ a b => h _ a b _ rfl,
    fun h _ a b _ e => e ▸ h _ a b⟩

theorem Preserves.copies (hm : Theory.Models M (theory n)) (laws : Rules D 0)
    (ml : MonoidLaws D) (p : Present X) (vf : D.valid d f)
    (a : Preserves D d X f) (r : Copies D f z) : Preserves D d X z := by
  obtain ⟨t,m,base,last,next⟩ := r
  obtain ⟨U,rfl⟩ := p
  obtain ⟨C,⟨c⟩,u,_,i,j,k,_⟩ := Context.parameters U U d t m m
  have h : ∀ w, D.atTime t m = w → Preserves D d (bits U) w := by
    refine iterate hm c (fun l => ∀ w, D.atTime t l = w → Preserves D d (bits U) w)
      ?_ m k ?_ ?_
    · repeat' with_reducible (first | apply preservesAr | frame_atom)
    · rintro w rfl
      rw [base]
      intro p _ ok
      rw [laws.hor.right]
      exact ok
    · rintro l lt ih w rfl
      rw [next l lt]
      exact a.join laws ml vf (ih _ rfl)
  exact h _ last

end Plain

end BMSBounds.Forest

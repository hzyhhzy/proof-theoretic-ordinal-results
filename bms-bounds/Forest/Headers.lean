import Forest.Closure

/-! Changes of header under renaming, and passage from a stack to
a stack with a new anchor. -/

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
  {u a : Bits M} {d p f m q t g z : Num M} {K : Family M} (E : System D L P)
section
include E
omit [Readable D]

theorem Fits.rename {e} (fit : Fits D L a d p f u) (ext : Along D a d p m q t)
    (edges : ∀ k i, D.edge e k i → ∃ j, D.edge f k j ∧ D.idx t (succ j) = succ i) :
    Fits D L a m q e u := by
  intro k i edge
  obtain ⟨j,w,ij⟩ := edges _ _ edge
  obtain ⟨small,link⟩ := fit k j w
  have j' := (succLt E.model).mpr small
  rw [← ext.agree E.model E.laws.maps j' ij]
  have v := E.laws.maps.before (E.laws.maps.extend ext.1) _ j'
  rw [ij] at v
  exact ⟨(succLt E.model).mp v,link⟩

theorem W.singletonTest (v : D.valid (succ d) D.nil)
    (fit : Fits D L a d p f u)
    (accept : ∀ m q e, Stack L a m q → Fits D L a m q e u →
      ∀ l, InductiveOn D L P a (read (part u l)) →
      ∀ z, Move D L P a m q (D.node m e D.nil) z → read (part u l) m q z) :
    W D L P u a d p (D.node d f D.nil) := by
  rintro m q t _ s ext rfl l c
  apply c m q _ s (E.laws.maps.valid ext.1 (E.laws.hor.node v))
  rintro k r b _ sr along rfl z mv
  obtain ⟨j,hj,move⟩ := Along.comp E.laws.maps ext along
  obtain ⟨e,eq,edges⟩ := E.laws.maps.node hj.1 fit.scoped v
  rw [← move,eq,E.laws.maps.nil hj.1] at mv
  exact accept k r e sr (Fits.rename E fit hj edges) l c z mv

end

section
variable (hm : Theory.Models M (theory n))
include hm

theorem Stack.up (s : Stack L a d p) (pa : Present a) (pu : Present u)
    (gu : L.good u) (ua : owns u a) :
    ∃ w, Stack L u (succ d) w ∧ label u (succ d) w d = a ∧
      Slice u (succ d) w d p ∧ ∀ j, below j (succ d) → label u (succ d) w j = label a d p j := by
  obtain ⟨w,sw,ok⟩ := s.append hm pa pu gu ua
  have eq := (ok d (ltNext hm d)).trans (label_top ..)
  refine ⟨w,sw,eq,?_,ok⟩
  intro j l
  rw [eq,ok j (ltLift hm l),label_before hm l]

omit [Readable D] in
theorem Slice.liftAlong {w}
    (sl : Slice u (succ d) p d w) (eq : label u (succ d) p d = a)
    (after : ∀ j, below j (succ m) → label u (succ m) q j = label a m f j)
    (atQ : Along D a d w m f t)
    (maps : Maps D h) :
    Along D u (succ d) p (succ m) q t := by
  refine ⟨maps.extend atQ.1,?_⟩
  intro i l j ij
  have lj := maps.before (maps.extend atQ.1) i l
  rw [ij] at lj
  have prev := sl.agree hm l
  rw [eq] at prev
  exact prev.symm.trans ((atQ.agree hm maps l ij).trans (after j lj).symm)

end

end BMSBounds.Forest

import Forest.Diagonal

/-! The intersection of closed families is closed under weakening and
under the progress rule. Prefixing by a previously accepted forest gives
a new closed family. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (eligible Closed)
variable {M : Structure.{0,0,0,0} sig} {n h : Nat}

structure System {X : Real M} (D : Ops M) (L : Language (bits X) h) (P : Calls M) : Prop where
  model : Theory.Models M (theory h)
  laws : Rules D h
  knows : ∀ {a}, L.good a → eligible (bits X) a
  ar : CallsAr (bits X) P
  sol : Solves D L P

variable {X : Real M} {D : Ops M} [Readable D] {P : Calls M} {L : Language (bits X) h}
  {u a : Bits M} {d p f m q t g z : Num M} {K : Family M} (E : System D L P)

section
include E
omit [Readable D]

theorem W.test (s : Stack L a d p) (w : W D L P u a d p f)
    (nu : Named u K) (closed : InductiveOn D L P a K) : K d p f := by
  obtain ⟨l,rfl⟩ := nu
  obtain ⟨t,e,fixed⟩ := Along.refl E.laws.maps a d p
  exact w d p t f s e (fixed f) l closed

theorem W.weaken (w : W D L P u a d p f) (v : Along D a d p m q t) :
    W D L P u a m q (D.move t f) := by
  intro l r b y sr ext eq k c
  obtain ⟨j,comp,move⟩ := Along.comp E.laws.maps v ext
  exact w l r j y sr comp ((move f).trans eq) k c

theorem W.closed (u a : Bits M) : InductiveOn D L P a (W D L P u a) := by
  rintro d p f _ vf ready m q t _ s atQ rfl l c
  apply c m q _ s (E.laws.maps.valid atQ.1 vf)
  intro k r b y sr ext eq z mv
  obtain ⟨j,comp,move⟩ := Along.comp E.laws.maps atQ ext
  exact W.test E sr (ready k r j y sr comp ((move f).trans eq) z mv) ⟨l,rfl⟩ c

theorem W.nil (s : Stack L a d p) : W D L P u a d p D.nil := by
  apply W.closed E u a d p _ s (E.laws.hor.empty _)
  intro m q t b _ ext eq z mv
  rw [E.laws.maps.nil ext.1] at eq
  subst b
  rcases mv with st | ⟨i,_,e,g,_,_,_,_,_,_,hole⟩
  · exact (E.laws.hor.stop _ _ st).elim
  · exact (E.laws.hor.stopHole _ _ _ _ hole).elim

theorem Move.right (vf : D.valid d f) (vg : D.valid d g) (nz : g ≠ D.nil)
    (mv : Move D L P a d p (D.join f g) z) :
    ∃ y, Move D L P a d p g y ∧ z = D.join f y := by
  rcases mv with st | ⟨i,w,e,b,s,sl,sc,fit,c,v,hole⟩
  · obtain ⟨y,st,_,eq⟩ := E.laws.hor.step vf vg nz st
    exact ⟨y,.inl st,eq⟩
  · obtain ⟨y,hl,_,eq⟩ := E.laws.hor.hole vf vg nz s hole
    exact ⟨y,.inr ⟨i,w,e,b,s,sl,sc,fit,c,v,hl⟩,eq⟩

end

def quotient (D : Ops M) (a : Bits M) (K : Family M) (d p f : Num M) : Family M :=
  fun m q g => ∀ t, Along D a d p m q t →
    ∀ w, D.move t f = w → ∀ z, D.join w g = z → K m q z

theorem namedQuotient (pu : Present u) (gu : eligible (bits X) u)
    (hm : Theory.Models M (theory n)) (ua : owns u a)
    {B : Bits M} (ub : owns u B) (d p f : Num M) :
    Named u (quotient D a (read B) d p f) := by
  apply collectArgs hm pu gu a B ua ub d p f (fun x y => quotient D x (read y))
  intro C a b i j k d p f x va vb vi vj vk vd vp vf
  unfold quotient
  frame_arith

include E
omit [Readable D] in
theorem quotient_closed (vf : D.valid d f)
    (wf : W D L P u a d p f) (nu : Named u K) (c : InductiveOn D L P a K) :
    InductiveOn D L P a (quotient D a K d p f) := by
  rintro m q g sq vg ready t ext _ rfl _ rfl
  by_cases empty : g = D.nil
  · rw [empty,E.laws.hor.right]
    exact W.test E sq (W.weaken E wf ext) nu c
  have vm := E.laws.maps.valid ext.1 vf
  apply c m q _ sq (E.laws.hor.join vm vg)
  rintro k r b _ sr along rfl z mv
  rw [E.laws.maps.join along.1 vm vg] at mv
  obtain ⟨y,step,rfl⟩ := Move.right E (E.laws.maps.valid along.1 vm)
    (E.laws.maps.valid along.1 vg) (E.laws.maps.nonempty along.1 vg empty) mv
  obtain ⟨j,v,eq⟩ := Along.comp E.laws.maps ext along
  exact ready k r b _ sr along rfl y step j v _ (eq f) _ rfl

theorem W.join (pu : Present u) (gu : L.good u) (ua : owns u a)
    (vf : D.valid d f) (vg : D.valid d g)
    (wf : W D L P u a d p f) (wg : W D L P u a d p g) :
    W D L P u a d p (D.join f g) := by
  rintro m q t _ sq ext rfl l c
  rw [E.laws.maps.join ext.1 vf vg]
  have nb : owns u (part u l) := ⟨l,rfl⟩
  have nq := namedQuotient (D:=D) pu (E.knows gu) E.model ua nb d p f
  have qc := quotient_closed E vf wf (K:=read (part u l)) ⟨l,rfl⟩ c
  exact W.test E sq (W.weaken E wg ext) nq qc t ext _ rfl _ rfl

end BMSBounds.Forest

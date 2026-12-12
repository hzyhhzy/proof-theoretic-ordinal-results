import Forest.Columns

/-! An arithmetic predicate solving the equation for external calls. A call
in the defining expression for a is always evaluated at a label in a.
It can therefore be replaced by a single fixed truth query in a. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (eligible Closed)
variable {M : Structure.{0,0,0,0} sig} {n h : Nat}

variable {X : Bits M} {D : Ops M} {L : Language X h} {P Q : Calls M}
  {u a : Bits M} {d p m q f z : Num M}

section
variable (hm : Theory.Models M (theory n)) (gu : L.good u)
  (eq : ∀ y, owns u y → P y = Q y)

include hm gu eq
theorem move_congr (ua : owns u a) (s : Stack L a d p) :
    Move D L P a d p f z ↔ Move D L Q a d p f z := by
  have co (i : Num M) (v : below i d) :=
    eq _ (s.under hm gu ua ((succLt hm).mpr v))
  constructor
  · rintro (e|⟨i,w,b,g,v,sl,sc,fit,c,good,yes⟩)
    · exact .inl e
    · exact .inr ⟨i,w,b,g,v,sl,sc,fit,(co i v) ▸ c,good,yes⟩
  · rintro (e|⟨i,w,b,g,v,sl,sc,fit,c,good,yes⟩)
    · exact .inl e
    · exact .inr ⟨i,w,b,g,v,sl,sc,fit,(co i v).symm ▸ c,good,yes⟩

theorem inductive_congr (ua : owns u a) (K : Family M) :
    InductiveOn D L P a K ↔ InductiveOn D L Q a K := by
  constructor <;> intro closed d p f s v r <;> apply closed d p f s v <;>
    intro m q t g sq atQ move z step <;> apply r m q t g sq atQ move z
  · exact (move_congr hm gu eq ua sq).mp step
  · exact (move_congr hm gu eq ua sq).mpr step

theorem w_congr (ua : owns u a) :
    W D L P u a d p f ↔ W D L Q u a d p f := by
  constructor <;> intro w m q t g s atQ move l closed <;>
    apply w m q t g s atQ move l
  · exact (inductive_congr hm gu eq ua _).mpr closed
  · exact (inductive_congr hm gu eq ua _).mp closed

theorem lift_congr :
    Lift D L P u d p f ↔ Lift D L Q u d p f := by
  constructor <;> intro w m q t g s atQ move v sl e fit z r
  · exact (w_congr hm gu eq (s.ownsAt hm (ltNext hm m))).mp
      (w m q t g s atQ move v sl e fit z r)
  · exact (w_congr hm gu eq (s.ownsAt hm (ltNext hm m))).mpr
      (w m q t g s atQ move v sl e fit z r)
end

def probe (L : Language X h) : OpenCalls M :=
  fun r a y d p f => L.test (zero M) (pair r (pair r (arg d p f))) y a

theorem probeAr (L : Language X h) : OpenAr X (probe L) := by
  intro C r u a d p f x t v y i j k
  exact L.testAr x (Tm.zero _) (t.pair (t.pair (argAr i j k))) y v

def question (D : Ops M) (L : Language X h) (b : Num M) (a : Bits M) : Prop :=
  ∃ r d p f, b = pair r (arg d p f) ∧ Lift D L (probe L r a) a d p f

theorem question_iff (hm : Theory.Models M (theory n)) (r : Num M) :
    question D L (pair r (arg d p f)) a ↔ Lift D L (probe L r a) a d p f := by
  refine ⟨?_,fun yes => ⟨_,_,_,_,rfl,yes⟩⟩
  rintro ⟨_,_,_,_,s,yes⟩
  obtain ⟨rfl,v⟩ := FragmentPairing.injective hm s
  obtain ⟨rfl,rfl,rfl⟩ := arg_inj hm v
  exact yes

variable [Readable D]
set_option maxHeartbeats 700000 in
theorem questionAr : ColumnDescent.ArithmeticMatrix X (fun b a _ => question D L b a) := by
  intro C b a w x v i _
  unfold question
  repeat' with_reducible (first | apply liftAr (B:=probe L) (probeAr L) | apply argAr | col_atom)

omit [Readable D] in
theorem diagonal (hm : Theory.Models M (theory n)) (X : Real M) (D : Ops M) [Readable D]
    (pos : below (zero M) (number M h)) :
    ∃ P, CallsAr (bits X) P ∧ Solves D (RelativeChains.language hm X h) P := by
  let L := RelativeChains.language hm X h
  obtain ⟨r,tr,query⟩ := nameClosed hm (X:=X) pos (question D L) (questionAr (D:=D) (L:=L))
  let P : Calls M := fun a => Lift D L (probe L r a) a
  refine ⟨P,?_,?_⟩
  · intro C a d p f x v i j k
    exact liftAr (D:=D) (L:=L) (B:=probe L) (probeAr L) x (tr C) v v i j k
  · intro a pa ga d p f
    have self y (ay : owns a y) : probe L r a y = P y := by
      funext m q z
      apply propext
      exact (query _ _ a pa ga ay).trans (question_iff hm r)
    exact lift_congr (L:=L) hm ga self

#print axioms diagonal

end BMSBounds.Forest

import Forest.Families

/-! The arithmetic closure of an eligible label suffices for arbitrary
fixed tests and numerical families. The syntax code of the test is an
actual closed term. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (eligible Closed)
variable {M : Structure.{0,0,0,0} sig} {n h : Nat}

open RelativeChains (Program tests language bitAt graph matrixCode eligible)
open ColumnDescent (ArithmeticMatrix Matrix)

theorem codeTm (C : Context M) (j : Program) : C.Tm (fun _ => j.code M) := by
  induction j with
  | input => exact Tm.zero _
  | op g a b i k => exact RelativeChains.Op.nodeAr g i k

/-- The colour-zero test can evaluate an arithmetic predicate with a
closed term as its uniform program index. -/
theorem nameClosed (hm : Theory.Models M (theory n)) {X : Real M}
    (pos : below (zero M) (number M h)) (f : Num M → Bits M → Prop)
    (ok : ArithmeticMatrix (bits X) (fun b p _ => f b p)) :
    ∃ d : Num M, (∀ C : Context M, C.Tm (fun _ => d)) ∧
      ∀ b p a, Present a → eligible (bits X) a → owns a p →
        ((language hm X h).test (zero M) (pair d b) p a ↔ f b p) := by
  obtain ⟨c,good⟩ := matrixCode (X:=X) (m:=fun b p _ => f b p) hm ok
  refine ⟨pair (c.code M) (c.code M),fun C => (codeTm C c).pair (codeTm C c),?_⟩
  intro b p a pa ga ap
  have pp := pa.project hm ap
  change tests (bits X) h (owns a) _ _ _ ↔ _
  rw [RelativeChains.unroll hm pos]
  constructor
  · rintro ⟨_,_,_,eq,v,av,F,_,B,_,_,_,_,_,cert,_,yes,_⟩
    obtain ⟨code,rfl⟩ := FragmentPairing.injective hm eq
    obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm code
    unfold bitAt at yes
    rw [c.sound hm cert] at yes
    exact (good _ _ _ pp (pa.project hm av) _).mp yes
  · intro yes
    obtain ⟨F,B,u,v,cert⟩ := c.available hm ga.1 ga.2 ap ap
    refine ⟨_,_,_,rfl,p,ap,F,u,B,v,F,u,B,v,cert,cert,?_,fun l hl =>
      (FiniteLabels.below_zero hm l hl).elim⟩
    unfold bitAt
    rw [c.sound hm cert]
    exact (good _ _ _ pp pp _).mpr yes

theorem argAr {C : Context M} {d p f} (a : C.Tm d) (b : C.Tm p) (c : C.Tm f) :
    C.Tm (fun x => arg (d x) (p x) (f x)) := a.pair (b.pair c)

theorem arg_inj (hm : Theory.Models M (theory n)) {a b c d e f : Num M}
    (eq : arg a b c = arg d e f) : a=d ∧ b=e ∧ c=f := by
  obtain ⟨v,w⟩ := FragmentPairing.injective hm eq
  exact ⟨v,FragmentPairing.injective hm w⟩

def Named (u : Bits M) (F : Family M) := ∃ i, read (part u i) = F

theorem collect (hm : Theory.Models M (theory n)) {X : Real M}
    {u : Bits M} (pu : Present u) (gu : eligible (bits X) u)
    (A B : Bits M) (ua : owns u A) (ub : owns u B)
    (P : Bits M → Bits M → Family M)
    (ar : ∀ {C : Context M} {a b d p f}, C.V (fun _ => bits X) → C.V a → C.V b →
      C.Tm d → C.Tm p → C.Tm f → C.Ar (fun x => P (a x) (b x) (d x) (p x) (f x))) :
    Named u (P A B) := by
  let m : Matrix M := fun z a b => ∃ d p f, z = arg d p f ∧ P a b d p f
  have ma : ArithmeticMatrix (bits X) m := by
    intro C d y z x w r s
    unfold m
    repeat' with_reducible (first | apply ar | apply argAr | col_atom)
  obtain ⟨c,good⟩ := matrixCode hm ma
  obtain ⟨F,T,_,t,cert⟩ := c.available hm gu.1 gu.2 ua ub
  obtain ⟨j,eq⟩ := gu.1.proj t (zero M)
  refine ⟨j,?_⟩
  funext d p f
  rw [eq]
  apply propext
  change graph (part T (zero M)) (arg d p f) (zero M) ↔ _
  rw [c.sound hm cert,good _ _ _ (pu.project hm ua) (pu.project hm ub)]
  refine ⟨?_, fun v => ⟨d,p,f,rfl,v⟩⟩
  rintro ⟨_,_,_,e,v⟩
  obtain ⟨rfl,rfl,rfl⟩ := arg_inj hm e
  exact v

/-- An extra triple of number parameters can be passed by a singleton
and a pair of columns. Only membership in the singleton is inspected. -/
theorem collectArgs (hm : Theory.Models M (theory n)) {X : Real M}
    {u : Bits M} (pu : Present u) (gu : eligible (bits X) u)
    (A B : Bits M) (ua : owns u A) (ub : owns u B) (i j k : Num M)
    (P : Bits M → Bits M → Num M → Num M → Num M → Family M)
    (ar : ∀ {C : Context M} {a b i j k d p f}, C.V (fun _ => bits X) → C.V a → C.V b →
      C.Tm i → C.Tm j → C.Tm k → C.Tm d → C.Tm p → C.Tm f →
      C.Ar (fun x => P (a x) (b x) (i x) (j x) (k x) (d x) (p x) (f x))) :
    Named u (P A B i j k) := by
  obtain ⟨s,us,one⟩ := gu.1.single (arg i j k)
  obtain ⟨v,uv,_,r⟩ := gu.1.append us ub (zero M)
  obtain ⟨w,uw,keep,last⟩ := gu.1.append uv us (succ (zero M))
  let Q : Bits M → Bits M → Family M := fun a b d p f =>
    ∃ l m n, part b (succ (zero M)) (arg l m n) ∧ P a (part b (zero M)) l m n d p f
  have equal : Q A w = P A B i j k := by
    funext d p f
    unfold Q
    rw [keep _ (ltNext hm _),r,last]
    apply propext
    refine ⟨?_,fun t => ⟨_,_,_,(one _).mpr rfl,t⟩⟩
    rintro ⟨_,_,_,eq,t⟩
    obtain ⟨rfl,rfl,rfl⟩ := arg_inj hm ((one _).mp eq)
    exact t
  rw [← equal]
  apply collect hm pu gu A w ua uw Q
  intro C a b d p f x v w y t r
  unfold Q
  repeat' with_reducible (first | apply ar | apply argAr | apply RelativeChains.columnAr | col_atom)

end BMSBounds.Forest

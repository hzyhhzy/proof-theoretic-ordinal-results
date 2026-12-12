import Forest.Source
import RelativeChains

/-! Pull back the universal closed-family test to an actual BM4 initial
segment. No injectivity of the coding into words is required. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open CertifiedPresentation (Binary Unary Rel Holds at₁ at₂ at₁_read at₂_read)

namespace Uniform


variable {M : Model} {h t : ℕ}

theorem activeLocal {C : Context M} {x} (h : ℕ) (u : C.Tm x) :
    C.Ar (fun v => Holds (rowActive h) (x v)) := by
  obtain ⟨i,hi⟩ := u
  simpa only [hi] using specialize C (activeAr h (term i))

theorem rawLocal {C : Context M} {x y} (h : ℕ) (u : C.Tm x) (v : C.Tm y) :
    C.Ar (fun s => Rel (Segment.raw h) (x s) (y s)) := by
  obtain ⟨i,hi⟩ := u
  obtain ⟨j,hj⟩ := v
  simpa only [hi,hj] using specialize C (rawAr h (term i) (term j))

/-- No element of P lies strictly below any active preimage of f. -/
def Safe (h : ℕ) (I : Num M → Num M) (P : Bits M) : Bits M :=
  fun f => ∀ x, Holds (rowActive (h+1)) x → I x = f →
    ∀ y, Holds (rowActive (h+1)) y → Rel (Segment.raw (h+1)) y x → ¬P y

theorem safePresent (hm : Theory.Models M (theory h)) (b : Chart h) (P : Real M) :
    Present (Safe h (b.op M) (bits P)) := by
  obtain ⟨C,⟨u⟩,p,_⟩ := Context.parameters P P (zero M) (zero M) (zero M) (zero M)
  have v : C.V (fun _ => Safe h (b.op M) (bits P)) := by
    unfold Context.V Safe
    repeat' with_reducible (first
      | apply activeLocal
      | apply rawLocal
      | apply FunctionCode.localize b
      | col_atom)
  exact v.realize hm u

def Descending (h : ℕ) (P : Bits M) :=
  ∀ x, P x → ∃ y, P y ∧ Holds (rowActive (h+1)) y ∧ Rel (Segment.raw (h+1)) y x

theorem safeClosed {D : Ops M} {I : Num M → Num M} (peel : Peels D h I)
    {P : Bits M} (down : Descending h P) (f : Num M)
    (safe : ∀ z, D.step (zero M) f z → Safe h I P z) : Safe h I P f := by
  rintro x ax rfl y ay yx py
  obtain ⟨z,az,mv,rfl|yz⟩ := peel x y ax ay yx
  · obtain ⟨w,pw,aw,wy⟩ := down _ py
    exact safe _ mv _ az rfl w aw wy pw
  · exact safe _ mv z az rfl y ay yz py

/-- The pullback only needs induction from this particular spine.
Arithmetic induction and the reflection argument both provide it. -/
theorem minimum_of_spine (hm : Theory.Models M (theory h))
    (D : Ops M) (b : Chart h)
    (peel : Peels D h (b.op M)) (start : Start D h t (b.op M))
    (induct : ∀ X : Real M, (∀ f, D.valid (zero M) f →
        (∀ z, D.step (zero M) f z → bits X z) → bits X f) →
      bits X (spine D (spelling h t M) 0 (t+1))) :
    Segment.Minimum M (Segment.segment (h+1) t) := by
  rintro P ⟨x,px⟩
  by_contra fail
  have lower (y) (py : member y P) :
      ∃ z, member z P ∧ Rel (Segment.segment (h+1) t) z y := by
    by_contra no
    exact fail ⟨y,py,fun z zy pz => no ⟨z,pz,zy⟩⟩
  have down : Descending h (bits P) := by
    intro y py
    obtain ⟨z,pz,e⟩ := lower y py
    obtain ⟨az,_,_,_,zy⟩ := (Segment.read _ _ _ _).mp e
    exact ⟨z,pz,az,zy⟩
  obtain ⟨X,eq⟩ := safePresent hm b P
  have closed : ∀ f, D.valid (zero M) f →
      (∀ z, D.step (zero M) f z → bits X z) → bits X f := by
    rw [eq]
    exact fun f _ => safeClosed peel down f
  have atRoot := induct X closed
  rw [eq] at atRoot
  obtain ⟨az,code⟩ := start
  obtain ⟨y,py,r⟩ := lower x px
  obtain ⟨ay,_,yc,_⟩ := (Segment.read _ _ _ _).mp r
  exact atRoot _ az code y ay yc py

theorem minimum (hm : Theory.Models M (theory h)) (pos : 0 < h)
    (refl : RelativeChains.Reflection M h)
    (D : Ops M) [Readable D] (laws : Rules D h) (b : Chart h)
    (peel : Peels D h (b.op M)) (start : Start D h t (b.op M))
    (scope : InScope D h t (t+1)) : Segment.Minimum M (Segment.segment (h+1) t) :=
  minimum_of_spine hm D b peel start (run hm pos laws refl _ _ scope)

theorem diagonal_guard (pos : 0 < h) (ref : FixedReflection h) (t : ℕ) :
    GuardedDiagonal h (h+1) t := by
  obtain ⟨c⟩ := programs
  obtain ⟨b⟩ := functionCode (Picture.image_pr h)
  have e := c.effective
  have v := c.standard
  have laws := protectRules e (h:=h) (by rw [v]; exact Word.rules h)
  obtain ⟨φ,a,u,s⟩ := laws.both ((peelsGuard e v b).both
    ((startGuard e v b t).both (scopeGuard e v h t (t+1) le_rfl)))
  refine ⟨φ,a,u,?_⟩
  intro M hm g
  obtain ⟨w,p,start,scope⟩ := s M g
  letI := e.readable M
  apply (Segment.padding hm _ _).mp
  apply (Segment.minimum_iff _).mpr
  exact minimum hm pos (ref M hm) _ w b p start scope

theorem diagonal_lt (pos : 0 < h) (ref : FixedReflection h) (t : ℕ) :
    matrixRank (BMSBounds.diagonal (h+1) t) < pto h :=
  (diagonal_guard pos ref t).strict

/-- Supremum over external widths, after obtaining a separate
well-order derivation for each guarded recursive comparison. -/
theorem next_row_le (pos : 0 < h) (ref : FixedReflection h) : rowLimit (h+1) ≤ pto h := by
  rw [rowLimit_eq_iSup_diagonal]
  exact Ordinal.iSup_le fun t => Order.succ_le_iff.mpr (diagonal_lt pos ref t)

#print axioms minimum
#print axioms diagonal_lt
#print axioms next_row_le

end Uniform

end BMSBounds.Forest

import ColumnDescent.Logic
import FiniteLabels

/-! Arithmetic comprehension and minimization for parameterized relations.
The pairing polynomial need not be surjective. -/

namespace BMSBounds.ColumnDescent
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
variable {M : Structure.{0,0,0,0} sig}
open Context (Ar Tm V)

namespace Context

theorem parameters (X U : Real M) (a b c d : Num M) :
    ∃ C : Context M, Nonempty C.D ∧ C.V (fun _ => bits X) ∧ C.V (fun _ => bits U) ∧
      C.Tm (fun _ => a) ∧ C.Tm (fun _ => b) ∧ C.Tm (fun _ => c) ∧ C.Tm (fun _ => d) := by
  let η := ((((((Env.empty (M := M)).pushFree (sort := N) d).pushFree (sort := N) c
    ).pushFree (sort := N) b).pushFree (sort := N) a).pushFree (sort := S) U).pushFree (sort := S) X
  let C : Context M := ⟨Unit,[],[S,S,N,N,N,N],fun _ => η⟩
  refine ⟨C,⟨()⟩,?_,?_,?_,?_,?_,?_⟩
  · exact V.ofTerm (C := C) (.fvar .here)
  · exact V.ofTerm (C := C) (.fvar (.there .here))
  · exact ⟨.fvar (.there (.there .here)),fun _ => rfl⟩
  · exact ⟨.fvar (.there (.there (.there .here))),fun _ => rfl⟩
  · exact ⟨.fvar (.there (.there (.there (.there .here)))),fun _ => rfl⟩
  · exact ⟨.fvar (.there (.there (.there (.there (.there .here))))),fun _ => rfl⟩

variable {C : Context M} {n : Nat}

theorem line (hm : Theory.Models M (theory n)) (x : C.D) (p : Num M → Prop)
    (h : C.more.Ar (fun v => p v.2)) : ∃ R : Real M, ∀ i, member i R ↔ p i := by
  obtain ⟨R,r⟩ := V.realize (C := C) (X := fun _ => p) hm h x
  exact ⟨R,fun i => Iff.of_eq (congrFun r i)⟩

theorem tab₂ (hm : Theory.Models M (theory n)) (x : C.D) (p : Num M → Num M → Prop)
    (h : C.more.more.more.Ar (fun v => p v.1.2 v.2)) :
    ∃ R : Real M, ∀ i j, column R i j ↔ p i j := by
  obtain ⟨R,r⟩ := line (C := C) hm x (fun y => ∃ i j, y = pair i j ∧ p i j) (by
    apply Ar.ex
    apply Ar.ex
    exact Ar.and (Ar.eq (Tm.last C).wk.wk ((Tm.last C.more).wk.pair (Tm.last _))) h)
  refine ⟨R,fun i j => (r _).trans ⟨?_,fun a => ⟨i,j,rfl,a⟩⟩⟩
  rintro ⟨a,b,e,q⟩
  obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm e
  exact q

theorem tab₃ (hm : Theory.Models M (theory n)) (x : C.D) (p : Num M → Num M → Num M → Prop)
    (h : C.more.more.more.more.Ar (fun v => p v.1.1.2 v.1.2 v.2)) :
    ∃ R : Real M, ∀ i j k, column R i (pair j k) ↔ p i j k := by
  obtain ⟨R,r⟩ := line (C := C) hm x (fun y => ∃ i j k, y = pair i (pair j k) ∧ p i j k) (by
    apply Ar.ex
    apply Ar.ex
    apply Ar.ex
    apply Ar.and _ h
    col_arith)
  refine ⟨R,fun i j k => (r _).trans ⟨?_,fun a => ⟨i,j,k,rfl,a⟩⟩⟩
  rintro ⟨a,b,c,e,q⟩
  obtain ⟨rfl,e'⟩ := FragmentPairing.injective hm e
  obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm e'
  exact q

theorem ind (hm : Theory.Models M (theory n)) (x : C.D) (p : Num M → Prop)
    (h : C.more.Ar (fun v => p v.2)) (base : p (zero M))
    (step : ∀ i, p i → p (succ i)) : ∀ i, p i := by
  obtain ⟨R,r⟩ := line (C := C) hm x p h
  have ax : ∀ P : Real M, (member (zero M) P ∧ (∀ i, member i P → member (succ i) P)) →
      ∀ i, member i P := hm _ .induction
  exact fun i => (r i).mp (ax R ⟨(r _).mpr base,fun j hj =>
    (r _).mpr (step j ((r _).mp hj))⟩ i)

theorem least (hm : Theory.Models M (theory n)) (x : C.D) (p : Num M → Prop)
    (h : C.more.Ar (fun v => p v.2)) (existsP : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, below j i → ¬p j := by
  obtain ⟨R,r⟩ := line (C := C) hm x p h
  obtain ⟨D,⟨d⟩,t,_⟩ := parameters R R (zero M) (zero M) (zero M) (zero M)
  by_contra no
  have none : ∀ b, ∀ j, below j b → ¬ bits R j := by
    apply ind (C := D) hm d (fun b => ∀ j, below j b → ¬bits R j)
    · col_arith
    · exact fun j hj => (FiniteLabels.below_zero hm j hj).elim
    · intro b ih j hj
      rcases (FiniteLabels.below_succ hm j b).mp hj with lt | rfl
      · exact ih j lt
      · exact fun hit => no ⟨j,(r _).mp hit,fun i hi hp => ih i hi ((r i).mpr hp)⟩
  obtain ⟨i,hi⟩ := existsP
  exact none (succ i) i ((FiniteLabels.below_succ hm i i).mpr (.inr rfl)) ((r i).mpr hi)

end Context
end BMSBounds.ColumnDescent

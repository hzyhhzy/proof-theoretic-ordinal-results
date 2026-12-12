import RelativeChains.Sigma

/-! An ACA₀ model supplies every gate and closure operation. -/

namespace BMSBounds.RelativeChains
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open RealSubmodel (Family model)
open ColumnDescent.Context (parameters tab₂ tab₃ line)

theorem five (x p v a b : Real M) :
    ∃ C : ColumnDescent.Context M, Nonempty C.D ∧ C.V (fun _ => bits x) ∧
      C.V (fun _ => bits p) ∧ C.V (fun _ => bits v) ∧ C.V (fun _ => bits a) ∧ C.V (fun _ => bits b) := by
  let η := (((((Env.empty (M := M)).pushFree (sort:=S) b).pushFree (sort:=S) a
    ).pushFree (sort:=S) v).pushFree (sort:=S) p).pushFree (sort:=S) x
  let C : ColumnDescent.Context M := ⟨Unit,[],[S,S,S,S,S],fun _ => η⟩
  refine ⟨C,⟨()⟩,?_,?_,?_,?_,?_⟩
  · exact V.ofTerm (C := C) (.fvar .here)
  · exact V.ofTerm (C := C) (.fvar (.there .here))
  · exact V.ofTerm (C := C) (.fvar (.there (.there .here)))
  · exact V.ofTerm (C := C) (.fvar (.there (.there (.there .here))))
  · exact V.ofTerm (C := C) (.fvar (.there (.there (.there (.there .here)))))

theorem singles (hm : Theory.Models M (theory n)) (i : Num M) :
    ∃ Y : Real M, ∀ j, member j Y ↔ j=i := by
  obtain ⟨X⟩ := M.nonempty S
  obtain ⟨C,⟨d⟩,_,_,u,_⟩ := parameters X X i i i i
  exact line (C := C) hm d (fun j => j=i) (by col_arith)

theorem join (hm : Theory.Models M (theory n)) {X Y : Bits M} (x : Present X)
    (y : Present Y) (i : Num M) :
    ∃ z, Present z ∧ (∀ j, below j i → part z j=part X j) ∧ part z i=Y := by
  obtain ⟨X,rfl⟩ := x
  obtain ⟨Y,rfl⟩ := y
  obtain ⟨C,⟨d⟩,u,v,w,_⟩ := parameters X Y i i i i
  obtain ⟨z,hz⟩ := tab₂ (C:=C) hm d
    (fun j q => (below j i ∧ part (bits X) j q) ∨ (j=i ∧ bits Y q))
    (by unfold part; col_arith)
  refine ⟨_,⟨z,rfl⟩,fun j lt => funext fun q => propext ((hz j q).trans ?_),
    funext fun q => propext ((hz i q).trans ?_)⟩
  · have ne : j ≠ i := fun eq => FragmentPairing.below_irrefl hm _ (eq ▸ lt)
    simp only [lt,ne,true_and,false_and,or_false]
  · simp only [FragmentPairing.below_irrefl hm,false_and,true_and,or_iff_right,not_false_eq_true]

theorem stack (hm : Theory.Models M (theory n)) {r a b : Bits M}
    (cr : Present r) (ca : Present a) (cb : Present b) :
    ∃ d, Present d ∧ Stack r a b d := by
  obtain ⟨R,rfl⟩ := cr
  obtain ⟨A,rfl⟩ := ca
  obtain ⟨B,rfl⟩ := cb
  obtain ⟨C,⟨x⟩,u,v,w,_⟩ := five R A B A B
  obtain ⟨d,hd⟩ := tab₂ (C:=C) hm x (fun i y =>
    (i = zero M ∧ bits R y) ∨ (∃ j, i = left j ∧ part (bits A) j y) ∨
      (∃ j, i = right j ∧ part (bits B) j y)) (by unfold left right part; col_arith)
  exact ⟨_,⟨d,rfl⟩,hd⟩

theorem operate (hm : Theory.Models M (theory n)) (g : Op) {x p v a b : Bits M}
    (hx : Present x) (hp : Present p) (hv : Present v) (ha : Present a) (hb : Present b) :
    ∃ d, Present d ∧ ∀ q y, graph d q y ↔ g.eval x p v (graph a) (graph b) q y := by
  obtain ⟨X,rfl⟩ := hx
  obtain ⟨P,rfl⟩ := hp
  obtain ⟨V,rfl⟩ := hv
  obtain ⟨A,rfl⟩ := ha
  obtain ⟨B,rfl⟩ := hb
  obtain ⟨C,⟨z⟩,u,w,r,s,t⟩ := five X P V A B
  obtain ⟨d,hd⟩ := tab₂ (C:=C) hm z
    (g.eval (bits X) (bits P) (bits V) (graph (bits A)) (graph (bits B)))
    (by apply Op.evalAr; all_goals col_arith)
  exact ⟨_,⟨d,rfl⟩,hd⟩

theorem ident (hm : Theory.Models M (theory n)) :
    ∃ z, Present z ∧ ∀ q y, graph (part z (zero M)) q y ↔ q=y := by
  obtain ⟨X⟩ := M.nonempty S
  obtain ⟨C,⟨d⟩,_⟩ := parameters X X (zero M) (zero M) (zero M) (zero M)
  obtain ⟨Y,r⟩ := tab₃ (C:=C) hm d (fun _ q y => q=y) (by col_arith)
  exact ⟨_,⟨Y,rfl⟩,r (zero M)⟩

/-- Here A is an external enumeration of the sets in the model.
The enumeration itself need not belong to that model. -/
theorem closed_of_enum (hm : Theory.Models M (theory n)) (A : Bits M)
    (e : Present = owns A) : Closed A := by
  have p (i) : Present (part A i) := by rw [e]; exact ⟨i,rfl⟩
  refine ⟨fun v i => e ▸ (p v).part hm i,?_,?_,?_,?_,?_⟩
  · intro v u i
    obtain ⟨z,hz,r⟩ := join hm (p v) (p u) i
    obtain ⟨j,rfl⟩ := (show owns A z from e ▸ hz)
    exact ⟨j,r⟩
  · intro i
    obtain ⟨Y,r⟩ := singles hm i
    obtain ⟨j,hj⟩ := (show owns A (bits Y) by rw [←e]; exact ⟨Y,rfl⟩)
    exact ⟨j,by rw [hj]; exact r⟩
  · obtain ⟨z,hz,r⟩ := ident hm
    obtain ⟨j,rfl⟩ := (show owns A z from e ▸ hz)
    exact ⟨j,r⟩
  · intro r a b
    obtain ⟨z,hz,w⟩ := stack hm (p r) (p a) (p b)
    obtain ⟨j,rfl⟩ := (show owns A z from e ▸ hz)
    exact ⟨j,w⟩
  · intro g x v u a b
    obtain ⟨z,hz,r⟩ := operate hm g (p x) (p v) (p u) (p a) (p b)
    obtain ⟨j,rfl⟩ := (show owns A z from e ▸ hz)
    exact ⟨j,r⟩

theorem closed_of_aca {A : Family M} (aca : Theory.Models (model A) (theory 0))
    {a : Bits M} (coded : field A = owns a) : Closed a := by
  have e : @Present (model A) = field A := by
    funext X
    exact propext ⟨fun ⟨Y,r⟩ => ⟨Y.val,Y.property,r⟩,fun ⟨Y,m,r⟩ => ⟨⟨Y,m⟩,r⟩⟩
  have h := closed_of_enum aca a (e.trans coded)
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,?_⟩
  intro g
  have u := h.2.2.2.2.2 g
  cases g <;> exact u

#print axioms closed_of_aca

end BMSBounds.RelativeChains

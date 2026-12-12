import RelativeChains.Aca

/-! Finite chains of ordinary coded ACA₀ models with relative Σ¹ₕ
correctness. Neither the test language nor BM4 occurs in the hypothesis. -/

namespace BMSBounds.RelativeChains
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open RealSubmodel (Family model liftEnv)

/-- The code itself is an ambient real. All sets of the submodel are
exactly its columns. The code need not be among those columns. -/
structure Code (M : Structure.{0,0,0,0} sig) where
  name : Real M
  sets : Family M
  coded : field sets = owns (bits name)
  aca : Theory.Models (model sets) (theory 0)

/-- Agreement on Σ¹ₕ formulas with the same free parameters, in both
submodels. Their number domains coincide with the ambient number domain. -/
def Agrees (h : Nat) (A U : Family M) :=
  ∀ {F : SortContext sig} (a : OpenFormula sig F), Prefix false h a →
    ∀ (e : Env (model A) [] F) (d : Env (model U) [] F),
      liftEnv A e = liftEnv U d → (a.satisfies e ↔ a.satisfies d)

def Next {s : Nat} (f : Fin s → Code M) :=
  ∀ (i : Fin s) (lt : i.val+1 < s), owns (bits (f ⟨i.val+1,lt⟩).name) (bits (f i).name)

/-- A chain with t+1 inner models followed by the final model. Only
adjacent code membership and correctness relative to the last model
are requested. In particular the final model may be incorrect in M. -/
def BetaChains (M : Structure.{0,0,0,0} sig) (h : Nat) :=
  ∀ (X : Real M) (t : Nat), ∃ f : Fin (t+2) → Code M,
    owns (bits (f 0).name) (bits X) ∧ Next f ∧
      ∀ i : Fin (t+1), Agrees h (f i.castSucc).sets (f (Fin.last (t+1))).sets

namespace Code
variable {A U : Code M} {h s : Nat}

theorem closed (A : Code M) : Closed (bits A.name) := closed_of_aca A.aca A.coded

theorem subset (m : owns (bits U.name) (bits A.name))
    {Y} (y : owns (bits A.name) Y) : owns (bits U.name) Y := by
  obtain ⟨i,rfl⟩ := y
  exact U.closed.proj m i

theorem transitive {f : Fin s → Code M} (a : Next f) (i j : Fin s) (lt : i<j) :
    owns (bits (f j).name) (bits (f i).name) := by
  obtain ⟨j,hj⟩ := j
  change i.val < j at lt
  induction j with
  | zero => omega
  | succ j ih =>
    let k : Fin s := ⟨j,by omega⟩
    have last := a k hj
    by_cases e : i.val=j
    · have eq : i=k := Fin.ext e
      rw [eq]; exact last
    · exact subset last (ih k.isLt (by omega))

theorem contains {f : Fin (s+1) → Code M} (a : Next f) {Y} (y : owns (bits (f 0).name) Y)
    (i : Fin (s+1)) : owns (bits (f i).name) Y := by
  by_cases e : 0=i
  · rw [← e]; exact y
  exact subset (transitive a 0 i (Fin.pos_of_ne_zero (Ne.symm e))) y

private abbrev args (M : Structure.{0,0,0,0} sig) (k u : Num M)
    (R T : Real M) : ColumnDescent.Context M where
  D := Unit
  B := []
  F := [S,S,N,N]
  atEnv _ := ((((Env.empty (M:=M)).pushFree (sort:=N) u).pushFree
    (sort:=N) k).pushFree (sort:=S) T).pushFree (sort:=S) R

private theorem read {k u : Num M} {R T : Real M}
    (A : Code M) (rx : A.sets.belongs R) (ty : A.sets.belongs T) :
    ∃ e : Env (model A.sets) [] [S,S,N,N], liftEnv A.sets e = (args M k u R T).atEnv () := by
  refine ⟨(args (model A.sets) k u ⟨R,rx⟩ ⟨T,ty⟩).atEnv (),?_⟩
  apply Env.ext
  · intro _ i; cases i
  · intro _ i
    match i with
    | .here | .there .here | .there (.there .here) | .there (.there (.there .here)) => rfl

theorem test_agreement (hm : Theory.Models M (theory n)) (agreement : Agrees h A.sets U.sets)
    {X p : Bits M} (ax : owns (bits A.name) X) (ap : owns (bits A.name) p)
    (ux : owns (bits U.name) X) (up : owns (bits U.name) p) (k u : Num M) :
    tests X h (owns (bits A.name)) k u p ↔ tests X h (owns (bits U.name)) k u p := by
  rw [←A.coded] at ax ap ⊢
  rw [←U.coded] at ux up ⊢
  obtain ⟨R,ar,rfl⟩ := ax
  obtain ⟨T,at',rfl⟩ := ap
  obtain ⟨R',ur,x⟩ := ux
  obtain ⟨T',ut,y⟩ := up
  have ext : ∀ X Y : Real M, (∀ z, member z X ↔ member z Y) → X=Y := hm _ .extensionality
  have er := ext R' R (fun z => Iff.of_eq (congrFun x z))
  have et := ext T' T (fun z => Iff.of_eq (congrFun y z))
  subst R' T'
  let C := args M k u R T
  have cx : C.V (fun _ => bits R) := V.ofTerm (C := C) (.fvar .here)
  have cp : C.V (fun _ => bits T) := V.ofTerm (C := C) (.fvar (.there .here))
  have ck : C.Tm (fun _ => k) := ⟨.fvar (.there (.there .here)),fun _ => rfl⟩
  have cu : C.Tm (fun _ => u) := ⟨.fvar (.there (.there (.there .here))),fun _ => rfl⟩
  obtain ⟨φ,hφ,r⟩ := sigma hm h cx ck cu cp
  obtain ⟨e,he⟩ := read (k:=k) (u:=u) A ar at'
  obtain ⟨d,hd⟩ := read (k:=k) (u:=u) U ur ut
  exact (r A.sets (singles A.aca) () e he).symm.trans ((agreement φ hφ e d
    (he.trans hd.symm)).trans (r U.sets (singles U.aca) () d hd))

end Code

theorem reflection_of_beta (hm : Theory.Models M (theory n)) {h : Nat}
    (a : BetaChains M h) : Reflection M h := by
  intro X t
  obtain ⟨f,first,chain,agree⟩ := a X t
  let U := f (Fin.last (t+1))
  have incl (i : Fin (t+1)) : owns (bits U.name) (bits (f i.castSucc).name) :=
    Code.transitive chain _ _ (Fin.castSucc_lt_last i)
  have all := Code.contains chain first
  refine ⟨U.name,encode hm ⟨fun i => bits (f i.castSucc).name,⟨U.closed,all _⟩,
    fun i => ⟨(f i.castSucc).closed,all _⟩,incl,fun i j lt =>
      Code.transitive chain i.castSucc j.castSucc lt,?_⟩⟩
  exact fun i k _ u p m => Code.test_agreement hm (agree i) (all _) m (all _)
    (Code.subset (incl i) m) k u

#print axioms reflection_of_beta

end BMSBounds.RelativeChains

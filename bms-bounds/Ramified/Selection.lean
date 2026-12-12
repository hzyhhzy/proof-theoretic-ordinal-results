import Ramified.Catalogue

/-! The base case of selection and the explicit certificate used at a
successor. The choice records may vary, but the selected output is unique. -/

namespace BMSBounds.Ramified
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open RelativeChains (Program extend newest termExt valueExt graphAr)
namespace Catalogue
variable {K : Catalogue M} {X x y w s : Bits M} {b : Num M} {d : Nat}
variable {C : ColumnDescent.Context M}

abbrev Select (M : Structure.{0,0,0,0} sig) := Bits M → Bits M → Num M → Bits M → Prop

/-- A partial function returning one proof if the request succeeds. -/
structure Chooses (K : Catalogue M) (X : Bits M) (n d : Nat) (f : Select M) : Prop where
  level : ∀ {C : ColumnDescent.Context M} {x y b s}, C.V (fun _ => X) → C.V x → C.V y →
    C.Tm b → C.V s → Exist C n (fun z => f (x z) (y z) (b z) (s z))
  sound : ∀ {x y b s}, K.dom x → K.dom y → Present s → f x y b s → K.evidence X d x y b s
  exists_of : ∀ {x y b}, K.dom x → K.dom y → K.wins X d x y b → ∃ s, Present s ∧ f x y b s
  unique : ∀ {x y b s t}, K.dom x → K.dom y → Present s → Present t → f x y b s → f x y b t → s=t

def initial (X : Bits M) (a : Program) : Select M := fun x y b v =>
  script X 1 x y b v ∧ ∃ t, Present t ∧ Search.Pick a ⟨X,mix x y,b⟩ v t

theorem chooseBase (hm : Theory.Models M (theory n)) (hn : 2 ≤ n) (h : Rich X K.dom) :
    ∃ f, K.Chooses X n 0 f := by
  obtain ⟨X,rfl⟩ := h.real h.seed
  let F : ColumnDescent.Matrix M := fun b p w => script (bits X) 1 (fst p) (snd p) b w
  have ar : ColumnDescent.ArithmeticMatrix (bits X) F := by
    intro C i p z t u w r
    unfold F fst snd; apply scriptAr; all_goals col_arith
  obtain ⟨a,r⟩ := RelativeChains.matrixCode hm ar
  refine ⟨initial (bits X) a,?_,fun _ _ _ q => q.1,?_,?_⟩
  · intro C x y b s t u v l w
    apply Proj.up _ hn
    unfold initial
    apply Proj.both (Proj.ar (scriptAr _ t u v l w))
    apply Proj.set
    have cx : Search.Params (extend C) (fun z => ⟨bits X,mix (x z.1) (y z.1),b z.1⟩) :=
      ⟨valueExt t,valueExt (mixAr u v),termExt l⟩
    exact (Search.pickPi hm cx (valueExt w) (newest _)).turn
  · rintro x y b ax ay ⟨w,pw,q⟩
    have p := h.real (h.join ax ay)
    have good (v) (pv : Present v) : Search.valid a ⟨bits X,mix x y,b⟩ v ↔
        script (bits X) 1 x y b v := by
      change a.run _ _ _ _ _ ↔ _
      rw [r b _ v p pv]
      simp only [F,fst_mix hm,snd_mix hm]
    obtain ⟨v,t,pv,pt,o⟩ := Search.obtainPick hm hn (c:=⟨bits X,mix x y,b⟩)
      a (show Present (bits X) from ⟨X,rfl⟩) p
    exact ⟨v,pv,(good v pv).mp (o.hit ⟨w,pw,(good _ pw).mpr q⟩),t,pt,o⟩
  · rintro x y b s t _ _ ps pt ⟨_,v,pv,o⟩ ⟨_,w,pw,q⟩
    exact (o.unique hm ps pv pt pw q).1

/-- T marks appeals. U stores their individual proofs. Requiring just
one verified appeal at each earlier position avoids a countable-choice
step inside the prefix. -/
def Certificate (K : Catalogue M) (X : Bits M) (d : Nat) (x y : Bits M) (b : Num M)
    (s T U : Bits M) :=
  K.evidence X (d+1) x y b s ∧
    ∀ i, K.earlier s i → script X (d+2) x y b (K.prior s i) →
      (∃ r, issue (d+2) b (K.prior s i) r ∧ graph T i r) ∧
      ∀ r, graph T i r → K.evidence X d (K.prior s i) (K.prior s i) r (part (part U i) r)

def select (K : Catalogue M) (X : Bits M) (d : Nat) : Select M := fun x y b s =>
  ∃ T, Present T ∧ ∃ U, Present U ∧ K.Certificate X d x y b s T U

theorem selected_first (hm : Theory.Models M (theory n)) (ps : Present s)
    (a : K.select X d x y b s) : K.First (K.qualifies X d x y b) s := by
  obtain ⟨T,_,U,pU,e,fail⟩ := a
  obtain ⟨ok,q⟩ := succ_evidence.mp e
  refine ⟨ps,ok,q,?_⟩
  intro i lt f
  obtain ⟨⟨r,u,t⟩,h⟩ := fail i lt f.1
  exact f.2 ⟨r,u,_,(pU.part hm i).part hm r,h r t⟩

theorem certLevel (hm : Theory.Models M (theory n)) (h : K.Readable X) (d : Nat)
    {x y b s T U} (x₀ : C.V (fun _ => X)) (a : C.V x) (c : C.V y) (k : C.Tm b)
    (m : C.V s) (t : C.V T) (u : C.V U) :
    Univ C (d+1) (fun z => K.Certificate X d (x z) (y z) (b z) (s z) (T z) (U z)) := by
  unfold Certificate
  apply Proj.both (rating hm h _ x₀ a c k m)
  apply Proj.all hm
  have i := ColumnDescent.Context.Tm.last C
  have r := ColumnDescent.Context.Tm.last C.more
  have p := h.project m.wk i
  apply Proj.imp (Proj.ar (h.before m.wk i))
  apply Proj.imp (Proj.ar (scriptAr _ x₀.wk a.wk c.wk k.wk p))
  apply Proj.both
  · apply Proj.ar
    exact ColumnDescent.Context.Ar.ex (C:=C.more) (u:=fun z r => issue (d+2) (b z.1)
      (K.prior (s z.1) z.2) r ∧ graph (T z.1) z.2 r)
      ((issueAr _ k.wk.wk p.wk r).and (graphAr t.wk.wk i.wk r))
  · apply Proj.all hm
    apply Proj.imp (Proj.ar (graphAr t.wk.wk i.wk r))
    exact (rating hm h d x₀.wk.wk p.wk p.wk r ((u.wk.wk.part i.wk).part r)).weaken

theorem selectLevel (hm : Theory.Models M (theory n)) (h : K.Readable X) (d : Nat)
    {x y b s} (x₀ : C.V (fun _ => X)) (a : C.V x) (c : C.V y) (k : C.Tm b) (m : C.V s) :
    Exist C (d+2) (fun z => K.select X d (x z) (y z) (b z) (s z)) := by
  unfold select
  apply Proj.set
  apply Proj.set
  exact (certLevel hm h d (valueExt (valueExt x₀)) (valueExt (valueExt a))
    (valueExt (valueExt c)) (termExt (termExt k)) (valueExt (valueExt m))
    (valueExt (newest _)) (newest _)).turn

#print axioms selectLevel
end Catalogue

end BMSBounds.Ramified

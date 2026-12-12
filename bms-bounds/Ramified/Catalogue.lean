import Ramified.Appeals

/-! A wellordered list of names, with an internal enumeration of the
values before each name. No enumeration of all names is assumed. -/

namespace BMSBounds.Ramified
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

structure Catalogue (M : Structure.{0,0,0,0} sig) where
  ok : Bits M → Prop
  val : Bits M → Bits M
  earlier : Bits M → Num M → Prop
  prior : Bits M → Num M → Bits M

open RelativeChains (Program extend newest termExt valueExt graphAr)
namespace Catalogue
variable {K : Catalogue M} {X x y w s : Bits M} {b : Num M} {d : Nat}
variable {C : ColumnDescent.Context M}

def dom (K : Catalogue M) : Domain M := fun x =>
  ∃ s, Present s ∧ K.ok s ∧ K.val s=x

def First (K : Catalogue M) (P : Bits M → Prop) (s : Bits M) :=
  Present s ∧ K.ok s ∧ P (K.val s) ∧ ∀ i, K.earlier s i → ¬ P (K.prior s i)

def Internal (K : Catalogue M) (P : Bits M → Prop) :=
  ∀ s, Present s → K.ok s → ∃ T, Present T ∧ ∀ i, K.earlier s i → (T i ↔ P (K.prior s i))

structure Ordered (K : Catalogue M) : Prop where
  prev : ∀ {s}, Present s → K.ok s → ∀ i, K.earlier s i → K.dom (K.prior s i)
  first : ∀ {P}, K.Internal P → (∃ y, K.dom y ∧ P y) → ∃ s, K.First P s
  unique : ∀ {P s t}, K.First P s → K.First P t → s=t

structure Readable (K : Catalogue M) (X : Bits M) : Prop where
  check : ∀ {C : ColumnDescent.Context M} {s}, C.V (fun _ => X) → C.V s →
    Univ C 1 (fun z => K.ok (s z))
  value : ∀ {C : ColumnDescent.Context M} {s}, C.V s → C.V (fun z => K.val (s z))
  before : ∀ {C : ColumnDescent.Context M} {s i}, C.V s → C.Tm i →
    C.Ar (fun z => K.earlier (s z) (i z))
  project : ∀ {C : ColumnDescent.Context M} {s i}, C.V s → C.Tm i →
    C.V (fun z => K.prior (s z) (i z))

def evidence (K : Catalogue M) (X : Bits M) :
    Nat → Bits M → Bits M → Num M → Bits M → Prop
  | 0 => script X 1
  | d+1 => fun x y b s =>
      K.ok s ∧ script X (d+2) x y b (K.val s) ∧
      ¬ ∃ r, issue (d+2) b (K.val s) r ∧
        ∃ z, Present z ∧ evidence K X d (K.val s) (K.val s) r z

def wins (K : Catalogue M) (X : Bits M) (d : Nat) (x y : Bits M) (b : Num M) :=
  ∃ z, Present z ∧ K.evidence X d x y b z

def qualifies (K : Catalogue M) (X : Bits M) (d : Nat) (x y : Bits M) (b : Num M)
    (w : Bits M) :=
  script X (d+2) x y b w ∧ ¬ ∃ r, issue (d+2) b w r ∧ K.wins X d w w r

theorem succ_evidence :
    K.evidence X (d+1) x y b s ↔ K.ok s ∧ K.qualifies X d x y b (K.val s) := Iff.rfl

theorem firstOrder (hm : Theory.Models M (theory n)) (c : Rich X K.dom)
    (ax : K.dom x) (ay : K.dom y) (b : Num M) :
    K.wins X 0 x y b ↔ ∃ w, K.dom w ∧ Task X 1 K.dom x y b w := by
  simp only [base_task hm,wins,evidence]
  let F : ColumnDescent.Matrix M := fun b p w => script X 1 (fst p) (snd p) b w
  have ar : ColumnDescent.ArithmeticMatrix X F := by
    intro C i p z t u w r
    unfold F fst snd
    apply scriptAr; all_goals col_arith
  have e (v) : F b (mix x y) v ↔ script X 1 x y b v := by
    simp only [F,fst_mix hm,snd_mix hm]
  constructor
  · rintro ⟨v,pv,a⟩
    obtain ⟨w,m,q⟩ := c.choose (c.join ax ay) ar b ⟨v,pv,(e _).mpr a⟩
    exact ⟨w,m,(e _).mp q⟩
  · exact fun ⟨v,m,a⟩ => ⟨v,c.real m,a⟩

theorem wins_iff (hm : Theory.Models M (theory n)) (c : Rich X K.dom)
    (d : Nat) (ax : K.dom x) (ay : K.dom y) (b : Num M) :
    K.wins X d x y b ↔ ∃ w, K.dom w ∧ Task X (d+1) K.dom x y b w := by
  induction d generalizing x y b with
  | zero => exact firstOrder hm c ax ay b
  | succ d ih =>
    constructor
    · rintro ⟨s,ps,q⟩
      obtain ⟨ok,r,neg⟩ := succ_evidence.mp q
      have m : K.dom (K.val s) := ⟨s,ps,ok,rfl⟩
      refine ⟨_,m,(decompose hm).mpr ⟨r,?_⟩⟩
      exact fun ⟨u,k,f⟩ => neg ⟨u,k,(ih m m u).mpr f⟩
    · rintro ⟨_,⟨s,ps,q,rfl⟩,t⟩
      have m : K.dom (K.val s) := ⟨s,ps,q,rfl⟩
      obtain ⟨r,neg⟩ := (decompose hm).mp t
      exact ⟨s,ps,succ_evidence.mpr ⟨q,r,fun ⟨u,k,f⟩ => neg ⟨u,k,(ih m m u).mp f⟩⟩⟩

theorem qualifies_iff (hm : Theory.Models M (theory n)) (c : Rich X K.dom)
    (aw : K.dom w) :
    K.qualifies X d x y b w ↔ Task X (d+2) K.dom x y b w := by
  rw [decompose hm]
  unfold qualifies
  simp only [wins_iff hm c d aw aw]

def Rated (K : Catalogue M) (X : Bits M) (d : Nat) :=
  ∀ {C : ColumnDescent.Context M} {x y b s}, C.V (fun _ => X) → C.V x → C.V y → C.Tm b →
    C.V s → Univ C d (fun z => K.evidence X d (x z) (y z) (b z) (s z))

theorem ratedWins (r : K.Rated X d) {x y b}
    (t : C.V (fun _ => X)) (u : C.V x) (v : C.V y) (k : C.Tm b) :
    Exist C (d+1) (fun z => K.wins X d (x z) (y z) (b z)) := by
  unfold wins
  apply Proj.set
  exact (r (valueExt t) (valueExt u) (valueExt v) (termExt k) (newest _)).turn

theorem ratedValue (hm : Theory.Models M (theory n)) (r : K.Rated X d) {x y b w}
    (t : C.V (fun _ => X)) (u : C.V x) (v : C.V y) (k : C.Tm b) (s : C.V w) :
    Univ C (d+1) (fun z => K.qualifies X d (x z) (y z) (b z) (w z)) := by
  unfold qualifies
  apply Proj.both (Proj.ar (scriptAr _ t u v k s))
  apply Proj.neg (b:=false)
  apply Proj.num hm
  apply Proj.both (Proj.ar (issueAr _ k.wk s.wk (ColumnDescent.Context.Tm.last _)))
  exact ratedWins r t.wk s.wk s.wk (ColumnDescent.Context.Tm.last _)

theorem rating (hm : Theory.Models M (theory n)) (h : K.Readable X) (d : Nat) :
    K.Rated X d := by
  induction d with
  | zero => exact fun t u v k s => Proj.ar (scriptAr 1 t u v k s)
  | succ d ih =>
    intro C x y b s t u v k p
    refine ((h.check t p).up (Nat.succ_pos d)).both
      (ratedValue hm ih t u v k (h.value p))

#print axioms rating
end Catalogue

end BMSBounds.Ramified

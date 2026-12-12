import Ramified.Rich

/-! One set witness per positive test, with fixed coordinate projections. -/

namespace BMSBounds.Ramified
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open RelativeChains (Cert bitAt assignment tests normal reply certAr bitAr assignmentAr)
open ColumnDescent (ArithmeticMatrix Matrix)

def pack (v F D G E : Bits M) := mix v (mix F (mix D (mix G E)))
def readF (w : Bits M) := fst (snd w)
def readD (w : Bits M) := fst (snd (snd w))
def readG (w : Bits M) := fst (snd (snd (snd w)))
def readE (w : Bits M) := snd (snd (snd (snd w)))

def checkBody (X p w : Bits M) (u : Num M) :=
  ∃ f g b, u=pair (pair f g) b ∧ Cert X p (fst w) (readF w) (readD w) f ∧
    Cert X p (fst w) (readG w) (readE w) g ∧ bitAt (readD w) b

def input (w : Bits M) (j i : Num M) := part (part (fst w) j) i

def marked (w : Bits M) (k u l j i e : Num M) :=
  below l k ∧ ∃ f g b, u=pair (pair f g) b ∧ bitAt (readE w) (assignment b l j i e)

abbrev Test (M : Structure.{0,0,0,0} sig) := Num M → Num M → Bits M → Prop

def challenge (t : Test M) (w : Bits M) (k u : Num M) :=
  ∃ l j i e, marked w k u l j i e ∧ t l e (input w j i)

def accept (X : Bits M) (t : Test M) (k u : Num M) (p w : Bits M) :=
  checkBody X p w u ∧ ¬challenge t w k u

def probe (X : Bits M) (A : Domain M) : Nat → Test M
  | 0 => fun _ _ _ => False
  | d+1 => fun k u p => below k (number M (d+1)) ∧
      ∃ w, A w ∧ accept X (probe X A d) k u p w

variable {A B : Domain M} {X w p : Bits M} {d h : Nat} {k u : Num M}

theorem challenge_iff (hm : Theory.Models M (theory n)) (w : Bits M) (k f g b : Num M) :
    challenge (tests X d A) w k (pair (pair f g) b) ↔
    reply X d A k b (readE w) (fst w) := by
  constructor
  · rintro ⟨l,j,i,e,⟨lt,f',g',b',eq,mark⟩,r⟩
    obtain ⟨q,rfl⟩ := FragmentPairing.injective hm eq
    exact ⟨l,j,i,e,⟨lt,mark⟩,r⟩
  · rintro ⟨l,j,i,e,⟨lt,mark⟩,r⟩
    exact ⟨l,j,i,e,⟨lt,f,g,b,rfl,mark⟩,r⟩

theorem probe_tests (hm : Theory.Models M (theory n)) (r : Rich X A) (d : Nat) :
    probe X A d = tests X d A := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext k u p
    apply propext
    rw [normal hm,probe,ih]
    constructor
    · rintro ⟨lt,w,aw,⟨f,g,b,rfl,e⟩,no⟩
      have proj := fun {x} (a : A x) => r.project hm a (number M 1)
      have proj₀ := fun {x} (a : A x) => r.project hm a (number M 0)
      exact ⟨_,_,_,⟨lt,rfl⟩,fst w,proj₀ aw,readF w,proj₀ (proj aw),readD w,proj₀ (proj (proj aw)),
        readG w,proj₀ (proj (proj (proj aw))),readE w,proj (proj (proj (proj aw))),e,
        fun a => no ((challenge_iff hm w k f g b).mpr a)⟩
    · rintro ⟨f,g,b,⟨lt,rfl⟩,v,av,F,aF,D,aD,G,aG,E,aE,e,no⟩
      refine ⟨lt,pack v F D G E,r.join av (r.join aF (r.join aD (r.join aG aE))),
        ⟨f,g,b,rfl,?_⟩,?_⟩
      · simp only [readF,readD,readG,readE,pack,fst_mix hm,snd_mix hm]; exact e
      · rw [challenge_iff hm]
        simp only [readE,pack,fst_mix hm,snd_mix hm]
        exact no

theorem checkBodyAr {C : ColumnDescent.Context M} {x p w u} (r : C.V x) (s : C.V p)
    (t : C.V w) (l : C.Tm u) :
    C.Ar (fun z => checkBody (x z) (p z) (w z) (u z)) := by
  unfold checkBody readF readD readG readE fst snd
  repeat' with_reducible (first | apply certAr | apply bitAr | col_atom)

theorem markedAr {C : ColumnDescent.Context M} {w k u l j i e} (m : C.V w)
    (a : C.Tm k) (b : C.Tm u) (c : C.Tm l) (d : C.Tm j) (f : C.Tm i) (g : C.Tm e) :
    C.Ar (fun z => marked (w z) (k z) (u z) (l z) (j z) (i z) (e z)) := by
  unfold marked readE snd
  repeat' with_reducible (first | apply bitAr | apply assignmentAr | col_atom)

theorem inputV {C : ColumnDescent.Context M} {w j i}
    (r : C.V w) (s : C.Tm j) (t : C.Tm i) :
    C.V (fun z => input (w z) (j z) (i z)) :=
  ((r.part (ColumnDescent.Context.Tm.number C 0)).part s).part t

theorem Rich.firstLevel (h : Rich X A) (ap : A p) :
    probe X A 1 k u p ↔ probe X Present 1 k u p := by
  constructor
  · rintro ⟨lt,w,m,b,no⟩
    exact ⟨lt,w,h.real m,b,no⟩
  · rintro ⟨lt,w,m,b,_⟩
    let F : Matrix M := fun u p w => checkBody X p w u
    have ar : ArithmeticMatrix X F := fun x l s t => checkBodyAr x s t l
    obtain ⟨z,az,e⟩ := h.choose ap ar u ⟨w,m,b⟩
    exact ⟨lt,z,az,e,fun ⟨_,_,_,_,_,f⟩ => f⟩

#print axioms probe_tests
#print axioms Rich.firstLevel

end BMSBounds.Ramified

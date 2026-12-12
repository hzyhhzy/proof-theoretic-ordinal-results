import ColumnDescent.Family

/-! Simultaneous reflection of internally finite blocks. The two uses
of formula naming are at different endpoints with the *same* test
index and lower tuple. No induction on a standard tuple length is used. -/

namespace BMSBounds.ColumnDescent
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below)
open CertifiedPresentation (Rel Holds canonical)
open CertifiedPresentation.Raw (candidate tables checker)
open OrdinalChart (Code)
open FormalEndpoint (number)
open CertificateRank (Rep)
variable {M : Structure.{0,0,0,0} sig}
open CodedLabelSequences
open GraphRow (Tuple TupleBelow EntryValue)
open DiagramFormula (historyEntry)


namespace Family
variable {h n : Nat} (A : Family M h)

private theorem unique {w f i x y : Num M} (g : Tuple w f) (iw : below i w)
    (u : EntryValue f i x) (v : EntryValue f i y) : x = y := by
  obtain ⟨_,_,eq⟩ := g i iw
  exact (eq x u).trans (eq y v).symm

theorem reflect (hm : Theory.Models M (theory (n+1))) (names : A.Names) :
    ReflectsLabelBlocks A.W A.E := by
  intro k a b w z f g bf edge low high starts
  obtain ⟨kh,ab,down⟩ := (A.reads k a b bf).mp edge
  have af := ab.1
  obtain ⟨p,pa,lower⟩ := pack hm (A.atPoint a) (A.append a af) w f low.1
    (fun i hi x fx => (A.labels a af x).mpr (low.2 i hi x fx))
  have pb := A.projects ab p pa
  have front (i) (hi : below i w) (x) :
      (A.atPoint b).entry p i x ↔ EntryValue f i x :=
    (A.agrees ab p pa i x).symm.trans (lower i hi x)
  obtain ⟨q,qb,upper⟩ := pack hm (A.atPoint b) (A.append b bf) z g high.1
    (fun j hj y gy => (A.labels b bf y).mpr (high.2 j hj y gy))
  obtain ⟨e,he⟩ := names k kh w z b f g low.1 high.1
  have atB : A.Query (A.mask b f g) k w z b p := by
    refine ⟨q,qb,⟨?_,?_,?_,?_,?_⟩,?_⟩
    · intro j hj
      obtain ⟨y,gy,eq⟩ := high.1 j hj
      exact ⟨y,(upper j hj y).mpr gy,fun x ex => eq x ((upper j hj x).mp ex)⟩
    · intro j hj y ey
      exact (A.labels b bf y).mpr (high.2 j hj y ((upper j hj y).mp ey))
    · intro i hi x ex j hj y ey
      have xa := low.2 i hi x ((front i hi x).mp ex)
      rcases starts j hj y ((upper j hj y).mp ey) with lt | rfl
      · exact A.trans xa lt
      · exact xa
    · rintro i hi x ex j hj y ey l _ ⟨x',y',fx,gy,row⟩
      obtain rfl := unique low.1 hi ((front i hi x).mp ex) fx
      obtain rfl := unique high.1 hj ((upper j hj y).mp ey) gy
      exact row
    · intro i hi x ex j hj y ey
      have ux {x' : Num M} := unique (y := x') high.1 hi ((upper i hi x).mp ex)
      have uy {y' : Num M} := unique (y := y') high.1 hj ((upper j hj y).mp ey)
      constructor
      · rintro ⟨x',y',gx,gy,lt⟩
        obtain rfl := ux gx
        obtain rfl := uy gy
        exact lt
      · rintro l _ ⟨x',y',gx,gy,row⟩
        obtain rfl := ux gx
        obtain rfl := uy gy
        exact row
    · rintro j hj y ey l _ ⟨y',gy,row⟩
      obtain rfl := unique high.1 hj ((upper j hj y).mp ey) gy
      exact row
  obtain ⟨v,_,atoms,up⟩ :=
    (he a af p pa).mp (down e p pa ((he b bf p pb).mpr atB))
  obtain ⟨image,tot,decoded⟩ := unpack hm (A.atPoint a) v z atoms.total
  have small (j) (hj : below j z) (y) (gy : EntryValue g j y) (l x)
      (r : historyEntry A.E l x y) : below l (number M h) :=
    ((A.reads l x y (high.2 j hj y gy).1).mp r).1
  refine ⟨image,⟨tot,?_⟩,?_,?_,?_,?_⟩
  · intro j hj y ey
    exact (A.labels a af y).mp (atoms.eligible j hj y ((decoded j hj y).mp ey))
  · intro i hi x fx j hj y ey
    exact atoms.earlier i hi x ((lower i hi x).mpr fx) j hj y ((decoded j hj y).mp ey)
  · intro i hi x fx j hj y gy y' ey l r
    exact atoms.into i hi x ((lower i hi x).mpr fx) j hj y' ((decoded j hj y').mp ey)
      l (small j hj y gy l x r) ⟨x,y,fx,gy,r⟩
  · intro j hj y gy y' ey i hi x gx x' ex
    have ins := atoms.inside j hj y' ((decoded j hj y').mp ey)
      i hi x' ((decoded i hi x').mp ex)
    exact ⟨fun lt => ins.1 ⟨y,x,gy,gx,lt⟩,fun l r =>
      ins.2 l (small i hi x gx l y r) ⟨y,x,gy,gx,r⟩⟩
  · intro j hj y gy y' ey l lk r
    exact up j hj y' ((decoded j hj y').mp ey) l lk ⟨y,gy,r⟩

def space (hm : Theory.Models M (theory (n+1))) (names : A.Names) {t : Nat}
    (C : A.Chain t) : Space M h t where
  W := A.W
  E := A.E
  trans := A.trans
  rows := A.positive
  reflect := A.reflect hm names
  b := C.cap
  ys := C.ys
  bf := C.capIn
  bounded := C.bounded
  inc := C.chain
  links := A.clique C

#print axioms reflect
end Family
end BMSBounds.ColumnDescent

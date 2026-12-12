import Forest.Boundary

/-! The root introduction lemma. The family obtained by allowing all
headers at a is a column of the next model and is inductive on a.
No model is asked for its own code. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (eligible Closed)
variable {M : Structure.{0,0,0,0} sig} {n h : Nat}

variable {X : Real M} {D : Ops M} [Readable D] {P : Calls M} {L : Language (bits X) h}
  {u a : Bits M} {d p f m q t g z : Num M} {K : Family M} (E : System D L P)
variable {v : Num M} {y : Bits M}

def belowRoot (P : Calls M) (a : Bits M) : Family M :=
  fun m p g => ∀ d, m = succ d → P a d p g

include E

/-- The closure premise remains applicable when insertion has also
occurred in the smaller context below the root. -/
theorem addRoot (pa : Present a) (c : Boundary L a d p y v) (fg : Fits D L y d v f a)
    (vg : D.valid (succ d) g)
    (ready : Ready D L P a (belowRoot P a) (succ d) p g) :
    W D L P a y d v (D.node d f g) := by
  have hm := E.model
  have maps := E.laws.maps
  have ay := c.inside hm
  by_cases emp : g = D.nil
  · rw [emp]
    exact W.singleton E pa c.big.1 ay fg
  apply W.closed E a y _ _ _ (c.small hm) (E.laws.hor.node vg)
  rintro m q t _ sq along rfl z mv
  obtain ⟨w,sw,tip,cut,eq⟩ := sq.up hm (pa.project hm ay) pa c.big.1 ay
  have large := c.cut.liftAlong hm c.tip eq along maps
  have c' : Boundary L a m w y q := ⟨sw,tip,cut⟩
  obtain ⟨e,change,edges⟩ := maps.node along.1 fg.scoped vg
  rw [change] at mv
  have b := maps.extend along.1
  exact c'.under E pa (Fits.rename E fg along edges) (maps.valid b vg)
    (maps.nonempty b vg emp) (fun r step => ready _ _ t _ sw large rfl r step m rfl) mv

theorem belowRoot_inductive (pa : Present a) :
    InductiveOn D L P a (belowRoot P a) := by
  rintro _ p g s vg ready d rfl
  apply (E.sol a pa s.1 _ _ _).mpr
  rintro m q t _ sq along rfl v cut f fit _ rfl
  have bound : Boundary L a m q (label a (succ m) q m) v := ⟨sq,rfl,cut⟩
  apply addRoot E pa bound fit (E.laws.maps.valid along.1 vg)
  intro l w b y sw ext eq z step
  obtain ⟨j,comp,move⟩ := Along.comp E.laws.maps along ext
  exact ready _ _ j y sw comp ((move _).trans eq) z step

omit [Readable D] in
theorem belowRoot_named (pu : Present u) (gu : L.good u) (ua : owns u a) :
    Named u (belowRoot P a) := by
  apply collect E.model pu (E.knows gu) a a ua ua (fun y _ => belowRoot P y)
  intro C b _ m p f x v _ i j k
  unfold belowRoot
  have pc : CallsAr (bits X) P := E.ar
  unfold CallsAr at pc
  repeat' with_reducible (first | apply pc | frame_atom)

theorem root (pu : Present u) (gu : L.good u) (ua : owns u a)
    (c : Boundary L a d p y v) (fit : Fits D L y d v f a)
    (tree : W D L P u a (succ d) p g) :
    W D L P a y d v (D.node d f g) := by
  have pa := pu.project E.model ua
  have fam := W.test E c.big tree (belowRoot_named E pu gu ua) (belowRoot_inductive E pa)
  exact c.fill E pa fit (fam d rfl)

#print axioms root

end BMSBounds.Forest

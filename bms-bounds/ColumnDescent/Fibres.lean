import ColumnDescent.Request

/-! Transport of arithmetic tests between the real formulation and the
numerically indexed fibres used by the certificate checker. -/

namespace BMSBounds.ColumnDescent
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
variable {M : Structure.{0,0,0,0} sig}
open Context (Ar Tm V)
open OrdinalChart (Code)
open DiagramFormula (historyEntry)
open CodedLabelSequences (Level Appends)
variable {X U : Real M} {h n : Nat} {L : Language (bits X) h}
open GraphRow (Tuple EntryValue)
open FragmentTests (ReadsTable)
open Family (Mask)

namespace Book
variable (B : Book L U) (hm : Theory.Models M (theory n))

include hm in
theorem atIndex {a p} (fa : member a B.W.field) (pa : member p (B.atLevel a).objects)
    (i : Num M) : ∃ y, (B.atLevel a).entry p i y ∧ ∀ x, (B.atLevel a).entry p i x → x=y := by
  have got := L.project (B.good fa) (B.has pa) i
  obtain ⟨y,ya,eq⟩ := B.object hm got
  have fy := ((B.objects _ _).mp ya).1
  refine ⟨y,(B.entry _ _ _ _).mpr ⟨fy,eq⟩,fun x ex => ?_⟩
  obtain ⟨fx,ex'⟩ := (B.entry _ _ _ _).mp ex
  exact uniqueIndex hm fx fy (ex'.trans eq.symm)

theorem read {a p i x} (e : (B.atLevel a).entry p i x) :
    valAt U x = part (valAt U p) i := ((B.entry _ _ _ _).mp e).2

theorem eligible {a p i x} (fa : member a B.W.field) (pa : member p (B.atLevel a).objects)
    (e : (B.atLevel a).entry p i x) :
    member x (B.atLevel a).labels ↔ L.good (part (valAt U p) i) := by
  obtain ⟨first,eq⟩ := (B.entry _ _ _ _).mp e
  rw [B.labels,Node,eq]
  exact ⟨fun d => d.1.2,fun g => ⟨⟨first,g⟩,L.project (B.good fa) (B.has pa) _⟩⟩

theorem lt {a p q i j x y} (u : (B.atLevel a).entry p i x) (v : (B.atLevel a).entry q j y) :
    B.W.lt x y ↔ L.ordinary (part (valAt U p) i) (part (valAt U q) j) := by
  obtain ⟨fx,ex⟩ := (B.entry _ _ _ _).mp u
  obtain ⟨fy,ey⟩ := (B.entry _ _ _ _).mp v
  rw [Code.lt,B.field,B.field,B.order,Node,Node,ex,ey]
  exact ⟨fun d => ⟨d.1.2,d.2.1.2,d.2.2⟩,fun d => ⟨⟨fx,d.1⟩,⟨fy,d.2.1⟩,d.2.2⟩⟩

theorem row {a p q i j x y} (u : (B.atLevel a).entry p i x) (v : (B.atLevel a).entry q j y) (l) :
    historyEntry B.E l x y ↔ L.coloured l (part (valAt U p) i) (part (valAt U q) j) := by
  obtain ⟨fx,ex⟩ := (B.entry _ _ _ _).mp u
  obtain ⟨fy,ey⟩ := (B.entry _ _ _ _).mp v
  rw [B.rows,Node,Node,ex,ey]
  exact ⟨fun d => ⟨d.1.2,d.2.1.2,d.2.2⟩,fun d => ⟨⟨fx,d.1⟩,⟨fy,d.2.1⟩,d.2.2⟩⟩

include hm in
theorem atoms {a p v m w z} (fa : member a B.W.field) (pa : member p (B.atLevel a).objects)
    (va : member v (B.atLevel a).objects) :
    (B.family hm).Atoms m w z a p v ↔ L.matrix m w z (valAt U p) (valAt U v) := by
  have front := B.atIndex hm fa pa
  have back := B.atIndex hm fa va
  constructor
  · intro atms
    refine ⟨?_,?_,?_⟩
    · intro j hj
      obtain ⟨y,ey,_⟩ := back j
      exact (B.eligible fa va ey).mp (atms.eligible j hj y ey)
    · intro i hi j hj
      obtain ⟨x,ex,_⟩ := front i
      obtain ⟨y,ey,_⟩ := back j
      exact ⟨(B.lt ex ey).mp (atms.earlier i hi x ex j hj y ey),fun l hl mark =>
        (B.row ex ey l).mp (atms.into i hi x ex j hj y ey l hl mark)⟩
    · intro i hi j hj
      obtain ⟨x,ex,_⟩ := back i
      obtain ⟨y,ey,_⟩ := back j
      have inner := atms.inside i hi x ex j hj y ey
      exact ⟨fun mark => (B.lt ex ey).mp (inner.1 mark),
        fun l hl mark => (B.row ex ey l).mp (inner.2 l hl mark)⟩
  · rintro ⟨good,into,inside⟩
    refine ⟨fun j _ => back j,?_,?_,?_,?_⟩
    · exact fun j hj _ ey => (B.eligible fa va ey).mpr (good j hj)
    · exact fun i hi _ ex j hj _ ey => (B.lt ex ey).mpr (into i hi j hj).1
    · exact fun i hi _ ex j hj _ ey l hl mark => (B.row ex ey l).mpr ((into i hi j hj).2 l hl mark)
    · intro i hi x ex j hj y ey
      exact ⟨fun mark => (B.lt ex ey).mpr ((inside i hi j hj).1 mark),
        fun l hl mark => (B.row ex ey l).mpr ((inside i hi j hj).2 l hl mark)⟩

include hm in
theorem query {a p k} (fa : member a B.W.field) (pa : member p (B.atLevel a).objects)
    (kh : below k (number M h)) (m : Mask M) (w z : Num M) :
    (B.family hm).Query m k w z a p ↔ L.ask m k w z (valAt U p) (valAt U a) := by
  constructor
  · rintro ⟨v,va,atms,up⟩
    refine ⟨valAt U v,B.has va,(B.atoms hm fa pa va).mp atms,?_⟩
    rintro l lk j i e ⟨hj,mark,no⟩ hit
    obtain ⟨y,ey,_⟩ := B.atIndex hm fa va j
    have row := ((B.rows l y a).mp (up j hj y ey l lk mark)).2.2
    rw [B.read ey] at row
    exact no (row.2.2 e i hit)
  · rintro ⟨V,aV,mat,excl⟩
    obtain ⟨v,va,rfl⟩ := B.object hm aV
    have atms := (B.atoms hm fa pa va).mpr mat
    refine ⟨v,va,atms,?_⟩
    intro j hj y ey l lk mark
    have ya := (B.label fa).mp (atms.eligible j hj y ey)
    refine (B.rows _ _ _).mpr ⟨(B.field _).mp ya.1,(B.field _).mp fa,
      FragmentPairing.below_trans hm lk kh,B.sub ya,?_⟩
    rw [B.read ey]
    exact fun e i hit => Classical.byContradiction (fun no =>
      excl l lk j i e ⟨hj,mark,no⟩ hit)

theorem names (hm : Theory.Models M (theory (n+1))) {R : Real M}
    (er : reader (bits X) = bits R) (r : ReadsTable R) : (B.family hm).Names := by
  intro k kh w z b f g _ _
  obtain ⟨u,v,y,s,matchFlags⟩ := encode hm er r (B.family hm) w z b f g
  obtain ⟨d,spec⟩ := L.request hm kh w z u v y s
  refine ⟨d,fun a fa p pa => ?_⟩
  have spec' := spec _ (present (a := a) hm U) (B.good fa) _ (B.has pa)
  refine spec'.trans ((B.query hm fa pa kh _ w z).symm.trans ?_)
  exact ⟨queryOfAgrees hm kh matchFlags,queryOfAgrees hm kh matchFlags.symm⟩

#print axioms names
end Book
end BMSBounds.ColumnDescent

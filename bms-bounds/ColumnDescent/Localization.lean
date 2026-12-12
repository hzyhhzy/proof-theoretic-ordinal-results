import ColumnDescent.Predicate

/-! Locality of the descent predicate. The numerical tuple of labels in
the outer checker is equivalent to a single column of a. This equivalence
is essential: the outer enumeration is unavailable as an inner parameter. -/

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
open CertifiedPresentation (Rel canonical at₂ at₂_read)
open CertifiedPresentation.Raw (candidate tables)
open CertificateSyntax (Mark)
open CertificateRank (Rep)
open CodedLabelSequences (pack unpack)

namespace Book
variable (B : Book L U) (hm : Theory.Models M (theory (n+1)))

theorem fits_iff {a w e p f} (fa : member a B.W.field) (pa : member p (B.atLevel a).objects)
    (total : Tuple w f) (code : ∀ i, below i w → ∀ x, EntryValue f i x ↔ (B.atLevel a).entry p i x) :
    L.fits w e (valAt U p) ↔ Rep B.W B.E (number M h) w e f a := by
  constructor
  · rintro ⟨valid,pairs⟩
    refine ⟨fa,total,?_,?_⟩
    · intro i hi x fx
      exact (B.label fa).mp ((B.eligible fa pa ((code i hi x).mp fx)).mpr (valid i hi))
    · intro i hi x fx j hj y fy
      have ix := (code i hi x).mp fx
      have jy := (code j hj y).mp fy
      exact ⟨fun ij => (B.lt ix jy).mpr ((pairs i hi j hj).1 ij),
        fun l hl mark => (B.row ix jy l).mpr ((pairs i hi j hj).2 l hl mark)⟩
  · intro r
    constructor
    · intro i hi
      obtain ⟨x,fx,_⟩ := total i hi
      exact (B.eligible fa pa ((code i hi x).mp fx)).mp ((B.label fa).mpr (r.bounded i hi x fx))
    · intro i hi j hj
      obtain ⟨x,fx,_⟩ := total i hi
      obtain ⟨y,fy,_⟩ := total j hj
      have ix := (code i hi x).mp fx
      have jy := (code j hj y).mp fy
      have facts := r.pairs i hi x fx j hj y fy
      exact ⟨fun ij => (B.lt ix jy).mp (facts.1 ij),
        fun l hl mark => (B.row ix jy l).mp (facts.2 l hl mark)⟩

include hm in
theorem localTuple {a} (fa : member a B.W.field) (w e : Num M) :
    (∃ f, Rep B.W B.E (number M h) w e f a) ↔ ∃ j, L.fits w e (part (valAt U a) j) := by
  constructor
  · rintro ⟨f,r⟩
    obtain ⟨p,pa,code⟩ := pack hm (B.atLevel a) (B.tupleExtension hm fa) w f r.total
      (fun i hi x fx => (B.label fa).mpr (r.bounded i hi x fx))
    obtain ⟨j,eq⟩ := B.has pa
    exact ⟨j,eq.symm ▸ (B.fits_iff fa pa r.total (fun i hi x => (code i hi x).symm)).mpr r⟩
  · rintro ⟨j,fit⟩
    obtain ⟨p,pa,eq⟩ := B.object hm (a := a) (v := part (valAt U a) j) ⟨j,rfl⟩
    obtain ⟨f,tot,code⟩ := unpack hm (B.atLevel a) p w (fun i _ => B.atIndex hm fa pa i)
    exact ⟨f,(B.fits_iff fa pa tot code).mp (eq.symm ▸ fit)⟩

/-- The evaluator uses the first test in the ambient label itself.
A separate choice of witnesses for truth values is unnecessary. -/
def evaluator (L : Language (bits X) h) (U : Real M) : Space.Evaluator M where
  has a y := y = a
  neg d i b a := L.test (zero M) (pair d i) (valAt U b) (valAt U a)

variable {P : Real M} {t : Nat} (ep : counter (bits X) = bits P)
  (names : (B.family hm).Names) (chain : (B.family hm).Chain t)

include ep in
theorem localHit {a} (fa : member a B.W.field) :
    ((B.family hm).space hm names chain).Hit P a ↔ L.danger (valAt U a) := by
  constructor
  · rintro ⟨x,xp,w,e,f,can,r⟩
    obtain ⟨j,fit⟩ := (B.localTuple hm fa w e).mp ⟨f,r⟩
    exact ⟨B.good fa,x,w,e,j,ep.symm ▸ (show bits P x from xp),can,fit⟩
  · rintro ⟨_,x,w,e,j,xp,can,fit⟩
    obtain ⟨f,r⟩ := (B.localTuple hm fa w e).mpr ⟨j,fit⟩
    rw [ep] at xp
    exact ⟨x,xp,w,e,f,can,r⟩

include ep in
theorem localProbe {a} (fa : member a B.W.field) (i : Num M) :
    ((B.family hm).space hm names chain).probe P (evaluator L U) i a ↔
      L.search i (valAt U a) := by
  constructor
  · rintro ⟨b,y,ba,hit,eq,asked⟩
    change y = a at eq
    subst y
    obtain ⟨j,eq⟩ := B.sub ba
    refine ⟨j,?_⟩
    rw [eq]
    exact ⟨(B.localHit hm ep names chain ba.1).mp hit,asked⟩
  · rintro ⟨j,hit,asked⟩
    obtain ⟨b,ba,eq⟩ := B.object hm (a := a) (v := part (valAt U a) j) ⟨j,rfl⟩
    rw [← eq] at hit asked
    have bb := (B.objects a b).mp ba
    have bf := (B.field _).mpr ⟨bb.1,hit.1⟩
    exact ⟨b,a,⟨bf,fa,(B.order _ _).mpr bb.2⟩,(B.localHit hm ep names chain bf).mpr hit,rfl,asked⟩

include ep in
theorem named (pos : below (zero M) (number M h)) :
    ((B.family hm).space hm names chain).Named P (evaluator L U) := by
  obtain ⟨d,eq⟩ := L.nameSearch pos
  refine ⟨d,fun a b ba i => ?_⟩
  have test := eq i _ _ (present hm U) (B.good ba.2.1) (B.sub ba)
  have e := test.trans (not_congr (B.localProbe hm ep names chain ba.1 i).symm)
  exact ⟨fun ⟨y,ya,u⟩ => e.mp (by change y = a at ya; subst y; exact u),
    fun no => ⟨a,rfl,e.mpr no⟩⟩

#print axioms named
end Book
end BMSBounds.ColumnDescent

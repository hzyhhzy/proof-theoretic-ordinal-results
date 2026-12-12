import ColumnDescent.Index

/-! From real columns to the numerical family used in block reflection. -/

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

namespace Book
variable (B : Book L U) (hm : Theory.Models M (theory n))

theorem label {a p} (fa : member a B.W.field) :
    member p (B.atLevel a).labels ↔ B.W.lt p a := by
  rw [B.labels]
  exact ⟨fun ⟨node,sub⟩ => ⟨(B.field _).mpr node,fa,(B.order _ _).mpr sub⟩,
    fun lt => ⟨(B.field _).mp lt.1,B.sub lt⟩⟩

theorem contains {a p} (lt : B.W.lt p a) : member p (B.atLevel a).objects :=
  (B.objects _ _).mpr ⟨((B.field _).mp lt.1).1,B.sub lt⟩

theorem has {a p} (pa : member p (B.atLevel a).objects) : owns (valAt U a) (valAt U p) :=
  ((B.objects _ _).mp pa).2

include hm in
theorem tupleExtension {a} (fa : member a B.W.field) : Appends (B.atLevel a) := by
  have ga := B.good fa
  constructor
  · obtain ⟨p,hp,_⟩ := B.object hm (L.contains ga)
    exact ⟨p,hp⟩
  · intro q i x oq lx
    have old := (B.labels a x).mp lx
    obtain ⟨v,av,prev,last⟩ := L.append ga (B.has oq) old.2 i
    obtain ⟨p,hp,rfl⟩ := B.object hm av
    refine ⟨p,hp,?_,?_⟩
    · intro j hj z
      rw [B.entry,B.entry,prev j hj]
    · intro z
      rw [B.entry,last]
      exact ⟨fun ⟨fz,eq⟩ => uniqueIndex hm fz old.1.1 eq, by
        rintro rfl
        exact ⟨old.1.1,rfl⟩⟩

include hm in
theorem evaluate {k a b} (bf : member b B.W.field) :
    historyEntry B.E k a b ↔ below k (number M h) ∧ B.W.lt a b ∧
      ∀ e p, member p (B.atLevel a).objects →
        L.test k e (valAt U p) (valAt U b) → L.test k e (valAt U p) (valAt U a) := by
  rw [B.rows]
  constructor
  · rintro ⟨na,_,hk,ab,down⟩
    refine ⟨hk,⟨(B.field _).mpr na,bf,(B.order _ _).mpr ab⟩,?_⟩
    intro e p pa
    obtain ⟨i,eq⟩ := B.has pa
    rw [← eq]
    exact down e i
  · rintro ⟨hk,ab,down⟩
    refine ⟨(B.field _).mp ab.1,(B.field _).mp bf,hk,B.sub ab,?_⟩
    intro e i
    obtain ⟨p,pa,eq⟩ := B.object hm (a := a) (v := part (valAt U a) i) ⟨i,rfl⟩
    rw [← eq]
    exact down e p pa

def family (hm : Theory.Models M (theory n)) : Family M h where
  W := B.W
  E := B.E
  atPoint := B.atLevel
  test k e p a := L.test k e (valAt U p) (valAt U a)
  labels _ fa _ := B.label fa
  includes := B.contains
  projects := by
    intro a b ab p pa
    exact (B.objects _ _).mpr ⟨((B.objects _ _).mp pa).1,
      L.down (B.good ab.2.1) (B.has pa) (B.sub ab)⟩
  inside := fun fx fa pa => ⟨fx,fa,(B.order _ _).mpr (B.has pa)⟩
  append _ := B.tupleExtension hm
  agrees := fun {_ _} _ p _ i x => (B.entry _ p i x).trans (B.entry _ p i x).symm
  reads _ _ _ := B.evaluate hm

include hm in
/-- Reserve the last of the inner models for the cap. The ambient
enumeration U is one model further out. -/
theorem chain {t : Nat} (A : L.Chain U (t+1)) :
    Nonempty ((B.family hm).Chain t) := by
  choose f first val using fun i => indexOf hm (A.inside i)
  have valid (i) : member (f i) B.W.field :=
    (B.field _).mpr ⟨first i,(val i).symm ▸ A.valid i⟩
  have inc (i j) (lt : i < j) : B.W.lt (f i) (f j) :=
    ⟨valid i,valid j,(B.order _ _).mpr (by rw [val,val]; exact A.nested i j lt)⟩
  let last := Fin.last (t+1)
  have lt (i : Fin (t+1)) : i.castSucc < last := Fin.castSucc_lt_last _
  refine ⟨⟨f last,fun i => f i.castSucc,valid last,
    fun i => inc _ _ (lt i),fun i j ij => inc _ _ (Fin.castSucc_lt_castSucc_iff.mpr ij),?_⟩⟩
  intro i k kh e p pi
  have pp : owns (A.level i.castSucc) (valAt U p) := (val i.castSucc) ▸ B.has pi
  have pl := L.down (A.valid last) pp (A.nested _ _ (lt i))
  change L.test _ _ _ (valAt U (f i.castSucc)) ↔ L.test _ _ _ (valAt U (f last))
  rw [val,val]
  exact (A.correct _ k kh e _ pp).trans (A.correct _ k kh e _ pl).symm

#print axioms chain
end Book
end BMSBounds.ColumnDescent

import Fragment

/-! The certificate rules only need positive row facts. In particular
their runtime does not require a row to contain every pair satisfying a
recursive definition. -/
namespace BMSBounds
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column zero succ below)
open DiagramFormula (historyEntry)
open CertificateSyntax (Req Smaller fact ready)
variable {M : Structure.{0,0,0,0} sig}

structure PositiveRows (W : OrdinalChart.Code M) (E : Real M) : Prop where
  oriented : ∀ {k a b : Num M}, member b W.field → historyEntry E k a b → W.lt a b
  transitive : ∀ {k a b c : Num M}, member b W.field → member c W.field → historyEntry E k a b →
    historyEntry E k b c → historyEntry E k a c

theorem PositiveRows.ofCanonical {W : OrdinalChart.Code M} (wo : OrdinalChart.IsWellOrder W) {o E : Real M}
    {height : Num M} (ord : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y)
    (rows : DiagramRecursion.RowsOn W height o E) : PositiveRows W E :=
  ⟨fun bf e => ((SegmentRows.reflection wo ord rows bf).mp e).1,
    fun bf cf => SegmentRows.transitive wo ord rows bf cf⟩

/-- Reflect a block above its pivot below that pivot, retaining a lower
prefix. Both words and both widths are internal to the Henkin model. -/
def ReflectsLabelBlocks (W : OrdinalChart.Code M) (E : Real M) :=
  ∀ {k a b w z f g : Num M}, member b W.field → historyEntry E k a b →
    GraphRow.TupleBelow W.lt w f a → GraphRow.TupleBelow W.lt z g b →
    (∀ j, below j z → ∀ y, GraphRow.EntryValue g j y → W.lt a y ∨ a=y) →
    ∃ v, ReflectionBlock.Witness W E k a b w z f g v

structure PositiveState (M : Structure.{0,0,0,0} sig) where
  W : OrdinalChart.Code M
  E : Real M
  D : Real M
  h : Num M
  w : Num M
  bits : Num M
  f : Num M
  b : Num M
  trans : ∀ {x y z}, W.lt x y → W.lt y z → W.lt x z
  positive : PositiveRows W E
  rep : CertificateRank.Rep W E h w bits f b
  fixed : ∀ x y, column D x y ↔ CertificateValuation.Raw W E w f b x y D

namespace PositiveState

/-- A canonical state forgets its row recursion while preserving all
quantities and its numerical valuation literally. -/
def ofCanonical (st : CertificateRuntime.State M) : PositiveState M :=
  ⟨st.W,st.E,st.D,st.h,st.w,st.bits,st.f,st.b,st.wo.trans,PositiveRows.ofCanonical st.wo st.ord st.rows,st.rep,st.fixed⟩

instance : Coe (CertificateRuntime.State M) (PositiveState M) := ⟨ofCanonical⟩

def Meaning (st : PositiveState M) (s x y : Num M) :=
  st.W.lt x y ∧ (s=zero M ∨ ∃ k, s=succ k ∧ historyEntry st.E k x y)

def GoodFact (st : PositiveState M) (s x y : Num M) :=
  ∃ u v, column st.D x u ∧ column st.D y v ∧ st.Meaning s u v

def GoodReady (st : PositiveState M) (r : Req (M := M)) :=
  Smaller r ∧ ∃ v, CertificateValuation.Chosen st.W st.E st.D r v

def TrueItem (st : PositiveState M) (i : Num M) :=
  (∃ s x y, i=fact s x y ∧ st.GoodFact s x y) ∨ ∃ r, i=ready r ∧ st.GoodReady r

end PositiveState
end BMSBounds

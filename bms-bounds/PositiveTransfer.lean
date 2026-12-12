import FragmentPairing
import FragmentRules
import FragmentValuation

/-! An accepted numerical certificate transfers the entire bounded
representation to a strictly smaller point in the same chart. -/
namespace BMSBounds.PositiveTransfer
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real below column member zero succ)
open DiagramFormula (historyEntry)
open GraphRow (EntryValue)
open CertificateSyntax (Seen Trace Accepted Conclusion fact Beta)
variable {M : Structure.{0,0,0,0} sig} {level : Nat}

theorem traceSound (hM : Theory.Models M (theory (level+1))) (st : PositiveState M)
    (reflect : FragmentLifts.ReflectsBlocks st) {n p : Num M}
    (trace : Trace st.h st.w st.bits n p) : ∀ item, Seen p n item → st.TrueItem item := by
  obtain ⟨G,g⟩ := FragmentRuntime.truthSet st hM (FragmentPairing.facts hM).2
  have all := FragmentTrace.traceInduction hM G trace (fun _ v previous rule =>
    (g v).mpr (FragmentRules.ruleSound hM (FragmentPairing.facts hM) st reflect (fun x px => (g x).mp (previous x px)) rule))
  exact fun v ok => (g v).mp (all v ok)

theorem acceptedSound (hM : Theory.Models M (theory (level+1))) (st : PositiveState M)
    (reflect : FragmentLifts.ReflectsBlocks st) {w' bits' : Num M}
    (ok : Accepted st.h st.w st.bits w' bits') :
    ∃ d g, st.W.lt d st.b ∧ CertificateRank.Rep st.W st.E st.h w' bits' g d := by
  obtain ⟨n,p,labels,b,trace,last⟩ := ok
  have good (s x y : Num M) (line : Seen p n (fact s x y)) :=
    (FragmentRuntime.fact_iff st hM (FragmentPairing.facts hM) s x y).mp (traceSound hM st reflect trace _ line)
  obtain ⟨d,b₀,bd,zeroAt,smaller⟩ := good _ _ _ last.decrease
  obtain rfl := FragmentRuntime.unique st hM (FragmentPairing.facts hM) (FragmentRuntime.baseVal st) zeroAt
  have has (i x : Num M) (iw : below i w') (lx : Beta labels i x) : ∃ X, column st.D x X := by
    obtain ⟨X,_,dx,_,_⟩ := good _ _ _ (last.bounded i x iw lx)
    exact ⟨X,dx⟩
  obtain ⟨g,lift⟩ := FragmentLifts.liftWord hM (FragmentPairing.facts hM) st last.total has
  refine ⟨d,g,smaller.1,smaller.1.1,lift.1,?_,?_⟩
  · intro i iw X gx
    obtain ⟨x,lx,_⟩ := last.total i iw
    exact (FragmentRules.actual st hM (FragmentPairing.facts hM) (good _ _ _ (last.bounded i x iw lx)) ((lift.2 i x iw lx X).mp gx) bd).1
  · intro i iw X gx j jw Y gy
    obtain ⟨x,lx,_⟩ := last.total i iw
    obtain ⟨y,ly,_⟩ := last.total j jw
    have lines := last.pairs i j x y iw jw lx ly
    have meaning s (line : Seen p n (fact s x y)) := FragmentRules.actual st hM (FragmentPairing.facts hM) (good s x y line)
      ((lift.2 i x iw lx X).mp gx) ((lift.2 j y jw ly Y).mp gy)
    exact ⟨fun ij => (meaning _ (lines.1 ij)).1,
      fun k kh edge => FragmentRules.rowOf st hM (meaning _ (lines.2 k kh edge))⟩

/-- Local decrease without supplying an interpretation of certificate labels.
The valuation of every symbolic address is constructed in the given model. -/
theorem transferTransitive (hM : Theory.Models M (theory (level+1))) {W : OrdinalChart.Code M}
    (trans : ∀ {x y z}, W.lt x y → W.lt y z → W.lt x z)
    {E : Real M} {h w bits f b w' bits' : Num M}
    (rows : PositiveRows W E) (reflect : ReflectsLabelBlocks W E)
    (rep : CertificateRank.Rep W E h w bits f b) (ok : Accepted h w bits w' bits') :
    ∃ d g, W.lt d b ∧ CertificateRank.Rep W E h w' bits' g d := by
  obtain ⟨D,fixed⟩ := FragmentValuation.valuation hM (FragmentPairing.facts hM).2 W E w f b
  let st : PositiveState M := ⟨W,E,D,h,w,bits,f,b,trans,rows,rep,fixed⟩
  exact acceptedSound hM st reflect ok

/-- Recover the original interface for well-ordered charts. -/
theorem transfer (hM : Theory.Models M (theory (level+1))) {W : OrdinalChart.Code M} (wo : OrdinalChart.IsWellOrder W)
    {E : Real M} {h w bits f b w' bits' : Num M}
    (rows : PositiveRows W E) (reflect : ReflectsLabelBlocks W E)
    (rep : CertificateRank.Rep W E h w bits f b) (ok : Accepted h w bits w' bits') :
    ∃ d g, W.lt d b ∧ CertificateRank.Rep W E h w' bits' g d :=
  transferTransitive hM wo.trans rows reflect rep ok

/-- One chart and one standard finite clique initialize every forward mask
of this width, while transfer handles all internally accepted descendants. -/
theorem fixedWidthChart (hM : Theory.Models M (theory (level+1))) {h t : Nat}
    {W : OrdinalChart.Code M} (wo : OrdinalChart.IsWellOrder W) {E : Real M} {b : Num M}
    (rows : PositiveRows W E) (reflect : ReflectsLabelBlocks W E)
    (ys : Fin (t+1) → Num M) (bf : member b W.field) (bounded : ∀ i, W.lt (ys i) b)
    (inc : ∀ i j, i<j → W.lt (ys i) (ys j))
    (clique : ∀ k, below k (FormalEndpoint.number M h) → ∀ i j, i<j → historyEntry E k (ys i) (ys j)) :
    FixedWidthDiagramChart h t M := by
  obtain ⟨D,rank⟩ := FragmentTests.rankGraph hM (FragmentPairing.facts hM).2 W E (FormalEndpoint.number M h)
  obtain ⟨f,seed⟩ := FiniteLabels.seed hM (FragmentPairing.facts hM).2 W E _ _ ys b bf bounded inc clique
  refine ⟨W,D,wo,?_,?_⟩
  · intro e fw
    exact ⟨b,bf,(rank _ _).mpr ⟨_,e,f,rfl,seed e fw⟩⟩
  · intro x a _ xa y checked
    obtain ⟨w,e,g,rfl,rep⟩ := (rank x a).mp xa
    obtain ⟨w',e',u,v,rfl,eq,accepted⟩ := (CertifiedPresentation.Raw.checker_read h y _).mp checked
    obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hM eq
    obtain ⟨c,f',lt,rep'⟩ := transfer hM wo rows reflect rep accepted
    exact ⟨c,lt,(rank _ _).mpr ⟨u,v,f',rfl,rep'⟩⟩

/-- The geometric obligation at one diagonal. Each standard length may
use different coded sets and a different ordered field. -/
def Seed (h t : Nat) (M : Structure.{0,0,0,0} sig) :=
  ∃ (W : OrdinalChart.Code M) (E : Real M) (b : Num M) (ys : Fin (t+1) → Num M),
    OrdinalChart.IsWellOrder W ∧ PositiveRows W E ∧ ReflectsLabelBlocks W E ∧
    member b W.field ∧ (∀ i, W.lt (ys i) b) ∧ (∀ i j, i<j → W.lt (ys i) (ys j)) ∧
    ∀ k, below k (FormalEndpoint.number M h) → ∀ i j, i<j → historyEntry E k (ys i) (ys j)

theorem rowLimit_le_pto {h : Nat} (supply : ∀ t (M : Structure.{0,0,0,0} sig),
    Theory.Models M (theory (level+1)) → Seed h t M) : rowLimit h ≤ pto (level+1) := by
  apply rowLimit_le_pto_of_fixedWidthDiagramCharts
  intro t M hM
  obtain ⟨W,E,b,ys,wo,rows,reflect,bf,bounded,inc,clique⟩ := supply t M hM
  exact fixedWidthChart hM wo rows reflect ys bf bounded inc clique

#print axioms fixedWidthChart
#print axioms rowLimit_le_pto
end BMSBounds.PositiveTransfer

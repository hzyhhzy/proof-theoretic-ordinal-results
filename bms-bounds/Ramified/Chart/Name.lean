import Ramified.Chart.Normal

/-! The real naming an entry consists of a normal frame and a singleton for its top column. -/

namespace BMSBounds.Ramified.Chart
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V parameters)
open RelativeChains (graph Graph Domain someIn graphAr extend newest termExt valueExt)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}
variable {C : ColumnDescent.Context M}

open RelativeChains (Program)

def name (L : Frame M) (j : Num M) := mix L.dump (point j)
def view (s : Bits M) := Frame.read (fst s)
def output (s : Bits M) : Bits M := fun k =>
  ∃ j, snd s j ∧ (view s).entry (zero M) j k

def Before (L : Frame M) (a b i j : Num M) := L.lt i a ∨ (i=a ∧ below j b)
def earlier (s : Bits M) (t : Num M) :=
  ∃ b i j, snd s b ∧ t=pair i j ∧ Before (view s) (zero M) b i j

def coord (L : Frame M) (t i j : Num M) := t=pair i j ∧ L.field i
def prior (L : Frame M) (t : Num M) : Bits M := fun k =>
  (∃ i j, coord L t i j ∧ L.entry i j k) ∨
    ((¬∃ i j, coord L t i j) ∧ L.entry (zero M) (zero M) k)

def names (X : Bits M) (h : Nat) (p : Program) : Catalogue M where
  ok s := (∃ j, s=name (view s) j) ∧ Canonical X h p (view s)
  val := output
  earlier := earlier
  prior s := prior (view s)

theorem Symbols.view {s} (v : C.V s) : Symbols C (fun z => view (s z)) :=
  Symbols.read (fstV v)

theorem nameV {L j} (s : Symbols C L) (v : C.Tm j) :
    C.V (fun z => name (L z) (j z)) :=
  mixAr (mixAr s.field (mixAr s.order s.data)) (pointV v)

theorem priorV {L t} (s : Symbols C L) (v : C.Tm t) :
    C.V (fun z => prior (L z) (t z)) := by
  unfold ColumnDescent.Context.V prior coord
  frame_arith

theorem readable (hm : Theory.Models M (theory n)) (X : Bits M) (h : Nat) (p : Program) :
    (names X h p).Readable X := by
  constructor
  · intro C s x v
    apply Proj.both _ (canonicalPi hm h p x (Symbols.view v))
    apply Proj.ar
    apply ColumnDescent.Context.Ar.ex
    exact v.wk.eq (nameV (Symbols.view v.wk) (ColumnDescent.Context.Tm.last _))
  · intro C s v
    change C.V (fun z => output (s z))
    have l := Symbols.view v
    unfold ColumnDescent.Context.V output
    frame_arith
  · intro C s t v w
    change C.Ar (fun z => earlier (s z) (t z))
    have l := Symbols.view v
    unfold earlier Before
    frame_arith
  · intro C s t v w
    exact priorV (Symbols.view v) w

variable {L K : Frame M} {X s : Bits M} {h : Nat} {p : Program} {a b i j t : Num M}

theorem namePresent (hm : Theory.Models M (theory n)) (l : L.Internal) (j : Num M) :
    Present (name L j) := present_mix hm (l.dump hm) (pointPresent hm j)

theorem view_name (hm : Theory.Models M (theory n)) (L : Frame M) (j : Num M) :
    view (name L j)=L := by simp only [name,view,fst_mix hm,Frame.read_dump hm]

theorem viewPresent (hm : Theory.Models M (theory n)) (ps : Present s) : (view s).Internal :=
  ⟨(ps.part hm _).part hm _,((ps.part hm _).part hm _).part hm _,
    ((ps.part hm _).part hm _).part hm _⟩

theorem nameOk (hm : Theory.Models M (theory n)) (l : Normal X h p L) (j : Num M) :
    (names X h p).ok (name L j) :=
  by simp only [names,view_name hm]; exact ⟨⟨j,rfl⟩,(canonical_iff l.internal).mpr l⟩

theorem unpack (hm : Theory.Models M (theory n)) (ps : Present s) (m : (names X h p).ok s) :
    ∃ L j, Normal X h p L ∧ s=name L j := by
  obtain ⟨⟨j,e⟩,q⟩ := m
  exact ⟨view s,j,(canonical_iff (viewPresent hm ps)).mp q,e⟩

theorem output_name (hm : Theory.Models M (theory n)) (L : Frame M) (j : Num M) :
    output (name L j) = L.entry (zero M) j := by
  funext k
  simp only [output,view_name hm]
  simp [name,snd_mix hm,point]

theorem earlier_name (hm : Theory.Models M (theory n)) :
    earlier (name L b) t ↔ ∃ i j, t=pair i j ∧ Before L (zero M) b i j := by
  simp only [earlier,view_name hm]
  simp [name,snd_mix hm,point]

theorem prior_eq (hm : Theory.Models M (theory n)) (f : L.field i) (j) :
    prior L (pair i j)=L.entry i j := by
  funext k
  apply propext
  refine ⟨?_,fun y => .inl ⟨i,j,⟨rfl,f⟩,y⟩⟩
  rintro (⟨_,_,⟨e,_⟩,v⟩|⟨u,_⟩)
  · obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm e
    exact v
  · exact (u ⟨i,j,rfl,f⟩).elim

theorem prior_all (hm : Theory.Models M (theory n)) (f : L.field (zero M)) (t) :
    L.all (prior L t) := by
  by_cases r : ∃ i j, coord L t i j
  · obtain ⟨i,j,rfl,fi⟩ := r
    exact ⟨i,j,fi,(prior_eq hm fi j).symm⟩
  refine ⟨_,zero M,f,?_⟩
  funext k
  exact propext ⟨fun g => .inr ⟨r,g⟩,fun g =>
    g.elim (fun ⟨_,_,u,_⟩ => (r ⟨_,_,u⟩).elim) And.right⟩

theorem span_eq (hm : Theory.Models M (theory n)) (l : Normal X h p L) (j) :
    (names X h p).span (name L j)=L.all := by
  funext y
  apply propext
  change (∃ i, prior (view (name L j)) i=y) ↔ _
  rw [view_name hm]
  constructor
  · rintro ⟨t,rfl⟩
    exact prior_all hm l.root t
  · rintro ⟨a,b,m,rfl⟩
    exact ⟨_,prior_eq hm m b⟩

#print axioms readable

end BMSBounds.Ramified.Chart

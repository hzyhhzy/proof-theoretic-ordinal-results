import Ramified.Chart.Name

/-! Named values are precisely the entries in valid frames. The spans of names are nested. -/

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
variable {L K : Frame M} {X s x y : Bits M} {h : Nat} {p : Program} {a b i j t : Num M}
variable {P : Bits M → Prop}

theorem named (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (cx : Present X)
    (l : Valid X h p L) (r : L.all y) : (names X h p).dom y := by
  obtain ⟨a,b,f,rfl⟩ := r
  obtain ⟨K,_,k,g⟩ := normalize hm hn cx l f
  exact ⟨_,namePresent hm k.internal b,nameOk hm k b,
    (output_name hm K b).trans (congrFun (g.rows g.link) b)⟩

theorem represented (hm : Theory.Models M (theory n)) (r : (names X h p).dom x) :
    ∃ L, Normal X h p L ∧ L.all x := by
  obtain ⟨s,ps,m,rfl⟩ := r
  obtain ⟨L,j,l,rfl⟩ := unpack hm ps m
  exact ⟨L,l,_,j,l.root,(output_name hm L j).symm⟩

theorem nested (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (cx : Present X)
    (h : Nat) (p : Program) : (names X h p).Nested := by
  constructor
  · intro s ps m
    obtain ⟨L,j,l,rfl⟩ := unpack hm ps m
    rw [span_eq hm l]
    exact ⟨_,j,l.root,(output_name hm L j).symm⟩
  · intro s ps m i
    obtain ⟨L,j,l,rfl⟩ := unpack hm ps m
    apply named hm hn cx l.toValid
    rw [←span_eq hm l j]
    exact ⟨i,rfl⟩
  · intro s t ps m pt q
    obtain ⟨L,i,l,rfl⟩ := unpack hm ps m
    obtain ⟨K,j,k,rfl⟩ := unpack hm pt q
    rw [span_eq hm l,span_eq hm k]
    exact (comparable hm hn l.toOrder k.toOrder).imp
      (all_subset hm hn cx l.toValid k.toValid) (all_subset hm hn cx k.toValid l.toValid)

theorem together (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (cx : Present X)
    (u : (names X h p).dom x) (v : (names X h p).dom y) :
    ∃ L, Normal X h p L ∧ L.all x ∧ L.all y := by
  obtain ⟨L,l,r⟩ := represented hm u
  obtain ⟨K,k,s⟩ := represented hm v
  rcases comparable hm hn l.toOrder k.toOrder with f|g
  · exact ⟨K,k,all_subset hm hn cx l.toValid k.toValid f x r,s⟩
  · exact ⟨L,l,r,all_subset hm hn cx k.toValid l.toValid g y s⟩

theorem Before.field (v : Before L a b i j) (f : L.field a) : L.field i :=
  v.elim And.left fun q => q.1.symm ▸ f

def Initial (P : Bits M → Prop) (L : Frame M) (a b : Num M) :=
  P (L.entry a b) ∧ ∀ i j, Before L a b i j → ¬P (L.entry i j)

theorem Initial.shrink {R : Graph M} (v : Initial P K a b) (g : Shrink L K a R) :
    Initial P L (zero M) b := by
  refine ⟨by rw [g.rows g.link]; exact v.1,?_⟩
  intro i j q
  obtain ⟨k,e⟩ := g.total (q.field (g.left g.link))
  rw [g.rows e]
  apply v.2
  rcases q with lt|⟨rfl,l⟩
  · exact .inl ((g.cmp e g.link).mp lt)
  · exact .inr ⟨g.fn e g.link,l⟩

theorem first_iff (hm : Theory.Models M (theory n)) (l : Normal X h p L) :
    (names X h p).First P (name L b) ↔ Initial P L (zero M) b := by
  change (Present _ ∧ _ ∧ P (output (name L b)) ∧ ∀ i, earlier (name L b) i →
    ¬P (prior (view (name L b)) i)) ↔ _
  rw [output_name hm,view_name hm]
  constructor
  · rintro ⟨_,_,v,q⟩
    refine ⟨v,fun i j t => ?_⟩
    rw [←prior_eq hm (t.field l.root)]
    exact q _ ((earlier_name hm).mpr ⟨i,j,rfl,t⟩)
  · rintro ⟨v,w⟩
    refine ⟨namePresent hm l.internal b,nameOk hm l b,v,?_⟩
    intro t q
    obtain ⟨i,j,rfl,r⟩ := (earlier_name hm).mp q
    rw [prior_eq hm (r.field l.root)]
    exact w i j r

theorem Initial.root_in (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (cx : Present X)
    (l : Normal X h p L) (k : Normal X h p K)
    (u : Initial P L (zero M) a) (v : Initial P K (zero M) b) (f : Included L K) :
    eqAt L K (zero M) (zero M) := by
  obtain ⟨j,e⟩ := f _ l.root
  rcases k.top hm hn cx e.right with lt|rfl
  · have hit := u.1
    rw [agreement hm hn cx l.toValid k.toValid e] at hit
    exact (v.2 j a (.inl lt) hit).elim
  exact e

theorem Initial.unique (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (cx : Present X)
    (l : Normal X h p L) (k : Normal X h p K)
    (u : Initial P L (zero M) a) (v : Initial P K (zero M) b) : name L a=name K b := by
  have e := (comparable hm hn l.toOrder k.toOrder).elim
    (u.root_in hm hn cx l k v) (fun r => (v.root_in hm hn cx k l u r).symm hm)
  obtain rfl := l.unique hm hn cx k e
  rcases FragmentPairing.below_trichotomy hm a b with lt|rfl|gt
  · exact (v.2 _ _ (.inr ⟨rfl,lt⟩) u.1).elim
  · rfl
  · exact (u.2 _ _ (.inr ⟨rfl,gt⟩) v.1).elim

#print axioms Initial.unique

end BMSBounds.Ramified.Chart

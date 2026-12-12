import Ramified.Chart.Spans

/-! Minimization over the predecessors of one name, followed by normalization. -/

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
variable {L : Frame M} {X T : Bits M} {h : Nat} {p : Program} {a b i j k d : Num M}
variable {P : Bits M → Prop}

theorem Before.trans (hm : Theory.Models M (theory n)) (o : Order L)
    (u : Before L a b i j) (v : Before L i j k d) : Before L a b k d := by
  rcases u with lt|⟨rfl,l⟩ <;> rcases v with lt'|⟨rfl,l'⟩
  · exact .inl (o.tr lt' lt)
  · exact .inl lt
  · exact .inl lt'
  · exact .inr ⟨rfl,FragmentPairing.below_trans hm l' l⟩

theorem minimize (hm : Theory.Models M (theory n)) (o : Order L) (fa : L.field a)
    (hit : P (L.entry a b)) (pt : Present T)
    (good : ∀ i j, Before L a b i j → (T (pair i j) ↔ P (L.entry i j))) :
    ∃ i j, L.field i ∧ Initial P L i j := by
  let W (i j : Num M) := Before L a b i j ∧ T (pair i j)
  by_cases any : ∃ i, L.field i ∧ ∃ j, W i j
  · obtain ⟨C,⟨z⟩,s,t,_,_,u,v,_⟩ := oneFrame hm o.internal pt pt pt a b a
    obtain ⟨m,f,w,least⟩ := o.least (C:=C) hm z (fun i => ∃ j, W i j)
      (by unfold ColumnDescent.Context.V W Before; frame_arith) any
    obtain ⟨D,⟨x⟩,l,r,_,_,q,e,g⟩ := oneFrame hm o.internal pt pt pt a b m
    obtain ⟨d,⟨b₁,y⟩,low⟩ := ColumnDescent.Context.least (C:=D) hm x (W m)
      (by unfold W Before; frame_arith) w
    refine ⟨m,d,f,(good m d b₁).mp y,?_⟩
    intro i j ij yes
    have lt := b₁.trans hm o ij
    have q : W i j := ⟨lt,(good i j lt).mpr yes⟩
    rcases ij with lt' | ⟨rfl,t'⟩
    · exact least i lt' ⟨j,q⟩
    · exact low j t' q
  exact ⟨a,b,fa,hit,fun i j t y => any ⟨i,t.field fa,j,t,(good i j t).mpr y⟩⟩

theorem ordered (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (cx : Present X)
    (h : Nat) (p : Program) : (names X h p).Ordered := by
  constructor
  · exact fun ps q i _ => (nested hm hn cx h p).sub ps q i
  · rintro P small ⟨_,⟨s,ps,q,rfl⟩,hit⟩
    obtain ⟨T,pt,r⟩ := small s ps q
    obtain ⟨L,b,l,rfl⟩ := unpack hm ps q
    change P (output (name L b)) at hit
    rw [output_name hm] at hit
    have good (i j) (f : Before L (zero M) b i j) :
        T (pair i j) ↔ P (L.entry i j) := by
      have e := r (pair i j) ((earlier_name hm).mpr ⟨i,j,rfl,f⟩)
      change T (pair i j) ↔ P (prior (view (name L b)) (pair i j)) at e
      rw [view_name hm,prior_eq hm (f.field l.root)] at e
      exact e
    obtain ⟨i,j,fi,m⟩ := minimize hm l.toOrder l.root hit pt good
    obtain ⟨K,_,k,g⟩ := normalize hm hn cx l.toValid fi
    exact ⟨_,(first_iff hm k).mpr (m.shrink g)⟩
  · intro P s t fs ft
    obtain ⟨L,a,l,rfl⟩ := unpack hm fs.1 fs.2.1
    obtain ⟨K,b,k,rfl⟩ := unpack hm ft.1 ft.2.1
    exact Initial.unique hm hn cx l k ((first_iff hm l).mp fs) ((first_iff hm k).mp ft)

#print axioms ordered

end BMSBounds.Ramified.Chart

import Ramified.Selection

/-! Collect earlier failures using the preceding selection theorem.
The witnesses are obtained by comprehension of unique bits. -/

namespace BMSBounds.Ramified
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

theorem Proj.tab₃ {C : ColumnDescent.Context M} {h : Nat} (hm : Theory.Models M (theory n))
    (x : C.D) (P : Num M → Num M → Num M → Prop)
    (p : Exist C.more.more.more.more (h+1) (fun v => P v.1.1.2 v.1.2 v.2)) (hn : h+1 ≤ n) :
    ∃ Y, Present Y ∧ ∀ i j k, part (part Y i) j k ↔ P i j k := by
  have ar : Exist C.more (h+1) (fun t => ∃ i j k, t.2 = pair i (pair j k) ∧ P i j k) := by
    apply Proj.num hm
    apply Proj.num hm
    apply Proj.num hm
    apply Proj.both _ p
    apply Proj.ar; col_arith
  obtain ⟨Y,r⟩ := Proj.collect hm hn ar x
  refine ⟨_,⟨Y,rfl⟩,fun i j k => (r _).trans ⟨?_,fun q => ⟨i,j,k,rfl,q⟩⟩⟩
  rintro ⟨a,b,c,e,q⟩
  obtain ⟨rfl,e'⟩ := FragmentPairing.injective hm e
  obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm e'
  exact q

open RelativeChains (Program extend newest termExt valueExt graphAr)
namespace Catalogue
variable {K : Catalogue M} {X x y w s : Bits M} {b : Num M} {d : Nat}
variable {C : ColumnDescent.Context M}

open ColumnDescent.Context.Tm (last)
variable {f : Select M}

theorem simultaneous (hm : Theory.Models M (theory n)) (hn : d+1 ≤ n) (r : K.Readable X)
    (o : K.Ordered) (cx : Present X) (ps : Present s) (ok : K.ok s)
    (a : K.Chooses X n d f) :
    ∃ T U, Present T ∧ Present U ∧
      (∀ i j, graph T i j ↔ K.wins X d (K.prior s i) (K.prior s i) j) ∧
      ∀ i, K.earlier s i → ∀ j, graph T i j →
        K.evidence X d (K.prior s i) (K.prior s i) j (part (part U i) j) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨C,⟨z⟩,u,v,_⟩ := room (zero M) (zero M) (zero M) cx ps ps ps
    have p := r.project v.wk.wk.wk (last C.more).wk
    obtain ⟨T,pT,t⟩ := Proj.tab (C:=C) hm z
      (fun i j => K.wins X d (K.prior s i) (K.prior s i) j)
      (ratedWins (rating hm r d) u.wk.wk.wk p p (last _)) hn
    let R (i j k : Num M) :=
      ∃ w, Present w ∧ f (K.prior s i) (K.prior s i) j w ∧ w k
    have rs : Exist C.more.more.more.more (n+1)
        (fun t => R t.1.1.2 t.1.2 t.2) := by
      unfold R
      apply Proj.set
      apply Proj.both
      · exact a.level (valueExt u.wk.wk.wk.wk) (valueExt p.wk) (valueExt p.wk)
          (termExt (last C.more.more).wk) (newest _)
      · exact Proj.ar ((newest _).atTm (termExt (last _)))
    obtain ⟨U,pU,g⟩ := Proj.tab₃ (C:=C) hm z R rs le_rfl
    refine ⟨T,U,pT,pU,t,?_⟩
    intro i lt j hit
    have m := o.prev ps ok i lt
    obtain ⟨w,pw,c⟩ := a.exists_of m m ((t i j).mp hit)
    have e : part (part U i) j=w := by
      funext k
      apply propext
      apply (g i j k).trans
      exact ⟨fun ⟨_,py,u,b⟩ => (a.unique m m py pw u c) ▸ b,fun b => ⟨w,pw,c,b⟩⟩
    rw [e]
    exact a.sound m m pw c

theorem internal (hm : Theory.Models M (theory n)) (hn : d+1 ≤ n) (r : K.Readable X)
    (cx : Present X) (px : Present x) (py : Present y) (b : Num M) :
    K.Internal (K.qualifies X d x y b) := by
  intro s ps _
  obtain ⟨C,⟨z⟩,u,a,c,v,t,_⟩ := room b b b cx px py ps
  obtain ⟨T,m⟩ := Proj.collect hm hn (ratedValue hm (rating hm r d)
    u.wk a.wk c.wk t.wk (r.project v.wk (last _))) z
  exact ⟨_,⟨T,rfl⟩,fun i _ => m i⟩

theorem succession (hm : Theory.Models M (theory n)) (hn : d+2 ≤ n)
    (r : K.Readable X) (o : K.Ordered) (c : Rich X K.dom) (a : K.Chooses X n d f) :
    K.Chooses X n (d+1) (K.select X d) := by
  refine ⟨fun u t v q p => (selectLevel hm r d u t v q p).up hn,?_,?_,?_⟩
  · rintro x y b s _ _ _ ⟨_,_,_,_,q,_⟩
    exact q
  · intro x y b ax ay hit
    obtain ⟨s,ps,e⟩ := hit
    obtain ⟨os,q⟩ := succ_evidence.mp e
    have le : d+1 ≤ n := by omega
    have cx := c.real c.seed
    obtain ⟨t,pt,ot,m,min⟩ := o.first (internal hm le r cx (c.real ax) (c.real ay) b)
      ⟨_,⟨s,ps,os,rfl⟩,q⟩
    obtain ⟨T,U,pT,pU,eq,ev⟩ := simultaneous hm le r o cx pt ot a
    refine ⟨t,pt,T,pT,U,pU,succ_evidence.mpr ⟨ot,m⟩,fun i lt h => ⟨?_,ev i lt⟩⟩
    by_contra no
    exact min i lt ⟨h,fun ⟨j,iss,w⟩ => no ⟨j,iss,(eq i j).mpr w⟩⟩
  · exact fun _ _ ps pt u v => o.unique (selected_first hm ps u) (selected_first hm pt v)

theorem choices (hm : Theory.Models M (theory n)) (hn : 2 ≤ n)
    (r : K.Readable X) (o : K.Ordered) (c : Rich X K.dom)
    (d : Nat) (le : d+1 ≤ n) : ∃ f, K.Chooses X n d f := by
  induction d with
  | zero => exact chooseBase hm hn c
  | succ d ih =>
    obtain ⟨_,f⟩ := ih (by omega)
    exact ⟨_,succession hm le r o c f⟩

theorem selection (hm : Theory.Models M (theory n)) (hn : d+2 ≤ n)
    (r : K.Readable X) (o : K.Ordered) (c : Rich X K.dom) :
    K.Chooses X n (d+1) (K.select X d) := by
  obtain ⟨_,a⟩ := choices hm (by omega) r o c d (by omega)
  exact succession hm hn r o c a

#print axioms selection
end Catalogue

end BMSBounds.Ramified

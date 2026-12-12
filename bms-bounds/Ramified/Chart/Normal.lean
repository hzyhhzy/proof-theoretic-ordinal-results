import Ramified.Chart.Reindex

/-! A normal frame uses the least application codes at the root as position numbers. -/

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

def Numbered (X : Bits M) (h : Nat) (L : Frame M) :=
  ∀ T, Present T → Solves X h L (zero M) T → ∀ i, L.field i → Names T i i

structure Normal (X : Bits M) (h : Nat) (p : Program) (L : Frame M) : Prop
    extends Valid X h p L where
  tidy : Tidy L
  root : L.field (zero M)
  numbered : Numbered X h L

def Canonical (X : Bits M) (h : Nat) (p : Program) (L : Frame M) :=
  Checks X h p L ∧ Tidy L ∧ L.field (zero M) ∧ Numbered X h L

theorem canonicalPi (hm : Theory.Models M (theory n)) (h : Nat) (p : Program)
    {X L} (x : C.V X) (l : Symbols C L) :
    Univ C 1 (fun z => Canonical (X z) h p (L z)) := by
  unfold Canonical Numbered
  apply Proj.both (checksPi hm h p x l)
  apply Proj.both (Proj.ar (tidyAr l))
  apply Proj.both (Proj.ar (l.on (ColumnDescent.Context.Tm.zero _)))
  apply Proj.every
  apply Proj.ar
  repeat' with_reducible (first | apply solvesAr | apply namesAr | frame_atom)

variable {L K : Frame M} {X T U : Bits M} {h : Nat} {p : Program} {a b : Num M}

theorem canonical_iff (l : L.Internal) : Canonical X h p L ↔ Normal X h p L :=
  ⟨fun c => ⟨(check_iff l).mp c.1,c.2.1,c.2.2.1,c.2.2.2⟩,
    fun v => ⟨(check_iff l).mpr v.toValid,v.tidy,v.root,v.numbered⟩⟩

structure Shrink (L K : Frame M) (a : Num M) (R : Graph M) : Prop
    extends Embeds L K R where
  link : R (zero M) a
  total : ∀ {i}, L.field i → ∃ j, R i j
  rows : ∀ {i j}, R i j → L.entry i=K.entry j

theorem normalize (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (cx : Present X)
    (k : Valid X h p K) (fa : K.field a) :
    ∃ L R, Normal X h p L ∧ Shrink L K a R := by
  obtain ⟨T,v⟩ := evalAt hm hn cx k.internal h a
  let R := Names T
  have link : R (zero M) a := ⟨v.root,fun i l => (FiniteLabels.below_zero hm i l).elim⟩
  have sm : Small R := by
    obtain ⟨C,⟨z⟩,f,_⟩ := room a a a v.present v.present v.present v.present
    apply Small.ofTab hm
    apply tabPresent (C:=C) hm z
    unfold R
    apply namesAr; all_goals tab_arith
  have s : Injection K R :=
    ⟨fun f => v.on hm k.toOrder fa ⟨_,f.1⟩,
     fun u w => v.fn hm k.toOrder u.1 w.1,Names.unique hm⟩
  let L := copy K R
  have o : Order L := s.order hm k.toOrder sm
  have e := s.embeds hm
  have r : Shrink L K a R := ⟨e,link,fun f => f,s.entry hm⟩
  have sl : Slice X h L K R := by
    refine ⟨e,fun _ q _ => congrFun (r.rows q),?_⟩
    intro i j l u w b t d first left right act
    exact name_exists hm v.present
      (v.closed ⟨_,first.1⟩ ⟨_,left.1⟩ ⟨_,right.1⟩ act)
  refine ⟨L,R,⟨⟨o,?_⟩,copy_tidy hm K R,e.left link,?_⟩,r⟩
  · intro i fi
    obtain ⟨j,f⟩ := r.total fi
    exact sl.preserve hm hn cx o k.toOrder sm f (r.rows f) (k.follows j (e.right f))
  · intro U pu sol i fi
    obtain ⟨j,f⟩ := r.total fi
    have sync := sl.transport hm o k.toOrder cx sm link ⟨pu,sol⟩ v
    exact (names_iff e sync f i).mpr f

namespace Normal

theorem names (l : Normal X h p L) (v : Value X h L (zero M) T) (f : L.field a) :
    Names T a a := l.numbered T v.present v.solves a f

theorem top (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (cx : Present X)
    (l : Normal X h p L) (f : L.field a) : L.lt a (zero M) ∨ a=zero M := by
  obtain ⟨T,v⟩ := evalAt hm hn cx l.internal h (zero M)
  exact v.bounded hm l.toOrder ⟨_,(l.names v f).1⟩

theorem identity (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (cx : Present X)
    (l : Normal X h p L) (k : Normal X h p K)
    (root : eqAt L K (zero M) (zero M)) (e : eqAt L K a b) : a=b := by
  obtain ⟨T,u⟩ := evalAt hm hn cx l.internal h (zero M)
  obtain ⟨U,v⟩ := evalAt hm hn cx k.internal h (zero M)
  have s := matching hm hn cx l.toValid k.toValid
  have f := s.transport hm l.toOrder k.toOrder cx (eqAtSmall hm hn l.internal k.internal)
    root u v
  exact Names.unique hm ((names_iff s.toEmbeds f e a).mp (l.names u e.left)) (k.names v e.right)

theorem aligned (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (cx : Present X)
    (l : Normal X h p L) (k : Normal X h p K)
    (root : eqAt L K (zero M) (zero M)) (f : L.field a) : eqAt L K a a := by
  rcases l.top hm hn cx f with lt|rfl
  · obtain ⟨b,_,e⟩ := root.forth lt
    exact (l.identity hm hn cx k root e).symm ▸ e
  · exact root

theorem unique (hm : Theory.Models M (theory n)) (hn : 1 ≤ n) (cx : Present X)
    (l : Normal X h p L) (k : Normal X h p K)
    (root : eqAt L K (zero M) (zero M)) : L=K := by
  have align := fun {i} (e : L.field i) => l.aligned hm hn cx k root e
  apply l.tidy.ext k.tidy
  · exact funext fun _ => propext ⟨fun f => (align f).right,
      fun f => (k.aligned hm hn cx l (root.symm hm) f).right⟩
  · exact fun _ _ fi fj => eqAt.order hm hn l.toOrder k.toOrder (align fi) (align fj)
  · exact fun _ fi => agreement hm hn cx l.toValid k.toValid (align fi)

end Normal

#print axioms normalize
#print axioms Normal.unique

end BMSBounds.Ramified.Chart

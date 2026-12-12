import Forest.Programs

/-! Arithmetical tests for parameter maps, substitutions, and moves.
Each certificate is checked by a primitive recursive predicate. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (eligible Closed)

namespace Word
open Encodable (encode)
open Denumerable (ofNat)

open Primrec Uniform

abbrev Triple := ℕ × ℕ × ℕ
abbrev Five := ℕ × ℕ × ℕ × ℕ × ℕ

def mapTest (p : Triple) := emb p.1 p.2.1 p.2.2
def violation (p : Triple × Triple) : Prop :=
  let d := p.1.1
  let m := p.1.2.1
  let t := p.1.2.2
  let i := p.2.1
  let j := p.2.2.1
  let k := p.2.2.2
  idx t 0 ≠ 0 ∨ (i < j ∧ ¬idx t i < idx t j) ∨ idx t (d+k) ≠ m+k

theorem violation_pr : PrimrecPred violation := by
  have t : Primrec (fun p : Triple × Triple => p.1.2.2) := snd.comp (snd.comp fst)
  have i : Primrec (fun p : Triple × Triple => p.2.1) := fst.comp snd
  have j : Primrec (fun p : Triple × Triple => p.2.2.1) := fst.comp (snd.comp snd)
  have k : Primrec (fun p : Triple × Triple => p.2.2.2) := snd.comp (snd.comp snd)
  exact (Primrec.eq.comp (idx_pr.comp t (const 0)) (const 0)).not.or
    (((nat_lt.comp i j).and (nat_lt.comp (idx_pr.comp t i) (idx_pr.comp t j)).not).or
      (Primrec.eq.comp (idx_pr.comp t (nat_add.comp (fst.comp fst) k))
        (nat_add.comp (fst.comp (snd.comp fst)) k)).not)

theorem map_code : Nonempty (TestCode mapTest) := by
  obtain ⟨v⟩ := testCode violation_pr
  refine ⟨v.ex.neg.congr ?_⟩
  rintro ⟨d,m,t⟩
  constructor
  · intro no
    refine ⟨?_,?_,?_⟩
    · exact Classical.byContradiction fun e => no ⟨(0,0,0),.inl e⟩
    · intro i j ij
      exact Classical.byContradiction fun e => no ⟨(i,j,0),.inr (.inl ⟨ij,e⟩)⟩
    · intro k
      exact Classical.byContradiction fun e => no ⟨(0,0,k),.inr (.inr e)⟩
  · rintro ⟨a,b,c⟩ ⟨⟨i,j,k⟩,e|⟨lt,e⟩|e⟩
    · exact e a
    · exact e (b lt)
    · exact e (c k)

abbrev SlotData := Text × ℕ × ℕ × ℕ

def slotTest (p : Five) :=
  slot (word p.1) p.2.1 p.2.2.1 (word p.2.2.2.1) (word p.2.2.2.2)
def checkSlot (p : Five × SlotData) : Prop :=
  let w := p.2.1
  let l := p.2.2.1
  let v := p.2.2.2.1
  let r := p.2.2.2.2
  let i := p.1.2.1
  let e := p.1.2.2.1
  let b := word p.1.2.2.2.1
  word p.1.1 = w ++ [(l,v)] ∧ mark v r i ∧ high (i+1) b ∧
    word p.1.2.2.2.2 = graft w i l (mix r e v) b

theorem checkSlot_pr : PrimrecPred checkSlot := by
  have w : Primrec (fun p : Five × SlotData => p.2.1) := fst.comp snd
  have l : Primrec (fun p : Five × SlotData => p.2.2.1) := fst.comp (snd.comp snd)
  have v : Primrec (fun p : Five × SlotData => p.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have r : Primrec (fun p : Five × SlotData => p.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have i : Primrec (fun p : Five × SlotData => p.1.2.1) := fst.comp (snd.comp fst)
  have e : Primrec (fun p : Five × SlotData => p.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  have f : Primrec (fun p : Five × SlotData => p.1.2.2.2) := snd.comp (snd.comp (snd.comp fst))
  have b := readWord.comp (fst.comp f)
  exact (Primrec.eq.comp (readWord.comp (fst.comp fst))
    (list_append.comp w (list_cons.comp (l.pair v) (const [])))).and
    ((mark_pr v r i).and ((high_pr.comp (Primrec.succ.comp i) b).and
      (Primrec.eq.comp (readWord.comp (snd.comp f)) (graft_pr w i l (mix_pr r e v) b))))

theorem slot_code : Nonempty (TestCode slotTest) := by
  obtain ⟨v⟩ := testCode checkSlot_pr
  refine ⟨v.ex.congr ?_⟩
  intro x
  exact ⟨fun ⟨⟨w,l,e,r⟩,p⟩ => ⟨w,l,e,r,p⟩,fun ⟨w,l,e,r,p⟩ => ⟨(w,l,e,r),p⟩⟩

abbrev StepData := Text × ℕ × ℕ × Text × ℕ × ℕ × ℕ × ℕ

def stepTest (p : Triple) := step p.1 (word p.2.1) (word p.2.2)
def checkStep (p : Triple × StepData) : Prop :=
  let f := p.2.1
  let i := p.2.2.1
  let e := p.2.2.2.1
  let w := p.2.2.2.2.1
  let l := p.2.2.2.2.2.1
  let v := p.2.2.2.2.2.2.1
  let r := p.2.2.2.2.2.2.2.1
  let m := p.2.2.2.2.2.2.2.2
  let g := word p.1.2.1
  let z := word p.1.2.2
  g = z ++ [(l,v)] ∨
  g = f ++ (i,e) :: (w ++ [(l,v)]) ∧ p.1.1 ≤ i ∧ i < l ∧ high (i+1) w ∧
    (z = f ++ copies ((i,e) :: w) m ∨
     mark v r i ∧ z = f ++ (i,e) :: branches w i l (mix r e v) m)

theorem checkStep_pr : PrimrecPred checkStep := by
  have f : Primrec (fun p : Triple × StepData => p.2.1) := fst.comp snd
  have i : Primrec (fun p : Triple × StepData => p.2.2.1) := fst.comp (snd.comp snd)
  have e : Primrec (fun p : Triple × StepData => p.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have w : Primrec (fun p : Triple × StepData => p.2.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have tail : Primrec (fun p : Triple × StepData => p.2.2.2.2.2) :=
    snd.comp (snd.comp (snd.comp (snd.comp snd)))
  have l := fst.comp tail
  have v := fst.comp (snd.comp tail)
  have r := fst.comp (snd.comp (snd.comp tail))
  have m := snd.comp (snd.comp (snd.comp tail))
  have g : Primrec (fun p : Triple × StepData => word p.1.2.1) :=
    readWord.comp (fst.comp (snd.comp fst))
  have z : Primrec (fun p : Triple × StepData => word p.1.2.2) :=
    readWord.comp (snd.comp (snd.comp fst))
  have last := list_cons.comp (l.pair v) (const [])
  have root := i.pair e
  have block := list_cons.comp root w
  have out := list_append.comp f
    (list_cons.comp root (branches_pr w i l (mix_pr r e v) m))
  exact (Primrec.eq.comp g (list_append.comp z last)).or
    ((Primrec.eq.comp g (list_append.comp f (list_cons.comp root (list_append.comp w last)))).and
      ((nat_le.comp (fst.comp fst) i).and ((nat_lt.comp i l).and
        ((high_pr.comp (Primrec.succ.comp i) w).and
          ((Primrec.eq.comp z (list_append.comp f (copies_pr.comp block m))).or
           ((mark_pr v r i).and (Primrec.eq.comp z out)))))))

theorem step_code : Nonempty (TestCode stepTest) := by
  obtain ⟨v⟩ := testCode checkStep_pr
  refine ⟨v.ex.congr ?_⟩
  intro x
  constructor
  · rintro ⟨⟨p,i,e,w,l,v,r,m⟩,a|⟨eq,di,il,hw,b⟩⟩
    · exact .inl ⟨_,a⟩
    · refine .inr ⟨p,i,e,w,l,v,eq,di,il,hw,?_⟩
      exact b.imp (fun e => ⟨m,e⟩) (fun a => ⟨r,m,a⟩)
  · rintro (⟨⟨l,v⟩,eq⟩|⟨p,i,e,w,l,v,eq,di,il,hw,⟨m,t⟩|⟨r,m,t⟩⟩)
    · exact ⟨([],0,0,[],l,v,0,0),.inl eq⟩
    · exact ⟨(p,i,e,w,l,v,0,m),.inr ⟨eq,di,il,hw,.inl t⟩⟩
    · exact ⟨(p,i,e,w,l,v,r,m),.inr ⟨eq,di,il,hw,.inr t⟩⟩

end Word

end BMSBounds.Forest

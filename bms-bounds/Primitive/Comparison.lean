import Primitive.Lex

/-! Primitive recursion certificates for the bounded comparison and
the padded full-domain order at any given height. -/

namespace BMSBounds.Primitive
open YesMetaZFC.BMS StabilityFrame Z2BM4
open ConstructibleBridge
open Primrec

variable {α : Type} [Primcodable α]

theorem boundedAll {f : α → ℕ} {p : α → ℕ → Prop} (u : Primrec f)
    (v : PrimrecPred (fun z : ℕ × α => p z.2 z.1)) :
    PrimrecPred (fun x => ∀ i < f x, p x i) := by
  have t : PrimrecRel (fun i x => p x i) := v
  exact (t.forall_mem_list.comp (list_range.comp u) Primrec.id).of_eq (by simp)

theorem boundedSome {f : α → ℕ} {p : α → ℕ → Prop} (u : Primrec f)
    (v : PrimrecPred (fun z : ℕ × α => p z.2 z.1)) :
    PrimrecPred (fun x => ∃ i < f x, p x i) := by
  have t : PrimrecRel (fun i x => p x i) := v
  exact (t.exists_mem_list.comp (list_range.comp u) Primrec.id).of_eq (by simp)

theorem digit_pr {x : α → BMSArray} {i r : α → ℕ} (a : Primrec x) (b : Primrec i)
    (c : Primrec r) : Primrec (fun z => digit (x z) (i z) (r z)) :=
  Primrec.ite (nat_lt.comp b (list_length.comp a))
    (succ.comp (option_getD.comp (PrimitiveCoding.entry_l.comp (pair a (pair b c))) (const 0)))
    (const 0)

theorem earlier_pr (h : ℕ) : PrimrecRel (Earlier h) := by
  change PrimrecPred fun p : BMSArray × BMSArray => Earlier h p.1 p.2
  unfold Earlier
  apply boundedSome (list_length.comp snd)
  apply PrimrecPred.and
  · apply boundedAll fst
    apply boundedAll (const _)
    exact Primrec.eq.comp (digit_pr (fst.comp (snd.comp (snd.comp snd))) (fst.comp snd) fst)
      (digit_pr (snd.comp (snd.comp (snd.comp snd))) (fst.comp snd) fst)
  · apply boundedSome (const _)
    apply PrimrecPred.and
    · apply boundedAll fst
      exact Primrec.eq.comp (digit_pr (fst.comp (snd.comp (snd.comp snd))) (fst.comp (snd.comp snd)) fst)
        (digit_pr (snd.comp (snd.comp (snd.comp snd))) (fst.comp (snd.comp snd)) fst)
    exact nat_lt.comp (digit_pr (fst.comp (snd.comp snd)) (fst.comp snd) fst)
      (digit_pr (snd.comp (snd.comp snd)) (fst.comp snd) fst)

theorem active_pr (h : ℕ) : PrimrecPred (Comparison.Active h) :=
  (Primrec.eq.comp PrimitiveCoding.norm_l Primrec.id).and
    (nat_le.comp (PrimitiveCoding.height_l.comp PrimitiveCoding.decode_l) (const h))

theorem padded_pr (h : ℕ) : PrimrecRel (Comparison.Padded h) := by
  have act := active_pr h
  have l := act.comp (fst (α:=ℕ) (β:=ℕ))
  have r := act.comp (snd (α:=ℕ) (β:=ℕ))
  have cmp := (earlier_pr h).comp (PrimitiveCoding.decode_l.comp fst) (PrimitiveCoding.decode_l.comp snd)
  refine ((l.not.and (r.not.and (nat_lt.comp fst snd))).or
    ((l.not.and r).or (l.and (r.and cmp)))).of_eq ?_
  intro z
  unfold Comparison.Padded
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  exact and_congr_right fun v => and_congr_right fun w => (descent_iff v.2 w.2).symm

#print axioms padded_pr

end BMSBounds.Primitive

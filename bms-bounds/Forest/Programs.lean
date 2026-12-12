import Forest.Valid
import Forest.Functions

/-! Primitive recursive certificates for the word programs. The numerical
interpretation uses the same encodings as the depth and simulation proofs. -/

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

open Primrec

theorem readWord : Primrec word := Primrec.ofNat _
theorem readDigits : Primrec digits := Primrec.ofNat _

theorem get_pr : Primrec₂ Word.get :=
  (option_getD.comp (list_getElem?.comp (readDigits.comp fst) snd) (const 0)).to₂

theorem idx_pr : Primrec₂ idx := by
  have s : Primrec (fun p : ℕ × ℕ => ofNat Index p.1) := (Primrec.ofNat _).comp fst
  exact (Primrec.ite (nat_lt.comp snd (fst.comp s))
    (option_getD.comp (list_getElem?.comp (snd.comp (snd.comp s)) snd) (const 0))
    (nat_add.comp (fst.comp (snd.comp s)) (nat_sub.comp snd (fst.comp s)))).to₂

theorem insert_pr : Primrec₂ insert := by
  unfold insert table
  simp only [List.map_id]
  exact (Primrec.encode.comp (Primrec.pair (Primrec.succ.comp fst)
    (Primrec.pair (Primrec.succ.comp snd) (list_range.comp (Primrec.succ.comp fst))))).to₂

theorem rename_pr : Primrec₂ rename :=
  (Primrec.encode.comp (list_map (readDigits.comp snd)
    (idx_pr.comp (fst.comp fst) snd).to₂)).to₂

theorem act_pr : Primrec₂ act :=
  (Primrec.pair (idx_pr.comp fst (fst.comp snd)) (rename_pr.comp fst (snd.comp snd))).to₂

theorem shift_pr : Primrec₂ shift :=
  (list_map snd (act_pr.comp (fst.comp fst) snd).to₂).to₂

theorem copies_pr : Primrec₂ copies := by
  apply (list_flatten.comp (list_map (list_range.comp snd) (fst.comp fst).to₂)).to₂.of_eq
  intro w n
  simp [copies]

theorem mix_pr {α : Type} [Primcodable α] {r e v : α → ℕ}
    (a : Primrec r) (b : Primrec e) (c : Primrec v) :
    Primrec (fun p => mix (r p) (e p) (v p)) :=
  Primrec.encode.comp (list_append.comp (list_take.comp a (readDigits.comp c))
    (list_drop.comp a (readDigits.comp b)))

theorem graft_pr {α : Type} [Primcodable α] {w g : α → Text} {i l a : α → ℕ}
    (pw : Primrec w) (pi : Primrec i) (pl : Primrec l) (pa : Primrec a) (pg : Primrec g) :
    Primrec (fun p => graft (w p) (i p) (l p) (a p) (g p)) :=
  list_append.comp pw
    (list_cons.comp (pl.pair pa) (shift_pr.comp (insert_pr.comp pi pl) pg))

theorem branches_pr {α : Type} [Primcodable α] {w : α → Text} {i l a m : α → ℕ}
    (pw : Primrec w) (pi : Primrec i) (pl : Primrec l) (pa : Primrec a) (pm : Primrec m) :
    Primrec (fun p => branches (w p) (i p) (l p) (a p) (m p)) :=
  nat_iterate pm pw
    (graft_pr (pw.comp fst) (pi.comp fst) (pl.comp fst) (pa.comp fst) snd).to₂

theorem high_iff (d : ℕ) (w : Text) :
    d ≤ w.foldr (fun x n => min x.1 n) d ↔ high d w := by
  induction w with
  | nil => simp
  | cons x w ih => simp only [List.foldr_cons,le_min_iff,ih,high_cons]

theorem high_pr : PrimrecRel high := by
  have f : Primrec (fun p : ℕ × Text => p.2.foldr (fun x n => min x.1 n) p.1) :=
    list_foldr snd fst (nat_min.comp (fst.comp (fst.comp snd)) (snd.comp snd)).to₂
  exact (nat_le.comp fst f).of_eq (fun p => high_iff p.1 p.2)

theorem ok_pr : PrimrecRel ok := by
  have a : Primrec (fun p : ℕ × Text => (p.2.head?.getD (p.1,0)).1) :=
    fst.comp (option_getD.comp (list_head?.comp snd) (Primrec.pair fst (const 0)))
  apply ((high_pr.comp fst snd).and (Primrec.eq.comp a fst)).of_eq
  rintro ⟨d,w⟩
  cases w with
  | nil => simp
  | cons x w => simp only [List.head?_cons,Option.getD_some,high_cons,ok_cons]; aesop

theorem mark_pr {α : Type} [Primcodable α] {e k i : α → ℕ}
    (pe : Primrec e) (pk : Primrec k) (pi : Primrec i) :
    PrimrecPred (fun x => mark (e x) (k x) (i x)) :=
  Primrec.eq.comp (get_pr.comp pe pk) (Primrec.succ.comp pi)

end Word

end BMSBounds.Forest

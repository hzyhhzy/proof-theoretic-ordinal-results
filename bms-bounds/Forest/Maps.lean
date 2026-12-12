import Forest.Valid

/-! An embedding acts on the depths and on the nonzero entries of
each header. The action and composition are exact on codes. -/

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

variable {i d l m t u f v r k : ℕ} {w g : Text}
open StandardCertificateTrace (below_iff)

theorem act_id (e : ∀ i, idx t i = i) : act t = id := by
  funext x
  have b : idx t = id := funext e
  simp [act,rename,b]

theorem shift_id (e : ∀ i, idx t i = i) (w : Text) : shift t w = w := by
  simp only [shift, act_id e, List.map_id]

theorem act_comp (e : ∀ i, idx v i = idx u (idx t i)) :
    act v = act u ∘ act t := by
  funext x
  have b : idx v = idx u ∘ idx t := funext e
  simp only [act,rename,b,Function.comp_apply,digits_code,List.map_map]

theorem shift_comp (e : ∀ i, idx v i = idx u (idx t i)) (w : Text) :
    shift v w = shift u (shift t w) := by
  simp only [shift,List.map_map,act_comp e]

theorem emb.comp (b : emb d m t) (a : emb m l u) :
    ∃ v, emb d l v ∧ ∀ i, idx v i = idx u (idx t i) := by
  have tail (r : ℕ) : (idx u ∘ idx t) (d+r) = l+r := by
    rw [Function.comp_apply,b.2.2,a.2.2]
  refine ⟨table d l (idx u ∘ idx t),?_,congrFun (tabulate _ tail)⟩
  unfold emb
  rw [tabulate _ tail]
  exact ⟨by rw [Function.comp_apply,b.1,a.1],a.2.1.comp b.2.1,tail⟩

theorem emb.zero (a : emb 0 m t) : m = 0 ∧ ∀ i, idx t i = i := by
  obtain rfl : m = 0 := a.top.symm.trans a.1
  exact ⟨rfl,fun i => by simpa using a.2.2 i⟩

theorem emb.next (a : emb d m t) : emb (d+1) (m+1) t := by
  refine ⟨a.1,a.2.1,fun r => ?_⟩
  rw [Nat.add_assoc,Nat.add_assoc,a.2.2]

theorem emb.ok (a : emb d m t) (h : Word.ok d w) : Word.ok m (shift t w) := by
  constructor
  · intro x mem
    unfold shift at mem
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
    exact a.top ▸ a.2.1.monotone (h.1 y hy)
  · intro x z eq
    cases w with
    | nil => cases eq
    | cons y g =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact (congrArg (idx t) (ok_cons.mp h).1).trans a.top

theorem get_rename (z : idx t 0 = 0) (f k : ℕ) :
    get (rename t f) k = idx t (get f k) := by
  simp only [get, rename, digits_code, List.getElem?_map]
  simpa only [z] using Option.getD_map (idx t) 0 (digits f)[k]?

theorem source (b : emb d m t) (p : mark (rename t f) k i) :
    ∃ j, mark f k j ∧ idx t (j+1) = i+1 := by
  unfold mark at *
  rw [get_rename b.1] at p
  cases e : get f k with
  | zero => rw [e,b.1] at p; cases p
  | succ j => exact ⟨j,rfl,e ▸ p⟩

theorem mark.lt (p : mark f r i) : r < (digits f).length := by
  by_contra! h
  simp [mark,get,List.getElem?_eq_none h] at p

theorem get_mix (p : mark v r i) (e k : ℕ) :
    get (mix r e v) k = if k < r then get v k else get e k := by
  have len : ((digits v).take r).length = r := by
    rw [List.length_take,Nat.min_eq_left p.lt.le]
  simp only [get,mix,digits_code]
  split
  · rename_i lt
    rw [List.getElem?_append_left (by omega),List.getElem?_take,if_pos lt]
  · rename_i lt
    rw [List.getElem?_append_right (by omega),len,List.getElem?_drop,
        Nat.add_sub_of_le (Nat.le_of_not_lt lt)]

theorem node_law (d m t f g : ℕ) (b : emb d m t) :
    ∃ e : Num fullModel, ground.move t (ground.node d f g) = ground.node m e (ground.move t g) ∧
      ∀ k i, ground.edge e k i → ∃ j, ground.edge f k j ∧ ground.idx t (succ j) = succ i := by
  refine ⟨rename t f,?_,?_⟩
  · change encode (shift t (word (encode ((d,f)::word g)))) =
      encode ((m,rename t f) :: word (encode (shift t (word g))))
    rw [word_code,word_code]
    simp only [shift,List.map_cons,act,b.top]
  · change ∀ k i : ℕ, mark (rename t f) k i → ∃ j, mark f k j ∧ idx t (j+1) = i+1
    exact fun k i p => source (k:=k) (i:=i) (f:=f) b p

theorem maps (h : ℕ) : Maps ground h := by
  constructor
  · intro d
    have eq := tabulate (d:=(d : ℕ)) (m:=d) id (fun _ => rfl)
    refine ⟨table d d id, ⟨?_,?_,?_⟩,congrFun eq,fun f => ?_⟩
    · rw [eq]; rfl
    · rw [eq]; exact strictMono_id
    · rw [eq]; exact fun _ => rfl
    · exact (congrArg encode (shift_id (congrFun eq) (word f))).trans (code_word _)
  · intro d m l t u b a
    obtain ⟨v,c,e⟩ := emb.comp b a
    refine ⟨v,c,e,fun f => ?_⟩
    simp only [ground,word_code,shift_comp e]
  · exact fun a => emb.top a
  · intro d m t b i sm
    apply (below_iff ..).mpr
    exact (emb.top b) ▸ (show emb d m t from b).2.1 ((below_iff ..).mp sm)
  · intro m t a
    obtain ⟨e,r⟩ := emb.zero a
    exact ⟨e,fun f => (congrArg encode (shift_id r (word f))).trans (code_word _)⟩
  · exact fun a => emb.next a
  · intro d m t g a v
    simp only [ground,word_code]
    exact emb.ok a v
  · intros; simp only [ground,word_code,shift,List.map_nil]
  · intro d m t f _ _ ne eq
    apply ne
    have a := congrArg word eq
    simp only [ground,word_code,shift,List.map_eq_nil_iff] at a
    exact (code_word f).symm.trans (congrArg encode a)
  · intros; simp only [ground,word_code,shift,List.map_append]
  · intro d m t f g b _ _
    exact node_law d m t f g b

#print axioms maps

end Word

end BMSBounds.Forest

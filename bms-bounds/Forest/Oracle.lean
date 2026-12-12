import Forest.Tests
import Forest.Simulation

/-! A single interpretation of the word operations, with exact standard
values and uniform arithmetic definitions in arbitrary structures. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open CertifiedPresentation (Binary Unary Rel Holds at₁ at₂ at₁_read at₂_read)

namespace Uniform


open Word Scene
open Encodable (encode)

abbrev Algebra := ∀ M : Model, Ops M

structure Effective (D : Algebra) : Prop where
  nil : ∀ {C : Scene}, C.Val (fun M _ => (D M).nil)
  valid : ∀ {C : Scene} {i j}, C.Val i → C.Val j → C.Ar (fun M s => (D M).valid (i M s) (j M s))
  edge : ∀ {C : Scene} {i j k}, C.Val i → C.Val j → C.Val k →
    C.Ar (fun M s => (D M).edge (i M s) (j M s) (k M s))
  join : ∀ {C : Scene} {i j}, C.Val i → C.Val j → C.Val (fun M s => (D M).join (i M s) (j M s))
  node : ∀ {C : Scene} {i j k}, C.Val i → C.Val j → C.Val k →
    C.Val (fun M s => (D M).node (i M s) (j M s) (k M s))
  emb : ∀ {C : Scene} {i j k}, C.Val i → C.Val j → C.Val k →
    C.Ar (fun M s => (D M).emb (i M s) (j M s) (k M s))
  idx : ∀ {C : Scene} {i j}, C.Val i → C.Val j → C.Val (fun M s => (D M).idx (i M s) (j M s))
  move : ∀ {C : Scene} {i j}, C.Val i → C.Val j → C.Val (fun M s => (D M).move (i M s) (j M s))
  step : ∀ {C : Scene} {i j k}, C.Val i → C.Val j → C.Val k →
    C.Ar (fun M s => (D M).step (i M s) (j M s) (k M s))
  hole : ∀ {C : Scene} {i j k l m}, C.Val i → C.Val j → C.Val k → C.Val l → C.Val m →
    C.Ar (fun M s => (D M).hole (i M s) (j M s) (k M s) (l M s) (m M s))
  atTime : ∀ {C : Scene} {i j}, C.Val i → C.Val j → C.Val (fun M s => (D M).atTime (i M s) (j M s))

structure Programs where
  valid : TestCode (fun x : ℕ × ℕ => ok x.1 (word x.2))
  edge : TestCode (fun x : Triple => mark x.1 x.2.1 x.2.2)
  join : FunctionCode (fun x : ℕ × ℕ => encode (word x.1 ++ word x.2))
  node : FunctionCode (fun x : Triple => encode ((x.1,x.2.1)::word x.2.2))
  emb : TestCode mapTest
  idx : FunctionCode (fun x : ℕ × ℕ => Word.idx x.1 x.2)
  move : FunctionCode (fun x : ℕ × ℕ => encode (shift x.1 (word x.2)))
  step : TestCode stepTest
  hole : TestCode slotTest
  atTime : FunctionCode (fun x : ℕ × ℕ => Word.get x.1 x.2)

theorem programs : Nonempty Programs := by
  open Primrec in
    have valid : PrimrecPred (fun x : ℕ × ℕ => ok x.1 (word x.2)) :=
      ok_pr.comp fst (readWord.comp snd)
    have edge : PrimrecPred (fun x : Triple => mark x.1 x.2.1 x.2.2) :=
      mark_pr fst (fst.comp snd) (snd.comp snd)
    have join : Primrec (fun x : ℕ × ℕ => Encodable.encode (word x.1 ++ word x.2)) :=
      Primrec.encode.comp (list_append.comp (readWord.comp fst) (readWord.comp snd))
    have node : Primrec (fun x : Triple => Encodable.encode ((x.1,x.2.1)::word x.2.2)) :=
      Primrec.encode.comp (list_cons.comp (Primrec.pair fst (fst.comp snd))
        (readWord.comp (snd.comp snd)))
    have move : Primrec (fun x : ℕ × ℕ => Encodable.encode (shift x.1 (word x.2))) :=
      Primrec.encode.comp (shift_pr.comp fst (readWord.comp snd))
    obtain ⟨a⟩ := testCode valid
    obtain ⟨b⟩ := testCode edge
    obtain ⟨d⟩ := functionCode join
    obtain ⟨e⟩ := functionCode node
    obtain ⟨f⟩ := map_code
    obtain ⟨g⟩ := functionCode (α:=ℕ × ℕ) (idx_pr.comp fst snd)
    obtain ⟨j⟩ := functionCode move
    obtain ⟨k⟩ := step_code
    obtain ⟨l⟩ := slot_code
    obtain ⟨m⟩ := functionCode (α:=ℕ × ℕ) (get_pr.comp fst snd)
    exact ⟨a,b,d,e,f,g,j,k,l,m⟩

variable (c : Programs)

noncomputable def Programs.ops (M : Model) : Ops M where
  nil := number M (encode ([] : Text))
  valid i j := c.valid.op M (pack i j)
  edge i j k := c.edge.op M (pack i (pack j k))
  join i j := c.join.op M (pack i j)
  node i j k := c.node.op M (pack i (pack j k))
  emb i j k := c.emb.op M (pack i (pack j k))
  idx i j := c.idx.op M (pack i j)
  move i j := c.move.op M (pack i j)
  step i j k := c.step.op M (pack i (pack j k))
  hole i j k l m := c.hole.op M (pack i (pack j (pack k (pack l m))))
  atTime i j := c.atTime.op M (pack i j)

theorem Programs.effective : Effective c.ops where
  nil := (Tm.number _ _).val
  valid hi hj := c.valid.ar (pack_val hi hj)
  edge hi hj hk := c.edge.ar (pack_val hi (pack_val hj hk))
  join hi hj := c.join.val (pack_val hi hj)
  node hi hj hk := c.node.val (pack_val hi (pack_val hj hk))
  emb hi hj hk := c.emb.ar (pack_val hi (pack_val hj hk))
  idx hi hj := c.idx.val (pack_val hi hj)
  move hi hj := c.move.val (pack_val hi hj)
  step hi hj hk := c.step.ar (pack_val hi (pack_val hj hk))
  hole hi hj hk hl hm := c.hole.ar (pack_val hi (pack_val hj (pack_val hk (pack_val hl hm))))
  atTime hi hj := c.atTime.val (pack_val hi hj)

theorem pack2 (i j : ℕ) : pack (M:=fullModel) i j = encode (i,j) := pack_std i j

theorem pack3 (i j k : ℕ) :
    pack (M:=fullModel) i (pack j k) = encode (i,j,k) := by
  rw [pack_std,pack_std]; rfl

theorem pack5 (i j k l m : ℕ) :
    pack (M:=fullModel) i (pack j (pack k (pack l m))) = encode (i,j,k,l,m) := by
  rw [pack_std,pack_std,pack_std,pack_std]; rfl

theorem Programs.standard : c.ops fullModel = ground := by
  rw [ops,ground,Ops.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Picture.number_std _
  · funext i j
    rw [pack2]
    exact propext (c.valid.std (i,j))
  · funext i j k
    rw [pack3]
    exact propext (c.edge.std (i,j,k))
  · funext i j
    rw [pack2]
    exact (c.join.std (i,j))
  · funext i j k
    rw [pack3]
    exact (c.node.std (i,j,k))
  · funext i j k
    rw [pack3]
    exact propext (c.emb.std (i,j,k))
  · funext i j
    rw [pack2]
    exact (c.idx.std (i,j))
  · funext i j
    rw [pack2]
    exact (c.move.std (i,j))
  · funext i j k
    rw [pack3]
    exact propext (c.step.std (i,j,k))
  · funext i j k l m
    rw [pack5]
    exact propext (c.hole.std (i,j,k,l,m))
  · funext i j
    rw [pack2]
    exact (c.atTime.std (i,j))

#print axioms programs
#print axioms Programs.standard

end Uniform

end BMSBounds.Forest

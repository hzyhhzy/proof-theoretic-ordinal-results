import Forest.Simulation
import Forest.Functions
import SeedPadding

/-! A computable map from the actual natural-number presentation to
word codes. Parent queries are the ones from the BM4 source. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (eligible Closed)

namespace Picture
open Encodable (encode)
open YesMetaZFC.BMS Word
variable {A B : BMSArray} {a : ValidArray} {h i j k r l m x y : ℕ}

open ConstructibleBridge
open ArithmeticPresentation (code_l decode_l decode_code_l norm_code_l)
open Primrec

def image (h x : ℕ) := encode (render h (decode_l x).val.raw)

theorem depth_pr : Primrec₂ depth :=
  (option_getD.comp (PrimitiveCoding.entry_l.comp (Primrec.pair fst (Primrec.pair snd (const 0))))
    (const 0)).to₂

theorem tip_pr {α : Type} [Primcodable α] {A : α → BMSArray} {j r : α → ℕ}
    (a : Primrec A) (b : Primrec j) (v : Primrec r) :
    Primrec (fun p => tip (A p) (j p) (r p)) :=
  option_getD.comp (option_map (PrimitiveCoding.parent_l.comp (a.pair (v.pair b)))
    (Primrec.succ.comp (depth_pr.comp (a.comp fst) snd)).to₂) (const 0)

theorem header_pr (h : ℕ) : Primrec₂ (header h) :=
  (Primrec.encode.comp (list_map (const (List.range h))
    (tip_pr (fst.comp fst) (snd.comp fst) (Primrec.succ.comp snd)).to₂)).to₂

theorem point_pr (h : ℕ) : Primrec₂ (point h) :=
  ((depth_pr.comp fst snd).pair ((header_pr h).comp fst snd)).to₂

theorem render_pr (h : ℕ) : Primrec (render h) :=
  list_map (list_range.comp list_length)
    ((point_pr h).comp fst (nat_add.comp (const 0) snd)).to₂

theorem image_pr (h : ℕ) : Primrec (image h) :=
  Primrec.encode.comp ((render_pr h).comp PrimitiveCoding.decode_l)

theorem seed_code (h t : ℕ) :
    image h (diagonalCode (h+1) t) = spine ground (tag h t) 0 (t+1) := by
  rw [image,diagonalCode,decode_code_l]
  exact seed_image h t

open StabilityFrame
open CertifiedPresentation (Rel Holds)

theorem peel {x y : ℕ} (ax : Comparison.Active (h+1) x) (ay : Comparison.Active (h+1) y)
    (lt : Rel (M:=fullModel) (Segment.raw (h+1)) y x) :
    ∃ z : ℕ, Comparison.Active (h+1) z ∧
      ground.step (zero fullModel) (image h x) (image h z) ∧
      (y = z ∨ Rel (M:=fullModel) (Segment.raw (h+1)) y z) := by
  have desc := (Segment.raw_read ay ax).mp lt
  have edge (z : GeneratedArray) (s : Step z.val (decode_l x).val) :
      ground.step (zero fullModel) (image h x) (encode (render h z.val.raw)) := by
    simp only [ground,image,word_code]
    exact simulate ax.2 s
  obtain ⟨z,u,s⟩ := Relation.TransGen.tail'_iff.mp desc
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp u with rfl | d
  · exact ⟨y,ay,edge (decode_l y) s,.inl rfl⟩
  · have az : Comparison.Active (h+1) (code_l z) :=
      ⟨norm_code_l _,by rw [decode_code_l]; exact (HeightDescent.step_le_l s).trans ax.2⟩
    exact ⟨code_l z,az,by rw [show image h (code_l z) = encode (render h z.val.raw)
      by rw [image,decode_code_l]]; exact edge z s,
      .inr ((Segment.raw_read ay az).mpr (by rwa [decode_code_l]))⟩

#print axioms image_pr
#print axioms peel

end Picture

end BMSBounds.Forest

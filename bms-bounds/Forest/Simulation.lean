import Forest.Blocks
import Forest.Laws
import Forest.Seed

/-! Every genuine strict BM4 expansion is one forest move. This direction
is sufficient, and does not presume that arbitrary forests are BM4 matrices. -/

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

open StandardCertificateTrace (below_iff)

theorem expanding (c : ExpansionContext a) (ht : HeightDescent.height_l a ≤ h+1) (n : ℕ) :
    Word.step 0 (render h a.raw) (render h (a.expand n).raw) := by
  right
  refine ⟨front h c,baseDepth c,header h a.raw c.parentColumn,tail h c,endDepth c,
    header h a.raw c.lastIndex,split_input c h,Nat.zero_le _,rise c,tail_high c h,?_⟩
  rcases Nat.eq_zero_or_pos c.maximalRow with z|pos
  · exact .inl ⟨n+1,flat c z h n⟩
  · have lt := lt_of_lt_of_le (has_row c) ht
    exact .inr ⟨c.maximalRow-1,n,last_mark c lt pos,raised c lt pos n⟩

theorem simulate {b : ValidArray} (ht : HeightDescent.height_l a ≤ h+1) (s : Step b a) :
    Word.step 0 (render h a.raw) (render h b.raw) := by
  obtain ⟨⟨n,rfl⟩,ne⟩ := s
  cases v : maximalParentRow a.raw with
  | some r =>
    obtain ⟨c⟩ := exists_expansionContext_of_maximalParentRow_eq_some v
    exact expanding c ht n
  | none =>
    cases len : a.raw.length with
    | zero =>
      exfalso
      apply ne
      apply ValidArray.ext
      rw [ValidArray.raw_expand,expand,expandRaw,len]
      have e := List.length_eq_zero_iff.mp len
      rw [e]; rfl
    | succ l =>
      have eq : expandRaw a.raw n = a.raw.take l := by simp [expandRaw,len,v]
      left
      refine ⟨point h a.raw l,?_⟩
      rw [ValidArray.raw_expand,expand,eq,render_take _ _ _ (by omega),render,len,span_cat,
        zero_add,span_one]

theorem number_std (n : ℕ) : number fullModel n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [number,ih]; rfl

def seed (h t : ℕ) := (BMSBounds.diagonal (h+1) t).val.raw
def tag (h t : ℕ) := header h (seed h t)

theorem seed_length (h t : ℕ) : (seed h t).length = t+1 := by
  simp only [seed,BMSBounds.diagonal,SeedExpansion.expand_l,SeedExpansion.length_l]

theorem seed_depth {j t : ℕ} (h : ℕ) (lt : j < t+1) :
    depth (seed h t) j = j := by
  simp only [seed,BMSBounds.diagonal,SeedExpansion.expand_l,SeedExpansion.raw_l,depth_trim]
  simp [depth,entry?,lt,List.replicate_succ]

theorem seed_scoped (h t : ℕ) (j : ℕ) (lt : j < t+1) :
    Scoped ground h (number fullModel j) (tag h t j) := by
  intro k i edge
  have s := scope h (seed h t) j (k:=k) (i:=i) edge
  rw [seed_depth h lt] at s
  rw [number_std,number_std]
  exact ⟨(below_iff ..).mpr s.1,(below_iff ..).mpr s.2⟩

theorem seed_suffix (h t j m : ℕ) (le : j+m ≤ t+1) :
    spine ground (tag h t) j m = encode (span h (seed h t) j m) := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    rw [spine,ih (j+1) (by omega),number_std,node_code,span_succ,point,seed_depth h (by omega)]
    rfl

theorem seed_image (h t : ℕ) :
    encode (render h (seed h t)) = spine ground (tag h t) 0 (t+1) := by
  rw [render,seed_length,seed_suffix _ _ _ _ (by omega)]

#print axioms simulate
#print axioms seed_image

end Picture

end BMSBounds.Forest

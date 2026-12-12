import Forest.Maps
import Forest.Unroot

/-! Verification of the numerical laws in the standard model. -/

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

open StandardCertificateTrace (below_iff)

@[simp] theorem word_node (d e g : ℕ) :
    word (ground.node d e g) = (d,e)::word g := word_code _

@[simp] theorem word_nil : word ground.nil = [] := word_code _

theorem node_code (d e : ℕ) (w : Text) : ground.node d e (encode w) = encode ((d,e)::w) := by
  change encode ((d,e)::word (encode w)) = _
  rw [word_code]

theorem bare_plug {d f i e b z : ℕ} (small : i < d)
    (s : slot [(d,f)] i e (word b) (word z)) :
    ∃ r a t, mark f r i ∧ emb (i+1) (d+1) t ∧ (∀ j, j < i+1 → idx t j = j) ∧
      z = ground.node d a (ground.move t b) ∧
      ∀ k j : ℕ, mark a k j → mark e k j ∨ (k < r ∧ mark f k j) := by
  obtain ⟨p,l,v,r,eq,ptr,_,image⟩ := s
  obtain ⟨rfl,h⟩ := only_last eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  refine ⟨r,mix r e f,insert i d,ptr,emb_insert small,?_,?_,?_⟩
  · intro j lt
    rw [idx_insert,if_pos lt]
  · rw [show ground.move (insert i d) b = encode (shift (insert i d) (word b)) from rfl,
        node_code]
    exact (code_word z).symm.trans (congrArg encode image)
  · intro k j edge
    unfold mark at edge
    rw [get_mix ptr] at edge
    split at edge
    · exact .inr ⟨by assumption,edge⟩
    · exact .inl edge

theorem step_law {d e g z : ℕ} (h : ok (d+1) (word g)) (nz : word g ≠ [])
    (s : step d ((d,e)::word g) (word z)) :
    (∃ y, ground.step (succ d) g y ∧ ground.valid (succ d) y ∧ z = ground.node d e y) ∨
    (∃ y, ground.step (succ d) g y ∧ ground.valid (succ d) y ∧ Copies ground (ground.node d e y) z) ∨
    Thread ground d e g z := by
  rcases step.under h nz s with ⟨y,t,r⟩|⟨y,m,t,r⟩|⟨w,l,v,r,m,eq,p,dl,hw,wz⟩
  · refine .inl ⟨encode y,?_,?_,?_⟩
    · simp only [ground,word_code]; exact t
    · simp only [ground,word_code]; exact t.valid h
    · rw [node_code]
      exact (code_word _).symm.trans (congrArg encode r)
  · refine .inr (.inl ⟨encode y,?_,?_,?_⟩)
    · simp only [ground,word_code]; exact t
    · simp only [ground,word_code]; exact t.valid h
    · rw [node_code,← code_word z,r]
      exact copy_steps _ _
  · right; right
    rw [← code_word g,eq,← code_word z,wz]
    exact thread_steps w l v r m p dl hw

theorem vertical (h : ℕ) : Vertical ground h := by
  constructor
  · intro d f z s
    change step d (word (ground.node d f ground.nil)) (word z) at s
    rw [word_node,word_nil] at s
    exact (code_word z).symm.trans (congrArg encode (single s))
  · intro d f i e b z lt _ _ s
    change slot (word (ground.node d f ground.nil)) i e (word b) (word z) at s
    rw [word_node,word_nil] at s
    obtain ⟨r,a,t,ptr,emb,pre,im,mix⟩ := bare_plug ((below_iff ..).mp lt) s
    refine ⟨r,a,t,ptr,emb,fun j jl => pre j ((below_iff ..).mp jl),im,?_⟩
    intro k j edge
    exact (mix k j edge).imp_right fun u => ⟨(below_iff ..).mpr u.1,u.2⟩
  · intro d f g i e b z h nz s
    change slot (word (ground.node d f g)) i e (word b) (word z) at s
    rw [word_node] at s
    obtain ⟨y,v,r⟩ := slot.right (f:=[(d,f)]) s (word_ne nz)
    refine ⟨encode y,?_,?_,?_⟩
    · simp only [ground,word_code]; exact v
    · simp only [ground,word_code]; exact v.valid h
    · rw [node_code]
      exact (code_word z).symm.trans (congrArg encode r)
  · intro d f g z h nz s
    change step d (word (ground.node d f g)) (word z) at s
    rw [word_node] at s
    exact step_law h (word_ne nz) s
  · exact fun a s => step.valid s a
  · exact fun a s => slot.valid s a

theorem rules (h : ℕ) : Rules ground h := ⟨maps h,horizontal,vertical h⟩

#print axioms rules


end Word

end BMSBounds.Forest

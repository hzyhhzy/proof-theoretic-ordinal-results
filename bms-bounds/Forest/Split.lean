import Forest.Valid

/-! Factoring a suffix move through an arbitrary left context. An active
root cannot lie in the left factor because all later points in its
subtree have strictly larger depth. -/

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

variable {d i e : ℕ} {f g w z p b : Text} {x : Point}

theorem divide (eq : f ++ g = p ++ x::w) (_nz : g ≠ [])
    (no : ∀ a, w ≠ a ++ g) :
    ∃ q, p = f ++ q ∧ g = q ++ x::w := by
  rcases List.append_eq_append_iff.mp eq with v|⟨a,rfl,r⟩
  · exact v
  · cases a with
    | nil => exact ⟨[],by simp,r.symm⟩
    | cons y a =>
      obtain ⟨_,r⟩ := List.cons.inj r
      exact (no a r).elim

theorem divide_last (eq : f ++ g = p ++ [x]) (nz : g ≠ []) :
    ∃ q, p = f ++ q ∧ g = q ++ [x] := by
  apply divide eq nz
  intro q
  simp [nz]

theorem divide_high (eq : f ++ g = p ++ x::w) (h : ok d g) (nz : g ≠ [])
    (a : high (d+1) w) : ∃ q, p = f ++ q ∧ g = q ++ x::w := by
  apply divide eq nz
  rintro q rfl
  cases g with
  | nil => contradiction
  | cons y g =>
    have le := (high_cons.mp (high_cat.mp a).2).1
    exact Nat.not_succ_le_self d ((ok_cons.mp h).1 ▸ le)

theorem slot.right (s : slot (f ++ g) i e b z) (nz : g ≠ []) :
    ∃ y, slot g i e b y ∧ z = f ++ y := by
  obtain ⟨p,l,v,r,eq,act,hi,rfl⟩ := s
  obtain ⟨q,rfl,e'⟩ := divide_last eq nz
  exact ⟨_,⟨q,l,v,r,e',act,hi,rfl⟩,List.append_assoc ..⟩

theorem step.right (s : step d (f ++ g) z) (h : ok d g) (nz : g ≠ []) :
    ∃ y, step d g y ∧ z = f ++ y := by
  rcases s with ⟨x,eq⟩ | ⟨p,i,e,w,l,v,eq,di,il,hi,body⟩
  · obtain ⟨q,rfl,hq⟩ := divide_last eq nz
    exact ⟨q,.inl ⟨x,hq⟩,rfl⟩
  · have deep : high (d+1) (w ++ [(l,v)]) :=
      high_cat.mpr ⟨hi.lower (by omega),high_cons.mpr ⟨by dsimp; omega, high_nil⟩⟩
    obtain ⟨q,rfl,hq⟩ := divide_high eq h nz deep
    rcases body with ⟨m,rfl⟩ | ⟨r,m,t,rfl⟩
    · exact ⟨_,.inr ⟨q,i,e,w,l,v,hq,di,il,hi,.inl ⟨m,rfl⟩⟩,List.append_assoc ..⟩
    · exact ⟨_,.inr ⟨q,i,e,w,l,v,hq,di,il,hi,.inr ⟨r,m,t,rfl⟩⟩,List.append_assoc ..⟩

theorem word_ne {g : ℕ} (nz : g ≠ ground.nil) : word g ≠ [] := by
  intro e
  exact nz ((code_word g).symm.trans (congrArg encode e))

theorem horizontal : Horizontal ground := by
  constructor
  · intro d; simp only [ground,word_code,ok_nil]
  · intro d f g a b
    simp only [ground,word_code]
    exact ok.cat a b
  · intro f; simp only [ground,word_code,List.append_nil,code_word]
  · intro d f g a
    change ok d (word (encode (((d:ℕ),(f:ℕ)) :: word g)))
    rw [word_code]
    exact ok_cons.mpr ⟨rfl,(show ok ((d:ℕ)+1) (word g) from a).1.lower (Nat.le_succ d)⟩
  · intro d z
    simp only [ground,word_code]
    exact no_step _ _
  · intro i e b z
    simp only [ground,word_code]
    exact no_slot _ _ _ _
  · intro d f g z _ vg nz s
    simp only [ground,word_code] at s
    obtain ⟨y,mv,eq⟩ := step.right s vg (word_ne nz)
    refine ⟨encode y,?_⟩
    simp only [ground,word_code]
    exact ⟨mv,mv.valid vg,(code_word _).symm.trans (congrArg encode eq)⟩
  · intro d f g i e b z _ vg nz _ s
    simp only [ground,word_code] at s
    obtain ⟨y,mv,eq⟩ := slot.right s (word_ne nz)
    refine ⟨encode y,?_⟩
    simp only [ground,word_code]
    exact ⟨mv,mv.valid vg,(code_word _).symm.trans (congrArg encode eq)⟩

end Word

end BMSBounds.Forest

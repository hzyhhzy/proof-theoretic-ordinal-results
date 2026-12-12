import Forest.Split

/-! Inverting the addition of a root. For a pointed substitution at the
new root the open forest below it supplies the entire iteration. -/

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

variable {d e i : ℕ} {w g z : Text} {x : Point}

theorem only_last {y : Point} (eq : [x] = w ++ [y]) : w = [] ∧ x = y := by
  cases w with
  | nil => exact ⟨rfl,(List.cons.inj eq).1⟩
  | cons t w => simp at eq

theorem single (s : step d [x] z) : z = [] := by
  rcases s with ⟨y,eq⟩|⟨p,i,f,w,l,v,eq,_⟩
  · exact (only_last eq).1
  · have := congrArg List.length eq
    simp at this
    omega

theorem step.under (h : ok (d+1) g) (nz : g ≠ []) (s : step d ((d,e)::g) z) :
    (∃ y, step (d+1) g y ∧ z = (d,e) :: y) ∨
    (∃ y m, step (d+1) g y ∧ z = copies ((d,e)::y) m) ∨
    (∃ w l v r m, g = w ++ [(l,v)] ∧ mark v r d ∧ d < l ∧ high (d+1) w ∧
      z = (d,e) :: branches w d l (mix r e v) m) := by
  rcases s with ⟨y,eq⟩ | ⟨p,i,f,w,l,v,eq,_,il,hi,body⟩
  · cases z with
    | nil => exact (nz (List.cons.inj eq).2).elim
    | cons x z =>
      obtain ⟨rfl,t⟩ := List.cons.inj eq
      exact .inl ⟨z,.inl ⟨y,t⟩,rfl⟩
  · cases p with
    | nil =>
      obtain ⟨same,rfl⟩ := List.cons.inj eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      rcases body with ⟨m,rfl⟩|⟨r,m,p,rfl⟩
      · exact .inr (.inl ⟨w,m,.inl ⟨_,rfl⟩,rfl⟩)
      · exact .inr (.inr ⟨w,l,v,r,m,rfl,p,il,hi,rfl⟩)
    | cons x p =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      have di : d+1 ≤ i := (high_cons.mp (high_cat.mp h.1).2).1
      left
      rcases body with ⟨m,rfl⟩|⟨r,m,y,rfl⟩
      · exact ⟨_,.inr ⟨p,i,f,w,l,v,rfl,di,il,hi,.inl ⟨m,rfl⟩⟩,rfl⟩
      · exact ⟨_,.inr ⟨p,i,f,w,l,v,rfl,di,il,hi,.inr ⟨r,m,y,rfl⟩⟩,rfl⟩

def timeCode (m : ℕ) (F : ℕ → Text) := encode ((List.range (m+1)).map (fun j => encode (F j)))

theorem time_read {m j : ℕ} {F : ℕ → Text} (le : j ≤ m) :
    ground.atTime (timeCode m F) j = encode (F j) := by
  change get (timeCode m F) j = _
  simp [timeCode,get,show j < m+1 by omega]

theorem copy_steps (w : Text) (m : ℕ) : Copies ground (encode w) (encode (copies w m)) := by
  refine ⟨timeCode m (copies w),m,time_read (Nat.zero_le m),time_read (le_refl m),?_⟩
  intro k hk
  have lt := (StandardCertificateTrace.below_iff ..).mp hk
  change ground.atTime _ ((k:ℕ)+1) = _
  rw [time_read lt,time_read lt.le]
  change encode _ = encode (word (encode w) ++ word (encode (copies w k)))
  rw [word_code,word_code,copies_succ]

theorem thread_steps (w : Text) (l v r m : ℕ) (p : mark v r d) (dl : d < l)
    (h : high (d+1) w) :
    Thread ground d e (encode (w ++ [(l,v)])) (encode ((d,e)::branches w d l (mix r e v) m)) := by
  let F := branches w d l (mix r e v)
  refine ⟨timeCode m F,m,?_,?_,?_⟩
  · change ground.step _ _ (ground.atTime _ (0:ℕ))
    rw [time_read (Nat.zero_le m)]
    simp only [ground, word_code]
    exact .inl ⟨(l,v),rfl⟩
  · rw [time_read (le_refl m)]
    change encode ((d,e)::word (encode (F m))) = _
    rw [word_code]
  · intro k hk
    have lt := (StandardCertificateTrace.below_iff ..).mp hk
    change ground.hole _ _ _ _ (ground.atTime _ ((k:ℕ)+1))
    rw [time_read lt,time_read lt.le]
    simp only [ground,word_code]
    exact ⟨w,l,v,r,rfl,p,h.branches dl _ _,branches_succ ..⟩

end Word

end BMSBounds.Forest

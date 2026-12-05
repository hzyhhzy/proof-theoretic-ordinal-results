import Z2BM4.Equality

/-! The order type of generated BM4 matrices with at most `h` rows.
The first expansions of the taller seed are cofinal in this initial segment. -/
namespace BMSBounds

open YesMetaZFC.BMS StabilityFrame Z2BM4

local instance generatedDescentWellOrder : IsWellOrder GeneratedArray GeneratedStrictDescent where
  wf := bm4WellOrdered.wellFounded
  trichotomous x y f g := (bm4WellOrdered.trichotomy x y).resolve_right (fun s => s.elim f g)

noncomputable def matrixRank (a : GeneratedArray) : Ordinal.{0} :=
  Ordinal.typein GeneratedStrictDescent a

/-- The strict order on the generated arrays with at most h physical rows. -/
abbrev Rows (h : Nat) := {a : GeneratedArray // HeightDescent.height_l a.val ≤ h}

abbrev RowLT (h : Nat) (a b : Rows h) := GeneratedStrictDescent a.val b.val

local instance rowsWellOrder (h : Nat) : IsWellOrder (Rows h) (RowLT h) :=
  inferInstanceAs (IsWellOrder _ (Subrel GeneratedStrictDescent _))

noncomputable def rowLimit (h : Nat) : Ordinal.{0} := Ordinal.type (RowLT h)

def diagonal (h t : Nat) : GeneratedArray :=
  ⟨(validSeed (h+1)).expand t, .expand (.seed _) _⟩

theorem diagonal_height (h t : Nat) : HeightDescent.height_l (diagonal h t).val ≤ h := by
  simpa only [diagonal,SeedExpansion.expand_l] using HeightDescent.diagonal_le_l h t

theorem height_le_of_descent {a b : GeneratedArray} (e : GeneratedStrictDescent a b) :
    HeightDescent.height_l a.val ≤ HeightDescent.height_l b.val := by
  induction e with
  | single s => exact HeightDescent.step_le_l s
  | tail _ s ih => exact ih.trans (HeightDescent.step_le_l s)

/-- A nonempty descent from the taller seed starts at one of its actual diagonals. -/
theorem below_seed_iff_diagonal (a : GeneratedArray) (h : Nat) :
    GeneratedStrictDescent a (Item1Reduction.Oracle.seedMatrix (h+1)) ↔
      ∃ t, a = diagonal h t ∨ GeneratedStrictDescent a (diagonal h t) := by
  have child {x : GeneratedArray} (s : GeneratedStep x (Item1Reduction.Oracle.seedMatrix (h+1))) :
      ∃ t, x = diagonal h t := by
    obtain ⟨t,eq⟩ := s.1
    exact ⟨t,Subtype.ext eq⟩
  have less (t : Nat) : GeneratedStrictDescent (diagonal h t) (Item1Reduction.Oracle.seedMatrix (h+1)) :=
    Item1Reduction.below_taller_seed bm4WellOrdered _ _ (Nat.lt_succ_of_le (diagonal_height h t))
  constructor
  · intro p
    cases p with
    | single e =>
      obtain ⟨t,eq⟩ := child e
      exact ⟨t,.inl eq⟩
    | tail prior e =>
      obtain ⟨t,eq⟩ := child e
      exact ⟨t,.inr (eq ▸ prior)⟩
  · rintro ⟨t,rfl|p⟩
    · exact less t
    · exact p.trans (less t)

theorem rows_iff_below_seed (h : Nat) (a : GeneratedArray) :
    HeightDescent.height_l a.val ≤ h ↔
      GeneratedStrictDescent a (Item1Reduction.Oracle.seedMatrix (h+1)) := by
  constructor
  · intro bound
    exact Item1Reduction.below_taller_seed bm4WellOrdered a _ (Nat.lt_succ_of_le bound)
  · intro below
    obtain ⟨t,rfl|e⟩ := (below_seed_iff_diagonal a h).mp below
    · exact diagonal_height h t
    · exact (height_le_of_descent e).trans (diagonal_height h t)

theorem rowLimit_eq_seedRank (h : Nat) :
    rowLimit h = matrixRank (Item1Reduction.Oracle.seedMatrix (h+1)) := by
  unfold rowLimit matrixRank
  rw [← Ordinal.type_subrel]
  apply le_antisymm <;> apply Ordinal.type_le_iff'.2
  · exact ⟨RelEmbedding.ofMonotone (fun a => ⟨a.val,(rows_iff_below_seed h _).mp a.property⟩)
      (fun _ _ p => p)⟩
  · exact ⟨RelEmbedding.ofMonotone (fun a => ⟨a.val,(rows_iff_below_seed h _).mpr a.property⟩)
      (fun _ _ p => p)⟩

theorem rowLimit_eq_iSup_diagonal (h : Nat) :
    rowLimit h = ⨆ t, Order.succ (matrixRank (diagonal h t)) := by
  rw [rowLimit_eq_seedRank]
  apply le_antisymm
  · by_contra! small
    obtain ⟨a,ha⟩ := Ordinal.typein_surj GeneratedStrictDescent
      (small.trans_le (Ordinal.typein_lt_type _ _).le)
    have below : GeneratedStrictDescent a (Item1Reduction.Oracle.seedMatrix (h+1)) :=
      (Ordinal.typein_lt_typein _).mp (ha ▸ small)
    obtain ⟨t,rfl|p⟩ := (below_seed_iff_diagonal a h).mp below
    · exact (not_lt_of_ge (Ordinal.le_iSup (fun t => Order.succ (matrixRank (diagonal h t))) t))
        (ha ▸ Order.lt_succ _)
    · have through := ((Ordinal.typein_lt_typein _).mpr p).trans (Order.lt_succ _)
      exact (not_lt_of_ge (Ordinal.le_iSup (fun t => Order.succ (matrixRank (diagonal h t))) t))
        (ha ▸ through)
  · apply Ordinal.iSup_le
    intro t
    exact Order.succ_le_iff.mpr ((Ordinal.typein_lt_typein _).mpr
      ((rows_iff_below_seed h _).mp (diagonal_height h t)))

theorem rowLimit_strictMono : StrictMono rowLimit := by
  apply strictMono_nat_of_lt_succ
  intro h
  rw [rowLimit_eq_seedRank, rowLimit_eq_seedRank]
  apply (Ordinal.typein_lt_typein _).mpr
  apply Item1Reduction.below_taller_seed bm4WellOrdered
  simp [Item1Reduction.Oracle.seedMatrix,HeightDescent.height_l,raw_validSeed,seed,trimHeight,
    supportHeight_replicate_zero,supportHeight_replicate_one]

theorem rowLimit_le_fixedPresentation (h : Nat) :
    rowLimit h ≤ Ordinal.type (fixedHeightPresentation h).lt := by
  apply Ordinal.type_le_iff'.mpr
  let code (a : Rows h) := ConstructibleBridge.ArithmeticPresentation.code_l a.val
  have active (a : Rows h) : Comparison.Active h (code a) := by
    refine ⟨ConstructibleBridge.ArithmeticPresentation.norm_code_l _,?_⟩
    simpa only [code,ConstructibleBridge.ArithmeticPresentation.decode_code_l] using a.property
  refine ⟨RelEmbedding.ofMonotone code (fun a b ab => ?_)⟩
  apply (CertifiedPresentation.Raw.standard h (code a) (code b)).mpr
  exact .inr (.inr ⟨active a,active b,by
    simpa only [code,ConstructibleBridge.ArithmeticPresentation.decode_code_l] using ab⟩)

theorem rowLimit_lt_z2Ordinal (h : Nat) : rowLimit h < z2Ordinal :=
  (rowLimit_strictMono (Nat.lt_succ_self h)).trans_le
    ((rowLimit_le_fixedPresentation (h+1)).trans (Ordinal.le_iSup _ (fixedHeightPresentation (h+1))))

end BMSBounds

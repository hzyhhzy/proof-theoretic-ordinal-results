import ACA.Diagram

/-! Enumerate countably many requirements. Each task and each literal
decision is handled at a finite stage, with all old literals retained. -/

namespace BMSBounds.ACA
open Ordinal
variable {R : ℕ → ℕ → Prop} {k : ℕ} {α β : Ordinal.{0}}

open ProofSearch

abbrev Req := (Literal → Prop) → Prop
variable [BM4Numeric.Palette] {G : Names}

structure Dense (R : ℕ → ℕ → Prop) (G : Names) (P : Req) : Prop where
  mono : ∀ {U V : Literal → Prop}, (∀ l, U l → V l) → P U → P V
  extend : ∀ {D : List Literal}, Possible R G D →
    ∃ E : List Literal, D ⊆ E ∧ Possible R G E ∧ P (· ∈ E)

variable {A : Type} [Countable A] [Nonempty A]

theorem schedule (p : A → Req) (work : ∀ i, Dense R G (p i))
    (start : Possible R G []) : ∃ b : AtomicBranch, ∀ i, p i b.facts := by
  classical
  letI : Countable Literal := Literal.code_injective.countable
  letI : Nonempty Literal := ⟨.equal (.numeral 0) (.numeral 0)⟩
  obtain ⟨f,all⟩ := exists_surjective_nat (Literal × A)
  let State := {D : List Literal // Possible R G D}
  have next (n : ℕ) (s : State) : ∃ t : State,
      s.val ⊆ t.val ∧ ((f n).1 ∈ t.val ∨ (f n).1.opposite ∈ t.val) ∧
      p (f n).2 (· ∈ t.val) := by
    rcases decision s.property (f n).1 with yes | no
    · obtain ⟨E,inc,ok,u⟩ := (work (f n).2).extend yes
      exact ⟨⟨E,ok⟩,fun _ h => inc (.tail _ h),.inl (inc (.head _)),u⟩
    · obtain ⟨E,inc,ok,u⟩ := (work (f n).2).extend no
      exact ⟨⟨E,ok⟩,fun _ h => inc (.tail _ h),.inr (inc (.head _)),u⟩
  choose step h using next
  let path : ℕ → State := fun n => Nat.rec (motive:=fun _ => State) ⟨[],start⟩ step n
  have inc {i j} (le : i ≤ j) : (path i).val ⊆ (path j).val := by
    induction le with
    | refl => exact List.Subset.refl _
    | @step j _ ih =>
      intro _ m
      exact (h j (path j)).1 (ih m)
  let L (l : Literal) := ∃ n, l ∈ (path n).val
  have cover (D : List Literal) (seen : ∀ l ∈ D, L l) : ∃ n, D ⊆ (path n).val := by
    induction D with
    | nil => exact ⟨0,by simp⟩
    | cons a d ih =>
      obtain ⟨i,m⟩ := seen a (.head _)
      obtain ⟨j,t⟩ := ih (fun l k => seen l (.tail _ k))
      refine ⟨max i j,?_⟩
      intro q u
      rcases List.mem_cons.mp u with rfl | r
      · exact inc (le_max_left ..) m
      exact inc (le_max_right ..) (t r)
  refine ⟨⟨L,?_,?_⟩,?_⟩
  · intro l
    obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨n,e⟩ := all (l,a)
    have d : (f n).1 ∈ (path (n+1)).val ∨ (f n).1.opposite ∈ (path (n+1)).val :=
      (h n (path n)).2.1
    rw [e] at d
    exact d.imp (fun r => ⟨n+1,r⟩) (fun r => ⟨n+1,r⟩)
  · intro D q
    obtain ⟨i,s⟩ := cover D q
    exact (path i).property.realizes D fun _ m => s m
  · intro a
    obtain ⟨l⟩ := ‹Nonempty Literal›
    obtain ⟨n,e⟩ := all (l,a)
    have d : p (f n).2 (· ∈ (path (n+1)).val) := (h n (path n)).2.2
    rw [e] at d
    exact (work a).mono (fun _ u => ⟨n+1,u⟩) d

#print axioms schedule

end BMSBounds.ACA

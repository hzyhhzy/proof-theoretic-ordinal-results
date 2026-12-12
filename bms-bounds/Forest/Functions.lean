import Forest.Packing

/-! Interpret a primitive recursive graph. In models where the graph has
no unique value we use zero. No totality theorem for a nonstandard
primitive recursion is being assumed. -/

namespace BMSBounds.Forest
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context Language)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open CertifiedPresentation (Binary Unary Rel Holds at₁ at₂ at₁_read at₂_read)

namespace Uniform


open Scene
open Encodable (encode)
variable {C : Scene} {M : Model} {φ : Binary} {x y : C.Arguments}

def exactAt (φ : Binary) (i j : Num M) :=
  Rel φ i j ∧ ∀ k, Rel φ i k → k = j

noncomputable def output (φ : Binary) (i : Num M) : Num M := by
  classical
  exact if e : ∃ j, exactAt φ i j then e.choose else zero M

theorem output_of_exact {i j : Num M} (v : exactAt φ i j) : output φ i = j := by
  classical
  have e := Exists.intro j v (p:=exactAt φ i)
  rw [output,dif_pos e]
  exact v.2 _ e.choose_spec.1

theorem output_eq (i j : Num M) :
    output φ i = j ↔ exactAt φ i j ∨ (¬(∃ k, exactAt φ i k)) ∧ zero M = j := by
  classical
  by_cases h : ∃ k, exactAt φ i k
  · rw [or_iff_left (fun a => a.1 h)]
    refine ⟨fun e => e ▸ ?_,output_of_exact⟩
    rw [output,dif_pos h]
    exact h.choose_spec
  · rw [output,dif_neg h,or_iff_right (fun a => h ⟨_,a⟩),and_iff_right h]

theorem exactAr (a : Arithmetic φ) (u : C.Tm x) (v : C.Tm y) :
    C.Ar (fun M s => exactAt φ (x M s) (y M s)) := by
  unfold exactAt
  apply Ar.and (Tm.rel a u v)
  apply Ar.all
  exact (Tm.rel a u.wk (Tm.last C)).imp ((Tm.last C).eq v.wk)

theorem outputAr (a : Arithmetic φ) (u : C.Tm x) (v : C.Tm y) :
    C.Ar (fun M s => output φ (x M s) = y M s) := by
  have e := Ar.ex (f:=fun M s k => exactAt φ (x M s) k)
    (exactAr a u.wk (Tm.last _))
  exact ((exactAr a u v).or (e.neg.and ((Tm.zero C).eq v))).congr
    (fun _ _ => (output_eq _ _).symm)

theorem outputVal (a : Arithmetic φ) (u : C.Val x) :
    C.Val (fun M s => output φ (x M s)) :=
  u.wk.bind (fun _ s i => output φ i = s.2) (outputAr a (Tm.last _) (Tm.last _).wk)

abbrev UnaryFn := ∀ M : Model, Num M → Num M
abbrev UnaryRel := ∀ M : Model, Num M → Prop

structure FunctionCode {α : Type} [Encodable α] (f : α → ℕ) where
  op : UnaryFn
  val : ∀ {C : Scene} {x}, C.Val x → C.Val (fun M s => op M (x M s))
  std : ∀ x, op fullModel (encode x) = f x

structure TestCode {α : Type} [Encodable α] (p : α → Prop) where
  op : UnaryRel
  ar : ∀ {C : Scene} {x}, C.Val x → C.Ar (fun M s => op M (x M s))
  std : ∀ x, op fullModel (encode x) ↔ p x

section
variable {α : Type} [Denumerable α] {f : α → ℕ} {p : α → Prop}

theorem functionCode (pr : Primrec f) : Nonempty (FunctionCode f) := by
  let g := fun n => f (Denumerable.ofNat α n)
  have pg : Primrec g := pr.comp (Primrec.ofNat α)
  obtain ⟨φ,n,r⟩ := CertifiedPresentation.Primitive.ofPrimrec (Primrec.nat_iff.mp pg)
  refine ⟨⟨fun _ => output φ,outputVal (binary_pure n),fun x => ?_⟩⟩
  have eq : g (encode x) = f x := by simp [g]
  exact output_of_exact ⟨(r _ _).mpr eq,fun y b => ((r _ _).mp b).symm.trans eq⟩

theorem testCode (pr : PrimrecPred p) : Nonempty (TestCode p) := by
  classical
  let f : α → ℕ := fun x => if p x then 0 else 1
  have pf : Primrec f := Primrec.ite pr (Primrec.const 0) (Primrec.const 1)
  obtain ⟨b⟩ := functionCode pf
  refine ⟨⟨fun M n => b.op M n = zero M,fun x => (b.val x).eq (Tm.zero _).val,fun x => ?_⟩⟩
  change b.op fullModel (encode x) = (0:ℕ) ↔ _
  rw [b.std]
  by_cases h : p x <;> simp [f,h]

def TestCode.neg (b : TestCode p) : TestCode (fun x => ¬p x) :=
  ⟨fun M n => ¬b.op M n,fun x => (b.ar x).neg,fun x => not_congr (b.std x)⟩

def TestCode.congr {q : α → Prop} (b : TestCode p) (eq : ∀ x, p x ↔ q x) : TestCode q :=
  ⟨b.op,b.ar,fun x => (b.std x).trans (eq x)⟩

/-- The auxiliary witness type can itself be an arbitrary finite
product of numbers and lists. A single number quantifier suffices. -/
def TestCode.ex {β : Type} [Denumerable β] {s : α × β → Prop}
    (b : TestCode s) : TestCode (fun x => ∃ y, s (x,y)) where
  op M x := ∃ j, b.op M (pack x j)
  ar v := by
    apply Ar.ex
    exact b.ar (pack_val v.wk (Tm.last _).val)
  std x := by
    have spec (y : β) :
        b.op fullModel (pack (M:=fullModel) (encode x) (encode y)) ↔ s (x,y) := by
      rw [pack_std]
      exact b.std (x,y)
    constructor
    · rintro ⟨j,t⟩
      exact ⟨Denumerable.ofNat β j,(spec _).mp (by rwa [Denumerable.encode_ofNat])⟩
    · rintro ⟨y,t⟩
      exact ⟨_,(spec y).mpr t⟩

end

end Uniform

end BMSBounds.Forest

import ACA.Names

/-! A countable table of names closed under numerical gates. Introduce
each gate after all its parameters have been assigned permanently. -/

namespace BMSBounds.ACA
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open ProofSearch
open ArithmeticSearch (Address Atom numParam setParam)
open DeclarationSearch (Params)
open GateSaturation (Spec)
open Form
variable [ops : BM4Numeric.Palette]

variable {F : SortContext sig}

private def index (p : Params F) : Atom F → ℕ
  | .equals _ _ => 0
  | .bit i _ => setParam p i

private theorem atom_eq {G H : Names} {p : Params F} {a : Atom F}
    (e : G (index p a) = H (index p a)) : atom G p a = atom H p a := by
  cases a with
  | equals => rfl
  | bit i t =>
    change G (setParam p i)=H (setParam p i) at e
    funext v x y
    simp only [atom,e]

private theorem gate_eq (s : Spec) {G H : Names}
    (l : G (index s.params s.left)=H (index s.params s.left))
    (r : G (index s.params s.right)=H (index s.params s.right)) : gate G s = gate H s := by
  apply Name.ext
  simp only [gate,atom_eq l,atom_eq r]

private def stages (a : ℕ → Spec) : ℕ → Names
  | 0 => fun _ => root
  | n+1 => Function.update (stages a n) (n+1) (gate (stages a n) (a n))

private theorem retained (a : ℕ → Spec) {i n : ℕ} (le : i ≤ n) :
    stages a n i = stages a i i := by
  induction le with
  | refl => rfl
  | step h ih =>
    rw [stages,Function.update_of_ne (Nat.lt_succ_of_le h).ne]
    exact ih

structure Registered (G : Names) : Prop where
  base : G 0 = root
  find : ∀ s : Spec, ∃ i, G i = gate G s

theorem register : ∃ G, Registered G := by
  letI : Nonempty Spec := ⟨⟨[],.nil,.equals .atNumber .witness,.equals .witness .witness⟩⟩
  obtain ⟨f,onto⟩ := exists_surjective_nat Spec
  let a (n : ℕ) := f n.unpair.1
  let G i := stages a i i
  refine ⟨G,rfl,?_⟩
  intro s
  obtain ⟨j,e⟩ := onto s
  let b := max (index s.params s.left) (index s.params s.right)
  let n := Nat.pair j b
  have h : b ≤ n := Nat.right_le_pair ..
  have z : a n = s := by simp [a,n,e]
  refine ⟨n+1,?_⟩
  change stages a (n+1) (n+1) = _
  rw [stages,Function.update_self,z]
  exact gate_eq _ (retained a ((le_max_left ..).trans h))
    (retained a ((le_max_right ..).trans h))

#print axioms register

end BMSBounds.ACA

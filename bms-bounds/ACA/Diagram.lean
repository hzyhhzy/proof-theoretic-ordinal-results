import ACA.Register
import ACA.Uniform

/-! Finite signed diagrams. A diagram without a uniform refutation has
a standard numerical instantiation, with arbitrary set interpretations. -/

namespace BMSBounds.ACA
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open ProofSearch
open ArithmeticSearch (Address Atom numParam setParam)
open DeclarationSearch (Params)
open GateSaturation (Spec)
open Form
variable [ops : BM4Numeric.Palette]
variable {G : Names} {R : ℕ → ℕ → Prop} {D : List Literal}
open Ordinal

def read (G : Names) (v : Val) : Literal → Form
  | .equal t u => test (decide (t.eval v = u.eval v))
  | .distinct t u => (test (decide (t.eval v = u.eval v))).dual
  | .member i t => (G i).read v (t.eval v)
  | .absent i t => ((G i).read v (t.eval v)).dual

theorem read_opposite (G : Names) (v : Val) (l : Literal) :
    read G v l.opposite = (read G v l).dual := by
  cases l <;> simp only [Literal.opposite,read,dual_dual]

theorem read_atom (G : Names) (v : Val) {F} (p : Params F) (a : Atom F) (t u : NumericTerm) :
    read G v (a.fact p t u) = atom G p a v (t.eval v) (u.eval v) := by
  cases a <;> simp only [Atom.fact,atom,read,value_symbol]

theorem readLocal (G : Names) (l : Literal) : Local (fun v => read G v l) := by
  cases l with
  | equal t u =>
    exact (termLocal t).both (termLocal u) (fun x y => test (decide (x=y)))
  | distinct t u =>
    exact (termLocal t).both (termLocal u) (fun x y => (test (decide (x=y))).dual)
  | member i t => exact (G i).support.both (termLocal t) (fun f x => f x)
  | absent i t => exact (G i).support.both (termLocal t) (fun f x => (f x).dual)

theorem readSmall (G : Names) (l : Literal) : Uniform (fun v => read G v l) := by
  cases l with
  | equal | distinct => exact ⟨1,fun _ => trivial⟩
  | member i t =>
    obtain ⟨n,h⟩ := (G i).depth
    exact ⟨n,fun v => h v _⟩
  | absent i t =>
    obtain ⟨n,h⟩ := (G i).depth
    exact ⟨n,fun v => (h v _).dual⟩

def context (G : Names) : List Literal → Family
  | [], _ => ∅
  | l::D, v => insert (read G v l) (context G D v)

theorem contextLocal (G : Names) (D : List Literal) : Local (context G D) := by
  induction D with
  | nil => exact Local.const _
  | cons a _ ih => exact (readLocal G a).both ih insert

theorem here (G : Names) (v : Val) {l : Literal} (m : l ∈ D) : read G v l ∈ context G D v := by
  induction D with
  | nil => cases m
  | cons a _ ih =>
    rcases List.mem_cons.mp m with rfl | t
    · exact Set.mem_insert ..
    · exact Set.mem_insert_of_mem _ (ih t)

theorem contextSmall (G : Names) (D : List Literal) :
    ∃ n, ∀ v l, l ∈ D → Small n (read G v l) := by
  induction D with
  | nil => exact ⟨0,by simp⟩
  | cons a _ ih =>
    obtain ⟨n,p⟩ := readSmall G a
    obtain ⟨m,q⟩ := ih
    refine ⟨max n m,?_⟩
    intro v l h
    rcases List.mem_cons.mp h with rfl | r
    · exact (p v).up (le_max_left ..)
    · exact (q v _ r).up (le_max_right ..)

def Possible (R : ℕ → ℕ → Prop) (G : Names) (D : List Literal) :=
  ¬Refutes R (context G D)

/-- We do not need one assignment realizing the full diagram. Each
finite sublist gets its own assignment, possibly with unrelated values. -/
theorem Possible.realizes (p : Possible R G D) (E : List Literal) (inc : ∀ l ∈ E, l ∈ D) :
    ∃ (v : Val) (s : ℕ → ℕ → Prop), ∀ l ∈ E, l.holds v s := by
  by_contra no
  obtain ⟨n,h⟩ := contextSmall G D
  apply p
  refine ⟨0,cost n,cost_small n,fun v => ?_⟩
  have impossible := (no_set_interpretation_iff E v).mp
    (fun ⟨s,ok⟩ => no ⟨v,s,ok⟩)
  rcases impossible with ⟨x,y,m,e⟩|⟨x,y,m,e⟩|⟨i,x,y,a,b,e⟩
  · exact .bad (by simpa [read,e] using here G v (inc _ m))
  · exact .bad (by simpa [read,e,dual] using here G v (inc _ m))
  · have u := here G v (inc _ a)
    have w := here G v (inc _ b)
    apply Der.identity (h v _ (inc _ a)) u
    simpa only [read,e] using w

theorem decision (p : Possible R G D) (l : Literal) :
    Possible R G (l::D) ∨ Possible R G (l.opposite::D) := by
  by_contra! bad
  apply p
  apply refute_cut (P:=context G D) (readSmall G l)
  · exact not_not.mp bad.1
  · have e : context G (l.opposite::D) =
        fun v => insert (read G v l).dual (context G D v) := by
      funext v
      rw [context,read_opposite]
    rw [←e]
    exact not_not.mp bad.2

#print axioms Possible.realizes

end BMSBounds.ACA

import Forest.Oracle

/-! Use a uniformly arithmetical operation in a fixed context with
arbitrary set parameters. -/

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
variable {M : Model} {D : Algebra}

def free (B F : SortContext sig) : Scene :=
  ⟨fun M => Env M B F,B,F,fun _ e => e⟩

theorem term {B F} (t : NT B F) : (free B F).Val (fun _ e => t.eval e) :=
  Tm.val ⟨t,fun _ _ => rfl⟩

theorem specialize (C : Context M) {p : (free C.B C.F).Test}
    (s : (free C.B C.F).Ar p) : C.Ar (fun v => p M (C.atEnv v)) := by
  obtain ⟨φ,a,h⟩ := s
  exact ⟨φ,arithmeticWithParameters _ a,fun v => h M (C.atEnv v)⟩

theorem Effective.readable (e : Effective D) (M : Model) : Readable (D M) := by
  constructor
  · intro C _ _ hi hj
    obtain ⟨i,ei⟩ := hi
    obtain ⟨j,ej⟩ := hj
    simpa only [ei,ej] using
      specialize C (e.valid (term i) (term j))
  · intro C _ _ _ hi hj hk
    obtain ⟨i,ei⟩ := hi
    obtain ⟨j,ej⟩ := hj
    obtain ⟨k,ek⟩ := hk
    simpa only [ei,ej,ek] using
      specialize C (e.edge (term i) (term j) (term k))
  · intro C _ _ _ hi hj hz
    obtain ⟨i,ei⟩ := hi
    obtain ⟨j,ej⟩ := hj
    obtain ⟨z,ez⟩ := hz
    simpa only [ei,ej,ez] using
      specialize C ((e.join (term i) (term j)).eq (term z))
  · intro C _ _ _ _ hi hj hk hz
    obtain ⟨i,ei⟩ := hi
    obtain ⟨j,ej⟩ := hj
    obtain ⟨k,ek⟩ := hk
    obtain ⟨z,ez⟩ := hz
    simpa only [ei,ej,ek,ez] using
      specialize C ((e.node (term i) (term j) (term k)).eq (term z))
  · intro C _ _ _ hi hj hk
    obtain ⟨i,ei⟩ := hi
    obtain ⟨j,ej⟩ := hj
    obtain ⟨k,ek⟩ := hk
    simpa only [ei,ej,ek] using
      specialize C (e.emb (term i) (term j) (term k))
  · intro C _ _ _ hi hj hz
    obtain ⟨i,ei⟩ := hi
    obtain ⟨j,ej⟩ := hj
    obtain ⟨z,ez⟩ := hz
    simpa only [ei,ej,ez] using
      specialize C ((e.idx (term i) (term j)).eq (term z))
  · intro C _ _ _ hi hj hz
    obtain ⟨i,ei⟩ := hi
    obtain ⟨j,ej⟩ := hj
    obtain ⟨z,ez⟩ := hz
    simpa only [ei,ej,ez] using
      specialize C ((e.move (term i) (term j)).eq (term z))
  · intro C _ _ _ hi hj hk
    obtain ⟨i,ei⟩ := hi
    obtain ⟨j,ej⟩ := hj
    obtain ⟨k,ek⟩ := hk
    simpa only [ei,ej,ek] using
      specialize C (e.step (term i) (term j) (term k))
  · intro C _ _ _ _ _ hi hj hk hl hm
    obtain ⟨i,ei⟩ := hi
    obtain ⟨j,ej⟩ := hj
    obtain ⟨k,ek⟩ := hk
    obtain ⟨l,el⟩ := hl
    obtain ⟨m,em⟩ := hm
    simpa only [ei,ej,ek,el,em] using
      specialize C (e.hole (term i) (term j) (term k) (term l) (term m))
  · intro C _ _ _ hi hj hz
    obtain ⟨i,ei⟩ := hi
    obtain ⟨j,ej⟩ := hj
    obtain ⟨z,ez⟩ := hz
    simpa only [ei,ej,ez] using
      specialize C ((e.atTime (term i) (term j)).eq (term z))

theorem FunctionCode.localize {α : Type} [Encodable α] {f : α → ℕ}
    (a : FunctionCode f) {C : Context M} {x y}
    (u : C.Tm x) (v : C.Tm y) :
    C.Ar (fun t => a.op M (x t) = y t) := by
  obtain ⟨i,r⟩ := u
  obtain ⟨j,s⟩ := v
  simpa only [r,s] using specialize C ((a.val (term i)).eq (term j))

end Uniform

end BMSBounds.Forest

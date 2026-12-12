import Ramified.PathTable

/-! Unary search on names. One step asks for a witness for two
parameters in the parent chart, using three numerical coordinates. -/

namespace BMSBounds.Ramified
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

open RelativeChains (Program extend newest termExt valueExt graphAr)
namespace Catalogue
variable {K : Catalogue M} {X x y w s : Bits M} {b : Num M} {d : Nat}
variable {C : ColumnDescent.Context M}


def command (i j q : Num M) := pair i (pair j q)

def step (K : Catalogue M) (X : Bits M) (d : Nat) : Path.Rule M := fun a b p =>
  (∃ i j q, b=command i j q) ∧ ∀ i j q, b=command i j q →
    K.Certificate X d (K.prior a i) (K.prior a j) q (fst p) (fst (snd p)) (snd (snd p))

theorem step_level (hm : Theory.Models M (theory n)) (r : K.Readable X) (d : Nat) :
    Path.Level X d (K.step X d) := by
  intro C a b p t u k v
  unfold step
  apply Proj.both
  · apply Proj.ar; unfold command; col_arith
  apply Proj.all hm
  apply Proj.all hm
  apply Proj.all hm
  apply Proj.imp
  · apply Proj.ar; unfold command; col_arith
  apply certLevel hm r
  all_goals try unfold fst
  all_goals try unfold snd
  all_goals repeat' with_reducible (first | apply r.project | col_atom)

theorem viewStep (hm : Theory.Models M (theory n)) {a p} (pp : Present p)
    (m : K.step X d a b p) {i j q} (e : b=command i j q) :
    K.select X d (K.prior a i) (K.prior a j) q (fst p) :=
  ⟨_,(pp.part hm _).part hm _,_,(pp.part hm _).part hm _,m.2 i j q e⟩

theorem deterministic (hm : Theory.Models M (theory n)) (o : K.Ordered) (X : Bits M) (d : Nat) :
    Path.Deterministic (K.step X d) := by
  intro a p q b _ pp pq m u
  obtain ⟨i,j,r,e⟩ := m.1
  exact o.unique (selected_first hm (pp.part hm _) (viewStep hm pp m e))
    (selected_first hm (pq.part hm _) (viewStep hm pq u e))

theorem reaches_ok {p i} (os : K.ok s)
    (t : Path.Reaches (K.step X d) s i p) : K.ok p := by
  obtain ⟨F,_,G,pG,g,fi,rfl⟩ := t
  rcases g i fi with ⟨_,e⟩ | ⟨⟨j,b,rfl,_⟩,r⟩
  · exact e.symm ▸ os
  · have u := r j b rfl
    obtain ⟨x,y,q,e⟩ := u.1
    exact (succ_evidence.mp (u.2 x y q e).1).1

theorem realizes (hm : Theory.Models M (theory n)) (le : d+2 ≤ n)
    (r : K.Readable X) (o : K.Ordered) (c : Rich X K.dom) {a : Bits M}
    (i j q : Num M) (ax : K.dom (K.prior a i)) (ay : K.dom (K.prior a j))
    (yes : ∃ w, K.dom w ∧ Task X (d+2) K.dom (K.prior a i) (K.prior a j) q w) :
    ∃ p, Present p ∧ K.step X d a (command i j q) p ∧
      Task X (d+2) K.dom (K.prior a i) (K.prior a j) q (K.val (fst p)) := by
  obtain ⟨u,pu,sel⟩ := (selection hm le r o c).exists_of ax ay ((wins_iff hm c _ ax ay q).mpr yes)
  have m := selected_first hm pu sel
  obtain ⟨T,pT,U,pU,f⟩ := sel
  have pr := present_mix hm pu (present_mix hm pT pU)
  refine ⟨_,pr,⟨⟨i,j,q,rfl⟩,?_⟩,?_⟩
  · intro x y k e
    obtain ⟨rfl,p⟩ := FragmentPairing.injective hm e
    obtain ⟨rfl,rfl⟩ := FragmentPairing.injective hm p
    simp only [fst_mix hm,snd_mix hm]
    exact f
  · rw [fst_mix hm]
    exact (qualifies_iff hm c (show K.dom (K.val u) from ⟨u,pu,m.2.1,rfl⟩)).mp m.2.2.1

end Catalogue

end BMSBounds.Ramified

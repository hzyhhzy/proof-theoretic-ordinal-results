import Copying

/-! A row that copies its own positive diagrams can contain a pair which
is absent from the canonical row on the very same order. -/
namespace BMSBounds.PositiveRowCounterexample

open Z2BM4.RowReflection

private abbrev L := Nat × Nat
private abbrev lt := Prod.Lex (· < · : Nat → Nat → Prop) (· < · : Nat → Nat → Prop)
private theorem wf : WellFounded lt := (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
private theorem tr {a b c : L} (ab : lt a b) (bc : lt b c) : lt a c := by
  have ab := Prod.lex_iff.mp ab; have bc := Prod.lex_iff.mp bc
  apply Prod.lex_iff.mpr
  omega

private abbrev a : L := (1,0)
private abbrev b : L := (1,1)
private abbrev c : L := (1,2)
private noncomputable abbrev rows := row lt wf 1

/-- Every finite subtuple of the second block in a finite tail is moved
above all earlier finite labels; the finite labels remain fixed. -/
private theorem compress (n q : Nat) (f : Fin n → L) (under : ∀ i, lt (f i) (1,q)) :
    ∃ g : Fin n → L, (∀ i, lt (g i) a) ∧ (∀ i, lt (f i) a → g i=f i) ∧
      ∀ i j, lt (f i) (f j) → lt (g i) (g j) := by
  let cap := Finset.univ.sup (fun i => (f i).2)
  let g (i : Fin n) : L := (0,if (f i).1=0 then (f i).2 else cap+1+(f i).2)
  have maxed (i : Fin n) : (f i).2 ≤ cap := Finset.le_sup (f := fun j => (f j).2) (Finset.mem_univ i)
  have head (i : Fin n) : (f i).1 ≤ 1 := by have hi := (Prod.lex_iff.mp (under i)); omega
  refine ⟨g,fun i => Prod.lex_iff.mpr (.inl (show 0<1 by decide)),?_,?_⟩
  · intro i hi
    have eq : (f i).1=0 := by have h := Prod.lex_iff.mp hi; change _<1 ∨ _=1 ∧ _<0 at h; omega
    exact Prod.ext eq.symm (by simp [g,eq])
  · intro i j ij
    apply Prod.lex_iff.mpr; right; refine ⟨rfl,?_⟩
    have h := Prod.lex_iff.mp ij
    have ui := head i; have uj := head j; have bi := maxed i
    simp only [g]
    split <;> split <;> omega

/-- Finite ordinals have no outgoing canonical edge: pin their immediate
predecessor. At zero even a singleton has no image below the pivot. -/
private theorem noFinite (i : Nat) (y : L) : ¬rows 0 (0,i) y := by
  intro edge
  obtain ⟨under,_,ref⟩ := (row_iff lt wf tr 1 0 (0,i) y).mp edge
  cases i with
  | zero =>
    obtain ⟨g,word⟩ := ref 1 (fun _ => (0,0)) (fun _ => False) (fun _ => under) (fun _ h => h.elim)
    have v := Prod.lex_iff.mp (word.below 0)
    change _<0 ∨ _=0 ∧ _<0 at v; omega
  | succ i =>
    let f (j : Fin 2) : L := if j=0 then (0,i) else (0,i+1)
    have first : lt (0,i) (0,i+1) := Prod.lex_iff.mpr (.inr ⟨rfl,Nat.lt_succ_self i⟩)
    have all (j : Fin 2) : lt (f j) y := by simp only [f]; split <;> first | exact tr first under | exact under
    obtain ⟨g,word⟩ := ref 2 f (fun j => j=0) all (by intro j h; simp [f,h,first])
    have eq := word.fixes 0 rfl
    have lo := word.order 0 1 (by simpa [f] using first)
    have hi := Prod.lex_iff.mp (word.below 1)
    rw [eq] at lo
    have ho := Prod.lex_iff.mp lo
    simp only [f,if_pos rfl] at ho
    change (g 1).1 < 0 ∨ (g 1).1 = 0 ∧ (g 1).2 < i+1 at hi
    omega

private theorem firstEdge : rows 0 a b := by
  apply (row_iff lt wf tr ..).mpr
  refine ⟨Prod.lex_iff.mpr (.inr ⟨rfl,by decide⟩),by decide,?_⟩
  intro n f fixed under pins
  obtain ⟨g,bounds,same,order⟩ := compress n 1 f under
  refine ⟨g,bounds,fun i hi => same i (pins i hi),order,?_,fun k hi => by omega⟩
  intro k kh i j has
  obtain rfl : k=0 := by omega
  have rij := ((row_iff lt wf tr ..).mp has).1
  have h := Prod.lex_iff.mp rij
  have hb := Prod.lex_iff.mp (under j)
  change _<1 ∨ _=1 ∧ _<1 at hb
  have domain : (f i).1=0 := by omega
  have fin : f i=(0,(f i).2) := Prod.ext domain rfl
  exact (noFinite _ _ (fin ▸ has)).elim

private theorem missing : ¬rows 0 a c := by
  intro edge
  obtain ⟨_,_,ref⟩ := (row_iff lt wf tr ..).mp edge
  let f (i : Fin 2) : L := if i=0 then a else b
  have below (i : Fin 2) : lt (f i) c := by simp only [f]; split <;> apply Prod.lex_iff.mpr <;> exact Or.inr ⟨rfl,by decide⟩
  obtain ⟨g,word⟩ := ref 2 f (fun _ => False) below (fun _ h => h.elim)
  have copied := word.edges 0 (by decide) 0 1 (by simpa [f] using firstEdge)
  have low := Prod.lex_iff.mp (word.below 0)
  change _<1 ∨ _=1 ∧ _<0 at low
  have finite : g 0=(0,(g 0).2) := Prod.ext (by omega) rfl
  exact noFinite _ _ (finite ▸ copied)

def sparse (k : Nat) (x y : Nat × Nat) := k=0 ∧ x=(1,0) ∧ y=(1,2)

theorem sparse_reflects {x y : L} {k : Nat} (edge : sparse k x y) :
    Reflects lt 1 k sparse (fun l u => sparse l u y) (fun l u => sparse l u x) x y := by
  obtain ⟨rfl,rfl,rfl⟩ := edge
  intro n f fixed under pins
  obtain ⟨g,bounds,same,order⟩ := compress n 2 f under
  refine ⟨g,bounds,fun i hi => same i (pins i hi),order,?_,fun l hl => by omega⟩
  rintro l hl i j ⟨_,_,endAt⟩
  have no := Prod.lex_iff.mp (endAt ▸ under j)
  change 1<1 ∨ 1=1 ∧ 2<2 at no; omega

theorem sparse_positive_not_canonical :
    (∀ k x y, sparse k x y → lt x y) ∧
    (∀ k x y z, sparse k x y → sparse k y z → sparse k x z) ∧
    (∀ k x y, sparse k x y → Reflects lt 1 k sparse (fun l u => sparse l u y) (fun l u => sparse l u x) x y) ∧
    sparse 0 a c ∧ ¬row lt wf 1 0 a c := by
  refine ⟨?_,?_,fun _ _ _ => sparse_reflects,⟨rfl,rfl,rfl⟩,missing⟩
  · rintro _ _ _ ⟨_,rfl,rfl⟩; exact Prod.lex_iff.mpr (.inr ⟨rfl,by decide⟩)
  · rintro _ _ _ _ ⟨_,_,rfl⟩ ⟨_,h,_⟩; cases h

#print axioms sparse_positive_not_canonical
end BMSBounds.PositiveRowCounterexample

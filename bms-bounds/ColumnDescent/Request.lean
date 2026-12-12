import ColumnDescent.Encode

/-! A request with the lower tuple as its only varying real parameter.
All the comparisons in `matrix` are between named columns. The filter
describes precisely the failures that would contradict downward
reflection to a column of the proposed new block. -/

namespace BMSBounds.ColumnDescent
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
variable {M : Structure.{0,0,0,0} sig}
open Context (Ar Tm V)
open OrdinalChart (Code)
open DiagramFormula (historyEntry)
open CodedLabelSequences (Level Appends)
variable {X U : Real M} {h n : Nat} {L : Language (bits X) h}
open GraphRow (Tuple EntryValue)
open FragmentTests (ReadsTable)
open Family (Mask)

namespace Language
variable (L : Language (bits X) h)

/-- Each link between named codes includes eligibility of both ends. -/
def ordinary (a b : Bits M) := L.good a ∧ L.good b ∧ owns b a
def coloured (l : Num M) (a b : Bits M) :=
  L.good a ∧ L.good b ∧ L.link l a b

theorem ordinaryAr {C : Context M} {a b} (x : C.V (fun _ => bits X)) (u : C.V a) (v : C.V b) :
    C.Ar (fun t => L.ordinary (a t) (b t)) :=
  (L.goodAr x u).and ((L.goodAr x v).and (v.owns u))

theorem colouredAr {C : Context M} {l a b} (x : C.V (fun _ => bits X)) (d : C.Tm l)
    (u : C.V a) (v : C.V b) : C.Ar (fun t => L.coloured (l t) (a t) (b t)) :=
  (L.goodAr x u).and ((L.goodAr x v).and (L.linkAr x d u v))

def matrix (m : Mask M) (w z : Num M) (p v : Bits M) : Prop :=
  (∀ j, below j z → L.good (part v j)) ∧
  (∀ i, below i w → ∀ j, below j z →
    L.ordinary (part p i) (part v j) ∧
    ∀ l, below l (number M h) → m.into i j l → L.coloured l (part p i) (part v j)) ∧
  (∀ i, below i z → ∀ j, below j z →
    (m.order i j → L.ordinary (part v i) (part v j)) ∧
    ∀ l, below l (number M h) → m.row i j l → L.coloured l (part v i) (part v j))

def exclude (m : Mask M) (z : Num M) (v : Bits M) (l j i e : Num M) :=
  below j z ∧ m.up j l ∧ ¬ L.test l e (part (part v j) i) (part v j)

def ask (m : Mask M) (k w z : Num M) (p a : Bits M) :=
  ∃ v, owns a v ∧ L.matrix m w z p v ∧
    ∀ l, below l k → ∀ j i e, L.exclude m z v l j i e →
      ¬ L.test l e (part (part v j) i) a

def pack (w z u d r s : Num M) := pair w (pair z (pair u (pair d (pair r s))))

def positive : Matrix M := fun e p v => ∃ w z u d r s,
  e = pack w z u d r s ∧ L.matrix (flags (bits X) u d r s) w z p v

def negative : FilterTest M := fun e _ v l j i b => ∃ w z u d r s,
  e = pack w z u d r s ∧ L.exclude (flags (bits X) u d r s) z v l j i b

macro "request_atom " L:ident : tactic => `(tactic| first
  | apply Language.ordinaryAr $L
  | apply Language.colouredAr $L
  | apply Language.goodAr $L
  | apply Language.testAr $L
  | apply flagAr
  | col_atom)

set_option maxHeartbeats 1200000 in
theorem matrixAr {C : Context M} {w z u d r s p v} (x : C.V (fun _ => bits X))
    (a : C.Tm w) (b : C.Tm z) (c : C.Tm u) (f : C.Tm d) (g : C.Tm r) (_q : C.Tm s)
    (hp : C.V p) (hv : C.V v) :
    C.Ar (fun t => L.matrix (flags (bits X) (u t) (d t) (r t) (s t)) (w t) (z t) (p t) (v t)) := by
  unfold matrix
  simp only [flags]
  repeat' with_reducible request_atom L

theorem excludeAr {C : Context M} {z u d r s v l j i b} (x : C.V (fun _ => bits X))
    (a : C.Tm z) (_c : C.Tm u) (_f : C.Tm d) (_g : C.Tm r) (q : C.Tm s) (hv : C.V v)
    (hl : C.Tm l) (hj : C.Tm j) (hi : C.Tm i) (hb : C.Tm b) :
    C.Ar (fun t => L.exclude (flags (bits X) (u t) (d t) (r t) (s t)) (z t) (v t)
      (l t) (j t) (i t) (b t)) := by
  unfold exclude
  simp only [flags]
  repeat' with_reducible request_atom L

set_option maxHeartbeats 800000 in
theorem positiveAr : ArithmeticMatrix (bits X) L.positive := by
  intro C e p v x y hp hv
  unfold positive pack
  repeat' with_reducible (first | apply Language.matrixAr L | col_atom)

set_option maxHeartbeats 800000 in
theorem negativeAr : ArithmeticFilter (bits X) L.negative := by
  intro C e p v l j i b x y _ hv hl hj hi hb
  unfold negative pack
  repeat' with_reducible (first | apply Language.excludeAr L | col_atom)

private theorem unpack_iff (hm : Theory.Models M (theory n)) (w z u d r s : Num M)
    (P : Num M → Num M → Num M → Num M → Num M → Num M → Prop) :
    (∃ w' z' u' d' r' s', pack w z u d r s = pack w' z' u' d' r' s' ∧ P w' z' u' d' r' s') ↔
      P w z u d r s := by
  refine ⟨?_,fun a => ⟨w,z,u,d,r,s,rfl,a⟩⟩
  rintro ⟨_,_,_,_,_,_,eq,p⟩
  unfold pack at eq
  have ⟨e₁,f₁⟩ := FragmentPairing.injective hm eq
  have ⟨e₂,f₂⟩ := FragmentPairing.injective hm f₁
  have ⟨e₃,f₃⟩ := FragmentPairing.injective hm f₂
  have ⟨e₄,f₄⟩ := FragmentPairing.injective hm f₃
  have ⟨e₅,e₆⟩ := FragmentPairing.injective hm f₄
  rw [e₁,e₂,e₃,e₄,e₅,e₆]
  exact p

theorem request (hm : Theory.Models M (theory n)) {k} (kh : below k (number M h))
    (w z u d r s : Num M) :
    ∃ e, ∀ a, Present a → L.good a → ∀ p, owns a p →
      (L.test k e p a ↔ L.ask (flags (bits X) u d r s) k w z p a) := by
  obtain ⟨id,eq⟩ := L.universal k kh L.positive L.negative L.positiveAr L.negativeAr
  refine ⟨pair id (pack w z u d r s),fun a pa ga p ap => (eq _ p a pa ga ap).trans ?_⟩
  unfold ask positive negative
  apply exists_congr
  intro v
  apply and_congr Iff.rfl
  apply and_congr (unpack_iff hm w z u d r s (fun w z u d r s =>
    L.matrix (flags (bits X) u d r s) w z p v))
  exact forall_congr' fun l => imp_congr Iff.rfl <| forall_congr' fun j => forall_congr' fun i =>
    forall_congr' fun b => imp_congr (unpack_iff hm w z u d r s (fun _ z u d r s =>
      L.exclude (flags (bits X) u d r s) z v l j i b)) Iff.rfl

#print axioms request
end Language
end BMSBounds.ColumnDescent

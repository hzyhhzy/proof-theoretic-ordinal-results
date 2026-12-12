import Ramified.Coding

/-! Positive histories of a partial operation on reals. No test for
unsuccessful applications is made, even at nonstandard term codes. -/

namespace BMSBounds.Ramified
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph Graph Domain someIn)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

namespace Path

abbrev Rule (M : Structure.{0,0,0,0} sig) := Bits M → Num M → Bits M → Prop

def Deterministic (R : Rule M) :=
  ∀ {x y z b}, Present x → Present y → Present z → R x b y → R x b z → fst y=fst z

def code (j b : Num M) := succ (pair j b)
def out (G : Bits M) (i : Num M) := fst (part G i)

def Valid (R : Rule M) (s F G : Bits M) :=
  ∀ i, F i →
    (i=zero M ∧ out G i=s) ∨
    ((∃ j b, i=code j b ∧ F j) ∧ ∀ j b, i=code j b → R (out G j) b (part G i))

def Reaches (R : Rule M) (s : Bits M) (i : Num M) (t : Bits M) :=
  ∃ F, Present F ∧ ∃ G, Present G ∧ Valid R s F G ∧ F i ∧ out G i=t

variable {R : Rule M} {s t v F G H K : Bits M} {i j b : Num M}

theorem code_lt (hm : Theory.Models M (theory n)) (j b : Num M) : below j (code j b) :=
  before_of hm (le_pair_left hm _ _) (at_succ hm _)

theorem code_inj (hm : Theory.Models M (theory n)) {i c : Num M} (e : code i b=code j c) :
    i=j ∧ b=c := FragmentPairing.injective hm (inject hm e)

theorem outPresent (hm : Theory.Models M (theory n)) (p : Present G) (i) :
    Present (out G i) := (p.part hm _).part hm _

theorem Reaches.present (hm : Theory.Models M (theory n)) (p : Reaches R s i t) :
    Present t := by
  obtain ⟨_,_,_,m,_,_,rfl⟩ := p
  exact outPresent hm m i

theorem Reaches.base (hm : Theory.Models M (theory n)) (R : Rule M) (p : Present s) :
    Reaches R s (zero M) s := by
  obtain ⟨F,r⟩ := RelativeChains.singles hm (zero M)
  have m := present_mix hm (present_mix hm p p) p
  have eq : out (mix (mix s s) s) (zero M) = s := by
    change fst (fst (mix (mix s s) s)) = s
    rw [fst_mix hm,fst_mix hm]
  refine ⟨_,⟨F,rfl⟩,_,m,?_,(r _).mpr rfl,eq⟩
  intro i u
  obtain rfl := (r i).mp u
  exact .inl ⟨rfl,eq⟩

theorem Reaches.more (hm : Theory.Models M (theory n)) (p : Reaches R s j t)
    (pv : Present v) (ok : R t b v) : Reaches R s (code j b) (fst v) := by
  obtain ⟨_,⟨F,rfl⟩,G,pG,h,w,rfl⟩ := p
  let i := code j b
  have ji : below j i := code_lt hm _ _
  obtain ⟨C,⟨x⟩,u,_,t,_⟩ := ColumnDescent.Context.parameters F F i i i i
  obtain ⟨L,e⟩ := ColumnDescent.Context.line (C:=C) hm x
    (fun k => k=i ∨ (below k i ∧ bits F k)) (by col_arith)
  obtain ⟨Y,py,keep,last⟩ := RelativeChains.join hm pG pv i
  have same (k) (lt : below k i) : out Y k = out G k := congrArg fst (keep k lt)
  refine ⟨_,⟨L,rfl⟩,Y,py,?_,(e i).mpr (.inl rfl),congrArg fst last⟩
  intro k act
  rcases (e k).mp act with rfl | ⟨lt,f⟩
  · refine .inr ⟨⟨j,b,rfl,(e j).mpr (.inr ⟨ji,w⟩)⟩,?_⟩
    intro l c eq
    obtain ⟨rfl,rfl⟩ := code_inj hm eq
    rw [same _ ji,last]
    exact ok
  · rcases h k f with z | ⟨⟨l,c,eq,m⟩,r⟩
    · exact .inl ⟨z.1,(same k lt).trans z.2⟩
    · have li : below l i :=
        FragmentPairing.below_trans hm (code_lt hm l c) (eq ▸ lt)
      refine .inr ⟨⟨l,c,eq,(e l).mpr (.inr ⟨li,m⟩)⟩,?_⟩
      intro r' d q
      obtain ⟨rfl,rfl⟩ := code_inj hm (eq.symm.trans q)
      rw [same _ li,keep k lt]
      exact r _ _ eq

theorem agree (hm : Theory.Models M (theory n)) (det : Deterministic R)
    (pF : Present F) (pG : Present G) (pH : Present H) (pK : Present K)
    (u : Valid R s F G) (v : Valid R s H K) :
    ∀ k, F k → H k → out G k=out K k := by
  obtain ⟨C,⟨x⟩,a,b,c,d,_⟩ := room (zero M) (zero M) (zero M) pF pG pH pK
  apply Ramified.induction (C:=C) hm x (fun k => F k → H k → out G k=out K k)
  · unfold out fst; col_arith
  intro k ih fk hk
  rcases u k fk with ⟨rfl,e⟩ | ⟨⟨j,b,rfl,m⟩,r⟩
  · rcases v _ hk with ⟨_,f⟩ | ⟨⟨_,_,q,_⟩,_⟩
    · exact e.trans f.symm
    · exact (nonzero hm _ q.symm).elim
  · rcases v _ hk with ⟨q,_⟩ | ⟨⟨l,c,eq,a⟩,t⟩
    · exact (nonzero hm _ q).elim
    obtain ⟨rfl,rfl⟩ := code_inj hm eq
    have step := r j b rfl
    rw [ih j (code_lt hm _ _) m a] at step
    exact det (outPresent hm pK _) (pG.part hm _) (pK.part hm _) step (t j b rfl)

theorem Reaches.unique (hm : Theory.Models M (theory n)) (det : Deterministic R)
    (p : Reaches R s i t) (q : Reaches R s i v) : t=v := by
  obtain ⟨_,m,_,k,h,f,rfl⟩ := p
  obtain ⟨_,a,_,b,u,r,rfl⟩ := q
  exact agree (R:=R) hm det m k a b h u _ f r

end Path

end BMSBounds.Ramified

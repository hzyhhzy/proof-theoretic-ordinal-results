import WellFoundedForest

/-! A pointed well-founded extensional code for the entire quotient of
all well-founded components. The new node has every old object as a member. -/
namespace BMSBounds.CodedUniverseRoot
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair zero succ)
open CodedTreeQuotient (Graph)
open CertificateInterpretation (Test Values V)
variable {M : Structure.{0,0,0,0} sig} {n : Nat}

def old (x : Num M) := pair (zero M) x
def root (M : Structure.{0,0,0,0} sig) := pair (succ (zero M)) (zero M)

structure Code (Q U : Graph M) : Prop where
  domain : ∀ p, member p U.domain ↔ p=root M ∨ ∃ x, p=old x ∧ member x Q.domain
  edge : ∀ p q, column U.relation p q ↔ ∃ x, p=old x ∧ member x Q.domain ∧
    (q=root M ∨ ∃ y, q=old y ∧ member y Q.domain ∧ column Q.relation x y)

private theorem old_inj (hM : Theory.Models M (theory n)) : Function.Injective (@old M) :=
  fun _ _ eq => (FragmentPairing.injective hM eq).2
private theorem apart (hM : Theory.Models M (theory n)) (x : Num M) : old x ≠ root M := by
  intro eq
  exact (hM _ .nonzero (zero M) (FragmentPairing.injective hM eq).1.symm).elim

theorem make (hM : Theory.Models M (theory (n+1))) (Q : Graph M) : ∃ U, Code Q U := by
  let e : Values M := ⟨fun _ => zero M,fun p => match p with | .field => Q.domain | _ => Q.relation⟩
  let top := CertificateInterpretation.T.pair (.succ .zero) .zero
  let tag (slot : V) := CertificateInterpretation.T.pair .zero slot
  let dom : Test := .or (.eq V.a top) (.ex .x (.and (.eq V.a (tag .x)) (.mem .field V.x)))
  let edge : Test := .ex .x <| .and (.eq V.a (tag .x)) <| .and (.mem .field V.x) <| .or (.eq V.b top) <|
    .ex .y <| .and (.eq V.b (tag .y)) <| .and (.mem .field V.y) (.col .table V.x V.y)
  obtain ⟨D,hd⟩ := FragmentTests.realOf hM (FragmentPairing.facts hM).2 dom e .a
  obtain ⟨R,hr⟩ := FragmentTests.graphOf hM (FragmentPairing.facts hM).2 edge e .a .b
  exact ⟨⟨D,R⟩,⟨hd,hr⟩⟩

theorem Code.oldEdge (hM : Theory.Models M (theory n)) {Q U : Graph M} (c : Code Q U)
    {x y : Num M} (hx : member x Q.domain) (hy : member y Q.domain) :
    column U.relation (old x) (old y) ↔ column Q.relation x y := by
  rw [c.edge]
  constructor
  · rintro ⟨i,eq,_,top|⟨j,eq',_,h⟩⟩
    · exact (apart hM y top).elim
    · obtain rfl := old_inj hM eq; obtain rfl := old_inj hM eq'; exact h
  · exact fun edge => ⟨x,rfl,hx,.inr ⟨y,rfl,hy,edge⟩⟩

theorem Code.contains {Q U : Graph M} (c : Code Q U) (x : Num M) (hx : member x Q.domain) :
    member (old x) U.domain ∧ column U.relation (old x) (root M) :=
  ⟨(c.domain _).mpr (.inr ⟨x,rfl,hx⟩),(c.edge ..).mpr ⟨x,rfl,hx,.inl rfl⟩⟩

theorem Code.transitiveRoot {Q U : Graph M} (c : Code Q U) {x y : Num M}
    (xy : column U.relation x y) : column U.relation x (root M) := by
  obtain ⟨z,rfl,hz,_⟩ := (c.edge x y).mp xy
  exact (c.contains z hz).2

private theorem irreflexive (hM : Theory.Models M (theory (n+1))) {Q : Graph M} (wf : Q.WF)
    {x : Num M} (hx : member x Q.domain) : ¬column Q.relation x x := by
  let e : Values M := ⟨fun _ => x,fun _ => Q.domain⟩
  obtain ⟨P,one⟩ := FragmentTests.realOf hM (FragmentPairing.facts hM).2 (.eq V.y V.x) e .y
  have eq y : member y P ↔ y=x := one y
  obtain ⟨y,hy,py,min⟩ := wf P ⟨x,hx,(eq x).mpr rfl⟩
  obtain rfl := (eq y).mp py
  exact fun xx => min y hy xx py

theorem rooted (hM : Theory.Models M (theory (n+1))) {Q U : Graph M} (c : Code Q U)
    (wf : Q.WF) (ext : Q.Extensional) : U.WF ∧ U.Extensional := by
  constructor
  · intro P inh
    let e : Values M := ⟨fun _ => zero M,fun _ => P⟩
    obtain ⟨S,pre⟩ := FragmentTests.realOf hM (FragmentPairing.facts hM).2 (.mem .table (.pair .zero V.x)) e .x
    have slice x : member x S ↔ member (old x) P := pre x
    by_cases seen : ∃ x, member x Q.domain ∧ member x S
    · obtain ⟨x,hx,px,min⟩ := wf S seen
      refine ⟨old x,(c.contains _ hx).1,(slice x).mp px,?_⟩
      intro v _ child inside
      obtain ⟨y,rfl,hy,_⟩ := (c.edge v (old x)).mp child
      exact min y hy ((c.oldEdge hM hy hx).mp child) ((slice y).mpr inside)
    · obtain ⟨v,dv,pv⟩ := inh
      rcases (c.domain v).mp dv with rfl | ⟨x,rfl,hx⟩
      · refine ⟨root M,dv,pv,?_⟩
        intro z _ child pz
        obtain ⟨x,rfl,hx,_⟩ := (c.edge z _).mp child
        exact seen ⟨x,hx,(slice x).mpr pz⟩
      · exact (seen ⟨x,hx,(slice x).mpr pv⟩).elim
  · intro v w dv dw same
    have differs (x : Num M) (hx : member x Q.domain) :
        ¬(column U.relation (old x) (root M) ↔ column U.relation (old x) (old x)) := by
      intro both
      exact irreflexive hM wf hx ((c.oldEdge hM hx hx).mp (both.mp (c.contains x hx).2))
    rcases (c.domain v).mp dv with rfl | ⟨x,rfl,hx⟩ <;> rcases (c.domain w).mp dw with rfl | ⟨y,rfl,hy⟩
    · rfl
    · exact (differs y hy (same _ (c.contains y hy).1)).elim
    · exact (differs x hx (same _ (c.contains x hx).1).symm).elim
    · exact congrArg old (ext x y hx hy (fun z hz => (c.oldEdge hM hz hx).symm.trans
        ((same _ (c.contains z hz).1).trans (c.oldEdge hM hz hy))))

/-- The outer model has a single new-root code containing representatives
of every node of every internally well-founded component of the input. -/
theorem collect (hM : Theory.Models M (theory (n+1))) (T : WellFoundedForest.Family M) :
    ∃ (C : Real M) (G : Graph M) (E : Real M) (Q U : Graph M),
      (∀ i, member i C ↔ T.Founded i) ∧ WellFoundedForest.UnionCode T C G ∧
      CodedTreeQuotient.Represents G E ∧ CodedTreeQuotient.QuotientCode G E Q ∧ Code Q U ∧
      Q.WF ∧ Q.Extensional ∧ U.WF ∧ U.Extensional ∧ member (root M) U.domain ∧
      ∀ i x, T.Founded i → T.node i x → ∃ q, column E (pair i x) q ∧ column U.relation (old q) (root M) := by
  obtain ⟨C,G,E,Q,found,union,_,rep,quot,wf,ext,reps⟩ := WellFoundedForest.collapse hM T
  obtain ⟨U,c⟩ := make hM Q
  obtain ⟨uwf,uext⟩ := rooted hM c wf ext
  refine ⟨C,G,E,Q,U,found,union,rep,quot,c,wf,ext,uwf,uext,(c.domain _).mpr (.inl rfl),?_⟩
  intro i x fi hx
  obtain ⟨q,hq,eq⟩ := reps i x fi hx
  exact ⟨q,eq,(c.contains q hq).2⟩

#print axioms collect
end BMSBounds.CodedUniverseRoot

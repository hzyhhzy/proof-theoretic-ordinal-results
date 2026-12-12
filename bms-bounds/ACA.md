# [Arithmetic comprehension and one row of BM4](ACA.zh-CN.md)

In the [fragment definition](Fragment.lean), $T_0$ has arithmetic comprehension with number and set parameters and the set induction axiom. This is our presentation of $\mathsf{ACA}_0$. Let $p_0$ be the supremum of the order types of recursive linear orders with finite Hilbert derivations of their minimum principles in $T_0$. Let $\beta_1$ be the type of the generated BM4 matrices with at most one row. The [Lean proof](ACA.lean) has three independently checkable parts.

$$
 \varepsilon_0\ \le\ \beta_1\ \le\ p_0\ \le\ \varepsilon_0.
$$

The first part also proves $\beta_1\le\varepsilon_0$. The second gives a separate proof for each externally fixed width. The third uses infinitary cut elimination in the metatheory to construct a countermodel. None of the three takes an ordinal analysis of $\mathsf{PA}$ as a premise.

## Exact ranks in one row

Put $A_j=(0^j)(1^j)$ and $D_1(t)=A_2[t]$. Read row zero across the columns, supplying zero for an all-zero row that has been trimmed. The depth word of $D_1(t)$ is $[0,1,\ldots,t]$. For $E(\alpha)=\omega^\alpha$, [`OneRowRank.diagonal_rank`](OneRowRank/Exact.lean) gives

$$
 \rho(D_1(t))=E^{t+1}(0),\qquad
 (\rho(D_1(t)))_{t<\omega}=(1,\omega,\omega^\omega,\ldots).
$$

The superscript on $E$ counts iterations. [Scan](OneRowRank.lean) the word from right to left. Fix a natural number $H$ strictly above every depth. Initially all entries $s_i$ are zero. At depth $d$, replace $s_d$ by

$$
 \omega^{s_{H-1}+\cdots+s_{d+1}}+s_d,
$$

clear the deeper entries and leave the shallower ones alone. The total is the sum in decreasing depth order. All values stay below $\varepsilon_0$.

* Deleting a final zero changes a successor value $\gamma+1$ to $\gamma$.
* If the last column has a parent, the [copy rule](OneRowWords.lean) changes $p\,B\,[d]$ to $p\,B^{m+1}$. The first depth in $B$ is $u<d$ and the others are all at least $d$. Before reaching the common prefix $p$, the original value at depth $u$ is $\omega^{a+1}$ and the copies give $\omega^a(m+1)$. The latter values have supremum $\omega^{a+1}$. The lemma `rank_copy` shows that the common prefix preserves this supremum by tracking the one varying entry and using continuity in the right argument of ordinal addition and of exponentiation with base $\omega$.

Strict decrease bounds the matrix rank from above. For a generated matrix of height at most one whose word is empty or starts at zero, well-founded induction along the actual expansions gives the reverse bound using the successor and supremum identities. This applies in particular to every diagonal. The [row-limit identity](RowLimit.lean) gives $\beta_1=\sup_t(\rho(D_1(t))+1)$. The finite towers have supremum $\varepsilon_0$.

## Arithmetic comprehension for each fixed width

Work in any $M\models T_0$. Physical row zero represents forest depth and there are no remaining pointer rows. For a set $X$ of the model and a forest $g$ at depth $d$, consider the arithmetic predicate

$$
 P_{d,X}(g)\ \Longleftrightarrow\
 \forall p\;(\mathrm{Valid}_d(p)\land X(p)\ \to\ X(p\,g)),
$$

where $p\,g$ denotes concatenation. If $X$ is progressive for the forest moves, [`Preserves`](Forest/Plain.lean) is progressive as well. At general depth the code also requires that the last point cannot call an external position (`Quiet`). At the root this is automatic. Associativity makes it possible to concatenate repeated copies. Induction on the number of copies takes place inside the model and covers nonstandard numbers of copies.

Pass from $X$ to $g\mapsto P_{d,X}(\mathrm{node}_d(g))$ to obtain progressivity at depth $d+1$. After adding the root, each move comes from a move of the child forest, repeated concatenation of the result, or deletion of a singleton. Without available pointers any additional substitutions have length zero. [`Plain.walk`](Forest/PlainRoot.lean) iterates this argument along the externally fixed spine of length $t+1$.

To [pull this back](Forest/Pullback.lean), let $X$ say that no element of the proposed counterexample set lies below any active preimage of the forest. If the nonempty set has no least member, $X$ is progressive but excludes the starting spine. The arithmetic guard in the comparison asserts true facts about coding and simulation. When it fails the guarded relation is empty, and in the standard model it retains every original edge. [Padding](SeedPadding.lean) and completeness give a finite derivation. Thus [`one_diagonal_lt`](Forest/OneRow.lean) gives $\rho(D_1(t))<p_0$ for every standard $t$. The external supremum yields $\beta_1\le p_0$.

## A countermodel for the upper bound

Fix an arithmetic presentation $R$ of a recursive linear order with standard order type at least $\varepsilon_0$. We construct a model of $T_0$ containing a nonempty $P$ in which every $x\in P$ has some smaller $y\in P$. A finite proof of the minimum principle for $R$ would contradict soundness.

### Infinitary cut elimination

[`Der R k Γ α`](ACA/Calculus.lean) is a refutation with height bound $\alpha$ and cuts of depth below $k$. The requirements in $\Gamma$ are read conjunctively. Formulas are built from truth constants, signed literals $P(i)$, countable conjunctions and countable disjunctions. Two extra rules express the proposed counterexample.

1. If adding $P(i)$ leads to a refutation for every $i$, refute the original context.
2. If $P(x)$ is present and adding $P(i)$ leads to a refutation for every $i\,R\,x$, refute the original context.

The [reduction lemma](ACA/Reduction.lean) lowers a top-level cut. For suitably oriented premises of heights $\alpha,\beta$ the new bound is $\beta+1+\alpha$. Induct on the side with a conjunction, negative literal or true constant. A disjunction on the other side admits height-preserving inversion. A negative literal cannot trigger rule 2.

For $\gamma,\delta<\alpha$ one has $\omega^\gamma+1+\omega^\delta<\omega^\alpha$. Thus [eliminating one layer of cuts](ACA/Elimination.lean) costs at most an increase from $\alpha$ to $\omega^\alpha$. Finite iteration stays below $\varepsilon_0$.

In a cut-free tree, suppose $\alpha<\mathrm{otp}(R)$ and all requirements are positive literals of rank strictly above $\alpha$. A refutation of height at most $\alpha$ is impossible. In either extra rule choose the element of rank exactly $\alpha$ and pass to a child of strictly smaller height, preserving the invariant. This excludes a refutation of the empty context below $\varepsilon_0$ with a uniform finite cut bound.

### From finite requirements to a model

[Name](ACA/Names.lean) zero denotes $P$. Further names implement definitions of the form $\forall y\,\neg(L(x,y)\land R'(x,y))$ whose atoms can use earlier sets. Each name depends on finitely many number variables and has a uniform finite formula depth. The [registration procedure](ACA/Register.lean) includes each definition after its parameters have stabilized.

A finite list $D$ of signed atomic requirements is possible when there is no common pair $k<\omega$, $\alpha<\varepsilon_0$ for which **every** number assignment $v$ admits `Der R k (context G D v) α`. The tree may vary with the assignment. [Uniform bounds](ACA/Uniform.lean) allow the next atom to be decided by a cut. [Every finite sublist has a realization](ACA/Diagram.lean), since otherwise each assignment would give a false arithmetic test or a contradictory pair of formulas with a height bound depending only on their depths.

The following requirements can be met while preserving possibility.

* [Descent](ACA/Descending.lean) gives a first member of $P$ and a smaller member for each positive instance.
* [Defining equations](ACA/Gates.lean) ensure that each set name satisfies its definition. A false universal receives a witness in a number variable fresh for the current list and parameters.
* [Induction](ACA/Induction.lean) for a name $Q$ and a term $t$ requires $\neg Q(0)$, $Q(t)$ or some $Q(u)\land\neg Q(u+1)$. If every extension failed, at each assignment one could cut along $0,\ldots,t(v)$. The heights $\alpha+t(v)$ are uniformly bounded by $\alpha+\omega<\varepsilon_0$. This leaves room for a nonstandard number domain in the resulting model.

[Meeting the countably many requirements](ACA/Jobs.lean) produces a complete atomic branch. Quotient the number terms by equality on this branch and take the extensions of the set names for the set domain. The [existing model construction](FiniteExtraction.lean) uses the equations and induction to recover arithmetic comprehension with set parameters and the other axioms of $T_0$. The [countermodel theorem](ACA/Countermodel.lean) now gives

$$
 \forall q\in\mathrm{FragmentPresentation}(0),\qquad
 \mathrm{otp}(q)<\varepsilon_0.
$$

Taking the supremum gives $p_0\le\varepsilon_0$. The proof only needs realizations of finite sublists, with no common standard assignment for the entire branch assumed.

## Checks

~~~lean
import Bounds
open BMSBounds

example : pto 0 = Ordinal.epsilon 0 := aca_eq_epsilon
example : pto 0 = rowLimit 1 := aca_eq_one_row
example (n : Nat) : pto n = rowLimit (n+1) := pto_eq_rowLimit n

#print axioms OneRowRank.one_row_eq_epsilon
#print axioms ACA.epsilon_le_aca
#print axioms ACA.aca_le_epsilon
#print axioms aca_eq_one_row
#print axioms Segment.a2_independent
~~~

After following the [setup instructions](README.md), run `lake --wfail build +ACA` and `lake env leanchecker --fresh ACA`. The snippet above also uses the aggregate module `Bounds`. For the [specified arithmetic presentation](SeedSegment.lean), the minimum principle on the entire strict initial segment below $A_2$ is [independent of $T_0$](SeedIndependence.lean). This is compatible with the provable lower bound for each externally fixed $D_1(t)$.

# From finite relative reflection to the same-height BM4 bound

[中文](RELATIVE-MODELS.zh-CN.md) · [Bounds](Bounds.lean) · [Internal construction](Ramified.lean) · [Full argument](PROOF.md)

Write $T_n=\Pi^1_n\text{-}\mathsf{CA}_0$ with set parameters, $p_n=|T_n|_{\mathrm{WO}}$, and $\beta_n$ for the order type of the generated BM4 matrices of height at most $n$. For each standard $n\ge1$ we obtain

$$
\boxed{\beta_n\le p_n\le\beta_{n+1}}.
$$

This is the same-height argument. The [open forest proof](FORESTS.md) uses its model chains to obtain the sharper equality $p_n=\beta_{n+1}$ for $n\ge1$. In particular $p_2=\beta_3<p_3$. The same equality $p_n=\beta_{n+1}$ holds at $n=0$ by a [separate arithmetic proof](ACA.md).

**Verification status.** Both inequalities are [unconditional Lean theorems](Bounds.lean). For $n\ge2$, [`fixedReflection`](Ramified.lean) constructs the finite chains needed by the tests from the fragment axioms, including in models with nonstandard numbers. The [internal construction](#internal-construction-using-names) is given below. At $n=1$ [simultaneous search](FIRST.md) supplies the same chain condition. For the earlier same-height bound a [separate proof](OneRowRank.lean) and [closure under ordinal exponentiation](OrdinalPowerType.lean) suffice. Sections 1–5 describe the reflection condition and the passage to the original ordinal `pto`.

## 1. The input from relative reflection

Let $M\models T_n$ be a Henkin model and $I$ its number domain. Use $A_i=\{x:\langle i,x\rangle\in A\}$ and write $Y\in_c A$ for $(\exists i\in I)\ Y=A_i$. All submodels below have the same number domain $I$. Fix a real $X$ of $M$. For every *standard* $s\ge1$ we need a chain

$$
 X\in_c A_0\in_c A_1\in_c\cdots\in_c A_{s-1}\in_c U
$$

For the [condition used in the proof](RelativeChains/Finite.lean), each code contains $X$ and satisfies six arithmetic closure conditions. Each $A_i$ must agree with $U$ on the fixed tests through level $n$ with parameters in $A_i$. The tuple of earlier codes is stored inside $U$. There is no correctness requirement for $U$ relative to $M$. A stronger sufficient condition uses coded models of $\mathsf{ACA}_0$ and agreement on all ordinary $\Sigma^1_n$ formulas.

For context, see $\beta^n_0\mathsf{RFN}(s)$ in [Aguilera, Suzuki and Yokoyama, *On some subtheories of Strong Dependent Choice*, Definitions 2.4–2.9 and Corollary 2.15](https://arxiv.org/html/2411.17415v1#S2), with $i=n$ and $e=0$. For each fixed external length, the specific assertion about the tests is of the form $\forall X\exists Y$ with arithmetic matrix. Combine the finitely many codes into $Y$ and replace set quantifiers in a named model by column indices. This explains the relation with their characterization of $\Pi^1_2$ consequences. The direct proof below works with the fixed tests throughout.

### The exact test interface

[`Language` and `RelativeReflection`](ColumnDescent/Principle.lean) specify which part of this assertion the reduction uses. In the code the first row is numbered **zero**. A level-$k$ test $T_k(e,p;A)$ is a fixed $\Sigma^1_{k+1}$ formula with number argument $e$, one real parameter $p$, and the shared oracle $X$, evaluated in the domain enumerated by $A$. With $A$ given it is arithmetic because each set quantifier ranges over the columns of $A$. For the finitely many $k<n$ this is one arithmetic relation by cases, false outside the range. The predicate `good` requires $X$ to be a column and imposes [six closure conditions](RelativeChains/Closure.lean). These include column projection, extending a tuple at a specified position, and constructing evaluation tables. [Every coded $\mathsf{ACA}_0$ model](RelativeChains/Aca.lean) has this closure.

Here is why one choice of the tests works for the `universal` field. At level $k$ they must name, uniformly in $b,p$, every question

$$
\exists V\left[
  F(b,p,V)\ \wedge\
  \forall \ell<k\ \forall j,i,e\
  \bigl(G(b,p,V,\ell,j,i,e)\ \longrightarrow\
    \neg T_\ell(e,(V_j)_i)\bigr)\right].                    \tag{1}
$$

$F$ and $G$ are arithmetic with the same oracle $X$. In (1) the ambient domain is implicit. The index $\ell$ ranges over a fixed finite list. Each negated test is at most $\Pi^1_k$. The numerical universal quantifiers can be included in its universal block by coding the numbers together with the universally quantified sets. Hence (1) is $\Sigma^1_{k+1}$. At $k=0$ the last condition is empty.

More explicitly, construct the tests by external induction on $k$. For formula numbers of $F,G$, include in the first existential block truth tables for the two arithmetic matrices with the input data fixed and all numerical assignments allowed. Checking the subformula clauses is arithmetic. Each **fixed standard** formula has such a table in a coded $\mathsf{ACA}_0$ model by finitely many applications of arithmetic comprehension. Induction on its actual syntax gives uniqueness of the truth values. This defines a single test for every numerical code, and proves the required equivalence for the standard pair of formulas. Its meaning on nonstandard formula numbers needs no correctness theorem. The same fixed test, with all its number parameters, is used at both ends of a link. A test of an earlier level in (1) remains an actual formula in the ambient universe. When a model code is named, relativize the *whole fixed formula* to that code.

There is a small distinction between the semantic parameters of the Lean interface and the displayed formulas. `ArithmeticMatrix` and `ArithmeticFilter` require an [ordinary arithmetic formula](ColumnDescent/Arithmetic.lean) for every context realizing their inputs. Choose the context whose arguments range over all tuples of the indicated number variables and **actual reals of $M$**, with those variables as the corresponding coordinates of the environment and $X$ as a further fixed coordinate. This yields one formula for all assignments needed in (1). The restriction `Present a` ensures that every column being tested is a real of $M$ by arithmetic comprehension. There is no promise about arbitrary external subsets of $I$.

### What Lean constructs

1. [`BetaChains`](RelativeChains/Beta.lean) uses actual $\mathsf{ACA}_0$ submodels, adjacent code membership, and agreement on formulas with [`Prefix false n`](Fragment.lean). Environments must agree after both are mapped into $M$. The common parameters are therefore checked, including nonstandard numbers. For a chain indexed by `t` there are $t+1$ inner models and a final model.
2. [`Compile`](RelativeChains/Compile.lean) and [`Templates`](RelativeChains/Templates.lean) compile the two arithmetic formulas in (1) to programs. The [certificate](RelativeChains/Ledger.lean) records the active nodes and their values. [`Program`](RelativeChains/Program.lean) proves existence of tables and correctness at standard programs. This supplies [`universal`](RelativeChains/Universal.lean).
3. [`Prenex.pull`](RelativeChains/Prenex.lean) moves the arithmetic check for a uniquely specified number through an arbitrary set prefix. In particular, the number may be named by a singleton in the current existential block. Uniqueness is essential for commuting the check with a universal quantifier. [`Definable`](RelativeChains/Definable.lean) interprets the resulting formula in multiple submodels, and [`sigma`](RelativeChains/Sigma.lean) proves the bound of $n$ blocks for the tests.
4. [`reflection_of_beta`](RelativeChains/Beta.lean) uses that bound to deduce the [concrete condition `Finite`](RelativeChains/Finite.lean) for $X,U$ and the fixed length. The tuple of models is stored in a column of $U$. When $U$ is given, [`finiteAr`](RelativeChains/Finite.lean) establishes arithmetic definability in each ambient model. Finally, [`BetaReflection.fixed` and `FixedReflection.fragment`](RelativeChains.lean) give the hypothesis used in the descent proof.

This provides an alternative interface through `BetaReflection`. The main theorem constructs `FixedReflection` directly. It does not assert the stronger statement `BetaReflection n`.

## 2. Positive diagrams on coded models

Use all the eligible columns of $U$ as labels. Choose the least index for each distinct column. Let $a<b$ mean $a\in_c b$ on the corresponding codes. For $k<n$ put

$$
 a\prec_k b\quad\Longleftrightarrow\quad
 a<b\ \land\ \forall e\,\forall p\in_c a\
 \bigl(T_k(e,p;b)\ \longrightarrow\ T_k(e,p;a)\bigr).
$$

Ordinary membership is transitive here. Indeed, if $a$ is a column of $b$ and $b$ is in $c$, then $c$ contains the projections of $b$. This also proves transitivity for each row, by passing $p$ through the intermediate model. Agreement of two nested levels with the same $U$ gives the required downward implication between them. We use no well-ordering of the model codes.

At diagonal width $t+1$ take $s=t+2$. Use the first $t+1$ models as labels, $A_{t+1}$ as a bound, and $U$ as the enumeration. The bound is distinct from the enumeration. The initial representation has all required positive row facts. [Least indices and tables](ColumnDescent/Index.lean) · [Turning the chain into a family](ColumnDescent/Realization.lean) · [Initial representation](ColumnDescent/Space.lean)

## 3. Copying an internally finite block

Suppose $a\prec_k b$. The retained block has labels $F_i\in_c a$ and the block to copy has labels $Y_j\in_c b$ with $a=Y_j$ or $a\in_c Y_j$. Record four finite tables for row facts from $F$ into $Y$, ordinary links inside $Y$, row facts inside $Y$, and the row facts from $Y$ into $b$. Only the entries below row $k$ in the last table will be used. All of these are numerical flags. Their old witnesses need not be available in $a$.

Ask for one real $V$ coding a whole new block. Require each $V_j$ to be eligible, every $F_i$ to be a column of every $V_j$, and all marked ordinary and row relations between named objects to hold. This is the arithmetic matrix of (1), including the highest rows. Both arguments of each of those tests are named model codes. For a marked boundary link at $\ell<k$, rule out precisely those $i,e$ for which the new ambient model passes $T_\ell(e,(V_j)_i)$ but $V_j$ fails it. The latter failure is arithmetic in the named $V_j$. This is the filter in (1). Membership of $V_j$ in the ambient model already follows by projection of $V$.

The old $Y$ witnesses the request in $b$. Reflect it to $a$ at the **same index** and with the same prefix real. The witness there is the desired copy. At no point is the code of $a$ required as a real in $a$. The formulation accounts for nonstandard widths. Finite tuples of columns are collected by induction on a number, with a column number as witness at each stage. The numerical flags are collected in the outer structure using comprehension and represented by finite words, with an explicit bound for the pairing polynomial. [Tuple coding](CodedLabelSequences.lean) · [Flag encoding](ColumnDescent/Encode.lean) · [Test construction](ColumnDescent/Request.lean) · [Reading the witness](ColumnDescent/Fibres.lean) · [Reflection](ColumnDescent/Reflection.lean)

The [positive certificate transfer](PositiveTransfer.lean) uses only transitivity, forgetting row facts and copying. Thus a represented state at bound $b$ transfers along any accepted step to a represented state at some $a<b$. This applies to internally accepted proofs of any length. For a direct view on actual BM4 arrays, see [`OmegaDescent`](OmegaDescent.lean) and [Hunter, Lemma 2.5 and Theorem 2.7](https://arxiv.org/html/2307.04606v3#S2). Repeated copies can be inserted before the last copy, reusing the old last block as the witness. The direct array proof is separate from the numerical proof of the ordinal inequality.

## 4. Why a descending step is enough

Fix the subset $P$ appearing in the minimum principle for a rooted numerical step relation. Choose $X$ to contain $P$ and the numerical word reader **before** choosing the chain. The reader in the original checker has a set quantifier. [`FragmentTests.readsTable`](FragmentTests.lean) first supplies a single real for it by projective comprehension. No inner model has to construct that reader from scratch.

For an eligible label $b$ let $H(b)$ say that some state in $P$ has a representation strictly below $b$. This is arithmetic in $b,X$. A tuple of labels below $b$ may originally be supplied as a word of indices in $U$. Pack those labels into one column of $b$ and quantify over its index there. Conversely, decode such a column, choose its canonical outer indices and collect them into a numerical word. This proves that the local predicate agrees with the actual outer representation. It prevents an extra set quantifier over representations, or a hidden parameter $U$, from entering the following construction. [Local formula](ColumnDescent/Predicate.lean) · [Both directions of localization](ColumnDescent/Localization.lean)

Use the first test to define the following arithmetic predicate on a **named** $a$:

$$
 Q(e,a)\quad\Longleftrightarrow\quad
 \exists b\in_c a\,[H(b)\land T_0(\langle e,e\rangle,b;a)] .
$$

Here $H$ includes eligibility. By (1) at $k=0$, choose a number $d$ naming the arithmetic predicate $\neg Q(i,b)$, with number argument $i$ and real parameter $b$. The matrix ignores its existential witness and the filter is empty. The test definition was fixed before writing $Q$. Setting $D(a)=Q(d,a)$ gives, for eligible $a$,

$$
 D(a)\quad\Longleftrightarrow\quad
 \exists b\in_c a\,[H(b)\land\neg D(b)] .                       \tag{2}
$$

Suppose some label satisfies $H$. By (2) there is a $b$ with $H(b)\land\neg D(b)$. Take the original label if $D$ fails, or a witness otherwise. If $c<b$ satisfies $H$, then $\neg D(b)$ forces $D(c)$. Equation (2) supplies $u<c$ with $H(u)\land\neg D(u)$. Transitivity gives $u<b$, contradicting $\neg D(b)$. Thus $b$ is minimal for $H$. [Diagonal argument](ColumnDescent/Diagonal.lean)

If $P$ contains the root, the initial chain establishes $H$ at the bound. At a minimal label choose a state witnessing $H$. Any further step to a state in $P$ would contradict this minimality by certificate transfer. Hence $P$ has a state with no predecessor in $P$. No sequence of choices and no global well-foundedness of membership between coded models is used.

## 5. The ordinal bound

For $D_n(t)=(0^n)(1^n)\cdots(t^n)$ let $\rho(D_n(t))$ denote strict initial-segment rank. The previous step establishes the rooted stopping condition. [`cutMinimumOfStops` and `diagonalRank_lt_of_guard`](FragmentLower.lean) turn it into a Hilbert derivation of a minimum principle for a recursive presentation whose order type exceeds $\rho(D_n(t))$. The guard is the true arithmetic sentence specifying the numerical width at that particular root. It is part of the comparison formula, so there is no additional true-arithmetic axiom in the theory. On the standard numbers the guarded order has the required segment. In a model where the guard fails the guarded relation is empty.

It follows that $\rho(D_n(t))<p_n$ for each standard $t$. The [diagonal cofinality theorem](Lower.lean) gives

$$
 \beta_n=\sup_t\bigl(\rho(D_n(t))+1\bigr)\le p_n.
$$

This supremum is taken externally. Strictness at the same index for $n\ge0$ follows separately from the [exact value](Forest.lean) and strict growth of row limits. At the next fragment, [strict growth of the row limits](RowLimit.lean) gives $\beta_n<\beta_{n+1}\le p_{n+1}$.

## Internal construction using names

For $n=d+2$, [`finite_reflection_of_supply`](Ramified.lean) derives `FixedReflection n` from [`Ramified.Supply`](Ramified/Criterion.lean). The argument has two parts. First we prove a selection theorem for suitable families of names. Then we construct such a family for each parameter $X$ in every model of $T_n$.

- [`Search.obtainPick`, `Search.Pick.unique` and `Search.pickPi`](Ramified/Uniformization.lean) give a single-valued $\Pi^1_1$ search relation, with an auxiliary real, in every model of $T_n$. It finds a real satisfying a specified arithmetic program whenever one exists. A failed search has a canonical empty answer. In particular, this proves arithmetic selection for one program with varying parameters.
- A limit of good finite approximations need not satisfy an arbitrary arithmetic predicate. The [observations](Ramified/Samples.lean) also record number witnesses at successful gates. [Stability](Ramified/Stability.lean) shows that a pointwise limit with those records has the requisite truth values. Existence of a least prefix of each length uses [two blocks of comprehension](Ramified/Optimal.lean), and [a second application](Ramified/Stream.lean) collects their compatible digits.
- Given [an ordered list of names with the stated definability and closure](Ramified/Catalogue.lean), a search at level $n$ can select its first successful name. The proof of [`simultaneous`](Ramified/Collection.lean) collects the unique outputs of the preceding level, providing a single real of witnesses for the failures of earlier names. The [certificate](Ramified/Selection.lean) checks those witnesses. This is the step at which an unrestricted appeal to countable choice would change the theory.
- [`saturated_family`](Ramified/Subdomain.lean) collects a coded family closed under the required searches, including those with nonstandard parameters. [`Catalogue.progress`](Ramified/Criterion.lean) turns an extension property of these coded families into the desired fixed-length chains.

### How the names are constructed

Fix $n\ge2$ and a real $X$ of $M$. All sets of positions, comparisons and arrays used in an internal induction must be reals of $M$. A domain $A$ of reals used in describing the construction can be external. A subdomain $B\subseteq A$ is [saturated for the specified requests](Ramified/Saturation.lean) if every successful request with parameters from $B$ has a witness in $B$, with success still evaluated in $A$. Requests include pairing, projection, the arithmetic program and the positive part of a test. Induction on test depth gives agreement on parameters from $B$. This definition is restricted to the displayed requests.

1. **Positions and entries.** A [frame](Ramified/Chart/Frame.lean) codes an order and a real $R(a,i)$ at every position $a$ and numerical slot $i$. The [minimum condition](Ramified/Chart/Order.lean) applies to inhabited subsets present in $M$. At $a$ the domain consists of all entries at strictly earlier positions. Tests on that domain are [arithmetic](Ramified/Chart/Local.lean), since the two indices of an entry are numbers.
2. **Selecting predecessors.** [The operations](Ramified/Chart/Action.lean) return the first eligible position below their first argument. A numerical instruction can ask for the last predecessor, a position above a given one, a witness to a request, or a completed chain of a given length. A term starts at a root and combines three previous terms by one instruction. [Its evaluation](Ramified/Chart/Terms.lean) is obtained by comprehension of the union of supported graphs. Inserting a single consequence proves closure. [Internal induction on the term code](Ramified/Chart/Value.lean) proves determinacy. The [enumerating real](Ramified/Chart/Deck.lean) at a root lists the entries at reachable proper predecessors and uses $X$ as the default.
3. **Preservation.** A restriction closed under the operations retains a witness to every successful request at retained arguments. Hence [saturation](Ramified/Chart/Slice.lean) gives the same tests and the same successful candidates on the retained positions. The operation that asks for a higher predecessor preserves the absence of a last predecessor. A global first candidate is itself retained, so [term evaluations agree in both directions](Ramified/Chart/Transport.lean). The enumerating real is unchanged.
4. **The local law.** Each position stores $X$, its enumerating real, a [canonical table](Ramified/Chart/Advice.lean) of arithmetic answers and observation records, pairs of enumerated reals, and projections of answers. The law requires this for **every internal solution** of the arithmetic term recursion. A solution always exists. Its universal quantifier and the check of the recorded answers keep [validity](Ramified/Chart/Valid.lean) in $\Pi^1_1$.
5. **Comparison and normalization.** [Comparison](Ramified/Chart/Compare.lean) uses the union of the internal back-and-forth relations on positions. At matched positions, earlier agreement gives the same enumerating real and hence the same entries by uniqueness of the answers. This proves [agreement](Ramified/Chart/Agreement.lean) by internal induction. To name $R(a,i)$, restrict to the positions reachable from $a$ and use the least term reaching each as its number. The root is numbered zero. [Normalization](Ramified/Chart/Normal.lean) also fixes padding bits. Matched normalized roots therefore have literally equal codes.
6. **Minimizing a search.** A [name](Ramified/Chart/Name.lean) combines that code with the column number $i$. Let $D$ be the domain of values of all valid names present in $M$. To minimize a successful search, start in one witnessing frame, minimize over earlier positions and then columns, and normalize at the resulting position. Every earlier entry retained by normalization already occurred earlier in the original frame. [Comparison of roots proves uniqueness](Ramified/Chart/Spans.lean). The [minimization theorem](Ramified/Chart/Ordered.lean) only requires that the success bits for the earlier entries of each name form an internal real. No single enumeration of $D$ is used.
7. **Successor and union.** [Adding a greatest position](Ramified/Chart/Append.lean) first uses a blank row. Its contents are invisible to its own searches. Fill it using the local law. Above a normal frame the previous root is accessible as the last predecessor, and all its terms remain available. Thus a new stage can pair any two old values and solve arithmetic requests on them. This gives [the required closure of $D$](Ramified/Chart/Closure.lean). For a coded family, identify corresponding positions using [least representatives](Ramified/Chart/Representatives.lean). To find the minimum of an inhabited internal subset of the union, choose one of its points and pull the subset back to that component. Every predecessor of the local minimum belongs to that component as well. This proves [internal well-foundedness and preservation of the laws](Ramified/Chart/Limit.lean).
8. **Extension and iteration.** The union frame represents exactly the combined domain $A$ of the coded family. If $X\in A$, add a position. Its enumerating real belongs to $D$, contains $X$, and enumerates a subdomain $B$ saturated in $A$. [The operations also retain a completed chain of any available length](Ramified/Chart/Enumerate.lean). When the selected family is saturated in $D$, saturation composes from $B$ to $D$. Thus the new code is correct for the desired tests and can extend a chain by one. [`Chart.supply`](Ramified/Chart/Supply.lean) discharges the catalogue hypotheses. [`Progress.instanceAt`](Ramified/Stages.lean) iterates for each external length, and [`fixedReflection`](Ramified.lean) supplies the input to the column argument.

There are two distinct uses of induction here. Proofs over internal order positions or term numbers use an internal set of possible counterexamples. The final choice of how many times to extend a chain is an induction in the metatheory over a standard integer.

## Independence at a seed

Fix the encoding of the order. Write $S_{h,t}$ for [`Segment.segment h t`](SeedSegment.lean). It compares two numbers only if both are canonical codes of generated matrices in the strict segment below $D_h(t)$. On those codes it uses generated strict descent. In the standard model [`Segment.pairs` and `Segment.iso`](SeedSegment.lean) exclude any other edges and identify the order on valid codes with that entire segment. The sentence $\mathrm{Min}(S_{h,t})$ says that every inhabited set of numbers has a member with no smaller member in that set. Isolated numbers cannot violate this principle.

For $t=1$ we have $D_h(1)=A_h$. In particular

$$
\operatorname{otp}(S_{n+2,1}\text{ on valid codes})=\rho(A_{n+2})=\beta_{n+1}.
$$

The version $G_{h,t}$ includes the arithmetic conjunct `widthGuard h t` in the comparison itself. In the standard model the conjunct holds, so $G_{h,t}$ and $S_{h,t}$ have the same edges. The comparison $G_{h,t}$ is empty in any model in which the conjunct fails. [`Segment.proof`](SeedIndependence.lean) constructs a finite $T_h$ derivation of $\mathrm{Min}(G_{h,t})$ for $h\ge2$ and each standard $t$. Thus both minimum principles are true in the standard model.

Why does a proof in $T_n$ give a **strict** lower bound? The [padding equivalence](SeedPadding.lean) holds in every model of $T_n$. First place the inactive numbers belonging to the cut in numerical order, then the active strict segment, then the complement of the cut in numerical order. To find a minimal member of a given set, take the first of these three pieces that it meets. Arithmetic comprehension and the numerical least-number principle handle the two auxiliary pieces. In the active piece apply the minimum principle for $S_{h,t}$. In the reverse direction, every edge of $S_{h,t}$ is an edge of the padded relation. The standard padded order has a point above the entire strict segment, so its type is strictly greater than $\rho(D_h(t))$. For $G_{h,t}$ the guard is kept on the padded comparison, exactly as in §5.

Consequently a $T_n$ proof of either sentence with $h=n+2$ and $t=1$ would imply $\beta_{n+1}<p_n$, contradicting $p_n=\beta_{n+1}$ for $n\ge0$. Soundness in the standard model excludes a proof of either negation. This proves [`Segment.independent_all`](SeedIndependence.lean). By [`matrixRank_eq_pto_iff`](Forest.lean), $A_{n+2}$ is the unique generated matrix of rank $p_n$. No assertion of provability for every presentation below this rank follows. Provability in the intervening fragment for these specific formulas is a separate question. With a possibly different true arithmetic guard, [`MatrixCut.sharp_seed`](MatrixCut.lean) proves independence in $T_n$ and provability in $T_{n+1}$ for the same coded segment. [Arbitrary matrices](CUTS.md)

## Checking the scope

After [preparing the pinned sources](README.md#reproduce-the-checks), run

~~~sh
lake --wfail build
lake env leanchecker --fresh Ramified
lake env leanchecker --fresh RelativeChains
lake env leanchecker --fresh ColumnDescent
lake env leanchecker --fresh SeedIndependence
lake env leanchecker --fresh Bounds
lake env leanchecker --fresh OmegaDescent
~~~

The declarations to inspect are

~~~lean
import Bounds
open BMSBounds

#print BetaReflection
#print RelativeChains.BetaChains
#print RelativeChains.Agrees
#print FixedReflection
#check RelativeChains.sigma
#check RelativeChains.universal
#check RelativeChains.reflection_of_beta
#print ColumnDescent.FragmentReflection
#print ColumnDescent.RelativeReflection
#print ColumnDescent.Language
#check rowLimit_le_pto_of_beta_chains
#check rowLimit_lt_next_pto_of_beta_chains
#check rowLimitBounds_of_beta_chains
#check finiteRowBounds_of_beta_chains
#check Ramified.Chart.supply
#check fixedReflection
#check rowLimit_le_pto
#check finiteRowBounds
#check rowLimitBounds
#check rowLimit_lt_next_pto
#print axioms fixedReflection
#print axioms finiteRowBounds
#print axioms rowLimitBounds
~~~

Inspect the theorem types as well as the list of logical axioms. The conditional theorem `finiteRowBounds_of_beta_chains` still exposes the alternative hypothesis `BetaReflection n`. The equality `pto_eq_rowLimit` takes only the natural index. The only inputs to `finiteRowBounds` are $n$ and $1\le n$. The main conclusions use `propext`, `Classical.choice` and `Quot.sound`.

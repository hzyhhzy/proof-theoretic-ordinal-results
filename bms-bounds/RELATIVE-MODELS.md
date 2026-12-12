# From finite relative reflection to the same-height BM4 bound

[中文](RELATIVE-MODELS.zh-CN.md) · [Bounds](Bounds.lean) · [Model-theoretic input](ColumnDescent/Principle.lean) · [Full argument](PROOF.md)

Write $T_n=\Pi^1_n\text{-}\mathsf{CA}_0$ with set parameters, $p_n=|T_n|_{\mathrm{WO}}$, and $\beta_n$ for the order type of the generated BM4 matrices of height at most $n$. For each standard $n\ge1$ we obtain

$$
\boxed{\beta_n\le p_n\le\beta_{n+1}}.
$$

For instance $\beta_3\le p_3\le\beta_4$. Also $\beta_3<p_4$, since $\beta_3<\beta_4\le p_4$. Neither $\beta_3<p_3$ nor $p_2<\beta_3$ follows. The two endpoints in the box are consecutive **row limits**. Their ordinal difference is not being estimated.

**Verification status.** The upper bound is [unconditional in Lean](FiniteRowUpper.lean). The new Lean proof of the lower bound starts from [`FragmentReflection n`](ColumnDescent.lean), a principle about models of the original fragment. The argument for this principle from the literature is given in §1 on paper. Sections 2–5 explain the formalized reduction, including nonstandard lengths and the passage to the original ordinal `pto`. There is no change of theory or definition of the ordinal. The one-row inequality also has an [independent unconditional proof](Bounds.lean).

## 1. The input from relative reflection

Let $M\models T_n$ be a Henkin model and $I$ its number domain. Use $A_i=\{x:\langle i,x\rangle\in A\}$ and write $Y\in_c A$ for $(\exists i\in I)\ Y=A_i$. All submodels below have the same number domain $I$. Fix a real $X$ of $M$. For every *standard* $s\ge1$ we need a chain

$$
 X\in_c A_0\in_c A_1\in_c\cdots\in_c A_{s-1}\in_c U
$$

of coded models of $\mathsf{ACA}_0$. Each $A_i$ must agree with $U$ on the fixed $\Sigma^1_r$ tests for $1\le r\le n$ with parameters in $A_i$. The parameter $X$ can be included throughout by column projection. We do not require that $U$ be correct about $M$.

This is the application of $\beta^n_0\mathsf{RFN}(s)$ in [Aguilera, Suzuki and Yokoyama, *On some subtheories of Strong Dependent Choice*, Definitions 2.4–2.9 and Corollary 2.15](https://arxiv.org/html/2411.17415v1#S2). Take $i=n$ and $e=0$ in their notation. The fixed-length assertion has the form $\forall X\exists Y$ with arithmetic matrix. To see this, combine the finitely many codes into $Y$ and replace set quantifiers in a named model by column indices. Consequently the cited $\Pi^1_2$ characterization applies to each instance separately. Equivalently, iterate their Theorem 2.7 a fixed finite number of times in strong $\Sigma^1_n$ dependent choice and use conservation for this sentence. The paper supplies the reflection theorem. The application to BM4 is the argument below.

### The exact test interface

[`Language` and `RelativeReflection`](ColumnDescent/Principle.lean) specify which part of this assertion the reduction uses. In the code the first row is numbered **zero**. A level-$k$ test $T_k(e,p;A)$ is a fixed $\Sigma^1_{k+1}$ formula with number argument $e$, one real parameter $p$, and the shared oracle $X$, evaluated in the domain enumerated by $A$. With $A$ given it is arithmetic because each set quantifier ranges over the columns of $A$. For the finitely many $k<n$ this is one arithmetic relation by cases, false outside the range. Let `good` mean that the columns form an $\mathsf{ACA}_0$ model containing $X$. One may use the usual arithmetic closure test by join, relative computation and jump. Column projection and extending a tuple at a specified position are fixed arithmetic operations.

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

This constructs the language and chain required by `FragmentReflection n` on paper. Lean currently takes that implication from the fragment as an explicit hypothesis. In particular the axiom report for the conditional theorem does not certify this step.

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

This supremum is taken externally. The strict finite inequalities do not prove $\beta_n<p_n$. At the next fragment, [strict growth of the row limits](RowLimit.lean) gives $\beta_n<\beta_{n+1}\le p_{n+1}$.

## Checking the scope

After [preparing the pinned sources](README.md#reproduce-the-upper-bound-check), run

~~~sh
lake --wfail build
lake env leanchecker --fresh ColumnDescent
lake env leanchecker --fresh Bounds
lake env leanchecker --fresh OmegaDescent
~~~

The declarations to inspect are

~~~lean
import Bounds
open BMSBounds

#print ColumnDescent.FragmentReflection
#print ColumnDescent.RelativeReflection
#print ColumnDescent.Language
#check rowLimit_le_pto_of_reflection
#check rowLimit_lt_next_pto_of_reflection
#check finiteRowBounds_of_reflection
#print axioms finiteRowBounds_of_reflection
~~~

The last line reports Lean's logical axioms. The preceding lines display the hypotheses. In particular `finiteRowBounds_of_reflection` is a conditional theorem even when the axiom report contains only `propext`, `Classical.choice` and `Quot.sound`.

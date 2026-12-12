# [Open forests and the exact finite-row calibration](FORESTS.zh-CN.md)

Let $T_n=\Pi^1_n\text{-}\mathsf{CA}_0$, let $p_n$ be the supremum of the types of recursive linear orders provably well-ordered in $T_n$, and let $\beta_h$ be the order type of generated BM4 matrices of height at most $h$. For positive indices the [main theorem](Forest.lean) gives

$$
                        p_n=\beta_{n+1}\qquad(n\ge 1).
$$

[The arithmetic case](ACA.md) extends the formula to $n=0$, using ordinary arithmetic induction on the number of copies and a separate upper bound. The rest of this note assumes $n\ge 1$.

In particular $p_2=\beta_3=\rho((0000)(1111))$, where $\rho$ denotes the order type of the strict initial segment. The four-row seed represents the limit of the three-row matrices.

The [upper bound](FiniteRowUpper.lean) compiles each proof into a program of width $n+1$. The [previous lower bound](RELATIVE-MODELS.md) used one reflection level for each physical row, giving $\beta_n\le p_n$. Here we prove $\beta_{n+1}\le p_n$. We treat physical row zero as depth in an ordered forest, using induction over closed families. Each of the remaining $n$ rows still uses one reflection level.

The [theory and ordinal](Fragment.lean) use parameterized prenex comprehension and set induction. An arithmetic comparison formula defines a recursive linear order on the standard natural numbers. A proof is a finite Hilbert derivation of its minimum principle. The [row limit](RowLimit.lean) uses only matrices generated from seeds by expansion. See the [comparison with the primitive recursive convention](PROOF.md#objects-and-sources).

## 1. From expansions to forest moves

Number rows from zero. The depth of a column $v$ is its entry in row zero, with zero used when this row has been trimmed. Its header $f_v$ is a list of $n$ numbers. If the immediate parent of $v$ in row $k+1$ is a column of depth $i$, put $i+1$ in entry $k$ and write $f_v(k)\to i$. Put zero in the absence of a parent. The resulting word of pairs retains the original column order.

Allow more general words as forests. Over $d$ external parameters, each depth must be at least $d$ and the first depth, if present, must equal $d$. Write $B_{d,e}(G)$ for prefixing $(d,e)$ to $G$ and $FG$ for concatenation. The insertion $T_{i,\ell}$ fixes numbers up to $i$ and increases larger numbers by $\ell-i$. Apply it to depths and header entries alike. It inserts extra parameters just before path position $i$.

The [word rules](Forest/Words.lean) allow the following operations.

* Delete the last point.
* Suppose the word ends in $(i,e)R(\ell,v)$ with $d\le i<\ell$ and all depths in $R$ greater than $i$. Replace this suffix by any finite number of copies of $(i,e)R$.
* For the same suffix, suppose $v(r)\to i$. Let $a(k)=v(k)$ for $k<r$ and $a(k)=e(k)$ otherwise. Put
  $$
  H_0=R,\qquad H_{m+1}=R\,B_{\ell,a}(T_{i,\ell}H_m).
  $$
  Replace the suffix by $B_{i,e}(H_m)$.
* For an external position $i<d$, suppose the last point is $(\ell,v)$ with $v(r)\to i$. Given a header $e$ and a forest $H$, replace that point by $B_{\ell,a}(T_{i,\ell}H)$. Section 3 gives the conditions on the arguments of this external call.

The first three operations are internal moves. The external call lets a move on a subforest perform an iteration step for a larger tree. The empty forest has no moves. When the right factor is nonempty a move on a concatenation affects only the right factor. Indeed, an active root in the left factor would have to be shallower than the first point of the right factor, whose depth is exactly $d$. [Numerical laws](Forest/Rules.lean) · [Depth invariants](Forest/Valid.lean) · [Concatenation](Forest/Split.lean) · [Root inversion](Forest/Unroot.lean) · [Standard interpretation](Forest/Laws.lean)

### Why the rules cover every BM4 expansion

Let $b$ be the bad root and $c$ the last column, of depths $i$ and $\ell$. The root is a row-zero ancestor of $c$ and of every intermediate column. Each intermediate depth therefore exceeds $i$. When the active row is positive, copy $j$ increases all depths in the block by $j(\ell-i)$. When the active row is zero the depths are unchanged.

The immediate parent in a row is the ancestor of greatest column index in that row. The ancestry and locality clauses of [Hunter's Lemma 2.5](https://arxiv.org/html/2307.04606v3#S2) give three cases.

1. At a noninitial column of a copy, a parent is in the good prefix or in that copy. A parent in the good prefix has depth strictly less than $i$, while one in the block has depth at least $i$. The header therefore changes by the corresponding iterated insertion.
2. In the first column of a copy, parents in the active row and higher rows remain in the good prefix or remain absent.
3. Below the active row, the parent of a new first column is the copy in the preceding block of the corresponding parent of the old last column. The bad root was already an ancestor of that last column in this row, so the parent must be in the bad block.

Row zero therefore gives parallel repetition, while row $r+1$ gives the displayed iteration of $H_m$. Trimming all-zero rows changes neither depth nor parents. Only simulation from BM4 to words is needed. [Coordinates](Forest/Depth.lean) · [Direct parents](Forest/Parents.lean) · [Headers](Forest/Pointers.lean) · [Block identities](Forest/Blocks.lean) · [`Picture.simulate`](Forest/Simulation.lean)

## 2. Stacks and available reflection

In any $M\models T_n$, choose a real $X$ first. The numbers of $M$ may be nonstandard. Write $b\in_c a$ when $b$ is a column of $a$. An eligible label is a coded model containing $X$ and satisfying a [finite list of arithmetic closure conditions](RelativeChains/Closure.lean). For eligible $b\in_c a$, write $b\prec_k a$ for downward preservation of test $k$ from $a$ to $b$ on parameters from $b$. Test indices start at zero, so test $k$ uses reflection level $k+1$.

At two named endpoints these checks are arithmetic. Test $k$ can ask for a real satisfying a fixed arithmetic condition and excluding specified lower tests. The specification of which lower tests to exclude is itself arithmetic. One real can code several parameters and an entire table. [Test interface](ColumnDescent/Principle.lean) · [Universality](RelativeChains/Universal.lean) · [Finite chains](RelativeChains/Finite.lean)

A stack over $d$ parameters has positions $0,\ldots,d$. Position zero is a dummy. A pointer to depth $i$ names position $i+1$. Each label is eligible and contains all earlier labels. The final label $y$ is the anchor. One column of $y$ lists the earlier labels, so a number suffices to specify a stack with given anchor. We allow all representations of the same stack. A header $f$ fits a stack $p$ and a new root label $a$ if each $f(k)\to i$ has $i<d$ and $p_{i+1}\prec_k a$.

An embedding $\theta:p\hookrightarrow q$ preserves labels, is strictly increasing, fixes zero and sends the last position to the last position. Beyond the last position it acts by translation. Write $\theta_*F$ for the induced renumbering of depths and header entries. These embeddings compose and can be extended by appending a single new last label on both sides. At the dummy-only stack all numerical actions are identities. [Stacks and slices](Forest/Frames.lean) · [Extension](Forest/Stacks.lean) · [Renumbering](Forest/Maps.lean)

## 3. Two arithmetic predicates

Fix an anchor $y$. A family $K$ of pairs of stack and forest codes is **closed** if it satisfies the following induction rule. Suppose that for every embedding $\theta:p\hookrightarrow q$ each permitted successor $Z$ of $\theta_*F$ at $q$ belongs to $K(q,\cdot)$. Then $K(p,F)$ must hold. The rule is imposed on valid stacks and forests.

Write $W_u(p,F)$ if for every such extension and every family $K\in_c u$ closed at the given anchor we have $K(q,\theta_*F)$. Define

$$
 L_a(p,H)\ \longleftrightarrow\
  \forall\theta:(p,a)\hookrightarrow(q,a)\quad
  \forall e\text{ fitting }q,a,\quad
  W_a\bigl(q,B_{|q|,e}(\theta_*H)\bigr).
$$

Here $|q|$ excludes the dummy and $H$ has one more parameter than $p$. The embedding can insert new labels immediately before $a$. The definition tests every representation of the earlier segment.

For the external call let $a=p_{i+1}$ be the target label and let $p'$ be the stack before it. The arguments must be a header $e$ fitting $p',a$ and a valid forest $H$ satisfying $L_a(p',H)$. These are the arguments needed for a copy iteration viewed from the subforest. [Exact definitions](Forest/Families.lean)

The apparent circularity is resolved by arithmetic diagonalization. Write an arithmetic query $Q(s,b,a)$, where $b$ stores the stack length, code and forest. Unfold $L$, $W$ and closure. Where a call at a smaller label $z$ is needed, use the first universal test in $a$ to evaluate program $s$ on numerical input $(s,b')$ with parameter $z$. The label $z$ is a column of $a$, so the test gives the correct result. Taking $s$ to be the standard program code of $Q$ itself gives an arithmetic predicate satisfying the required equations. This argument requires no well-foundedness of the column relation. [Columns](Forest/Columns.lean) · [Diagonalization](Forest/Diagonal.lean)

## 4. Three induction rules

**Concatenation.** At a fixed anchor $W_u$ is closed, by composition of extensions. Given $W_u(p,F)$ and $W_u(p,G)$, fix a closed family $K\in_c u$ and form

$$
  J(q,H)\ \longleftrightarrow\
  \forall\theta:p\hookrightarrow q,\quad K(q,(\theta_*F)H).
$$

This is a column of $u$. When the right factor is empty, use $W_u(p,F)$. Otherwise each move affects only the right factor, so closure of $K$ and composition of embeddings give closure of $J$. Apply $W_u(p,G)$ to $J$. Number induction handles any internally finite repetition. [Closure and concatenation](Forest/Closure.lean) · [Iteration](Forest/Iteration.lean)

**A single root.** If the anchor belongs to $a$ and $f$ fits, then $W_a(p,B_{d,f}(\varnothing))$. Deletion gives the empty forest. For an external call fix all extensions and a closed family $K\in_c a$. Suppose the pointer is $f(r)\to i$, let $z=p_{i+1}$ and call the result $Z$. If $K$ rejects $Z$, ask in $a$ for a stack of the same length and a closed family rejecting the same numerical code $Z$. Keep the labels before $z$ fixed. For the pointers with $k<r$, also require the new endpoints to have the corresponding links to the current environment. The original stack and $K$ witness this request.

The new stack and the rejecting family fit in one real. Failures of the lower links use only tests below $r$, so test $r$ suffices for this request. By $z\prec_r a$ there are witnesses inside $z$. The reflected links justify the lower entries of the mixed header. The template header on the retained prefix justifies the higher entries. The definition of $L_z$ now forces the new closed family to accept $Z$, a contradiction. Only the existence of a rejecting witness has to reflect. [Reflection request](Forest/Reflection.lean) · [Singleton lemma](Forest/Singleton.lean)

**Adding a root.** If $a\in_c u$ then $W_u((p,a),G)$ implies $L_a(p,G)$. As an arithmetic predicate with parameter $a$, the family $L_a$ is a column of $u$. It suffices to prove its closure at anchor $a$. Suppose the successors of the subforest after all relevant embeddings satisfy $L_a$. For the empty subforest use the singleton lemma. Otherwise extend any further embedding below the root by adjoining that root, and check the four cases for $W_a$.

* Deletion and internal moves below the root commute with adding the root.
* Parallel copying at the root uses deletion followed by concatenation and repetition.
* Higher-row copying at the root starts with $L_a(H_0)$ by deletion. Given $L_a(H_m)$, the subforest can use the external call to its last parameter $a$ with argument $H_m$ and the current root header. This produces exactly $H_{m+1}$, so the premise gives $L_a(H_{m+1})$. Apply number induction inside the model.
* External calls to earlier parameters leave the path numbering and the stack before the parameter unchanged. They can be performed before adding the root.

Apply $W_u$ to this closed family and take the identity embedding to introduce a prescribed root. [Calls at the boundary](Forest/Boundary.lean) · [`Forest.root`](Forest/Root.lean)

## 5. Minimum principles and the supremum

For each externally fixed $t$, the seed expansion $D_{n+1}(t)=A_{n+2}[t]$ has $t+1$ columns at depths $0,\ldots,t$. In any $M\models T_n$, first specify $X$, then use [`positive_reflection`](Forest.lean) ([first level](FIRST.md), [higher levels](Ramified.lean)) for a sufficiently long finite chain. Every pair has the required links. Starting with the empty forest at the top, apply root introduction repeatedly to obtain the diagonal word in $W$ above the dummy-only stack. There are no external calls there. Consequently any $X$ inductive for the internal word moves contains the seed word. [`Forest.run`](Forest/Seed.lean)

To pull this back, suppose a nonempty set $P$ has no minimum in the strict segment presentation. Every member has a strict predecessor in $P$. Let $X$ consist of the words $f$ such that every active matrix code $x$ mapping to $f$ has no active strict predecessor in $P$. If $y\in P$ and $y<x$, one move from the word of $x$ reaches the word of some $z$ with $y=z$ or $y<z$. The latter case immediately excludes the successor from $X$. In the former case use a predecessor of $y$ in $P$. Thus $X$ is inductive. Membership of the seed word in $X$ contradicts the existence of members of $P$ in the segment. [Matrix codes](Forest/Image.lean) · [Pullback](Forest/Pullback.lean)

More precisely, combine the numerical laws, the first-move decomposition and the fixed seed data into a true arithmetic sentence $g_{n,t}$ and conjoin it to the comparison formula. In models failing the guard the guarded relation is empty and the minimum principle holds automatically. In other models the argument above applies. This keeps the standard order type unchanged and does not require a separate proof of the guard in $T_n$. The guard contains no assumption of well-ordering, reflection or set existence. [Uniform formulas](Forest/Uniform.lean) · [Numerical programs](Forest/Programs.lean) · [Laws](Forest/Protected.lean) · [Seed and first step](Forest/Source.lean)

[Padding and completeness](FragmentLower.lean) give a provably well-ordered recursive linear order with a point above the entire strict segment. Hence

$$
  \rho(D_{n+1}(t))<p_n,\qquad
  \beta_{n+1}=\sup_{t<\omega}\bigl(\rho(D_{n+1}(t))+1\bigr)\le p_n .
$$

There is a separate proof at each fixed width. The supremum is taken externally. Combining this bound with the previous upper bound proves the equality. This is consistent with [independence at the seed](SeedIndependence.lean), which concerns the entire $\beta_{n+1}$ in a specified presentation.

## Verification

Prepare the dependencies as in the [build instructions](README.md#reproduce-the-checks), then run

~~~sh
lake --wfail build +Forest
lake env leanchecker --fresh Forest
~~~

~~~lean
import Forest
open BMSBounds

#check next_diagonal_lt_pto
#check pto_eq_next_row
#check aca_eq_one_row
#check pto_eq_rowLimit
#check pi11_eq_two_rows
#check pi12_eq_three_rows
#check row_eq_previous_pto
#print axioms pto_eq_rowLimit
~~~

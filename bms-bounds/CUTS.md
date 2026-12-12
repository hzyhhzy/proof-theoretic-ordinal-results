# [Primitive recursive comparisons and provable initial segments](CUTS.zh-CN.md)

The [calibration theorem](Forest.lean) gives $p_n=\beta_{n+1}$. How complex are the standard comparisons witnessing the lower bound? Given a generated matrix, in which fragments can one prove the minimum principle for its strict initial segment using a suitable arithmetic formula?

## Restricting the supremum to primitive recursive comparisons

[`PrimitivePresentation n`](Primitive.lean) adds to `FragmentPresentation n` the requirement that the standard relation satisfy Lean's `PrimrecRel`. The Hilbert derivation still refers to the arithmetic formula of the presentation. The resulting supremum satisfies

$$
 p_n^{\rm pr}=p_n=\beta_{n+1}\qquad(n\ge0).
$$

* **Deciding strict descent.** At height bound $H$ compare the arrays column by column, using rows $0,\dots,H$ of each column in order. A missing column reads as 0. In an existing column read the entry plus one, filling missing entries with zero before adding one. This distinguishes a missing column from an all-zero column and is invariant under trimming zero rows. [`Earlier`](Primitive/Lex.lean) searches for a first difference with bounds given by the second matrix's length and $H+1$.
* **Agreement with the expansion order.** Deleting a final column decreases the lexicographic value. When there is a copy, the columns before the old final column are unchanged. The first new column agrees with the old final column up to the active row, where it has the strictly smaller parent value. Thus every strict expansion decreases this order. Transitivity and trichotomy on generated matrices give the converse.
* **Actual codes.** [`padded_pr`](Primitive/Comparison.lean) combines this bounded comparison with the upstream total decoder, normal-code test and height test. Cutting at a fixed endpoint and ordering the complement numerically also preserve primitive recursiveness. The arithmetic guards used for the forest proofs are true in the standard model. Hence the standard comparison in every proof given by `GuardedDiagonal.primitive` is primitive recursive. Taking all widths gives the lower bound. The upper bound follows by restricting the supremum.

Here `PrimrecRel` constrains the binary relation on standard natural numbers. For a convention that further prescribes a canonical graph formula for a primitive recursive program, see the [separate paper argument](PROOF.md#objects-and-sources).

## Cofinality without adding a successor

[`Segment.presentation_lt_pto`](SeedIndependence.lean) bounds the type of each individual presentation strictly below $p_n$. Given $\alpha<p_n$, choose a presentation of type strictly above $\alpha$. It follows that $\alpha+1<p_n$. Apply the row-limit supremum formula to obtain some $t$ with $\alpha<\rho(D_{n+1}(t))$. Thus

$$
 p_n=\sup_t \rho(D_{n+1}(t)).
$$

[`lt_pto_iff_primitive_typein`](Cofinality.lean) further shows that each $\alpha<p_n$ is the type of the strict initial segment at a point of a $T_n$-provable well-order with primitive recursive comparison. This includes finite ordinals. The whole linear order has domain $\mathbb N$.

## The strict initial segment of an arbitrary generated matrix

Let $a$ be a generated matrix, $H(a)$ its physical height after trimming, and $\rho(a)$ the type of its strict initial segment. Write $c(u)$ for the canonical code of $u$. Fix the following relation on **all pairs of natural numbers**.

$$
 R_a(y,x)\ \Longleftrightarrow\
 \exists u,v\ [c(u)=y\land c(v)=x\land u<v<a].
$$

[`MatrixCut.Presents`](MatrixCut.lean) requires an arithmetic formula to give precisely this relation in the standard model. Noncanonical numbers and codes outside the segment are isolated. The minimum principle $\mathrm{Min}(R)$ says that every nonempty set has an $R$-minimal element. [Padding](SeedPadding.lean) provides full-domain linear orders when needed for $p_n$.

For each $a$ there is **one** arithmetic comparison formula $r_a$ with primitive recursive standard relation $R_a$ such that, for every $n\ge0$,

$$
\begin{aligned}
 T_n\vdash\mathrm{Min}(r_a)
 &\iff H(a)\le n+1 \iff \rho(a)<p_n,\\
 \mathrm{Min}(r_a)\text{ is independent of }T_n
 &\iff n+1<H(a) \iff p_n\le\rho(a).
\end{aligned}
$$

This is `MatrixCut.exists_exact`. The least level admitting a proof is $\max\{H(a)-1,0\}$. The argument uses two observations.

1. **Include the comparison in the guard.** If arithmetic comparisons $r,s$ satisfy $r\subseteq s$ in the standard model, then $\forall y\,\forall x\,(r(y,x)\to s(y,x))$ is a true arithmetic sentence. If $T_n$ proves $\mathrm{Min}(s)$ under an arithmetic guard $g$, conjoin this inclusion with $g$. Under the new guard, $\mathrm{Min}(r)$ holds too. Putting the guard inside the comparison makes the relation empty in models where the guard fails, while keeping its original standard edges.
2. **Compare two initial segments.** If $H(a)\le n+1$, then $a\le D_{n+1}(t)$ for some externally fixed $t$. [The proof for that diagonal](Primitive.lean) can be restricted to the smaller segment. Conversely, if $H(a)>n+1$, then $A_{n+2}\le a$. A proof for $R_a$ under any true arithmetic guard would restrict to the segment below $A_{n+2}$. Padding would give a provable well-order strictly above $p_n$, a contradiction. Truth in the standard model rules out a proof of the negation.

Choose a guard once at the least possible level. The very same proof lifts to all stronger fragments. This argument proves existence and makes no claim of an algorithm computing a simplest guard from a matrix.

### Minimality and examples

By `MatrixCut.provable_iff` and `MatrixCut.independent_iff`, we have $\rho(a)<p_n$ exactly when some presentation of $R_a$ has a provable minimum principle. At $p_n\le\rho(a)$ the minimum principle is independent of $T_n$ for **every** arithmetic formula presenting $R_a$. Thus $A_{n+2}$ is the first matrix where independence holds for all presentations in this fixed coding. A particular formula at a smaller rank could still lack a proof.

| Matrix | Rank | Independence for all arithmetic presentations | Least fragment with some provable presentation |
| --- | --- | --- | --- |
| $A_2=(00)(11)$ | $\beta_1=\varepsilon_0$ | $T_0$ | $T_1$ |
| $A_3=(000)(111)$ | $\beta_2=p_1$ | $T_0,T_1$ | $T_2$ |
| $A_4=(0000)(1111)$ | $\beta_3=p_2$ | $T_0,T_1,T_2$ | $T_3$ |

`MatrixCut.sharp_seed` allows a true arithmetic conjunct in the [original segment formula](SeedSegment.lean). For $A_4$ it leaves undecided whether $T_3$ proves the minimum principle of the unguarded `Segment.segment 4 1` or the width-only `Segment.guarded 4 1`.

## Checks

~~~lean
import Bounds
open BMSBounds

example (n : Nat) : primitivePto n = rowLimit (n+1) :=
  primitivePto_eq_rowLimit n

example : primitivePto 0 = Ordinal.epsilon 0 :=
  (primitivePto_eq_pto 0).trans aca_eq_epsilon

example : primitivePto 1 = rowLimit 2 := primitivePto_eq_rowLimit 1

example (n : Nat) : pto n = ⨆ t, matrixRank (diagonal (n+1) t) :=
  pto_eq_iSup_diagonal n

#print MatrixCut.Presents
#print MatrixCut.Exact
#check MatrixCut.sharp_seed 0
#check MatrixCut.sharp_seed 1
#check MatrixCut.sharp_seed 2
#print axioms Primitive.descent_iff
#print axioms primitivePto_eq_pto
#print axioms MatrixCut.provable_iff
#print axioms MatrixCut.independent_iff
#print axioms MatrixCut.exists_exact
~~~

After the [setup](README.md#reproduce-the-checks), run `lake --wfail build` and `lake env leanchecker --fresh Bounds`.

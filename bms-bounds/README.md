# [Finite-row Bashicu matrix bounds for analytical comprehension](README.zh-CN.md)

Write $p_n=|\Pi^1_n\text{-}\mathsf{CA}_0|_{\mathrm{WO}}$ for the supremum of the order types of the recursive linear orders that $\Pi^1_n\text{-}\mathsf{CA}_0$ proves well-founded. Let $\beta_h$ be the order type of all generated Bashicu matrices (BM4) with at most $h$ rows. We prove

$$
\beta_n\le p_n\le\beta_{n+1}\qquad(n\ge1).
$$

[Lean verifies both inequalities](Bounds.lean) from the definitions of the original fragments. Equivalently, $p_{n-1}\le\beta_n\le p_n$ for $n\ge2$. The bounds use adjacent indices. They leave open which endpoint, if either, is attained. For example,

$$
\beta_2\le p_2\le\beta_3\le p_3\le\beta_4\le p_4,
\qquad \beta_3<p_4 .
$$

[The two-sided theorem](Bounds.lean) · [Lower-bound construction](RELATIVE-MODELS.md) · [Upper bound](FiniteRowUpper.lean) · [Full argument](PROOF.md)

## The original question and Goucher’s result

The MathOverflow question asks whether $p_2=\beta_3$ and, in particular, whether any finite number of rows bounds $p_2$. The upper bound above gives three rows. Equality remains open here. Rachel Hunter proved that the generated matrix order is well-founded. Adam P. Goucher formalized its equality with the proof-theoretic ordinal of full second-order arithmetic $Z_2$. In his construction the row bound depends on the individual proof. This project adapts his construction to obtain a bound depending only on the comprehension level $n$. [Original question](https://mathoverflow.net/q/518288) · [Hunter’s paper](https://arxiv.org/abs/2307.04606) · [Goucher’s answer](https://mathoverflow.net/a/518402) · [Goucher’s Lean repository at the revision used here](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0)

## The upper bound in Lean

```lean
import FiniteRowUpper

open BMSBounds

example (n : Nat) (hn : 1 ≤ n) : pto n ≤ rowLimit (n + 1) :=
  pto_le_next_row n hn
```

The formalization uses arithmetic formulas for recursive orders on $\mathbb N$ and finite Hilbert derivations of their minimum principles. It packs each block of set quantifiers into one set and compiles a derivation into a program of width $n+1$. Each program yields an order embedding below a particular matrix of height at most $n+1$. That matrix can vary with the proof. Taking the supremum over all proofs gives the non-strict upper bound. The paper explains the equivalence with the primitive recursive presentation convention in the original question. [Theory and ordinal](Fragment.lean) · [Row limits](RowLimit.lean) · [Quantifier blocks](Upper/PackedPrefix.lean) · [Program extraction](NodeAssembly.lean) · [Matrix ranking](Upper/SharedRanking.lean) · [Paper proof of the upper bound](PROOF.md#the-upper-bound)

## Two-sided bounds in Lean

~~~lean
import Bounds
open BMSBounds

example (n : Nat) (hn : 1 ≤ n) :
    rowLimit n ≤ pto n ∧ pto n ≤ rowLimit (n+1) :=
  finiteRowBounds n hn

example (n : Nat) (hn : 2 ≤ n) :
    pto (n-1) ≤ rowLimit n ∧ rowLimit n ≤ pto n :=
  rowLimitBounds n hn

example : pto 2 ≤ rowLimit 3 ∧ rowLimit 3 ≤ pto 3 := three_row_bounds
example (n : Nat) : rowLimit n < pto (n+1) := rowLimit_lt_next_pto n

#print axioms BMSBounds.finiteRowBounds
#print axioms BMSBounds.rowLimitBounds
~~~

For $n\ge2$, [`fixedReflection`](Ramified.lean) constructs the fixed-length chains required by the lower bound inside each model of the fragment. It uses [a family of canonical names](Ramified/Chart/Supply.lean) and [selection at the specified level](Ramified/Collection.lean). The [column argument](ColumnDescent.lean) then handles one arbitrary standard width at a time. The final supremum is taken externally. At $n=1$ the lower bound follows from [one-row descent](OneRowRank.lean) and [ordinal exponentiation](OrdinalPowerType.lean).

The [detailed proof](RELATIVE-MODELS.md) distinguishes this construction from a second sufficient condition using ordinary relative $\beta$-model chains. The theorem `finiteRowBounds` has only the displayed index and positivity hypothesis. [Other lower-bound approaches](LOWER-FRAGMENT.md)

## A concrete independent sentence

Put $T_n=\Pi^1_n\text{-}\mathsf{CA}_0$ and $A_j=(0^j)(1^j)$. For $n\ge1$ the minimum principle on the strict predecessors of $A_{n+2}$ is [independent of $T_n$](SeedIndependence.lean) in the [specific arithmetic presentation](SeedSegment.lean) defined here. In particular, for $T_2$ take $A_4=(0000)(1111)$. The order on its valid predecessor codes has type exactly $\beta_3$.

~~~lean
import Bounds
open BMSBounds

#check Segment.seed_type
#check Segment.a4_type
#print Segment.Independent
#check Segment.independent
#check Segment.a4_independent
#check Segment.a4_guarded_provable
#print axioms Segment.a4_independent
~~~

The [padding lemma](SeedPadding.lean) converts a proof for that segment to a proof for a recursive order on all natural numbers with a point above the segment. A $T_2$ proof would therefore give $\beta_3<p_2$, contrary to the upper bound. Standard-model truth rules out a proof of the negation. This argument works even if $p_2=\beta_3$.

A second formula includes the true arithmetic check that the root has the displayed width. It defines the same relation in the standard model. For this guarded formula Lean also constructs a $T_4$ proof. These results leave the $T_3$ case open. [Details of the two presentations](RELATIVE-MODELS.md#independence-at-a-seed)

## Reproduce the checks

Run the following commands from this directory with Git, Python 3.9 or later, and Elan. The preparation script reads the pinned Goucher revision and verifies the generated sources against their recorded hashes. [Lean toolchain](lean-toolchain) · [Dependency revisions](lake-manifest.json) · [Preparation script](Upper/prepare.py)

```sh
lake exe cache get Mathlib.Computability.RE Mathlib.Computability.Primrec.List Mathlib.Logic.Godel.GodelBetaFunction Mathlib.SetTheory.Ordinal.Family
python Upper/prepare.py .lake/packages/z2_eq_bm4
lake --wfail build
lake env leanchecker --fresh Ramified
lake env leanchecker --fresh SeedIndependence
lake env leanchecker --fresh Bounds
```

The axiom reports for `BMSBounds.finiteRowBounds`, `BMSBounds.rowLimitBounds` and `BMSBounds.rowLimit_lt_next_pto` list `propext`, `Classical.choice` and `Quot.sound`. For the standalone upper bound, use `lake --wfail build +FiniteRowUpper` and `lake env leanchecker --fresh FiniteRowUpper`.

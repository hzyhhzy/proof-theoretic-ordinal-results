# [Proof-theoretic ordinals of analytical comprehension in Bashicu matrices](README.zh-CN.md)

Write $p_n=|\Pi^1_n\text{-}\mathsf{CA}_0|_{\mathrm{WO}}$ for the supremum of the order types of the recursive linear orders that $\Pi^1_n\text{-}\mathsf{CA}_0$ proves well-founded. Let $\beta_h$ be the order type of all generated Bashicu matrices (BM4) with at most $h$ rows. With $T_0=\mathsf{ACA}_0$, the main result is

$$
 p_n=\beta_{n+1}\qquad(n\ge 0).
$$

[Lean verifies the equality](Forest.lean). For example, $\varepsilon_0=p_0=\beta_1<p_1=\beta_2<p_2=\beta_3<p_3=\beta_4$. One direction bounds every proof in the fragment. The other gives provable well-orders reaching cofinally far into the next row limit.

[Main theorem](Forest.lean) · [Comparisons and initial segments](CUTS.md) · [Arithmetic comprehension](ACA.md) · [First level](FIRST.md) · [Open forests](FORESTS.md) · [Model chains](RELATIVE-MODELS.md) · [Upper bound](FiniteRowUpper.lean) · [Full argument](PROOF.md)

## The original question and Goucher’s result

The MathOverflow question asks whether $p_2=\beta_3$ and, in particular, whether any finite number of rows bounds $p_2$. The theorem gives equality with the three-row limit for the definitions below. Rachel Hunter proved that the generated matrix order is well-founded. Adam P. Goucher formalized its equality with the proof-theoretic ordinal of full second-order arithmetic $Z_2$. In his construction the row bound depends on the individual proof. This project adapts his construction to obtain a bound depending only on the comprehension level $n$. [Original question](https://mathoverflow.net/q/518288) · [Hunter’s paper](https://arxiv.org/abs/2307.04606) · [Goucher’s answer](https://mathoverflow.net/a/518402) · [Goucher’s Lean repository at the revision used here](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0)

## The upper bound at positive levels

```lean
import FiniteRowUpper

open BMSBounds

example (n : Nat) (hn : 1 ≤ n) : pto n ≤ rowLimit (n + 1) :=
  pto_le_next_row n hn
```

The formalization uses arithmetic formulas for recursive orders on $\mathbb N$ and finite Hilbert derivations of their minimum principles. It packs each block of set quantifiers into one set and compiles a derivation into a program of width $n+1$. Each program yields an order embedding below a particular matrix of height at most $n+1$. That matrix can vary with the proof. Taking the supremum over all proofs gives the non-strict upper bound. [Lean also verifies](Primitive.lean) the same supremum when the standard binary relation must be primitive recursive. The [paper argument](PROOF.md#objects-and-sources) covers the additional convention of prescribing a particular formula for a program. [Theory and ordinal](Fragment.lean) · [Row limits](RowLimit.lean) · [Quantifier blocks](Upper/PackedPrefix.lean) · [Program extraction](NodeAssembly.lean) · [Matrix ranking](Upper/SharedRanking.lean) · [Paper proof of the upper bound](PROOF.md#the-upper-bound)

## Equality in Lean

~~~lean
import Bounds
open BMSBounds

example (n : Nat) : pto n = rowLimit (n+1) := pto_eq_rowLimit n
example (h : Nat) : rowLimit (h+1) = pto h := rowLimit_succ_eq_pto h
example : pto 0 = Ordinal.epsilon 0 := aca_eq_epsilon
example : pto 0 = rowLimit 1 := aca_eq_one_row
example : pto 1 = rowLimit 2 := pi11_eq_two_rows
example : pto 2 = rowLimit 3 := pi12_eq_three_rows
example : pto 3 = rowLimit 4 := pi13_eq_four_rows

#check primitivePto_eq_pto
#check pto_eq_iSup_diagonal
#check pto_strictMono
#check pto_eq_seedRank
#check matrixRank_lt_pto_iff
#check matrixRank_eq_pto_iff
#print axioms BMSBounds.pto_eq_rowLimit
#print axioms BMSBounds.pi12_eq_three_rows
~~~

At $n=0$ the [arithmetic proof](ACA.md) computes the exact ranks of one-row diagonals, proves the lower bound by induction on fixed spines, and proves the upper bound by infinitary cut elimination and a countermodel construction.

For $n=1$, [simultaneous search](FIRST.md) gives [`first_fixedReflection`](Ramified/First.lean). For $n\ge2$, [`fixedReflection`](Ramified.lean) constructs a fixed-length chain in each model of the fragment. The [open forest proof](FORESTS.md) uses physical row zero as depth and treats the remaining rows as pointers. It derives a proof for each externally fixed diagonal width in a presentation with a true arithmetic guard. Taking the supremum externally gives $\beta_{n+1}\le p_n$.

The [earlier interval](Bounds.lean) $\beta_n\le p_n\le\beta_{n+1}$ holds in Lean for all $n\ge1$. At $n=1$ its lower bound uses [one-row descent](OneRowRank.lean) and [ordinal exponentiation](OrdinalPowerType.lean). [Other approaches](LOWER-FRAGMENT.md)

## A concrete independent sentence

Put $T_n=\Pi^1_n\text{-}\mathsf{CA}_0$ and $A_j=(0^j)(1^j)$. For all $n\ge0$ the minimum principle on the strict predecessors of $A_{n+2}$ is [independent of $T_n$](SeedIndependence.lean) in the [specific arithmetic presentation](SeedSegment.lean) defined here. In particular, for $T_2$ take $A_4=(0000)(1111)$. The order on its valid predecessor codes has type exactly $\beta_3$.

More generally, for every generated matrix $a$, `matrixRank_lt_pto_iff` identifies $\rho(a)<p_n$ with having at most $n+1$ physical rows. The only generated matrix of rank $p_n$ is $A_{n+2}$. This compares ordinals. Whether a particular formula for a smaller order has a proof also depends on the presentation.

~~~lean
import Bounds
open BMSBounds

#check Segment.seed_type
#check Segment.a4_type
#print Segment.Independent
#check Segment.seed_type_eq_pto
#check Segment.presentation_lt_pto
#check Segment.independent_all
#check Segment.a2_independent
#check Segment.a3_independent
#check Segment.a4_independent
#check Segment.a4_guarded_provable
#check MatrixCut.sharp_seed 2
#check MatrixCut.exists_exact
#print axioms Segment.a4_independent
~~~

The [padding lemma](SeedPadding.lean) converts a proof for that segment to a proof for a recursive order on all natural numbers with a point above the segment. A $T_2$ proof would therefore give $\beta_3<p_2$, contrary to the upper bound. Standard-model truth rules out a proof of the negation. The equality $p_2=\beta_3$ is consistent with independence because the minimum principle here concerns the entire segment.

A second formula includes the true arithmetic check that the root has the displayed width. It defines the same relation in the standard model. For this guarded formula Lean also constructs a $T_4$ proof. Whether $T_3$ proves either of [these two formulas](RELATIVE-MODELS.md#independence-at-a-seed) is left open here.

[`MatrixCut.sharp_seed`](MatrixCut.lean) gives a possibly different true arithmetic guard. With this guard the minimum principle for the same $A_4$ segment is independent of $T_2$ and provable in $T_3$. For **every** generated matrix $a$, one can choose a single formula for the strict segment on canonical codes whose least proving fragment is $T_{\max\{H(a)-1,0\}}$, where $H(a)$ is the trimmed height. At and above $A_{n+2}$ every arithmetic formula defining that same coded relation gives independence of $T_n$. [Precise statements and examples](CUTS.md)

## Reproduce the checks

Run the following commands from this directory with Git, Python 3.9 or later, and Elan. The preparation script reads the pinned Goucher revision and verifies the generated sources against their recorded hashes. [Lean toolchain](lean-toolchain) · [Dependency revisions](lake-manifest.json) · [Preparation script](Upper/prepare.py)

```sh
lake exe cache get Mathlib.Computability.RE Mathlib.Computability.Primrec.List Mathlib.Logic.Godel.GodelBetaFunction Mathlib.SetTheory.Ordinal.Family
python Upper/prepare.py .lake/packages/z2_eq_bm4
lake --wfail build
lake env leanchecker --fresh Ramified
lake env leanchecker --fresh Ramified.First
lake env leanchecker --fresh ACA
lake env leanchecker --fresh Forest
lake env leanchecker --fresh SeedIndependence
lake env leanchecker --fresh Bounds
```

The axiom reports for `BMSBounds.pto_eq_rowLimit`, `BMSBounds.finiteRowBounds`, `BMSBounds.rowLimitBounds` and `BMSBounds.rowLimit_lt_next_pto` list `propext`, `Classical.choice` and `Quot.sound`. For the standalone upper bound, use `lake --wfail build +FiniteRowUpper` and `lake env leanchecker --fresh FiniteRowUpper`.

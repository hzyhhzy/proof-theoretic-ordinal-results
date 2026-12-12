# [Finite-row Bashicu matrix bounds for analytical comprehension](README.zh-CN.md)

Write $p_n=|\Pi^1_n\text{-}\mathsf{CA}_0|_{\mathrm{WO}}$ for the supremum of the order types of the recursive linear orders that $\Pi^1_n\text{-}\mathsf{CA}_0$ proves well-founded. Let $\beta_h$ be the order type of all generated Bashicu matrices (BM4) with at most $h$ rows. We prove

$$
\beta_n\le p_n\le\beta_{n+1}\qquad(n\ge1).
$$

The **upper bound** is unconditional in Lean for every $n\ge1$. For the **lower bound**, Lean derives $\beta_n\le p_n$ from finite relative reflection. Lean checks the translation from relative agreement on ordinary $\Sigma^1_n$ formulas to the fixed arithmetic tests used by the proof. This raises the previous lower endpoint from $\beta_{n-1}$ to $\beta_n$. The implication from the fragment axioms to reflection is currently a paper argument. At $n=1$ a separate Lean proof is unconditional. [Upper bound](FiniteRowUpper.lean) · [Two-sided theorem](Bounds.lean) · [Lower-bound proof](RELATIVE-MODELS.md) · [Full argument](PROOF.md)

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

## The reflection premise for the lower bound

~~~lean
import Bounds
open BMSBounds

example (n : Nat) (hn : 1 ≤ n) (r : BetaReflection n) :
    rowLimit n ≤ pto n ∧ pto n ≤ rowLimit (n+1) :=
  finiteRowBounds_of_beta_chains n hn r
~~~

For instance $\beta_3\le p_3\le\beta_4$ and $\beta_3<\beta_4\le p_4$. Each column carries a coded model. Only boundary links into the current universe need tests of lower complexity. An arithmetic diagonal argument supplies minimality for a single predicate without assuming well-foundedness of membership between all model codes. [Model chains](RelativeChains/Beta.lean) · [Exact formula complexity](RelativeChains/Sigma.lean) · [From reflection to the original PTO](RelativeChains.lean) · [Other lower-bound approaches](LOWER-FRAGMENT.md)

## Reproduce the upper-bound check

Run the following commands from this directory with Git, Python 3.9 or later, and Elan. The preparation script reads the pinned Goucher revision and verifies the generated sources against their recorded hashes. [Lean toolchain](lean-toolchain) · [Dependency revisions](lake-manifest.json) · [Preparation script](Upper/prepare.py)

```sh
lake exe cache get Mathlib.Computability.RE Mathlib.Computability.Primrec.List Mathlib.Logic.Godel.GodelBetaFunction Mathlib.SetTheory.Ordinal.Family
python Upper/prepare.py .lake/packages/z2_eq_bm4
lake --wfail build +FiniteRowUpper
lake env leanchecker --fresh FiniteRowUpper
```

The axiom report for `BMSBounds.pto_le_next_row` lists `propext`, `Classical.choice`, and `Quot.sound`. To build the full project, including the checked lower-bound cases, run `lake --wfail build`. Replay the lower-bound modules with `lake env leanchecker --fresh RelativeChains`. Use `#check BMSBounds.finiteRowBounds_of_beta_chains` to see the reflection premise.

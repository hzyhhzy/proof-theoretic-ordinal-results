# [Finite-row Bashicu matrix bounds for analytical comprehension](README.zh-CN.md)

How many rows of a Bashicu matrix suffice to bound the recursive well-orders provable in $\Pi^1_n\text{-}\mathsf{CA}_0$? Write $p_n$ for the supremum of their order types and $\beta_h$ for the order type of the generated BM4 matrices with at most $h$ rows. The paper argument gives

$$
\beta_{n-1}\ \le\ p_n\ \le\ \beta_{n+1} \qquad (n\ge 2).
$$

For example, $p_2\le\beta_3$ gives a three-row upper bound. Whether $p_2=\beta_3$ remains open here. The inequalities are between suprema. Each individual order in the upper-bound argument embeds below a particular matrix of at most $n+1$ rows. [English proof](PROOF.md)

## The original question and Goucher’s result

hzy's MathOverflow question gives the expansion algorithm, recalls the exact one- and two-row comparisons, and explicitly asks whether $p_2=\beta_3$. Rachel Hunter proved that the generated BMS order is well-founded. Adam P. Goucher subsequently formalized the equality between the full BMS order type and the proof-theoretic ordinal of $Z_2$. His compiler's height can grow at each application of modus ponens. The finite-height upper bound here needs a single width for **all** proofs at the same comprehension level. [Original question](https://mathoverflow.net/q/518288) · [Hunter’s paper](https://arxiv.org/abs/2307.04606) · [Goucher’s answer](https://mathoverflow.net/a/518402) · [Pinned upstream repository](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0)

## Lean verification

The theory uses number and set parameters, set induction, and prenex $\Pi^1_n$ comprehension. Its ordinal uses Goucher's arithmetic presentations of recursive orders on $\mathbb N$ and finite Hilbert derivations of their minimum principles. The English proof explains the relation to the primitive recursive convention in the original question. [Fragment and ordinal definitions](Fragment.lean)

| Direction | What Lean checks | What the paper still supplies |
| --- | --- | --- |
| Lower | The row limit is the supremum of the successor ranks of the actual diagonal matrices. Separate Hilbert proofs for their coded initial segments imply $\beta_{n-1}\le p_n$. | For general $n$, the construction within the fragment of sufficiently long elementary chains and the resulting proofs for each fixed diagonal. |
| Upper | The arithmetic gate interpretation, matrix allocation, descent at every program step, and the order embedding for each certified finite program. A family of programs of width $n+1$ gives $p_n\le\beta_{n+1}$. | The completeness and extraction argument producing a finite program of that width from every fragment proof, including term addressing and the generation of literal declarations. |

The combined Lean declaration is `finiteRowBounds_of_derivations_and_extraction`. Its type displays both outstanding hypotheses. The development also proves unconditionally that each individual fragment presentation lies below some finite row limit, with a bound depending on the proof. [Main declarations](Bounds.lean) · [Diagonal cuts](Lower.lean) · [Arithmetic translation](ArithmeticMatrix.lean) · [Fixed-width ranking](Upper/SharedRanking.lean) · [Upstream compiler comparison](Upper/UpperBound.lean)

There is also a second way to establish the lower bound. For each diagonal width, it suffices to exhibit a recursive label order whose minimum principle the fragment proves and a long enough finite chain in its highest required row relation. Lean propagates these labels through the actual matrix expansions and compares the diagonal rank with the label order. Lean proves unconditionally that the zero-row order type is $\omega$, and every fragment proves the minimum principle for the ordinary natural-number order. [Copying and the label-order criterion](Copying.lean) · [Zero rows and the natural order](Lower.lean)

## Reproduce the check

From this directory, use Git, Python 3.9 or later, and Elan. The toolchain and the upstream dependency are pinned. The preparation step reads the pinned Git objects, applies the local edits to the compiler, and verifies the generated Lean sources against their recorded hashes.

```sh
lake exe cache get Mathlib.Computability.RE Mathlib.Logic.Godel.GodelBetaFunction Mathlib.SetTheory.Ordinal.Family
python Upper/prepare.py .lake/packages/z2_eq_bm4
lake build
lake env leanchecker --fresh Bounds
```

[Toolchain](lean-toolchain) · [Dependency revisions](lake-manifest.json) · [Compiler preparation](Upper/prepare.py)

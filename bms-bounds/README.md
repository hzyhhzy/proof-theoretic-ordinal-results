# [Finite-row Bashicu matrix bounds for analytical comprehension](README.zh-CN.md)

How many rows of a Bashicu matrix suffice to bound the recursive well-orders provable in $\Pi^1_n\text{-}\mathsf{CA}_0$? Write $p_n$ for the supremum of their order types and $\beta_h$ for the order type of the generated BM4 matrices with at most $h$ rows. The paper argument gives

$$
\beta_{n-1}\ \le\ p_n\ \le\ \beta_{n+1} \qquad (n\ge 2).
$$

Both bounds for $n=2$ are machine-checked. The theorem `pi12_row_bounds` gives $\beta_1\le p_2\le\beta_3$. Whether $p_2=\beta_3$ remains open here. The inequalities are between suprema. Each individual order in the upper-bound argument embeds below a particular matrix of at most $n+1$ rows. [English proof](PROOF.md)

| Inequality | Unconditional Lean coverage |
| --- | --- |
| $p_n\le\beta_{n+1}$ | Every $n\ge1$. |
| $\beta_{n-1}\le p_n$ | $n=1,2$. For $n\ge3$ the general theorem still takes a chart hypothesis. |
| $\beta_1\le p_n$ | Every $n\ge1$. |

## The original question and Goucher’s result

hzy's MathOverflow question gives the expansion algorithm, recalls the exact one- and two-row comparisons, and explicitly asks whether $p_2=\beta_3$. Rachel Hunter proved that the generated BMS order is well-founded. Adam P. Goucher subsequently formalized the equality between the full BMS order type and the proof-theoretic ordinal of $Z_2$. His compiler's height can grow at each application of modus ponens. The finite-height upper bound here needs a single width for **all** proofs at the same comprehension level. [Original question](https://mathoverflow.net/q/518288) · [Hunter’s paper](https://arxiv.org/abs/2307.04606) · [Goucher’s answer](https://mathoverflow.net/a/518402) · [Pinned upstream repository](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0)

## Lean verification

The theory uses number and set parameters, set induction, and prenex $\Pi^1_n$ comprehension. Its ordinal uses Goucher's arithmetic presentations of recursive orders on $\mathbb N$ and finite Hilbert derivations of their minimum principles. The English proof explains the relation to the primitive recursive convention in the original question. [Fragment and ordinal definitions](Fragment.lean)

**The whole hierarchy.** Lean proves $\sup_n p_n=\operatorname{otp}(\mathrm{BM4})=|Z_2|$ and $p_n<|Z_2|$ for each finite $n$. For every fixed height $h$, some finite $N$ satisfies $\beta_h<p_N$, and the same $T_N$ proves the minimum principle for every standard diagonal cut at that height. The proof of existence does not give a numerical value for $N$. [Hierarchy and finite support](Hierarchy.lean) · [Main theorems](Bounds.lean)

**One row.** Lean ranks each one-row expansion below $\varepsilon_0$ by reading the column depths from right to left. In $T_1$ the formalization constructs recursive presentations realizing at least $\omega^\alpha$ from a presentation of $\alpha$. Their finite iterates reach $\varepsilon_0$ in the supremum. Thus $\beta_1\le\varepsilon_0\le p_1$, which supplies the lower half of the two-sided bound for $T_2$. [One-row expansions](OneRowWords.lean) · [Ordinal ranking](OneRowRank.lean) · [Exponentiation in the fragment](OrdinalPowerLower.lean) · [Ordinal comparison](OrdinalPowerType.lean)

**Indexed lower bound for $n\ge3$.** Lean identifies $\beta_h$ with the supremum of the successor ranks of its diagonals. It proves in full $Z_2$ a $\Sigma^1_2$ chart sentence for each fixed height and width. If $T_n$ proves these sentences separately for every standard width at $h=n-1$, the lower inequality follows. Lean checks certificate descent in the specified fragment even for its internally finite, nonstandard widths. For higher rows one still needs initial labels with the required reflection for every standard width. [Certificate transfer](FragmentTransfer.lean) · [Reflection criterion](PositiveTransfer.lean) An alternative uses recursive label orders and their highest-row relations. At width $t+1$ the copying theorem requires $t+1$ labels and a further point above them. At height zero, Lean proves $\beta_0=\omega\le p_n$ unconditionally. [Diagonal cuts](Lower.lean) · [Finite chart criterion](FragmentLower.lean) · [Audit of its hypotheses](LOWER-FRAGMENT.md) · [Copying and the label-order criterion](Copying.lean)

**Width two.** Every minimum-principle proof using only arithmetic comprehension admits a width-two certificate. In particular, $p_0\le\beta_2$. Each such proof may use arbitrary logical axioms, set induction and modus ponens. [Finite proof extraction](FiniteExtraction.lean) · [Arithmetic in the quotient](ArithmeticRealization.lean)

**Indexed upper bound.** The theorem `pto_le_next_row` proves $p_n\le\beta_{n+1}$ for every $n\ge1$. The proof packs each block of set quantifiers into one set. At the innermost block, both search branches keep the actual names of the gate registers, and the output reads the arithmetic matrix even at nonstandard numbers. The outer blocks quantify over all the sets represented in the same quotient. Combining the finitely many comprehension instances in a given Hilbert proof yields one bounded-width program for its minimum principle. Goucher’s matrix ranking bounds its order type. The resulting inequality permits equality of the suprema. [Packing](Upper/PackedPrefix.lean) · [Register truth](GateWireSemantics.lean) · [Innermost binder](GateTerminal.lean) · [Outer blocks](NodeAssembly.lean) · [Combining proof instances](UniformExtraction.lean) · [Program ranking](Upper/SharedRanking.lean) · [Ordinal theorem](Bounds.lean)

## Reproduce the check

From this directory, use Git, Python 3.9 or later, and Elan. The toolchain and the upstream dependency are pinned. The preparation step reads the pinned Git objects, applies the local edits to the compiler, and verifies the generated Lean sources against their recorded hashes.

```sh
lake exe cache get Mathlib.Computability.RE Mathlib.Logic.Godel.GodelBetaFunction Mathlib.SetTheory.Ordinal.Family Mathlib.SetTheory.Ordinal.Veblen Mathlib.SetTheory.Ordinal.CantorNormalForm Mathlib.SetTheory.Ordinal.Principal Mathlib.Computability.Primrec.List
python Upper/prepare.py .lake/packages/z2_eq_bm4
lake --wfail build
lake env leanchecker --fresh Bounds
```

[Toolchain](lean-toolchain) · [Dependency revisions](lake-manifest.json) · [Compiler preparation](Upper/prepare.py)

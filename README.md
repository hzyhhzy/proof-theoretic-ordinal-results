# [Proof-theoretic ordinal results](README.zh-CN.md)

Let $T_n=\Pi^1_n\text{-}\mathsf{CA}_0$ with $T_0=\mathsf{ACA}_0$. Put $p_n=|T_n|_{\mathrm{WO}}$ and let $\beta_h$ be the order type of the generated Bashicu matrices with at most $h$ rows. [`BMSBounds.pto_eq_rowLimit`](bms-bounds/Forest.lean) proves in Lean

$$
 p_n=\beta_{n+1}\qquad(n\ge 0).
$$

In particular $\varepsilon_0=p_0=\beta_1<p_1=\beta_2<p_2=\beta_3<p_3=\beta_4$. Every fixed diagonal of height at most $n+1$ has rank strictly below $p_n$. The supremum over widths of the $(n+1)$-row diagonals is $p_n$.

For $A_j=(0^j)(1^j)$ the seed $A_{n+2}$ is the unique generated matrix of rank $p_n$. In the [specified arithmetic coding](bms-bounds/SeedSegment.lean), the [minimum principle on its strict predecessors is independent of $T_n$](bms-bounds/SeedIndependence.lean). This gives $A_2$ for arithmetic comprehension, $A_3$ for $T_1$ and $A_4=(0000)(1111)$ for $T_2$.

[The same supremum holds with primitive recursive standard comparisons](bms-bounds/Primitive.lean). For each generated matrix one can [choose a single arithmetic presentation of its strict segment](bms-bounds/CUTS.md) provable exactly in the fragments for which its rank is strictly below $p_n$.

[Definitions and checks](bms-bounds/README.md) · [Arithmetic comprehension](bms-bounds/ACA.md) · [First level](bms-bounds/FIRST.md) · [Open forests](bms-bounds/FORESTS.md) · [Relative reflection](bms-bounds/RELATIVE-MODELS.md) · [Positive-level upper bound](bms-bounds/FiniteRowUpper.lean)

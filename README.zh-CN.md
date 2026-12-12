# [证明论序数研究结果](README.md)

记 $p_n=|\Pi^1_n\text{-}\mathsf{CA}_0|_{\mathrm{WO}}$，$\beta_h$ 为至多 $h$ 行可达 Bashicu 矩阵的序型。对每个 $n\ge1$，[有限行论证](bms-bounds/PROOF.md)给出

$$
\beta_n\le p_n\le\beta_{n+1} .
$$

[两个方向均已在 Lean 中形式化](bms-bounds/Bounds.lean)。从行数看，对 $n\ge2$ 有 $p_{n-1}\le\beta_n\le p_n$。特别地，$p_2\le\beta_3\le p_3$。另有严格界 $\beta_n<p_{n+1}$。这些结论仍不能判定 $p_2=\beta_3$。

[定理与构建说明](bms-bounds/README.zh-CN.md) · [下界构造](bms-bounds/RELATIVE-MODELS.zh-CN.md) · [上界](bms-bounds/FiniteRowUpper.lean)

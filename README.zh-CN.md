# [证明论序数研究结果](README.md)

记 $p_n=|\Pi^1_n\text{-}\mathsf{CA}_0|_{\mathrm{WO}}$，$\beta_h$ 为至多 $h$ 行可达 Bashicu 矩阵的序型。[开放森林论证](bms-bounds/FORESTS.zh-CN.md)与[有限宽度上界](bms-bounds/FiniteRowUpper.lean)给出

$$
p_n=\beta_{n+1}\qquad(n\ge 1).
$$

[Lean 已从定义出发验证等式](bms-bounds/Forest.lean)。特别地，$p_1=\beta_2$，$p_2=\beta_3$，$p_3=\beta_4$。每个固定宽度的 $n+1$ 行对角种子都具有严格小于 $p_n$ 的秩，对所有宽度取上确界恰得 $p_n$。[原有的双侧界](bms-bounds/Bounds.lean)对每个 $n\ge1$ 仍然成立。

对 $n\ge1$，在本文给出的编码下，$A_{n+2}$ 以下严格初段的最小元原理[独立于 $\Pi^1_n\text{-}\mathsf{CA}_0$](bms-bounds/SeedIndependence.lean)。$n=2$ 时对应的种子为 $A_4=(0000)(1111)$。

[定理与构建说明](bms-bounds/README.zh-CN.md) · [下界](bms-bounds/FORESTS.zh-CN.md) · [相对反射](bms-bounds/RELATIVE-MODELS.zh-CN.md) · [上界](bms-bounds/FiniteRowUpper.lean)

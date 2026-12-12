# [证明论序数研究结果](README.md)

记 $p_n=|\Pi^1_n\text{-}\mathsf{CA}_0|_{\mathrm{WO}}$，$\beta_h$ 为至多 $h$ 行可达 Bashicu 矩阵的序型。对每个 $n\ge1$，[有限行论证](bms-bounds/PROOF.md)给出

$$
\beta_n\le p_n\le\beta_{n+1} .
$$

[上界](bms-bounds/FiniteRowUpper.lean)已有无条件 Lean 证明。[同一行数的下界](bms-bounds/RelativeChains.lean)已在有限相对 $\beta$ 模型链存在的前提下通过 Lean 核验，[该前提的文献依据](bms-bounds/RELATIVE-MODELS.zh-CN.md)目前在纸面上给出。一行下界另有无条件 Lean 证明。$p_2=\beta_3$ 在这里仍未解决。[定理与构建说明](bms-bounds/README.zh-CN.md)

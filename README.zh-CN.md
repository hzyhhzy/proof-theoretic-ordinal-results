# [证明论序数研究结果](README.md)

记 $T_n=\Pi^1_n\text{-}\mathsf{CA}_0$，其中 $T_0=\mathsf{ACA}_0$。令 $p_n=|T_n|_{\mathrm{WO}}$，$\beta_h$ 为至多 $h$ 行可达 Bashicu 矩阵的序型。Lean 定理 [`BMSBounds.pto_eq_rowLimit`](bms-bounds/Forest.lean) 证明了

$$
 p_n=\beta_{n+1}\qquad(n\ge 0).
$$

特别地，$\varepsilon_0=p_0=\beta_1<p_1=\beta_2<p_2=\beta_3<p_3=\beta_4$。每个固定宽度的至多 $n+1$ 行对角矩阵，其秩都严格小于 $p_n$。对 $n+1$ 行对角矩阵的所有宽度取上确界，恰好得到 $p_n$。

记 $A_j=(0^j)(1^j)$。在可达矩阵中，$A_{n+2}$ 是唯一秩为 $p_n$ 的矩阵。在[指定的算术编码](bms-bounds/SeedSegment.lean)下，它的严格前驱上的最小元原理[独立于 $T_n$](bms-bounds/SeedIndependence.lean)。算术理解对应 $A_2$，$T_1$ 对应 $A_3$，$T_2$ 对应 $A_4=(0000)(1111)$。

把标准比较关系限制为原始递归关系，[上确界仍然相同](bms-bounds/Primitive.lean)。对每张可达矩阵，都能[给它的严格初段选定一个算术表示](bms-bounds/CUTS.zh-CN.md)，使其最小元原理在 $T_n$ 中可证当且仅当该矩阵的秩严格小于 $p_n$。

[定义与核验](bms-bounds/README.zh-CN.md) · [算术理解](bms-bounds/ACA.zh-CN.md) · [第一层](bms-bounds/FIRST.zh-CN.md) · [开放森林](bms-bounds/FORESTS.zh-CN.md) · [相对反射](bms-bounds/RELATIVE-MODELS.zh-CN.md) · [正整数层级的上界](bms-bounds/FiniteRowUpper.lean)

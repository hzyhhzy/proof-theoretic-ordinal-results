# [证明论序数研究结果](README.md)

记 $p_n=|\Pi^1_n\text{-}\mathsf{CA}_0|_{\mathrm{WO}}$，以 $\beta_h$ 表示 Bashicu 矩阵的 $h$ 行极限。Lean 已证明所有 $n\ge1$ 均满足 $p_n\le\beta_{n+1}$，并证明了双侧界 $\beta_1\le p_2\le\beta_3$。[有限行界](bms-bounds/README.zh-CN.md) · [Lean 定理](bms-bounds/Bounds.lean)

配套的英文论证提出了对所有 $n\ge2$ 的下界证明 $\beta_{n-1}\le p_n$。其中 $n\ge3$ 的下界仍待形式化。[英文证明](bms-bounds/PROOF.md) · [下界前提审查](bms-bounds/LOWER-FRAGMENT.md)

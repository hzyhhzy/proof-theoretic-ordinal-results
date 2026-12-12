# [Proof-theoretic ordinal results](README.zh-CN.md)

Let $p_n=|\Pi^1_n\text{-}\mathsf{CA}_0|_{\mathrm{WO}}$ and let $\beta_h$ denote the order type of the generated Bashicu matrices with at most $h$ rows. For every $n\ge1$ the [finite-row argument](bms-bounds/PROOF.md) gives

$$
\beta_n\le p_n\le\beta_{n+1}.
$$

Lean proves the [upper bound](bms-bounds/FiniteRowUpper.lean) unconditionally and the [same-height lower bound](bms-bounds/RelativeChains.lean) from finite chains of relatively correct coded models. The [model-theoretic input](bms-bounds/RELATIVE-MODELS.md) is justified on paper. The one-row lower bound is also unconditional in Lean. The equality $p_2=\beta_3$ remains open here. [Theorems and build instructions](bms-bounds/README.md)

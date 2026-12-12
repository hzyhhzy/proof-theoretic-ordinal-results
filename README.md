# [Proof-theoretic ordinal results](README.zh-CN.md)

Let $p_n=|\Pi^1_n\text{-}\mathsf{CA}_0|_{\mathrm{WO}}$ and let $\beta_h$ denote the order type of the generated Bashicu matrices with at most $h$ rows. For every $n\ge1$ the [finite-row argument](bms-bounds/PROOF.md) gives

$$
\beta_n\le p_n\le\beta_{n+1}.
$$

[Both inequalities are formalized in Lean](bms-bounds/Bounds.lean). Equivalently, $p_{n-1}\le\beta_n\le p_n$ for $n\ge2$. Thus $p_2\le\beta_3\le p_3$. The strict bound $\beta_n<p_{n+1}$ also holds. The comparison leaves $p_2=\beta_3$ open.

[Theorems and build instructions](bms-bounds/README.md) · [Construction of the lower bound](bms-bounds/RELATIVE-MODELS.md) · [Upper bound](bms-bounds/FiniteRowUpper.lean)

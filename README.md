# [Proof-theoretic ordinal results](README.zh-CN.md)

Let $p_n=|\Pi^1_n\text{-}\mathsf{CA}_0|_{\mathrm{WO}}$ and let $\beta_h$ denote the order type of the generated Bashicu matrices with at most $h$ rows. For every $n\ge1$ the [finite-row argument](bms-bounds/PROOF.md) gives

$$
\beta_n\le p_n\le\beta_{n+1}.
$$

[Both inequalities are formalized in Lean](bms-bounds/Bounds.lean). Equivalently, $p_{n-1}\le\beta_n\le p_n$ for $n\ge2$. Thus $p_2\le\beta_3\le p_3$. The strict bound $\beta_n<p_{n+1}$ also holds. The comparison leaves $p_2=\beta_3$ open.

[An explicit independent sentence](bms-bounds/SeedIndependence.lean) is the minimum principle for the strict predecessors of $A_{n+2}$ in the displayed coding, relative to $T_n=\Pi^1_n\text{-}\mathsf{CA}_0$ for $n\ge1$. For $T_2$ the seed is $A_4=(0000)(1111)$.

[Theorems and build instructions](bms-bounds/README.md) · [Construction of the lower bound](bms-bounds/RELATIVE-MODELS.md) · [Upper bound](bms-bounds/FiniteRowUpper.lean)

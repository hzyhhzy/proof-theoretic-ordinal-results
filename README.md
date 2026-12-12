# [Proof-theoretic ordinal results](README.zh-CN.md)

Let $p_n=|\Pi^1_n\text{-}\mathsf{CA}_0|_{\mathrm{WO}}$ and let $\beta_h$ denote the order type of the generated Bashicu matrices with at most $h$ rows. The [open forest argument](bms-bounds/FORESTS.md) and the [finite-width upper bound](bms-bounds/FiniteRowUpper.lean) give

$$
p_n=\beta_{n+1}\qquad(n\ge 1).
$$

[Lean checks the equality](bms-bounds/Forest.lean) directly from the definitions. In particular $p_1=\beta_2$, $p_2=\beta_3$, and $p_3=\beta_4$. Each fixed diagonal of height $n+1$ has rank strictly below $p_n$. The supremum over widths attains $p_n$. The [earlier interval](bms-bounds/Bounds.lean) holds for every $n\ge1$.

[An explicit independent sentence](bms-bounds/SeedIndependence.lean) is the minimum principle for the strict predecessors of $A_{n+2}$ in the displayed coding, relative to $T_n=\Pi^1_n\text{-}\mathsf{CA}_0$ for $n\ge1$. For $T_2$ the seed is $A_4=(0000)(1111)$.

[Theorems and build instructions](bms-bounds/README.md) · [Lower bound](bms-bounds/FORESTS.md) · [Relative reflection](bms-bounds/RELATIVE-MODELS.md) · [Upper bound](bms-bounds/FiniteRowUpper.lean)

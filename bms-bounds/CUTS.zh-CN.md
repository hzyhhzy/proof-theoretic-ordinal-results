# [原始递归比较与初段的可证性](CUTS.md)

[统一等式](Forest.lean)给出 $p_n=\beta_{n+1}$。本节回答与之相关的两个问题。下界见证的比较关系在标准自然数上有多复杂？给定一张具体的可达矩阵，哪些片段能用合适的算术公式证明其严格初段的最小元原理？

## 限制为原始递归比较

[`PrimitivePresentation n`](Primitive.lean) 在 `FragmentPresentation n` 之外，要求标准关系满足 Lean 的 `PrimrecRel`。它保留了同一份 Hilbert 推导，所用比较公式仍是算术公式。对这些表示取上确界，得到

$$
 p_n^{\rm pr}=p_n=\beta_{n+1}\qquad(n\ge0).
$$

* **判定严格展开关系。** 在行数不超过 $H$ 的矩阵上，逐列读取，第 $j$ 列按行号 $0,\dots,H$ 比较。整列缺失时读作 0，列存在时读作相应条目加 1，其中缺失条目补零。这样既能区分空列与零列，又不受裁剪全零行的影响。[`Earlier`](Primitive/Lex.lean) 在第二张矩阵的列数和 $H+1$ 以内搜索首个不同的位置。
* **证明与原序一致。** 删除末列会减小字典序。在有复制的展开中，原来的末列之前都不变。第一列新副本在活动行之前重现原末列的值，在活动行则使用严格较小的父列值。每次严格展开都减小字典序。由传递性和可达矩阵的三歧性，反向也成立。
* **转回实际编码。** [`padded_pr`](Primitive/Comparison.lean) 将上述有界比较与上游的总解码、规范码及高度检查合并。截取固定端点并对其余自然数按通常次序填充也保留原始递归性。用于森林证明的算术条件在标准模型中为真，故 `GuardedDiagonal.primitive` 给出的每份证明都有原始递归的标准比较。所有宽度共同给出下界，上界由限制取上确界的范围立即得到。

这里的 `PrimrecRel` 约束标准自然数上的二元关系。若还要求比较公式是某个预先指定的原始递归程序的规范图公式，则另见[总证明的纸面论证](PROOF.md#objects-and-sources)。

## 为什么上确界可以不加一

[`Segment.presentation_lt_pto`](SeedIndependence.lean) 给出每份证明对应的序型严格小于 $p_n$。任给 $\alpha<p_n$，先在上确界中取一份序型严格大于 $\alpha$ 的证明，仍有 $\alpha+1<p_n$。再应用行极限的上确界公式，便有某个 $t$ 使 $\alpha<\rho(D_{n+1}(t))$。所以

$$
 p_n=\sup_t \rho(D_{n+1}(t)).
$$

[`lt_pto_iff_primitive_typein`](Cofinality.lean) 还说明，每个 $\alpha<p_n$ 恰好是某个具有原始递归比较的 $T_n$ 可证良序中一个点的严格初段序型。这里包括有限序数，整个线序仍以全体自然数为域。

## 任意可达矩阵的严格初段

取可达矩阵 $a$，令 $H(a)$ 为裁剪后的物理行数，$\rho(a)$ 为严格初段序型。记 $c(u)$ 为矩阵 $u$ 的规范码。固定在**所有自然数对**上的关系

$$
 R_a(y,x)\ \Longleftrightarrow\
 \exists u,v\ [c(u)=y\land c(v)=x\land u<v<a].
$$

[`MatrixCut.Presents`](MatrixCut.lean) 要求算术公式在标准模型中逐对给出这个关系。非规范码和初段以外的数都是孤立点。这里考虑的是最小元原理 $\mathrm{Min}(R)$，即每个非空集合有一个 $R$-极小元。此前定义 $p_n$ 时所需的全域线序可通过[填充](SeedPadding.lean)获得。

对每个 $a$ 都存在**同一个**算术比较公式 $r_a$，其标准关系就是 $R_a$ 且原始递归。对所有 $n\ge0$，有

$$
\begin{aligned}
 T_n\vdash\mathrm{Min}(r_a)
 &\iff H(a)\le n+1 \iff \rho(a)<p_n,\\
 \mathrm{Min}(r_a)\text{ 独立于 }T_n
 &\iff n+1<H(a) \iff p_n\le\rho(a).
\end{aligned}
$$

这是 `MatrixCut.exists_exact`。最低可证层级是 $\max\{H(a)-1,0\}$。证明分两步。

1. **把包含关系写入算术条件。** 若两个算术比较 $r,s$ 在标准模型中满足 $r\subseteq s$，那么 $\forall y\,\forall x\,(r(y,x)\to s(y,x))$ 是一个真算术句。若 $T_n$ 在算术条件 $g$ 下能证明 $\mathrm{Min}(s)$，就把此包含关系与 $g$ 合取。在这个新条件下 $\mathrm{Min}(r)$ 也成立。把条件放进比较公式后，在条件不成立的模型内关系为空。这个过程保留了标准模型中的原有边。
2. **比较上下两个初段。** 若 $H(a)\le n+1$，则 $a\le D_{n+1}(t)$ 对某个外部固定的 $t$ 成立。[每个对角初段已有一份证明](Primitive.lean)，因此可向下限制。反过来，若 $H(a)>n+1$，则 $A_{n+2}\le a$。对 $R_a$ 的任意真算术条件下的证明都能向下限制到 $A_{n+2}$。由填充得到一份严格超过 $p_n$ 的可证良序，矛盾。标准模型中的真性排除对最小元原理的反驳。

在最低可证层级选取一次条件，向更强片段搬运同一份证明，便得到适用于所有 $n$ 的固定公式。证明只断言该条件**存在**，没有给出从矩阵有效输出最简条件的算法。

### 最小性和具体例子

`MatrixCut.provable_iff` 与 `MatrixCut.independent_iff` 说明，$\rho(a)<p_n$ 当且仅当存在一个表示 $R_a$ 的可证版本。若 $p_n\le\rho(a)$，则**每个**算术表示的最小元原理都独立于 $T_n$。因此 $A_{n+2}$ 是对这种固定编码而言，独立性对所有表示都成立的最小矩阵。某个特定的公式在更低的秩上也可能无法证明。

| 矩阵 | 秩 | 对所有算术表示成立的独立性 | 有一份可证表示的最低片段 |
| --- | --- | --- | --- |
| $A_2=(00)(11)$ | $\beta_1=\varepsilon_0$ | $T_0$ | $T_1$ |
| $A_3=(000)(111)$ | $\beta_2=p_1$ | $T_0,T_1$ | $T_2$ |
| $A_4=(0000)(1111)$ | $\beta_3=p_2$ | $T_0,T_1,T_2$ | $T_3$ |

`MatrixCut.sharp_seed` 允许在[原始初段公式](SeedSegment.lean)中合取一个真算术条件。对于 $A_4$，新证明没有判定 $T_3$ 能否证明不带条件的 `Segment.segment 4 1` 或只检查宽度的 `Segment.guarded 4 1` 的最小元原理。

## 复核

~~~lean
import Bounds
open BMSBounds

example (n : Nat) : primitivePto n = rowLimit (n+1) :=
  primitivePto_eq_rowLimit n

example : primitivePto 0 = Ordinal.epsilon 0 :=
  (primitivePto_eq_pto 0).trans aca_eq_epsilon

example : primitivePto 1 = rowLimit 2 := primitivePto_eq_rowLimit 1

example (n : Nat) : pto n = ⨆ t, matrixRank (diagonal (n+1) t) :=
  pto_eq_iSup_diagonal n

#print MatrixCut.Presents
#print MatrixCut.Exact
#check MatrixCut.sharp_seed 0
#check MatrixCut.sharp_seed 1
#check MatrixCut.sharp_seed 2
#print axioms Primitive.descent_iff
#print axioms primitivePto_eq_pto
#print axioms MatrixCut.provable_iff
#print axioms MatrixCut.independent_iff
#print axioms MatrixCut.exists_exact
~~~

依照[构建说明](README.zh-CN.md)准备依赖后，可运行 `lake --wfail build` 和 `lake env leanchecker --fresh Bounds`。

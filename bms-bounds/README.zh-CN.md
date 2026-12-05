# [分析理解体系的 Bashicu 矩阵有限行界](README.md)

$\Pi^1_n\text{-}\mathsf{CA}_0$ 可证良序的递归线序，序型最多需要多少行 Bashicu 矩阵来控制？记这些序型的上确界为 $p_n$，标准 BM4 中所有不超过 $h$ 行的可达矩阵的序型为 $\beta_h$。纸面论证给出

$$
\beta_{n-1}\ \le\ p_n\ \le\ \beta_{n+1} \qquad (n\ge 2).
$$

Lean 定理 `pi12_row_bounds` 已经证明了 $n=2$ 的双侧界 $\beta_1\le p_2\le\beta_3$。$p_2=\beta_3$ 在这里仍是未决问题。上下界比较的是上确界。对每一个可证良序，上界论证都给出一个至多 $n+1$ 行的具体矩阵，使该良序嵌入其严格初段。[英文证明](PROOF.md)

| 不等式 | 已有无条件 Lean 证明的范围 |
| --- | --- |
| $p_n\le\beta_{n+1}$ | 每个 $n\ge1$。 |
| $\beta_{n-1}\le p_n$ | $n=1,2$。对 $n\ge3$，现有通式仍以秩图存在性为前提。 |
| $\beta_1\le p_n$ | 每个 $n\ge1$。 |

## 原问题与 Goucher 的结果

hzy 在 MathOverflow 的原问题里列出了展开算法、一行和两行的精确对应，并明确问到 $p_2$ 是否等于三行极限。Rachel Hunter 证明了可达矩阵序的良序性。Adam P. Goucher 随后用 Lean 证明了整个 BMS 的序型等于 $Z_2$ 的证明论序数。他的编译器每使用一次肯定前件规则，所需高度都可能增加。这里的有限行上界需要让同一理解层级的**所有证明**共享一个宽度上限。[原问题](https://mathoverflow.net/q/518288) · [Hunter 的论文](https://arxiv.org/abs/2307.04606) · [Goucher 的回答](https://mathoverflow.net/a/518402) · [本项目使用的上游版本](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0)

## Lean 核验范围

形式化允许数和集合参数，采用集合归纳，以及前束 $\Pi^1_n$ 公式的理解公理。序数定义沿用 Goucher 的做法，取 $\mathbb N$ 上由算术公式表示的递归线序，并要求具备最小元原理的有限 Hilbert 推导。英文证明解释了这种定义与原问题中原始递归表示的关系。[片段公理与序数定义](Fragment.lean)

**整个层级。** Lean 证明了 $\sup_n p_n=\operatorname{otp}(\mathrm{BM4})=|Z_2|$，而每个有限层级都满足 $p_n<|Z_2|$。对每个固定行数 $h$，存在有限的 $N$ 使 $\beta_h<p_N$，而且同一 $T_N$ 能证明该高度每个标准对角初段的最小元原理。存在性证明没有给出 $N$ 的具体数值。[层级与有限支撑](Hierarchy.lean) · [主要定理](Bounds.lean)

**一行。** 对每个一行矩阵，从右向左读取各列深度可赋予一个小于 $\varepsilon_0$ 的秩，Lean 验证了每个严格展开都让秩下降。另一方面，从 $T_1$ 可证良序的一个表示出发，可以在同一体系中构造序型至少为 $\omega^\alpha$ 的表示。有限次迭代得到 $\varepsilon_0\le p_1$。合起来便有 $\beta_1\le\varepsilon_0\le p_1\le p_2$。[一行展开](OneRowWords.lean) · [序数赋值](OneRowRank.lean) · [片段内的指数构造](OrdinalPowerLower.lean) · [序型比较](OrdinalPowerType.lean)

**$n\ge3$ 时指定层级的下界。** Lean 证明了 $\beta_h$ 是该行数各对角矩阵的秩取后继所得的上确界。对每个固定行数与宽度，完整 $Z_2$ 能证明一个 $\Sigma^1_2$ 的秩图存在句。取 $h=n-1$，若 $T_n$ 对每个标准宽度分别证明该句，就得到下界。对模型中每个被接受的证书，下降步骤已在片段内核验，包括宽度为非标准数的情况。高行数尚需证明每个标准宽度都能取得具备所需反射性质的初始标签。[证书下降](FragmentTransfer.lean) · [反射条件](PositiveTransfer.lean)另一条判据使用递归标签序及其最高行关系。宽度为 $t+1$ 时，复制引理需要 $t+1$ 个标签和一个严格高于它们的点。零行的 $\beta_0=\omega\le p_n$ 已无条件通过核验。[对角初段](Lower.lean) · [固定宽度秩图判据](FragmentLower.lean) · [前提审查](LOWER-FRAGMENT.md) · [复制引理与标签序判据](Copying.lean)

**统一宽度二。** 任何只使用算术理解的最小元原理证明都有宽度二的证书，特别是 $p_0\le\beta_2$。这些证明可以使用任意逻辑公理、集合归纳和肯定前件规则。[有限证明提取](FiniteExtraction.lean) · [商模型中的算术](ArithmeticRealization.lean)

**指定层级的上界。** 定理 `pto_le_next_row` 已证明每个 $n\ge1$ 均满足 $p_n\le\beta_{n+1}$。证明把每一块集合量词压进同一个集合的各列。最内层的正、负两种搜索分支都保留实际引入的门寄存器名，使电路在非标准数上也能正确判定算术矩阵。其余各层对同一个商模型中的全部集合作量化。把一份 Hilbert 证明实际使用的有限多个理解实例合在一起，就得到一个有统一宽度上限的程序，再由 Goucher 的矩阵排序控制其序型。对所有证明取上确界后，仍有可能取等。[量词块编码](Upper/PackedPrefix.lean) · [寄存器真值](GateWireSemantics.lean) · [最内层量词](GateTerminal.lean) · [外层量词](NodeAssembly.lean) · [合并理解实例](UniformExtraction.lean) · [程序排序](Upper/SharedRanking.lean) · [序数上界](Bounds.lean)

## 复现

在本目录运行以下命令，需要 Git、Python 3.9 及以上版本和 Elan。仓库锁定了 Lean 和上游版本。准备脚本从指定的 Git 对象读取原文，对编译器应用本地修改，并按记录的哈希核对生成的 Lean 源文件。

```sh
lake exe cache get Mathlib.Computability.RE Mathlib.Logic.Godel.GodelBetaFunction Mathlib.SetTheory.Ordinal.Family Mathlib.SetTheory.Ordinal.Veblen Mathlib.SetTheory.Ordinal.CantorNormalForm Mathlib.SetTheory.Ordinal.Principal Mathlib.Computability.Primrec.List
python Upper/prepare.py .lake/packages/z2_eq_bm4
lake --wfail build
lake env leanchecker --fresh Bounds
```

[Lean 版本](lean-toolchain) · [依赖版本](lake-manifest.json) · [编译器准备脚本](Upper/prepare.py)

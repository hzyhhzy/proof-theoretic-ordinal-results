# [分析理解体系的 Bashicu 矩阵有限行界](README.md)

记 $p_n=|\Pi^1_n\text{-}\mathsf{CA}_0|_{\mathrm{WO}}$，即 $\Pi^1_n\text{-}\mathsf{CA}_0$ 可证良基的递归线序的序型上确界。记 $\beta_h$ 为所有至多 $h$ 行的可达 Bashicu 矩阵（BM4）的序型。我们证明了

$$
\beta_n\le p_n\le\beta_{n+1}\qquad(n\ge1).
$$

[Lean 已从原片段的定义出发验证两个方向](Bounds.lean)。固定行数来看，对 $n\ge2$ 有 $p_{n-1}\le\beta_n\le p_n$。“只差一层”指端点的指标相邻。两端能否取等还要另证。例如

$$
\beta_2\le p_2\le\beta_3\le p_3\le\beta_4\le p_4,
\qquad \beta_3<p_4 .
$$

[双侧界](Bounds.lean) · [下界的中文证明](RELATIVE-MODELS.zh-CN.md) · [上界](FiniteRowUpper.lean) · [英文总证明](PROOF.md)

## 原问题与 Goucher 的结果

MathOverflow 上的原问题问的是 $p_2$ 是否等于 $\beta_3$，以及能否先用有限行数给出 $p_2$ 的上界。本项目给出了三行上界，等号仍然未决。Rachel Hunter 证明了可达矩阵序是良序。Adam P. Goucher 用 Lean 证明了整个矩阵序的序型等于完整二阶算术 $Z_2$ 的证明论序数。Goucher 构造中的行数取决于具体证明，本项目在其构造的基础上给出了只依赖于理解层级 $n$ 的统一行数上界。[原问题](https://mathoverflow.net/q/518288) · [Hunter 的论文](https://arxiv.org/abs/2307.04606) · [Goucher 的回答](https://mathoverflow.net/a/518402) · [本项目使用的 Goucher 仓库版本](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0)

## 上界的 Lean 证明

```lean
import FiniteRowUpper

open BMSBounds

example (n : Nat) (hn : 1 ≤ n) : pto n ≤ rowLimit (n + 1) :=
  pto_le_next_row n hn
```

形式化用算术公式表示 $\mathbb N$ 上的递归线序，并要求有该序最小元原理的有限 Hilbert 推导。证明把每一块集合量词编码进一个集合，将推导编译成宽度为 $n+1$ 的程序。对每个程序，都能把原线序嵌入某个至多 $n+1$ 行的矩阵的严格初段。具体矩阵可以随证明而变。对所有证明取上确界，就得到非严格上界。英文纸面证明也解释了这个序数定义与原问题所用的原始递归表示为何等价。[体系与序数定义](Fragment.lean) · [矩阵行数极限](RowLimit.lean) · [量词块编码](Upper/PackedPrefix.lean) · [程序提取](NodeAssembly.lean) · [矩阵秩](Upper/SharedRanking.lean) · [上界的英文纸面证明](PROOF.md#the-upper-bound)

## 双侧界的 Lean 定理

~~~lean
import Bounds
open BMSBounds

example (n : Nat) (hn : 1 ≤ n) :
    rowLimit n ≤ pto n ∧ pto n ≤ rowLimit (n+1) :=
  finiteRowBounds n hn

example (n : Nat) (hn : 2 ≤ n) :
    pto (n-1) ≤ rowLimit n ∧ rowLimit n ≤ pto n :=
  rowLimitBounds n hn

example : pto 2 ≤ rowLimit 3 ∧ rowLimit 3 ≤ pto 3 := three_row_bounds
example (n : Nat) : rowLimit n < pto (n+1) := rowLimit_lt_next_pto n

#print axioms BMSBounds.finiteRowBounds
#print axioms BMSBounds.rowLimitBounds
~~~

当 $n\ge2$ 时，[`fixedReflection`](Ramified.lean) 在原片段的每个模型中构造下界所需的固定长度模型链。它用到了[规范名称族](Ramified/Chart/Supply.lean)和[对应层级的选择定理](Ramified/Collection.lean)。[按列下降的论证](ColumnDescent.lean)对每个外部固定的标准宽度分别成立，最后在理论外部取上确界。$n=1$ 时，下界由[一行下降](OneRowRank.lean)和[序数指数运算](OrdinalPowerType.lean)得到。

[详细证明](RELATIVE-MODELS.zh-CN.md)也列出了另一条以相对 $\beta$ 模型链为充分条件的路线。主定理 `finiteRowBounds` 只有上述指标和正性条件。[其他下界方法](LOWER-FRAGMENT.md)

## 一个具体的独立命题

记 $T_n=\Pi^1_n\text{-}\mathsf{CA}_0$，$A_j=(0^j)(1^j)$。在这里给出的[算术表示](SeedSegment.lean)下，对 $n\ge1$，$A_{n+2}$ 以下严格初段的最小元原理[独立于 $T_n$](SeedIndependence.lean)。特别地，对 $T_2$ 可以取 $A_4=(0000)(1111)$。其有效前驱码上的序型恰为 $\beta_3$。

~~~lean
import Bounds
open BMSBounds

#check Segment.seed_type
#check Segment.a4_type
#print Segment.Independent
#check Segment.independent
#check Segment.a4_independent
#check Segment.a4_guarded_provable
#print axioms Segment.a4_independent
~~~

[填充引理](SeedPadding.lean)把这一初段的证明转化为整个自然数域上某个递归序的证明，其中有一点位于该初段之上。若 $T_2$ 能证明原命题，就有 $\beta_3<p_2$，与上界矛盾。标准模型中的真性又排除了否定命题的证明。即使 $p_2=\beta_3$，独立性也成立。

另一个公式在比较关系中加入了一个真算术条件，检查根的宽度。两个公式在标准模型中定义同一个关系。对于带宽度条件的版本，Lean 还构造了 $T_4$ 中的证明。这里没有判定 $T_3$ 的情形。[两种表示的详细说明](RELATIVE-MODELS.zh-CN.md#种子初段的独立性)

## 复现核验

在本目录运行以下命令，需要 Git、Python 3.9 及以上版本和 Elan。准备脚本读取锁定版本的 Goucher 源码，并按记录的哈希核对生成的文件。[Lean 版本](lean-toolchain) · [依赖版本](lake-manifest.json) · [准备脚本](Upper/prepare.py)

```sh
lake exe cache get Mathlib.Computability.RE Mathlib.Computability.Primrec.List Mathlib.Logic.Godel.GodelBetaFunction Mathlib.SetTheory.Ordinal.Family
python Upper/prepare.py .lake/packages/z2_eq_bm4
lake --wfail build
lake env leanchecker --fresh Ramified
lake env leanchecker --fresh SeedIndependence
lake env leanchecker --fresh Bounds
```

`BMSBounds.finiteRowBounds`、`BMSBounds.rowLimitBounds` 和 `BMSBounds.rowLimit_lt_next_pto` 的公理报告只列出 `propext`、`Classical.choice` 和 `Quot.sound`。单独检查上界可运行 `lake --wfail build +FiniteRowUpper` 和 `lake env leanchecker --fresh FiniteRowUpper`。

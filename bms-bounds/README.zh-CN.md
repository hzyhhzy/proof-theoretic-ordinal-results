# [用 Bashicu 矩阵确定分析理解体系的证明论序数](README.md)

记 $p_n=|\Pi^1_n\text{-}\mathsf{CA}_0|_{\mathrm{WO}}$，即 $\Pi^1_n\text{-}\mathsf{CA}_0$ 可证良基的递归线序的序型上确界。记 $\beta_h$ 为所有至多 $h$ 行的可达 Bashicu 矩阵（BM4）的序型。取 $T_0=\mathsf{ACA}_0$，主结论为

$$
p_n=\beta_{n+1}\qquad(n\ge 0).
$$

[Lean 已验证等式](Forest.lean)。例如 $\varepsilon_0=p_0=\beta_1<p_1=\beta_2<p_2=\beta_3<p_3=\beta_4$。上界控制片段中的每一份证明，下界给出一族在下一行极限中共尾的可证良序。

[主定理](Forest.lean) · [比较与初段](CUTS.zh-CN.md) · [算术理解](ACA.zh-CN.md) · [第一层](FIRST.zh-CN.md) · [开放森林](FORESTS.zh-CN.md) · [模型链](RELATIVE-MODELS.zh-CN.md) · [上界](FiniteRowUpper.lean) · [英文总证明](PROOF.md)

## 原问题与 Goucher 的结果

MathOverflow 上的原问题问的是 $p_2$ 是否等于 $\beta_3$，以及能否先用有限行数给出 $p_2$ 的上界。在下文的定义下，本项目证明了三行极限与 $p_2$ 相等。Rachel Hunter 证明了可达矩阵序是良序。Adam P. Goucher 用 Lean 证明了整个矩阵序的序型等于完整二阶算术 $Z_2$ 的证明论序数。Goucher 构造中的行数取决于具体证明，本项目在其构造的基础上给出了只依赖于理解层级 $n$ 的统一行数上界。[原问题](https://mathoverflow.net/q/518288) · [Hunter 的论文](https://arxiv.org/abs/2307.04606) · [Goucher 的回答](https://mathoverflow.net/a/518402) · [本项目使用的 Goucher 仓库版本](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0)

## 正整数层级的上界

```lean
import FiniteRowUpper

open BMSBounds

example (n : Nat) (hn : 1 ≤ n) : pto n ≤ rowLimit (n + 1) :=
  pto_le_next_row n hn
```

形式化用算术公式表示 $\mathbb N$ 上的递归线序，并要求有该序最小元原理的有限 Hilbert 推导。证明把每一块集合量词编码进一个集合，将推导编译成宽度为 $n+1$ 的程序。对每个程序，都能把原线序嵌入某个至多 $n+1$ 行的矩阵的严格初段。具体矩阵可以随证明而变。对所有证明取上确界，就得到非严格上界。进一步要求标准二元关系原始递归，[Lean 也证明了上确界不变](Primitive.lean)。若另行规定程序必须采用某种固定的图公式，则见[英文纸面论证](PROOF.md#objects-and-sources)。[体系与序数定义](Fragment.lean) · [矩阵行数极限](RowLimit.lean) · [量词块编码](Upper/PackedPrefix.lean) · [程序提取](NodeAssembly.lean) · [矩阵秩](Upper/SharedRanking.lean) · [上界的英文纸面证明](PROOF.md#the-upper-bound)

## 等式的 Lean 定理

~~~lean
import Bounds
open BMSBounds

example (n : Nat) : pto n = rowLimit (n+1) := pto_eq_rowLimit n
example (h : Nat) : rowLimit (h+1) = pto h := rowLimit_succ_eq_pto h
example : pto 0 = Ordinal.epsilon 0 := aca_eq_epsilon
example : pto 0 = rowLimit 1 := aca_eq_one_row
example : pto 1 = rowLimit 2 := pi11_eq_two_rows
example : pto 2 = rowLimit 3 := pi12_eq_three_rows
example : pto 3 = rowLimit 4 := pi13_eq_four_rows

#check primitivePto_eq_pto
#check pto_eq_iSup_diagonal
#check pto_strictMono
#check pto_eq_seedRank
#check matrixRank_lt_pto_iff
#check matrixRank_eq_pto_iff
#print axioms BMSBounds.pto_eq_rowLimit
#print axioms BMSBounds.pi12_eq_three_rows
~~~

在 $n=0$ 时，[算术理解的证明](ACA.zh-CN.md)计算了一行对角矩阵的精确秩，通过对固定长度的链作归纳给出下界，用无穷切消和反模型构造得到上界。

在 $n=1$ 时，[同时选择见证](FIRST.zh-CN.md)给出 [`first_fixedReflection`](Ramified/First.lean)。当 $n\ge2$ 时，[`fixedReflection`](Ramified.lean) 在原片段的每个模型中构造固定长度的模型链。[开放森林证明](FORESTS.zh-CN.md)把物理第 0 行用作深度，把其余行看成父指针。对每个外部固定的对角宽度，分别给出带真算术条件的良序表示及证明，最后在理论外部取上确界，得到 $\beta_{n+1}\le p_n$。

[原双侧界](Bounds.lean) $\beta_n\le p_n\le\beta_{n+1}$ 对所有 $n\ge1$ 成立。其中 $n=1$ 的下界由[一行下降](OneRowRank.lean)和[序数指数运算](OrdinalPowerType.lean)得到。[其他下界方法](LOWER-FRAGMENT.md)

## 一个具体的独立命题

记 $T_n=\Pi^1_n\text{-}\mathsf{CA}_0$，$A_j=(0^j)(1^j)$。在这里给出的[算术表示](SeedSegment.lean)下，对所有 $n\ge0$，$A_{n+2}$ 以下严格初段的最小元原理[独立于 $T_n$](SeedIndependence.lean)。特别地，对 $T_2$ 可以取 $A_4=(0000)(1111)$。其有效前驱码上的序型恰为 $\beta_3$。

更一般地，`matrixRank_lt_pto_iff` 证明了对任意可达矩阵 $a$，$\rho(a)<p_n$ 当且仅当其物理行数至多为 $n+1$。秩恰为 $p_n$ 的可达矩阵只有 $A_{n+2}$。这是序数的比较。对更小的序数，某个具体公式是否可证还取决于所选的表示。

~~~lean
import Bounds
open BMSBounds

#check Segment.seed_type
#check Segment.a4_type
#print Segment.Independent
#check Segment.seed_type_eq_pto
#check Segment.presentation_lt_pto
#check Segment.independent_all
#check Segment.a2_independent
#check Segment.a3_independent
#check Segment.a4_independent
#check Segment.a4_guarded_provable
#check MatrixCut.sharp_seed 2
#check MatrixCut.exists_exact
#print axioms Segment.a4_independent
~~~

[填充引理](SeedPadding.lean)把这一初段的证明转化为整个自然数域上某个递归序的证明，其中有一点位于该初段之上。若 $T_2$ 能证明原命题，就有 $\beta_3<p_2$，与上界矛盾。标准模型中的真性又排除了否定命题的证明。这里考察的是整个初段的最小元原理，所以独立性与 $p_2=\beta_3$ 相容。

另一个公式在比较关系中加入了一个真算术条件，检查根的宽度。两个公式在标准模型中定义同一个关系。对于带宽度条件的版本，Lean 还构造了 $T_4$ 中的证明。这里没有判定 $T_3$ 能否证明[这两个特定公式](RELATIVE-MODELS.zh-CN.md#种子初段的独立性)。

[`MatrixCut.sharp_seed`](MatrixCut.lean) 允许选取另一个真算术条件。加上这个条件后，同一 $A_4$ 初段的最小元原理独立于 $T_2$，且可在 $T_3$ 中证明。对**任意**可达矩阵 $a$，都能为其规范码上的严格初段选择一个固定公式，使最低可证片段恰为 $T_{\max\{H(a)-1,0\}}$，其中 $H(a)$ 是裁剪后的行数。从 $A_{n+2}$ 起，对相应的编码关系选用任何算术表示，其最小元原理都独立于 $T_n$。[精确陈述与例子](CUTS.zh-CN.md)

## 复现核验

在本目录运行以下命令，需要 Git、Python 3.9 及以上版本和 Elan。准备脚本读取锁定版本的 Goucher 源码，并按记录的哈希核对生成的文件。[Lean 版本](lean-toolchain) · [依赖版本](lake-manifest.json) · [准备脚本](Upper/prepare.py)

```sh
lake exe cache get Mathlib.Computability.RE Mathlib.Computability.Primrec.List Mathlib.Logic.Godel.GodelBetaFunction Mathlib.SetTheory.Ordinal.Family
python Upper/prepare.py .lake/packages/z2_eq_bm4
lake --wfail build
lake env leanchecker --fresh Ramified
lake env leanchecker --fresh Ramified.First
lake env leanchecker --fresh ACA
lake env leanchecker --fresh Forest
lake env leanchecker --fresh SeedIndependence
lake env leanchecker --fresh Bounds
```

`BMSBounds.pto_eq_rowLimit`、`BMSBounds.finiteRowBounds`、`BMSBounds.rowLimitBounds` 和 `BMSBounds.rowLimit_lt_next_pto` 的公理报告只列出 `propext`、`Classical.choice` 和 `Quot.sound`。单独检查上界可运行 `lake --wfail build +FiniteRowUpper` 和 `lake env leanchecker --fresh FiniteRowUpper`。

# [分析理解体系的 Bashicu 矩阵有限行界](README.md)

记 $p_n=|\Pi^1_n\text{-}\mathsf{CA}_0|_{\mathrm{WO}}$，即 $\Pi^1_n\text{-}\mathsf{CA}_0$ 可证良基的递归线序的序型上确界。记 $\beta_h$ 为所有至多 $h$ 行的可达 Bashicu 矩阵（BM4）的序型。我们证明了

$$
\beta_n\le p_n\le\beta_{n+1}\qquad(n\ge1).
$$

**上界**已对所有 $n\ge1$ 无条件形式化。**下界**的 Lean 证明从有限相对反射推出 $\beta_n\le p_n$，把此前的下端点从 $\beta_{n-1}$ 提到 $\beta_n$。Lean 已验证如何从模型间对普通 $\Sigma^1_n$ 公式的一致性得到证明所需的各项测试。从片段公理得到模型链的步骤目前有纸面论证。$n=1$ 时另有无条件 Lean 证明。[上界](FiniteRowUpper.lean) · [双侧界](Bounds.lean) · [下界的中文证明](RELATIVE-MODELS.zh-CN.md) · [英文总证明](PROOF.md)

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

## 下界的反射前提

~~~lean
import Bounds
open BMSBounds

example (n : Nat) (hn : 1 ≤ n) (r : BetaReflection n) :
    rowLimit n ≤ pto n ∧ pto n ≤ rowLimit (n+1) :=
  finiteRowBounds_of_beta_chains n hn r
~~~

例如 $\beta_3\le p_3\le\beta_4$，且 $\beta_3<\beta_4\le p_4$。证明让每列携带一个编码模型。复制时，仅指向当前宇宙的关系需要低一层的测试。下降用算术对角论证，避免假设所有模型码之间的列关系良基。[模型链前提](RelativeChains/Beta.lean) · [量词复杂度](RelativeChains/Sigma.lean) · [从反射到原片段的 PTO](RelativeChains.lean) · [其他下界方法](LOWER-FRAGMENT.md)

## 复现上界核验

在本目录运行以下命令，需要 Git、Python 3.9 及以上版本和 Elan。准备脚本读取锁定版本的 Goucher 源码，并按记录的哈希核对生成的文件。[Lean 版本](lean-toolchain) · [依赖版本](lake-manifest.json) · [准备脚本](Upper/prepare.py)

```sh
lake exe cache get Mathlib.Computability.RE Mathlib.Computability.Primrec.List Mathlib.Logic.Godel.GodelBetaFunction Mathlib.SetTheory.Ordinal.Family
python Upper/prepare.py .lake/packages/z2_eq_bm4
lake --wfail build +FiniteRowUpper
lake env leanchecker --fresh FiniteRowUpper
```

`BMSBounds.pto_le_next_row` 的公理报告列出 `propext`、`Classical.choice` 和 `Quot.sound`。运行 `lake --wfail build` 可以构建整个项目，包括已验证的下界特例。 下界模块可用 `lake env leanchecker --fresh RelativeChains` 独立重放。用 `#check BMSBounds.finiteRowBounds_of_beta_chains` 查看反射前提。

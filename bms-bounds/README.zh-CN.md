# [分析理解体系的 Bashicu 矩阵有限行界](README.md)

$\Pi^1_n\text{-}\mathsf{CA}_0$ 可证良序的递归线序，序型最多需要多少行 Bashicu 矩阵来控制？记这些序型的上确界为 $p_n$，标准 BM4 中所有不超过 $h$ 行的可达矩阵的序型为 $\beta_h$。纸面论证给出

$$
\beta_{n-1}\ \le\ p_n\ \le\ \beta_{n+1} \qquad (n\ge 2).
$$

例如，$p_2\le\beta_3$ 给出三行上界。$p_2=\beta_3$ 在这里仍是未决问题。上下界比较的是上确界。对每一个可证良序，上界论证都给出一个至多 $n+1$ 行的具体矩阵，使该良序嵌入其严格初段。[英文证明](PROOF.md)

## 原问题与 Goucher 的结果

hzy 在 MathOverflow 的原问题里列出了展开算法、一行和两行的精确对应，并明确问到 $p_2$ 是否等于三行极限。Rachel Hunter 证明了可达矩阵序的良序性。Adam P. Goucher 随后用 Lean 证明了整个 BMS 的序型等于 $Z_2$ 的证明论序数。他的编译器每使用一次分离规则，所需高度都可能增加。这里的有限行上界需要让同一理解层级的**所有证明**共享一个宽度上限。[原问题](https://mathoverflow.net/q/518288) · [Hunter 的论文](https://arxiv.org/abs/2307.04606) · [Goucher 的回答](https://mathoverflow.net/a/518402) · [本项目使用的上游版本](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0)

## Lean 核验范围

形式化允许数和集合参数，采用集合归纳，以及前束 $\Pi^1_n$ 公式的理解公理。序数定义沿用 Goucher 的做法，取 $\mathbb N$ 上由算术公式表示的递归线序，并要求具备最小元原理的有限 Hilbert 推导。英文证明解释了这种定义与原问题中原始递归表示的关系。[片段公理与序数定义](Fragment.lean)

| 方向 | Lean 已核验 | 仍由纸面论证承担 |
| --- | --- | --- |
| 下界 | 各个对角矩阵的秩取后继再求上确界，恰为该行数的极限。若逐个取得相应编码初段的 Hilbert 推导，就有 $\beta_{n-1}\le p_n$。 | 对一般的 $n$，在片段内构造足够长的初等链，并据此为每个固定对角初段给出推导。 |
| 上界 | 算术电路的解释、矩阵分配、程序每一步的严格下降，以及每个通过验证的有限程序给出的序嵌入。若程序宽度统一为 $n+1$，就有 $p_n\le\beta_{n+1}$。 | 从每份片段证明提取该宽度有限程序的完备性论证，包括项的寻址和具体声明的生成。 |

合并声明 `finiteRowBounds_of_derivations_and_extraction` 的类型明确列出这两个前提。另有一个无条件通过 Lean 核验的结论：每一个片段可证良序都低于某个有限行极限，所需行数可以依赖该证明。[主要声明](Bounds.lean) · [对角初段](Lower.lean) · [算术公式翻译](ArithmeticMatrix.lean) · [固定宽度排序证明](Upper/SharedRanking.lean) · [与上游编译器的比较](Upper/UpperBound.lean)

下界还有另一条已核验的判据。对每个对角宽度，只要给出一个片段可证良序的递归标签序，并在它的最高所需行关系上找到足够长的有限链，Lean 就能沿实际矩阵展开传递这些标签，把对角矩阵的秩压在标签序内。零行的情形有无条件的证明：其序型为 $\omega$，而每个片段都能证明自然数通常次序的最小元原理。[复制引理与标签序判据](Copying.lean) · [零行与自然数序](Lower.lean)

## 复现

在本目录运行以下命令，需要 Git、Python 3.9 及以上版本和 Elan。仓库锁定了 Lean 和上游版本。准备脚本从指定的 Git 对象读取原文，对编译器应用本地修改，并按记录的哈希核对生成的 Lean 源文件。

```sh
lake exe cache get Mathlib.Computability.RE Mathlib.Logic.Godel.GodelBetaFunction Mathlib.SetTheory.Ordinal.Family
python Upper/prepare.py .lake/packages/z2_eq_bm4
lake build
lake env leanchecker --fresh Bounds
```

[Lean 版本](lean-toolchain) · [依赖版本](lake-manifest.json) · [编译器准备脚本](Upper/prepare.py)

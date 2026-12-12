# [算术理解与一行 BM4](ACA.md)

按[片段的定义](Fragment.lean)，$T_0$ 允许带数参数和集合参数的算术理解，以及集合归纳公理。它就是这里采用的 $\mathsf{ACA}_0$。记 $p_0$ 为有 $T_0$ 有限 Hilbert 良序证明的递归线序的序型上确界。记 $\beta_1$ 为至多一行的可达 BM4 矩阵的序型。[Lean 证明](ACA.lean)分成三个可以独立检查的方向。

$$
\varepsilon_0\ \le\ \beta_1\ \le\ p_0\ \le\ \varepsilon_0.
$$

第一步还给出反向不等式 $\beta_1\le\varepsilon_0$。第二步只对外部固定的宽度逐一构造证明。第三步在元理论中作无穷证明的切消，用得到的界来构造反模型。三步都不需要把 $\mathsf{PA}$ 的序数分析当作输入。

## 一行矩阵的精确秩

令 $A_j=(0^j)(1^j)$，$D_1(t)=A_2[t]$。按列读取第 0 行，已删去的全零行仍读作零。$D_1(t)$ 的深度序列为 $[0,1,\ldots,t]$。令 $E(\alpha)=\omega^\alpha$，则 [`OneRowRank.diagonal_rank`](OneRowRank/Exact.lean) 给出

$$
 \rho(D_1(t))=E^{t+1}(0),\qquad
 (\rho(D_1(t)))_{t<\omega}=(1,\omega,\omega^\omega,\ldots).
$$

这里 $E^{t+1}$ 表示迭代。从右到左[扫描](OneRowRank.lean)深度序列。选一个严格大于所有深度的自然数 $H$。初始各槽 $s_i=0$。遇到深度 $d$，把 $s_d$ 改为

$$
 \omega^{s_{H-1}+\cdots+s_{d+1}}+s_d,
$$

再清空所有 $i>d$ 的槽，保留较浅的槽。总值按深度递减相加。每一步的值都小于 $\varepsilon_0$。

* 若末尾为零，删除它使总值从 $\gamma+1$ 变为 $\gamma$。
* 若末列有父列，[复制规则](OneRowWords.lean)把 $p\,B\,[d]$ 变为 $p\,B^{m+1}$。块 $B$ 的首项 $u<d$，其余项均至少为 $d$。扫描到公共前缀 $p$ 之前，原式在深度 $u$ 的值为 $\omega^{a+1}$，复制后为 $\omega^a(m+1)$。后者的上确界正是前者。`rank_copy` 证明公共前缀保留这一上确界。具体地，扫描时跟踪唯一发生变化的槽，用左加常量和以 $\omega$ 为底的指数运算对右参数的连续性。

严格下降给出矩阵秩的上界。对每个可达的、深度序列为空或以零开头的一行矩阵，沿实际展开作良基归纳，用上面的后继和上确界等式得到反向界。对角矩阵符合这一条件。[行极限定理](RowLimit.lean)给出 $\beta_1=\sup_t(\rho(D_1(t))+1)$，有限塔的上确界等于 $\varepsilon_0$。

## 为什么每个固定宽度只需算术理解

在任意 $M\models T_0$ 中，矩阵的第 0 行仍表示森林深度，已经没有其余各行的父指针。设 $X$ 是模型中的一个集合。对深度 $d$ 的森林 $g$，考虑算术谓词

$$
 P_{d,X}(g)\ \Longleftrightarrow\
 \forall p\;(\mathrm{Valid}_d(p)\land X(p)\ \to\ X(p\,g)).
$$

这里 $p\,g$ 表示拼接。若 $X$ 对下降步满足归纳条件，则 [`Preserves`](Forest/Plain.lean) 也满足相应条件。代码在一般深度还要求当前末列不能调用外部位置（`Quiet`）。根处此条件自动成立。拼接的结合律使 $P_{d,X}$ 允许重复拼接。对副本数量的归纳在模型内部进行，因而也适用于非标准的副本数量。

把 $X$ 换成 $g\mapsto P_{d,X}(\mathrm{node}_d(g))$，便得到深度 $d+1$ 的归纳条件。加根后的每一步来自子森林的一步、把结果重复拼接，或删除单个根。没有可用的指针时，额外的替换只能进行零次。[`Plain.walk`](Forest/PlainRoot.lean) 对外部固定的 $t+1$ 逐层使用这一步，得到对角矩阵所对应的链在 $X$ 中。

[拉回到矩阵](Forest/Pullback.lean)时，取 $X$ 表示在给定森林的所有原像之下都找不到目标集合的元素。若非空目标集合没有最小元，则 $X$ 满足归纳条件，且起始链不能属于 $X$，矛盾。有关编码及模拟的真算术条件放进比较公式。条件失效时受限比较没有边，在标准模型中则保留全部原有的边。再用[填充引理](SeedPadding.lean)和完备性得到有限证明。[`one_diagonal_lt`](Forest/OneRow.lean) 因此对每个标准 $t$ 给出 $\rho(D_1(t))<p_0$。在理论外部取上确界即得 $\beta_1\le p_0$。

## 上界的反模型论证

固定一个递归线序的算术表示 $R$，设其标准序型至少为 $\varepsilon_0$。目标是构造一个 $T_0$ 模型，其中存在非空集合 $P$，且每个 $x\in P$ 都有更小的 $y\in P$。这样，任何声称 $R$ 满足最小元原理的有限证明都会与可靠性矛盾。

### 无穷切消

[`Der R k Γ α`](ACA/Calculus.lean) 表示高度界为 $\alpha$ 的反驳树，上下文 $\Gamma$ 中的要求按合取理解，允许深度小于 $k$ 的切公式。公式由真假常量、带正负号的 $P(i)$、可数合取和可数析取生成。除了逻辑规则，有两条针对反例集合的规则。

1. 若加入任意 $P(i)$ 后都能得到反驳，则原上下文也可反驳。
2. 若已有 $P(x)$，且对每个 $i\,R\,x$ 加入 $P(i)$ 都能得到反驳，则原上下文可反驳。

[归约引理](ACA/Reduction.lean)把一次最高层的切降到较低层，两个前提的高度界按方向记为 $\alpha,\beta$，新界为 $\beta+1+\alpha$。选择合取、负文字或真常量的一侧作归纳，析取一侧可以保持高度作反演。负文字不会触发第二条规则。

若 $\gamma,\delta<\alpha$，则 $\omega^\gamma+1+\omega^\delta<\omega^\alpha$。因此[消去一层切](ACA/Elimination.lean)只需把高度界从 $\alpha$ 提高到 $\omega^\alpha$。有限次迭代保持在 $\varepsilon_0$ 以下。

对无切树，若高度界为 $\alpha<\mathrm{otp}(R)$，上下文中只有秩严格大于 $\alpha$ 的正文字，则不可能有反驳。上述任一规则都可以选择秩恰为 $\alpha$ 的元素，进入高度界严格更小的子树并保持条件。这排除了从空上下文出发、高度低于 $\varepsilon_0$ 且切深度有统一有限界的反驳。

### 从有限要求到模型

[集合名称](ACA/Names.lean) 0 表示 $P$。其余名称可逐步定义为 $\forall y\,\neg(L(x,y)\land R'(x,y))$，其中原子可引用已有的集合。每个名称只依赖有限个数变量，并有统一的有限公式深度。[登记过程](ACA/Register.lean)使每项定义在其参数固定之后出现。

对有限的带符号原子表 $D$，称它可延伸，当且仅当不存在一对统一的界 $k<\omega$、$\alpha<\varepsilon_0$，使得**每个**数变量赋值 $v$ 都有 `Der R k (context G D v) α`。赋值变动时允许反驳树改变。[统一界](ACA/Uniform.lean)保证可以通过一次切来决定下一个原子。[每个有限子表都可实现](ACA/Diagram.lean)，否则任何赋值都会导致算术错误或一对矛盾文字，且反驳高度只取决于表中公式深度。

可延伸性允许继续满足下列要求。

* [下降](ACA/Descending.lean)保证 $P$ 非空，并为每个正例给出更小的正例。
* [定义方程](ACA/Gates.lean)保证每个集合名称满足其算术定义。若全称式为假，用未被当前有限表和参数占用的数变量记录见证。
* [归纳](ACA/Induction.lean)对每个名称 $Q$ 和项 $t$，选取 $\neg Q(0)$、$Q(t)$ 或某个 $Q(u)\land\neg Q(u+1)$。若都不能延伸，对给定赋值可沿 $0,\ldots,t(v)$ 作有限次切。高度界 $\alpha+t(v)$ 统一由 $\alpha+\omega<\varepsilon_0$ 控制。这一步解释了为什么能允许日后模型的数域是非标准的。

[依次满足可数项要求](ACA/Jobs.lean)，得到完备的原子分支。对数项按分支中的相等关系取商，用集合名称的外延作为集合域。[已有的模型构造](FiniteExtraction.lean)从定义方程及归纳得到带集合参数的全部算术理解和 $T_0$ 的其余公理。[反模型定理](ACA/Countermodel.lean)由此推出

$$
 \forall q\in\mathrm{FragmentPresentation}(0),\qquad
 \mathrm{otp}(q)<\varepsilon_0.
$$

取上确界得到 $p_0\le\varepsilon_0$。这个论证没有要求一个标准赋值同时实现整条分支。

## 复核

~~~lean
import Bounds
open BMSBounds

example : pto 0 = Ordinal.epsilon 0 := aca_eq_epsilon
example : pto 0 = rowLimit 1 := aca_eq_one_row
example (n : Nat) : pto n = rowLimit (n+1) := pto_eq_rowLimit n

#print axioms OneRowRank.one_row_eq_epsilon
#print axioms ACA.epsilon_le_aca
#print axioms ACA.aca_le_epsilon
#print axioms aca_eq_one_row
#print axioms Segment.a2_independent
~~~

依照[构建说明](README.zh-CN.md)准备依赖后，可运行 `lake --wfail build +ACA` 和 `lake env leanchecker --fresh ACA`。上例还使用了总入口 `Bounds`。在[指定的算术表示](SeedSegment.lean)中，整个 $A_2$ 以下严格初段的最小元原理[独立于 $T_0$](SeedIndependence.lean)。这与每个外部固定的 $D_1(t)$ 给出一个可证下界相容。

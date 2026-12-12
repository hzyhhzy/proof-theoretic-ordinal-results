# 从有限相对反射得到同一行数的 BM4 下界

[English](RELATIVE-MODELS.md) · [双侧界](Bounds.lean) · [反射前提](RelativeChains/Beta.lean) · [英文总证明](PROOF.md)

记 $T_n=\Pi^1_n\text{-}\mathsf{CA}_0$，允许集合参数。$p_n=|T_n|_{\mathrm{WO}}$ 是它可证良序的递归线序的序型上确界，$\beta_n$ 是至多 $n$ 行可达 BM4 矩阵的序型。对每个外部固定的 $n\ge1$，得到

$$
\boxed{\beta_n\le p_n\le\beta_{n+1}} .
$$

例如 $\beta_3\le p_3\le\beta_4$。又因为 $\beta_3<\beta_4\le p_4$，所以 $\beta_3<p_4$。这里的“一行”指两个端点是相邻行数的极限。$\beta_3<p_3$ 和 $p_2<\beta_3$ 均未由此得出。

**核验范围。** [上界](FiniteRowUpper.lean)已有无条件 Lean 定理。下界的新 Lean 证明以 [`BetaReflection n`](RelativeChains.lean) 为显式前提。由片段公理得到模型链的存在性仍引用文献。Lean 已核验从模型链到下界的推导，包括可能非标准的内部长度，以及从下降到原有 `pto` 定义的转换。一行下界另有[无条件 Lean 证明](Bounds.lean)。

## 1. 需要何种相对反射

在任意 Henkin 模型 $M\models T_n$ 内工作。设数域为 $I$。对实数 $A$，写 $A_i=\{x:\langle i,x\rangle\in A\}$，并用 $Y\in_c A$ 表示存在 $i\in I$ 使得 $Y=A_i$。下文的编码模型共用数域 $I$，无需把它认作标准自然数。给定 $M$ 的一个实数 $X$，对每个**外部固定**的 $s\ge1$，需要一条编码模型链

$$
 X\in_c A_0\in_c A_1\in_c\cdots\in_c A_{s-1}\in_c U .
$$

要求这些模型满足 $\mathsf{ACA}_0$，而且对每个 $i<s$，$A_i$ 与 $U$ 关于取自 $A_i$ 的参数的指定 $\Sigma^1_r$ 测试一致，其中 $1\le r\le n$。投影封闭性使每个模型都包含 $X$。对 $U$ 相对于 $M$ 的正确性没有要求。

在 [Aguilera、Suzuki 和 Yokoyama，*On some subtheories of Strong Dependent Choice*，定义 2.4–2.9 及推论 2.15](https://arxiv.org/html/2411.17415v1#S2) 中，取 $i=n$、$e=0$，使用 $\beta^n_0\mathsf{RFN}(s)$。固定长度的断言有算术矩阵的 $\forall X\exists Y$ 形式。把所有模型码合成 $Y$，在已经命名的模型内把集合量词换成列号量词即可。因此可以逐个应用该文关于 $\Pi^1_2$ 后果的刻画。也可以在强 $\Sigma^1_n$ 依赖选择中使用固定有限次该文定理 2.7，再用保守性。文献提供反射结论，应用到 BM4 的推导见下文。

### 与 Lean 测试定义的对应

[`Language` 和 `RelativeReflection`](ColumnDescent/Principle.lean) 列出了实际使用的条件。Lean 的行号从 **0** 开始。第 $k$ 行采用固定的 $\Sigma^1_{k+1}$ 公式。它的数参数是 $e$，实数参数是 $p$，还可以使用共同参数 $X$。记该公式在 $A$ 内的值为 $T_k(e,p;A)$。给出 $A$ 的码后，该值可以用算术式表示。由于 $n$ 是外部固定整数，对 $k<n$ 分情况即可在一个算术关系中同时处理所有行，范围外取假。具体构造的 `good` 要求 $X$ 是一列，并满足[六个闭包条件](RelativeChains/Closure.lean)，包括取投影、在指定位置接上一列和构造求值表。[编码的 $\mathsf{ACA}_0$ 模型满足这些条件](RelativeChains/Aca.lean)。

`universal` 要求同一测试能对每个固定的算术矩阵 $F,G$ 表示下式，数参数 $b$ 和实数参数 $p$ 可以变化。当前宇宙省略不写。

$$
 \exists V\left[
 F(b,p,V)\ \wedge\
 \forall\ell<k\ \forall j,i,e\
 \bigl(G(b,p,V,\ell,j,i,e)\longrightarrow
   \neg T_\ell(e,(V_j)_i)\bigr)\right].                             \tag{1}
$$

$\ell$ 只取外部固定的有限多个值。每个否定测试至多是 $\Pi^1_k$。可把所需数值与全称量化的实数一起编码，把全称数量词并入全称块。所以整个问题为 $\Sigma^1_{k+1}$。$k=0$ 时最后一条为空。

具体地，按外部自然数 $k$ 递推定义测试。把 $F,G$ 的公式编号和 $b$ 一起编码，在第一个存在块再取两张算术真值表，覆盖全部数赋值，按子公式核验。每条**固定的标准公式**所需的表都可通过有限次算术理解得到，正确性由对这棵语法树归纳证明。这样对所有输入数码都定义了同一个测试。只需证明它在所选标准公式编号处的含义。链的两个端点使用同一个测试，数参数可以是非标准数。在式 (1) 中低层测试仍以当前宇宙求值。若目标是一个已经命名的模型，就把整个固定测试相对化到其列。

Lean 中的 `ArithmeticMatrix` 和 `ArithmeticFilter` 要求对实现各输入的每个语境都存在[原二阶算术语言中的算术公式](ColumnDescent/Arithmetic.lean)。特别地，可以选取由所有数参数和 $M$ 的**实际实数**取值组成的语境，另把 $X$ 放入一个固定位置。这就给出了对所有所需赋值统一的公式。`Present a` 确保通过算术理解可以把 $a$ 的任意一列取为 $M$ 中的实数。这里不需要对数域 $I$ 的任意外部子集作保证。

### 已经形式化的部分

1. [`BetaChains`](RelativeChains/Beta.lean) 要求有编码的 $\mathsf{ACA}_0$ 子模型，相邻模型满足列包含关系，内层与最外层关于 [`Prefix false n`](Fragment.lean) 公式一致。两个环境提升到 $M$ 后必须相等，所以实际比较的参数相同，数参数也可以是非标准数。长度指标 `t` 对应 $t+1$ 个内层模型和一个最外层模型。
2. [`Compile`](RelativeChains/Compile.lean) 和 [`Templates`](RelativeChains/Templates.lean) 把式 (1) 的两条算术公式编成程序。[求值证书](RelativeChains/Ledger.lean) 记录用到的节点和各节点的值。[`Program`](RelativeChains/Program.lean) 证明每个标准程序所需的表存在且求值正确，从而得到 [`universal`](RelativeChains/Universal.lean)。
3. [`Prenex.pull`](RelativeChains/Prenex.lean) 允许把唯一指定某个数的算术条件移过任意集合量词前缀。特别地，可以在当前存在块中用单元素集合给数命名。移过全称量词时用到唯一性。[`Definable`](RelativeChains/Definable.lean) 在不同子模型中解释同一个公式，[`sigma`](RelativeChains/Sigma.lean) 证明测试至多使用 $n$ 个块。
4. [`reflection_of_beta`](RelativeChains/Beta.lean) 用这个复杂度界推出关于 $X,U$ 和固定长度的[具体条件 `Finite`](RelativeChains/Finite.lean)。模型元组保存在 $U$ 的一列里。给出 $U$ 后，[`finiteAr`](RelativeChains/Finite.lean) 证明该关系在每个环境模型中可用算术公式表示。最后经 [`BetaReflection.fixed` 和 `FixedReflection.fragment`](RelativeChains.lean) 得到下降证明所用的前提。

余下的前提是编码模型的存在性。`BetaReflection` 中没有关于测试语言、真值谓词或 BM4 序数比较的假设。

## 2. 直接用模型码作标签

从 $U$ 的列中选出合格的模型码，每个不同的列取最小列号。标签之间写 $a<b$ 表示 $a\in_c b$。对 $k<n$ 定义

$$
 a\prec_k b\quad\Longleftrightarrow\quad
 a<b\ \land\ \forall e\,\forall p\in_c a\
 \bigl(T_k(e,p;b)\longrightarrow T_k(e,p;a)\bigr).
$$

若 $a$ 是 $b$ 的一列而 $b$ 在 $c$ 中，投影封闭性使得 $a$ 也在 $c$ 中。因此普通关系传递。参数 $p$ 能通过中间模型，所以每个行关系也传递。两个嵌套模型都与同一个 $U$ 一致，就能得到它们之间所需的向下蕴含。此处无须证明模型码之间的列关系是良序。

对角矩阵宽度为 $t+1$ 时取 $s=t+2$。前 $t+1$ 个模型给各列作标签，$A_{t+1}$ 用作额外上界，$U$ 是外层枚举。初始表示所需的正关系由此全部成立。[最小列号与关系表](ColumnDescent/Index.lean) · [模型链的转换](ColumnDescent/Realization.lean) · [初始表示](ColumnDescent/Space.lean)

## 3. 一次反射复制整个块

设 $a\prec_k b$。保留部分的标签为 $F_i\in_c a$，原块标签为 $Y_j\in_c b$，其中 $a=Y_j$ 或 $a\in_c Y_j$。用四张有限表记下从 $F$ 进入 $Y$ 的行关系、$Y$ 内部的普通关系和行关系，以及从 $Y$ 到 $b$ 的行关系。最后一张表只读严格低于 $k$ 的部分。表中的信息可写成数码，原来的见证无须属于 $a$。

一次询问是否存在编码整批副本的实数 $V$。要求每个 $V_j$ 都是合格标签，每个 $F_i$ 都在每个 $V_j$ 内，且保留前面各表指定的普通关系和行关系。这里的两个端点均已命名，所以包括最高行在内，都只是式 (1) 的算术矩阵。对于 $\ell<k$ 的跨界关系，只须排除当前宇宙中 $T_\ell(e,(V_j)_i)$ 为真、而 $V_j$ 中为假的情形。后一个否定在已经命名的 $V_j$ 上检查，属于算术部分。$V_j$ 属于当前宇宙由投影封闭性保证。

在 $b$ 中，原块 $Y$ 就是见证。用同一个测试编号和同一个前缀实数反射到 $a$，得到副本。整个过程没有把 $a$ 的码当作 $a$ 内的集合参数。若前缀或原块长度非标准，仍可对数归纳，每步以一个列号见证新元组的存在。标志表在外层用理解公理得到，再编码成数值字，配对多项式的范围也已核验。[元组编码](CodedLabelSequences.lean) · [标志编码](ColumnDescent/Encode.lean) · [测试构造](ColumnDescent/Request.lean) · [读出副本](ColumnDescent/Fibres.lean) · [整块反射](ColumnDescent/Reflection.lean)

[正关系证书转移](PositiveTransfer.lean)只需要传递性、从行关系忘掉行号、整块复制。因此只要某状态在上界 $b$ 下有表示，任意一步通过检查的后继就在某个 $a<b$ 下有表示。这也处理模型内部认可的非标准长度证书。另有一条[直接针对实际矩阵展开的证明](OmegaDescent.lean)，可对照 [Hunter 引理 2.5 和定理 2.7](https://arxiv.org/html/2307.04606v3#S2)。需要多份复制时，可以把每个新副本插在最后一份之前，原块始终留在最后，供下一次使用。

## 4. 为什么一次下降就够

固定根处最小元原理中的集合 $P$。**先**把 $P$ 和数值字的读取关系编码进 $X$，**再**选模型链。原检查器读取数值字的公式含有集合量词，[`FragmentTests.readsTable`](FragmentTests.lean) 用一次射影理解取得整张关系表，内层模型可以直接使用它。

令 $H(b)$ 表示 $b$ 是合格模型，且 $P$ 中某个状态在 $b$ 下有表示。它是 $b,X$ 的算术性质。外部检查器可能用 $U$ 中的一串列号表示旧标签。若各标签都在 $b$ 中，可以把它们合成 $b$ 的一列，仅量化该列号。反过来，给定这样的一列，可以解码元组并选取各项在外部的最小列号，重新写成数值字。两种表示等价，故 $H$ 中无须加入额外的集合存在量词或外层枚举 $U$。[局部公式](ColumnDescent/Predicate.lean) · [局部化的两个方向](ColumnDescent/Localization.lean)

用第一行测试写出关于已命名模型 $a$ 的算术式

$$
 Q(e,a)\quad\Longleftrightarrow\quad
 \exists b\in_c a\,[H(b)\land T_0(\langle e,e\rangle,b;a)] .
$$

取式 (1) 中的 $k=0$，令 $d$ 是算术性质 $\neg Q(i,b)$ 的编号，其中 $i$ 为数输入，$b$ 为实数输入，忽略存在见证，禁用条件取空。写 $Q$ 时第一行测试早已固定。令 $D(a)=Q(d,a)$，对合格的 $a$ 得

$$
 D(a)\quad\Longleftrightarrow\quad
 \exists b\in_c a\,[H(b)\land\neg D(b)] .                           \tag{2}
$$

若 $H$ 非空，总能取到满足 $H(b)\land\neg D(b)$ 的 $b$。若原标签不满足 $D$ 就用自身，否则用式 (2) 的见证。假如某个 $c<b$ 满足 $H$，则 $\neg D(b)$ 迫使 $D(c)$ 成立。由式 (2) 再取得 $u<c$ 使 $H(u)\land\neg D(u)$，传递性给出 $u<b$，与 $\neg D(b)$ 矛盾。故 $b$ 对 $H$ 极小。[对角论证](ColumnDescent/Diagonal.lean)

若 $P$ 含根，初始模型链就使 $H$ 非空。在极小标签下选取见证 $H$ 的状态。若它还有一步进入 $P$ 的后继，证书转移会给出更低的标签，矛盾。于是 $P$ 中存在一个元素，它在 $P$ 内没有一步前驱。这里只用一次下降，无须在弱理论中连续选择无穷多个模型。

## 5. 取序型上确界

写 $D_n(t)=(0^n)(1^n)\cdots(t^n)$，$\rho(D_n(t))$ 为其严格初段的序型。上一步证明了从指定根停止的性质。[`cutMinimumOfStops` 和 `diagonalRank_lt_of_guard`](FragmentLower.lean) 据此给出一个递归呈现，其最小元原理在原片段中有 Hilbert 推导，序型严格大于 $\rho(D_n(t))$。其中用到的算术条件说明该根的数值宽度。这个条件写在比较公式中，没有向理论增添真算术公理。在标准数域上比较保留了所需初段，在条件不成立的模型里比较关系为空。

因此，对每个外部固定的 $t$ 有 $\rho(D_n(t))<p_n$。由[对角矩阵的共尾性](Lower.lean)，

$$
 \beta_n=\sup_t\bigl(\rho(D_n(t))+1\bigr)\le p_n .
$$

上确界是在理论外部取的，逐个初段的严格不等式不蕴含 $\beta_n<p_n$。对更高一层的片段，[行极限的严格增长性](RowLimit.lean) 给出 $\beta_n<\beta_{n+1}\le p_{n+1}$。

## 从片段公理出发的另一条路线

当 $n=d+2$ 时，[`finite_reflection_of_supply`](Ramified.lean) 把 `FixedReflection n` 归约到 [`Ramified.Supply`](Ramified/Criterion.lean)。这条路线要求对每个实数参数 $X$ 构造一族有序的名称。下面的引理均不假设反射。

- [`Search.obtainPick`、`Search.Pick.unique` 和 `Search.pickPi`](Ramified/Uniformization.lean) 在每个 $T_n$ 模型中给出带辅助实数的单值 $\Pi^1_1$ 搜索关系。给定一个算术程序，只要有解就选出满足它的实数，无解时返回约定的空集。程序固定，参数可以变化。
- 满足算术条件的一系列近似，其极限可能不满足原条件。因此还要[记录每个成功节点使用的数值见证](Ramified/Samples.lean)。[稳定性引理](Ramified/Stability.lean) 证明这些记录逐项稳定时，极限满足所需真值。对每个长度，先用[两个量词块的概括](Ramified/Optimal.lean)证明最优前缀存在，再[收集彼此相容的各位](Ramified/Stream.lean)。
- 给定[具有指定可定义性和闭包性质的名称序列](Ramified/Catalogue.lean)，第 $n$ 层搜索可以选出第一个成功的名称。[`simultaneous`](Ramified/Collection.lean) 把低一层的唯一输出收集起来，从而能用一个实数给出先前各名称失败的见证。[证书](Ramified/Selection.lean)逐项核对这些见证。这一步若直接使用任意可数选择，就会改变所用体系。
- [`saturated_family`](Ramified/Subdomain.lean) 构造对所需搜索封闭的编码族，允许参数非标准。[`Catalogue.progress`](Ramified/Criterion.lean) 从编码族的扩张性质推出所需的固定长度模型链。

这条路线还需要构造满足 `Catalogue.Adequate` 的名称族，包括证明它的扩张性质。上面从 `BetaReflection` 出发的证明与这条路线相互独立。

## 复核

先按[构建说明](README.zh-CN.md#复现上界核验)准备依赖，再运行

~~~sh
lake --wfail build
lake env leanchecker --fresh Ramified
lake env leanchecker --fresh RelativeChains
lake env leanchecker --fresh ColumnDescent
lake env leanchecker --fresh Bounds
lake env leanchecker --fresh OmegaDescent
~~~

在 Lean 中可以逐一检查

~~~lean
import Bounds
open BMSBounds

#print BetaReflection
#print RelativeChains.BetaChains
#print RelativeChains.Agrees
#print FixedReflection
#check RelativeChains.sigma
#check RelativeChains.universal
#check RelativeChains.reflection_of_beta
#print ColumnDescent.FragmentReflection
#print ColumnDescent.RelativeReflection
#print ColumnDescent.Language
#check rowLimit_le_pto_of_beta_chains
#check rowLimit_lt_next_pto_of_beta_chains
#check rowLimitBounds_of_beta_chains
#check finiteRowBounds_of_beta_chains
#print axioms finiteRowBounds_of_beta_chains
~~~

最后一行报告逻辑公理，前几行显示定理的实际假设。即使公理列表只有 `propext`、`Classical.choice` 和 `Quot.sound`，`finiteRowBounds_of_beta_chains` 仍是带前提的定理。

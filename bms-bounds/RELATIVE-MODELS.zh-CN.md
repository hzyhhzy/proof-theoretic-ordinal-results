# 从有限相对反射得到同一行数的 BM4 下界

[English](RELATIVE-MODELS.md) · [双侧界](Bounds.lean) · [内部构造](Ramified.lean) · [英文总证明](PROOF.md)

记 $T_n=\Pi^1_n\text{-}\mathsf{CA}_0$，允许集合参数。$p_n=|T_n|_{\mathrm{WO}}$ 是它可证良序的递归线序的序型上确界，$\beta_n$ 是至多 $n$ 行可达 BM4 矩阵的序型。对每个外部固定的 $n\ge1$，得到

$$
\boxed{\beta_n\le p_n\le\beta_{n+1}} .
$$

这是同一行数的论证。新的[开放森林证明](FORESTS.zh-CN.md)沿用这里的模型链，对 $n\ge1$ 得到更强的等式 $p_n=\beta_{n+1}$。特别地，$p_2=\beta_3<p_3$。$n=0$ 的等式由[单独的算术证明](ACA.zh-CN.md)给出。

**核验范围。** [两个方向都已有无条件 Lean 证明](Bounds.lean)。当 $n\ge2$ 时，[`fixedReflection`](Ramified.lean) 由片段公理构造固定测试所需的有限链，允许模型中的数非标准。具体见下文的[内部构造](#从片段公理出发的内部构造)。$n=1$ 时，[同时选择见证](FIRST.zh-CN.md)也给出所需的链。原来的同一行数下界另用[一行下降](OneRowRank.lean)及[序数指数闭包](OrdinalPowerType.lean)。第 1 至 5 节说明反射条件和从下降到原有 `pto` 定义的推导。

## 1. 需要何种相对反射

在任意 Henkin 模型 $M\models T_n$ 内工作。设数域为 $I$。对实数 $A$，写 $A_i=\{x:\langle i,x\rangle\in A\}$，并用 $Y\in_c A$ 表示存在 $i\in I$ 使得 $Y=A_i$。下文的编码模型共用数域 $I$，无需把它认作标准自然数。给定 $M$ 的一个实数 $X$，对每个**外部固定**的 $s\ge1$，需要一条编码模型链

$$
 X\in_c A_0\in_c A_1\in_c\cdots\in_c A_{s-1}\in_c U .
$$

[实际使用的条件](RelativeChains/Finite.lean)要求每个码都包含 $X$ 并满足六项算术闭包条件。对于来自 $A_i$ 的参数，$A_i$ 与 $U$ 在直至第 $n$ 层的指定测试上一致。所有先前模型码构成的元组存在于 $U$ 中。对 $U$ 相对于 $M$ 的正确性没有要求。一项较强的充分条件是这些码表示 $\mathsf{ACA}_0$ 模型，并且对所有普通的 $\Sigma^1_n$ 公式有相应的一致性。

相关背景见 [Aguilera、Suzuki 和 Yokoyama，*On some subtheories of Strong Dependent Choice*，定义 2.4–2.9 及推论 2.15](https://arxiv.org/html/2411.17415v1#S2) 中 $i=n$、$e=0$ 的 $\beta^n_0\mathsf{RFN}(s)$。对于每个外部固定的长度，指定测试的断言有算术矩阵的 $\forall X\exists Y$ 形式。只需把有限多个模型码合成 $Y$，在已命名的模型内把集合量词换成列号量词即可。这解释了它与该文关于 $\Pi^1_2$ 后果的刻画之间的联系。下文直接证明所需的固定测试条件。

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

这是使用 `BetaReflection` 的另一条路线。主定理直接构造 `FixedReflection`，没有断言更强的 `BetaReflection n`。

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

上确界是在理论外部取的。对 $n\ge0$，由[精确等式](Forest.lean)和行极限严格增长另得 $\beta_n<p_n$。对更高一层的片段，[行极限的严格增长性](RowLimit.lean) 给出 $\beta_n<\beta_{n+1}\le p_{n+1}$。

## 从片段公理出发的内部构造

当 $n=d+2$ 时，[`finite_reflection_of_supply`](Ramified.lean) 把 `FixedReflection n` 归约到 [`Ramified.Supply`](Ramified/Criterion.lean)。证明分两步。先对具有指定性质的名称族证明选择定理，再在 $T_n$ 的每个模型中，为每个实数参数 $X$ 构造这样的名称族。

- [`Search.obtainPick`、`Search.Pick.unique` 和 `Search.pickPi`](Ramified/Uniformization.lean) 在每个 $T_n$ 模型中给出带辅助实数的单值 $\Pi^1_1$ 搜索关系。给定一个算术程序，只要有解就选出满足它的实数，无解时返回约定的空集。程序固定，参数可以变化。
- 满足算术条件的一系列近似，其极限可能不满足原条件。因此还要[记录每个成功节点使用的数值见证](Ramified/Samples.lean)。[稳定性引理](Ramified/Stability.lean) 证明这些记录逐项稳定时，极限满足所需真值。对每个长度，先用[两个量词块的概括](Ramified/Optimal.lean)证明最优前缀存在，再[收集彼此相容的各位](Ramified/Stream.lean)。
- 给定[具有指定可定义性和闭包性质的名称序列](Ramified/Catalogue.lean)，第 $n$ 层搜索可以选出第一个成功的名称。[`simultaneous`](Ramified/Collection.lean) 把低一层的唯一输出收集起来，从而能用一个实数给出先前各名称失败的见证。[证书](Ramified/Selection.lean)逐项核对这些见证。这一步若直接使用任意可数选择，就会改变所用体系。
- [`saturated_family`](Ramified/Subdomain.lean) 构造对所需搜索封闭的编码族，允许参数非标准。[`Catalogue.progress`](Ramified/Criterion.lean) 从编码族的扩张性质推出所需的固定长度模型链。

### 名称族的构造

固定 $n\ge2$，取 $M$ 的一个实数 $X$。在模型内作归纳时，用来归纳的位置集、比较关系和各张表都必须由 $M$ 中的实数编码。描述构造时用到的实数域 $A$ 则可以是外部定义的。若参数来自 $B\subseteq A$ 的请求一旦在 $A$ 中成功，就能在 $B$ 中找到一个见证，且仍由 $A$ 判断成功与否，就称 $B$ 对 $A$ 中的[指定请求饱和](Ramified/Saturation.lean)。请求包括配对、取列、求解算术程序以及测试中寻找见证的步骤。对测试深度归纳可得，两个域对来自 $B$ 的参数有相同的测试结果。这里的饱和性只涉及列出的请求。

1. **位置和条目。** 一张[表](Ramified/Chart/Frame.lean)编码一个序，并在每个位置 $a$、每个数值列号 $i$ 处存放实数 $R(a,i)$。[良序条件](Ramified/Chart/Order.lean)要求模型内每个非空子集都有最小元。在位置 $a$，只考虑严格更早各处的条目形成的实数域。因为两个下标都是数，这个域上的测试可以[算术地表达](Ramified/Chart/Local.lean)。
2. **选出前驱。** [各项操作](Ramified/Chart/Action.lean)在第一个参数以下，选出最早符合要求的位置。数码可指定寻找最大前驱、某个位置以上的前驱、满足请求的见证，或具有指定长度的已完成模型链。从根出发，每次用一项操作组合三个已有的项。[求值表](Ramified/Chart/Terms.lean)由理解公理取得，把所有符合递归条件的部分图取并。加入单个推论即可证明封闭性。对项的数码作[内部归纳](Ramified/Chart/Value.lean)，得到求值的单值性。根处的[枚举实数](Ramified/Chart/Deck.lean)列出可达的严格前驱上的全部条目，缺省值取 $X$。
3. **限制后的一致性。** 若保留的位置对各项操作封闭，则用保留下来的参数发起的成功请求，仍有一个见证被保留。因此由[饱和性](Ramified/Chart/Slice.lean)可知，保留的位置上的测试结果和候选资格不变。寻找更高前驱的操作保证原来没有最大前驱时，限制后也没有。全局最早候选本身会被保留，故[求值可双向转移](Ramified/Chart/Transport.lean)，枚举实数也保持不变。
4. **每个位置的规则。** 每个位置存放 $X$、枚举实数、算术查询答案及其观察记录的[规范表](Ramified/Chart/Advice.lean)、枚举实数所列各项的配对以及查询答案的投影。规则要求对求值递归的**每个内部解**都满足这些等式。内部解已证存在。全称量词与对答案记录的检查使[有效性](Ramified/Chart/Valid.lean)仍然是 $\Pi^1_1$ 条件。
5. **比较和规范化。** 取模型内所有双向匹配关系的并，来[比较位置](Ramified/Chart/Compare.lean)。对于相互对应的两个位置，若更早的对应条目均相同，则它们的枚举实数相同，再由答案唯一性得出当前位置的条目也相同。内部归纳给出[一致性](Ramified/Chart/Agreement.lean)。要给 $R(a,i)$ 编号，先限制到从 $a$ 可达的位置，再用到达每个位置的最小项码给它编号。根的编号为零。[规范化](Ramified/Chart/Normal.lean)还固定了填充位。因此，根彼此对应的规范表，其编码逐位相等。
6. **寻找最早的解。** 一个[名称](Ramified/Chart/Name.lean)由规范表和根上的列号 $i$ 组成。设 $D$ 为模型内所有有效名称所指的实数域。从任一给出解的表出发，先按位置、再按列号找最早的解，然后在选定位置规范化。新表中排在解之前的条目在原表中也排在它之前。[比较根可证唯一性](Ramified/Chart/Spans.lean)。[最小化定理](Ramified/Chart/Ordered.lean)只要求每个名称之前各条目的成功与否能编码成一个内部实数，无需枚举整个 $D$。
7. **后继与并。** [添加最大位置](Ramified/Chart/Append.lean)时，先把新位置的数据留空。它自己的搜索读不到这些数据，故可以在搜索后按生成规则写入。若原表已规范化，新根可以找到最大前驱，即原根，进而到达原表中的所有位置。因此能对原表中的任意两个实数配对，也能为它们求解算术请求，得到 [$D$ 所需的闭包性质](Ramified/Chart/Closure.lean)。合并一个已编码的表族时，用[最小代表](Ramified/Chart/Representatives.lean)标识彼此对应的位置。在并的一个非空内部子集中任选一点，把子集拉回该点所在的表中求最小元。这个局部最小元的所有前驱在同一张表中都有代表，因此它也是整个子集的最小元。由此得到[并的内部良基性和各位置规则](Ramified/Chart/Limit.lean)。
8. **扩张和迭代。** 并表恰好表示该族列出的实数域 $A$。若 $X\in A$，再添一个位置。新位置上的枚举实数属于 $D$，包含 $X$，列出的子域 $B$ 对 $A$ 饱和。[各项操作还会为每个已有的链长保留一条可用的链](Ramified/Chart/Enumerate.lean)。若所选的族使得 $A$ 对 $D$ 饱和，复合即得 $B$ 对 $D$ 饱和。于是新码对指定测试正确，并能使链长增加一。[`Chart.supply`](Ramified/Chart/Supply.lean)满足了名称族所需的全部条件。[`Progress.instanceAt`](Ramified/Stages.lean)按外部固定长度迭代，最后由 [`fixedReflection`](Ramified.lean) 得到按列下降证明所需的前提。

这里归纳的范围有两种。对于模型内部的位置和项码，用内部集合收集可能的反例。最后决定把模型链延长多少次时，在元理论中对标准自然数归纳。

## 种子初段的独立性

先固定序的编码。用 $S_{h,t}$ 表示 [`Segment.segment h t`](SeedSegment.lean)。只有当两个数都是 $D_h(t)$ 的严格前驱的规范码时才比较，比较关系取可达矩阵上的严格下降关系。在标准模型中，[`Segment.pairs` 和 `Segment.iso`](SeedSegment.lean) 排除了其他边，并给出有效码上的序和整个严格初段之间的序同构。句子 $\mathrm{Min}(S_{h,t})$ 表示每个非空数集都包含一个在该集合中没有更小元素的成员。孤立的无效码不会破坏此性质。

取 $t=1$，有 $D_h(1)=A_h$。于是

$$
\operatorname{otp}(S_{n+2,1}\text{ 在有效码上的限制})=\rho(A_{n+2})=\beta_{n+1}.
$$

另一个版本 $G_{h,t}$ 在比较关系中加入算术合取项 `widthGuard h t`。它在标准模型中为真，所以 $G_{h,t}$ 与 $S_{h,t}$ 的边完全相同。在这个条件不成立的模型中，$G_{h,t}$ 为空关系。对于 $h\ge2$ 和每个外部固定的标准数 $t$，[`Segment.proof`](SeedIndependence.lean) 给出了 $\mathrm{Min}(G_{h,t})$ 在 $T_h$ 中的有限推导。由此两个版本的最小元原理在标准模型中都为真。

为什么原片段中的一个证明会给出**严格**下界？[填充等价性](SeedPadding.lean)在 $T_n$ 的每个模型中都成立。先把初段中的无效码按自然数顺序放在最前面，再接上有效码构成的严格初段，最后把初段外的数按自然数顺序放在末尾。给定非空集合，取它遇到的第一段。在两个辅助段中，用算术理解和自然数最小元原理即可。在有效段中，应用 $S_{h,t}$ 的最小元原理。反过来，$S_{h,t}$ 的每条边都是填充关系的边。在标准模型中，填充后的序有一点位于整个严格初段之上，故它的序型严格大于 $\rho(D_h(t))$。对于 $G_{h,t}$，按第 5 节的方法在填充后的比较关系中保留宽度条件。

取 $h=n+2$ 和 $t=1$。若 $T_n$ 能证明两个版本中的任一个，就有 $\beta_{n+1}<p_n$，与 $n\ge0$ 时的等式 $p_n=\beta_{n+1}$ 矛盾。标准模型中的可靠性排除了两个否定命题的证明。这就得到 [`Segment.independent_all`](SeedIndependence.lean)。由 [`matrixRank_eq_pto_iff`](Forest.lean)，$A_{n+2}$ 是唯一秩为 $p_n$ 的可达矩阵。仅凭这一点无法断言更小的秩的每个具体表示均可证。中间片段能否证明这两个特定公式仍需单独研究。允许选择另一个真算术条件时，[`MatrixCut.sharp_seed`](MatrixCut.lean) 证明了同一编码初段的最小元原理独立于 $T_n$ 且可在 $T_{n+1}$ 中证明。[任意矩阵的情形](CUTS.zh-CN.md)

## 复核

先按[构建说明](README.zh-CN.md#复现核验)准备依赖，再运行

~~~sh
lake --wfail build
lake env leanchecker --fresh Ramified
lake env leanchecker --fresh RelativeChains
lake env leanchecker --fresh ColumnDescent
lake env leanchecker --fresh SeedIndependence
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
#check Ramified.Chart.supply
#check fixedReflection
#check rowLimit_le_pto
#check finiteRowBounds
#check rowLimitBounds
#check rowLimit_lt_next_pto
#print axioms fixedReflection
#print axioms finiteRowBounds
#print axioms rowLimitBounds
~~~

核验时同时查看定理类型和逻辑公理列表。`finiteRowBounds_of_beta_chains` 仍保留了另一条路线的前提 `BetaReflection n`。主等式 `pto_eq_rowLimit` 只需给出自然数指标。早先的 `finiteRowBounds` 的输入只有 $n$ 和 $1\le n$。所列主结论只使用 `propext`、`Classical.choice` 和 `Quot.sound`。

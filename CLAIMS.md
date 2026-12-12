# 定理、量词与 Lean 声明对照

[中文说明](README.zh-CN.md) · [论文](PAPER.md) · [审计清单](Audit.lean) · [声明和完整日志](verification/check.txt)

除非另列，新增的声明用 `Rainbow.Cone.` 作前缀。表中链接指向定义或证明的起始行。`#check` 打印声明的完整类型，`#print axioms` 列出传递公理。重放还处理私有声明和自动生成的声明。以下“新增”只表示相对于复用的代码版本。

## 量词对照

| 读者要检查的内容 | 对应定义与来源 |
|---|---|
| 有编号、可为零的全局配额，所有目标边两两异色，允许非诱导副本 | [Graph.Copy、Graph.Universal](Rainbow/Graph.lean#L17)，[Matches](Rainbow/Simultaneous.lean#L11)。对称函数的对角不计入边数。[mass](Rainbow/Basic.lean) 在两个方向计数，故右端为 $2w_i$ |
| 任意 $n\ge N$ 和任意合法向量，存在满足配额且避开目标的实现 | [Graph.Universal](Rainbow/Graph.lean#L22)。正整数 $k$ 的全程结论显式要求 $1\le k$。最终量词用 `∀ᶠ k : ℕ in atTop` |
| 真实最小门槛 | [Linear](Rainbow/Forcing.lean#L86) 与 [Bridge.middle](Rainbow/OneLink.lean#L116) 使用 `IsLeast`，前者有正整数 $D$ 使 $k\le DN$ 且 $N\le 2k$。$D$ 不要求独立于目标 |
| 任意线性上界、排除全部线性上界 | [AtMostLinear、BeyondLinear、Linear.upper、BeyondLinear.excludes](Rainbow/Minimum.lean#L11)。后者对每个实数 $M$ 要求最终所有可行起点都大于 $Mk$，本身没有断言存在有限起点 |
| 退化度恰二 | [Graph.DegeneracyTwo](Rainbow/Criteria.lean#L16)。每个非空点集内有度至多二的顶点，另有非空点集内所有度至少二 |
| 强化划分 | [Graph.OrderedSplit](Rainbow/Criteria.lean#L24)。两个诱导森林，左部每个非空子集有同一顶点同时满足两项限制。旧判据 [Graph.ordered_threshold](Rainbow/Ordered.lean) 仅以划分失败为充分条件 |
| 边数、全邻点、嵌入和同构 | [twiceEdges](Rainbow/Graph.lean#L76) 为度数和，[Centre](Rainbow/Saturation.lean#L10) 含顶点属于点集的要求，[Fits](Rainbow/Completion.lean#L11) 只保边，[Iso](Rainbow/SmallTrees.lean#L25) 双向保邻接 |

## 新的配额构造和图论判据

| 论文 | 证明位置 | 覆盖范围 |
|---|---|---|
| 引理 1 | [Nested.arrange、sorted](Rainbow/Nested.lean#L46)，[Nested.allocate](Rainbow/Nested.lean#L115) | $b\ge k\ge1$，$n=k+b$。右部星与左部星配对，排序后逐色账目不变。`Nested` 的完整前缀为 `Rainbow.Nested.` |
| 引理 2 | [Pattern](Rainbow/Saturation.lean#L16)，[row](Rainbow/Saturation.lean#L25)，[suffix](Rainbow/Saturation.lean#L79)，[saturation](Rainbow/Saturation.lean#L121) | 任意有限点集上的对称、无自环的邻接关系。任意 $m\ge2$ 点子集的度数和加六至多为 $4m$，取等时存在全邻点 |
| 定理 3 | [pattern_of_copy](Rainbow/Forcing.lean#L29)，[simultaneous](Rainbow/Forcing.lean#L70) | 先定配额，再选一个染色，再量化任意目标及其彩虹副本。每个副本可有自己的秩和标记 |
| 定理 3 的阈值 | [exclude、threshold、noncone](Rainbow/Forcing.lean#L90)，[Pattern.restrict、obstruction](Rainbow/Obstruction.lean#L8) | 可以只在目标的一部分顶点和一部分边上验证。对所有 $k\ge1$ 有起点 $2k$，并且固定目标的最小阈值有线性阶 |

## 最小性和路径平方

| 论文 | 证明位置 | 覆盖范围 |
|---|---|---|
| 定理 4 的证例 | [subdiv、sub_simple、sub_count、sub_no、sub_linear](Rainbow/Five.lean#L11)，[ordered_certificate、sub_ordered、sub_degeneracy、sub_connected](Rainbow/Five.lean#L45) | 在 `Fin 5` 上精确定义，七边。$R=\{1,3\}$，左部按 $0,2,4$ 删除 |
| 定理 4 的穷尽性 | [small_cover](Rainbow/Completion.lean#L62)，[gem_cover](Rainbow/Completion.lean#L96)，[completion](Rainbow/Completion.lean#L129) | 任意有限顶点类型，至多五点，退化度恰二。给出细分图同构，或给出三页书、宝石图之一的子图嵌入 |
| 从结构到真实下界 | [Fits.restrict、past、small_gap、covered](Rainbow/Minimum.lean#L29) | 同一个正整数 $L$ 和起效点覆盖两种嵌入下所有目标。下界适用于每个可行起点。`past` 对任意固定 $M$ 证明 $Mk<k^{4/3}/L$ 最终成立 |
| 线性当且仅当同构 | [iso_linear、minimum、below_five](Rainbow/Minimum.lean#L85) | 两个等价式分别处理任意线性上界及匹配的双边界。其他情形得到 `BeyondLinear` |
| 定理 5 | [tree_count、tree_linear、tree_small](Rainbow/Trees.lean#L10)，[path_linear、six_ordered、six](Rainbow/Trees.lean#L56) | 任意无全邻点的简单 2-树。`Gem.square m` 用下标距离 1 或 2 定义。路径平方线性阶覆盖每个固定 $m\ge6$，仅在 $m=6$ 主张并核验强化划分 |

## 加入固定单边

本节声明前缀为 `Rainbow.Cone.Bridge.`。`edge false` 对应 $A_t$，`edge true` 对应 $B_t$，均限制到 `X t`。论文中的 $B_t$ 只在这对例子中表示加边图，纯书图一律写作 `Book.adj t`。

| 论文 | 证明位置 | 覆盖范围 |
|---|---|---|
| 指定边与五点核心 | [edge、single_edge、size、attachment、five、linear](Rainbow/Bridge.lean#L11) | 仅增加无向边 $02$。加边图对所有 $t\ge2$ 满足线性双边界 |
| 两图共同结构 | [ordered、degeneracy、connected](Rainbow/Bridge.lean#L53)，[book、peak](Rainbow/OneLink.lean#L16) | 每个 $t\ge2$ 均有同一个诱导书图，书脊 $34$ 有 $t$ 个公共邻居，并对所有边证明这个上界 |
| 加边前的阶和差距 | [leaf_book、middle、fixed_gap](Rainbow/OneLink.lean#L85) | `leaf_book` 适用于 $t\ge2$。其余两项固定 $t\ge3$，常数及起效点可依赖 $t$。不等式对所有充分大的 $k$ 成立 |

## 复用范围与核验

基础输入为 [Book.pay](Rainbow/Payments.lean)、[Book.paint_mass](Rainbow/Paired.lean)、[Unequal.assign](Rainbow/RowShares.lean)、[Graph.linear_lower](Rainbow/LinearLower.lean)、[Book.books](Rainbow/BookUpper.lean)、[Gem.gem](Rainbow/Results.lean)、[SmallTrees.small_isos、square_twoTree](Rainbow/SmallTrees.lean) 和 [Graph.branches_order](Rainbow/BranchedBooks.lean)。版本、来源与许可见 [NOTICE](NOTICE.md)。

[verify.py](verify.py) 检查源码清单与 `Audit.lean` 对应，逐模块重新编译，并调用 [Replay.lean](Replay.lean)。[sanity.py](sanity.py) 提供独立有限检查，未参与任何 Lean 证明。

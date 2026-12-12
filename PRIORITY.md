# 查新与归属记录

核对日期为北京时间 2026 年 12 月 13 日。对照对象是[定理表](CLAIMS.md)中的精确量词，尤其是逐色配额下“对所有向量存在实现”的方向。

**结论。** 本次未检出覆盖下述整组结果的早先证明。较有辨识度的增量是配额实现中对 $2m-3$ 等号的全邻点限制、退化度二图五点以内的线性阶充要条件，以及两个保留强化划分的目标间指定单边导致的最终分离。相关图、边数上界、装箱与子图单调性各有更早背景。不能把未检出视为首创证明，亦未主张首次形式化。

## 原题、日期与原文范围

* 已核对 [Gyárfás、Pálvölgyi、Patkós、Wales](https://arxiv.org/abs/1903.04380) 的 2019-03-11 初稿记录、2019-07-26 第四版，以及 [Feffer、Fu、Yan](https://arxiv.org/abs/1910.13623) 的 2019-10-30 初稿、2020-08-22 修订。这两篇研究禁彩虹三角形时的颜色分布。[Yan 的 2023-03-19 个人稿](https://arxiv.org/abs/2303.10748)于 2023-09-12 撤回。以上日期不直接用作一般退化度二问题的提出日。
* 可定位的公开提问为 [Jun Yan 在 Warwick 的 2023-05-19 讲义](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31)。封面有日期，第 4 页以连通图引入参数，第 30 页给界，第 31 页询问所有退化度二图的阶。未确认文件最早上传时刻。
* [Zhuo Wu 与 Jun Yan，2023-09-11，arXiv:2309.05606v1](https://arxiv.org/abs/2309.05606v1)的[定义 1.3、引理 1.4、问题 1.5 及定理 1.7–1.9](https://arxiv.org/pdf/2309.05606v1#page=2)采用一般简单图，$k$ 为正整数，允许零配额，必须从一个最小起点起实现每个规模、每个向量。如果没有这样的起点则为无穷。该文已给退化度二的一般线性下界与三角形阶上界，以及退化度至少三的线性阶。本文的命题不替代其一般问题。
* [该文引理 3.3](https://arxiv.org/pdf/2309.05606v1#page=5)在 $n\ge2k$ 时给一批新点的关联边至多两种颜色，借此避开最小度至少三的目标。这与我们的起点相同。本文要排除的五点图有度二顶点。仅靠每次至多两色及边数计数，不能得到本文使用的等号结构。`OrderedSplit` 及其逆向猜想来自后续工作。

## 本系列的直接对照

以下使用公开提交的北京时间，已通过 GitHub 接口核对列出的版本。它们属于同一账号的系列研究。复用源码和版本见 [NOTICE](NOTICE.md)。

| 既有成果 | 与本次的关系 |
|---|---|
| 12 月 12 日 [含环伪森林](https://github.com/QingCaiA/rainbow-cycle-budgets/tree/f1f600d2068642ab07b578e3c26c176befe33749)，[蝴蝶图与风车早期界](https://github.com/QingCaiA/rainbow-windmill-budgets/tree/45f0090aa2c9331c2f289942dd245c82855d8043)，[一般固定风车](https://github.com/QingCaiA/rainbow-friendship-order/tree/706e1e1bccb0d3ab5ae3b02979e114d9d438e67c) | 已有三角形阶的多类例子和强迫向量。共心三角形的判据不能单凭最大三角形数搬到本题 |
| 12 月 12 日 [退化度二与 Split](https://github.com/QingCaiA/rainbow-degeneracy-two/tree/a07deded2c46a91e369bf4df8b7b286421236b9c)，[Split 极小障碍](https://github.com/QingCaiA/split-obstructions/tree/dba6fbaf930cb03f786b8169257bb1891f3916f7) | 前者给出不可划分时的充分条件，后者的九点最小性针对不可 Split。本次五点最小性针对实际线性上界，且例子通过更强的划分条件 |
| 12 月 13 日 [书图与菱形](https://github.com/QingCaiA/rainbow-book-quotas/tree/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1)，[宝石图、五点 2-树和局部色数](https://github.com/QingCaiA/rainbow-triangle-trees/tree/154a10f63f0315b2ee85d79184d6afc6b8335e7e) | 三页书和宝石图的 $k^{4/3}$ 阶为五点唯一性的直接输入。旧工作只给六点及更长路径平方 $O(k^{4/3})$。本次对所有固定 $m\ge6$ 给出线性双边界 |
| 12 月 13 日 [多环仙人掌](https://github.com/QingCaiA/rainbow-cactus-order/tree/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233) | 已有同规模同边数的分离。本次固定单边对的边数相差一，比较的两个增长阶及保留的划分性质不同 |
| 12 月 13 日 [有序划分、接树书图与四边分离](https://github.com/QingCaiA/rainbow-quota-separations/tree/6eb414e5caa0d1c5fb2df77e5ce1b7cbe0cc10ae) | 最接近的前作。已证明 `OrderedSplit` 失败则线性、旧 `Split` 的逆命题失败。该八点核不能通过强化划分。其固定一步结论只对无穷多个 $k$，且未指定哪一步。本次两图都通过 `OrderedSplit`，固定补边 $02$，每个充分大的 $k$ 都成立。加边前的阶直接调用接树书图定理 |
| 12 月 13 日 [书脊端点粘合与侧边扩张](https://github.com/QingCaiA/rainbow-book-gluing/tree/25b90c5021e0eb97e23fdc9f39512eaf35f11d05) | 书脊共点粘合、沿书的一条侧边再接三角形及相应子图强迫判据。本文让新点连接两个不同页，使用的是无全邻点的等号障碍 |
| 12 月 13 日 [完全二部图](https://github.com/QingCaiA/rainbow-biclique-quotas/tree/29be077db100d260a7fe0ee16b21e1c094341501) | $K_{2,3}$ 上补公共端点之间的边已有从三角形阶降到 $k^{4/3}$ 阶的单边例子。本次证明从 $k^{4/3}$ 阶到线性阶，新增边的两个端点也不同。没有把任意“加一条边可降阶”当成新结论 |

## 分项检索与方法来源

**配额排序与等号。** 检索 equal loads、alias method、two fragments、colour class sizes、star decomposition、nested neighbourhoods、universal vertex、extremal 2-degenerate、$2n-3$。两标签分摊已有背景。[Bals 等，2026-11-06](https://arxiv.org/abs/2611.09267)研究可分片物品的负载平衡。形式化直接使用上述有序划分库中的 `Unequal.assign`，特化到等宽行。新的步骤是把右部的反序星和左部的星视为一组，保持总代价后再排序，进而在饱和后缀里证明较早行的所有标记只能落到同一个全邻点。没有将二退化图边数上界、排序、配额分摊或归纳法单独列为首创。

**五点图和 2-树。** 组合检索 subdivided $K_4$、single-edge subdivision、$K_4$ with one edge subdivided、diamond、gem、2-tree、square of a path、fan、cone、rainbow quota、rainbow threshold。查到的 [Rainbow Turán number of clique subdivisions，2021](https://arxiv.org/abs/2106.13803)从正常染色与边数条件强迫某个细分，不指定这里的五点细分及任意全局配额。[Kim 等，2018-05-22](https://arxiv.org/abs/1805.08424)从局部、全局颜色上界出发。[Lo 等，2025-11-16](https://arxiv.org/abs/2511.12505)的星染色对同色不相交边有约束，我们允许同色跨多颗星。小图补图讨论是基础结构推理，未单独主张新颖性。检索重点为它与真实阈值下界结合后的等价式。

**固定一条边。** 另查 book graph、extra edge、pendant vertex、page vertices、rainbow forbidden subgraphs、preorder、edge deletion、anti-Ramsey、Gallai–Ramsey。[Schiermeyer、Soták，2012-10-25](https://arxiv.org/abs/1210.6924)和 [Bal、Cutler，2026-11-19](https://arxiv.org/abs/2611.26748)涉及最大颜色数或局部颜色数。[Maezawa、Saito，2025-02-02](https://arxiv.org/abs/2502.00667)考察颜色足够多时禁图性质间的蕴含。[Cao、Lu、Zhang，2026-08-05](https://arxiv.org/abs/2608.04845)研究随机宿主的熵与计数。这些问题的输入不能直接替代每组精确配额。倍率不等式是两端增长阶的直接运算，方法继承前作。

**原始形式化。** 只读核对 Google DeepMind 的 [formal-papers-2023 固定版本](https://github.com/google-deepmind/formal-papers-2023/tree/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606) 中 [Defs.lean](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/Defs.lean)、[Triangle.lean](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/Triangle.lean)、[DegeneracyTwo.lean](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/DegeneracyTwo.lean)。已有扩展自然数门槛、退化度二的一般有限性与上界、三角形等结论。此处用 `IsLeast` 及对所有可行起点的量化，不导入该项目。没有在所读声明中发现全邻点判据或五点唯一性定理。

## 覆盖与局限

网页、arXiv 论文及全文检索还使用论文题名、作者、编号、colour / color distribution sequences、prescribed multiplicities、$g(H,k)$、rainbow H-free、颜色分布、禁彩虹、配额、退化度二等词。GitHub 代码搜索 `rainbowColorThreshold extension:lean` 可见五个公开文件，准确题名可见三个，均属 Google DeepMind 上述项目。`OrderedSplit rainbow`、`DegeneracyTwo subdiv rainbow`、`cubeScale square rainbow` 与 Lean 后缀的组合，以及相关 TeX、Isabelle、Coq/Rocq 查询未见其他可比结果。已知近期仓库本身也会漏检，故另按提交直接核查。

[OpenAlex 的联合预印本记录](https://openalex.org/W4386655748)查询时显示引文计数为零。联合稿、[三角形早期论文](https://openalex.org/W2921953080)和[另一篇后续论文](https://openalex.org/W3034771006)的引用列表、Semantic Scholar 的联合稿接口本次返回 HTTP 429。Crossref 的题名查询前四项未定位到对应后续论文。不能据此推断没有引用。无法排除付费全文、冷门术语、其他语言、学位论文、新近或未公开结果及独立并行研究。Lean 重放只认证形式推导，不能证明优先权或替代同行评审。

# 平稳权重下的 Černý 二次界

一个有 $n$ 个状态的完全确定自动机若能被同一个词从所有初始状态送到同一状态，就称为可同步。Černý 猜想断言每个这样的自动机都有长度至多 $(n-1)^2$ 的复位词。**一般猜想仍然开放。** 本仓库用 Lean 4 证明了剩余平稳权重与奇权状态对的两个充分条件，并给出这些估计的适用局限。[近期综述](https://arxiv.org/abs/2608.24245v2)

论文合订本包含主要定理、证明、三个技术附录和参考文献。技术附录也可单独下载，内含三个准欧拉配置的证明、精确复位长度的实例及完整转移表。[论文 PDF](output/pdf/cerny-stationary-bounds.pdf) · [正文源稿](paper/proof.md) · [技术附录 PDF](output/pdf/cerny-parity-appendix.pdf) · [附录源稿](paper/parity.md)

**定理。** 设每个字母的概率都为正，概率之和为 1。若相应的状态转移矩阵有一个正整数左平稳向量 $u$，某个状态 $q$ 满足

$$
\sum_{x\ne q}u(x)\le n+1,\qquad n\ge9,
$$

则存在长度至多 $(n-1)^2$ 的复位词。特别地，这覆盖了恰有三个状态的平稳权重为 2、其余均为 1 的情形。字母表可以是任意有限大小。所用的基本扩张引理和高代价子集计数来自 Dave Goel 的准欧拉自动机手稿。本仓库用最短扩张词的后缀把每一个超额代价单位分配给一个不同的子集，由此推得上述条件。[上游手稿，第 2 节及推论 5.15](https://hexagonmath.org/pdf/2611.00635v1) · [上游 Lean 源码，固定提交](https://github.com/david44hello/paper_cerny-1969-conjecture-quasi-eulerian/tree/43f4cba51949747059edc0943c50c545bc9cf387/lean)

## 证明与可复算结果

**三个准欧拉配置。** 设 $m=n-1$。对 Goel 定理 5.9 留下的三个二字母配置，第 5 节和附录 A 证明了下表的复位长度上界。上界对每个配置的全部成员成立，无须限制奇权状态对的合并距离或最早奇环的深度。字母按附录 A.2 的转移表命名。[配置定义与权重引理](paper/parity.md#cut-mass) · [定理 A.3](paper/parity.md#unconditional-bound)

| 配置 | 无距离条件的上界 | 满足 $(n-1)^2$ 的置换子族 |
|:---|:---|:---|
| I、II | $\lfloor5m^2/4\rfloor-m$ | $a$ 或 $b$ 是置换 |
| III | $\lfloor5m^2/4\rfloor-\lfloor m/2\rfloor$ | $a$ 或 $b$ 是置换 |

三个配置也都在从异常状态 $x,y$ 出发、至多 $\lfloor m/2\rfloor$ 步覆盖全图时满足 $(n-1)^2$。配置 III 中 $b$ 为置换时，给 $x$ 多计一份权重，使增权条件落在 $y$ 与 $yb$ 之间，补齐了最后一种置换情形。[基数扩张](paper/parity.md#permutation-bound) · [配置 III 的证明](paper/parity.md#last-permutation)

**两个字母均非置换。** 配置 II 的一个无限族，其两个字母在原图上各有两个循环。在 $Qb$ 上用 $b,ab$ 扩张，得到上界 $3+(n-3)(n-1)+2$。例如 $n=15$ 时上界为 173，精确复位长度为 31。对更一般的成员，若能从合格的单字母纤维出发，每块至多 $n$ 步增权 2 或到达全集，便满足 $(n-1)^2$。一个八状态反例中，某个起点需要 9 步才能增权 2，换一个起点可在总长 22 内复位。4 至 9 状态的 5,272,287 个规范化双非置换实例全部存在符合预算的路径。一般状态数下，这条路径的存在性仍待证明。[较小像集定理](paper/parity.md#image-core) · [无限族](paper/parity.md#singular-family) · [相容路径与反例](paper/parity.md#compatible-path) · [逐配置计数](paper/parity.md#path-enumeration)

配置 II 的另一无限族精确说明了逐层求和的损失。$n=2h+1$ 时，逐权重最坏代价之和为 $5h^2-2$，实际最短复位词长为 $(n-2)^2+1$。[逐层精确值](paper/parity.md#orbit-obstruction)

**让短步骤补回超支。** 新的像集定理考察 $n-1$ 点像集上的置换循环 $C$。若另一个返回作用的入度差支持在 $C$ 上，其循环平移张成整个零和空间，并满足定理的相交与可达条件，就能按实际路径的子集基数限制昂贵步骤的总数。$C$ 占像集至少一半时满足猜想上界。从 $C$ 每层向外至少增加两个状态（末层可只增一个）时也成立，循环占比可以趋于零。[定理 A.11 与假设](paper/parity.md#cycle-profile) · [推论 A.12](paper/parity.md#cycle-accounting)

这给 I、II、III 各自提供了双非置换无限族。三个 62 状态成员的旧距离判据都失效，新定理给出 3281 的上界，原字母复位词长分别为 667、409、916。配置 II 的一个 81 状态成员中，在所选的两个返回作用下，扩大指定子集恰须 119 步，总预算仍为 6399。对其余成员，交叉计算原图覆盖半径和权重层，把充分覆盖比例从 $1/2$ 渐近提高到任意固定的 $\alpha<1-1/\sqrt6$。[无限族](paper/parity.md#three-core-families) · [119 步的下界与构造](paper/parity.md#long-core-block) · [实例](paper/parity.md#core-examples) · [覆盖比例](paper/parity.md#radius-envelope)

**奇权状态对。** 若正整数平稳向量恰有两个奇数坐标，且某个长 $d$ 的词将这两个状态合并，则去掉一个状态后总权重至多为 $2(n-1)$、且 $2^{d+2}\le n+1$ 时，同样有 $\mathrm{rt}(A)\le(n-1)^2$。也可用短词作用于这两个状态所得的状态对组成非二分图来检验。充分条件和一个无法满足其总权重条件的 16 状态实例均有 Lean 证明。[奇权状态与二次界](paper/parity.md) · [Lean 证明](CernyBounds/Parity.lean)

设 $L$ 为从单点权重起、低于全体状态总权重的不同子集权重数。逆像扩张时，每一步都达到一个更大的权重。对每个整数 $2\le j\le n$，最短复位长度满足

$$
\operatorname{rt}(A)\le (n-j)L+2^j-2.
$$

在经典的 17 状态 Černý 自动机上，改变正字母概率、平稳向量、起点或 $j$，该式的右侧始终至少是 402，实际最短长度是 256。另一个九状态自动机恰有三个权重为 2 的状态，定理给出 64，实际最短长度是 28。Lean 核验了两个具体复位词及关于 402 的全称命题。两个最短长度另由幂集广度优先搜索复算。[经典自动机的 Lean 证明](CernyBounds/Barrier.lean) · [独立复算程序](verify.py)

| 文件 | 可核验的内容 |
| --- | --- |
| [Suffix.lean](CernyBounds/Suffix.lean) | 等权重的后缀引理、后缀计数界、任意超额 $e$ 的整数定理与 $n\ge9$ 的三个状态权重为 2 的推论 |
| [Counting.lean](CernyBounds/Counting.lean) | 任意层数的计数不等式及其闭式 |
| [Stationary.lean](CernyBounds/Stationary.lean) | 按各层起点计数的估计及整数权重推论 |
| [TwoWeights.lean](CernyBounds/TwoWeights.lean) | 两值权重的表示与粗略估计的 $n\ge17$ 推论 |
| [Example.lean](CernyBounds/Example.lean) | 九状态例子的平稳方程、28 步复位词与定理实例 |
| [Barrier.lean](CernyBounds/Barrier.lean) | 经典例子的全部正平稳向量、402 的限制与 256 步复位词 |
| [Parity.lean](CernyBounds/Parity.lean) | 奇偶代价估计、短词像图非二分判据以及三循环推论 |
| [OrbitGrowth.lean](CernyBounds/OrbitGrowth.lean) | 像对上的二染色传播、由原图覆盖推出奇环、等概率平稳向量的一侧权重界 |
| [JointPath.lean](CernyBounds/JointPath.lean) | 相容扩张链的复位词与长度预算、配置 III 的增权恒等式、八状态纤维首次增权 2 的精确代价 9 |
| [CoreBudget.lean](CernyBounds/CoreBudget.lean) | 同一路径的基数计数、跨深度求和、循环恰占像集一半时的截断与每层增两点的预算 |
| [RunLengths.lean](CernyBounds/RunLengths.lean) | 16 状态实例在所有正字母概率下的整数权重限制与精确复位阈值 2 |
| [verify.py](verify.py) | 枚举三个固定配置在 4 至 6 状态的 15,696 种有标号转移补全，逐子集核验其中 12,754 个可同步实例。复算附录 A、B 的实例及三状态二字母枚举 |
| [verify_joint.cpp](verify_joint.cpp) | 按普通状态的首次发现顺序生成双非置换配置，分别检查逐子集预算和至少有一条相容路径的条件 |
| [verify_core.py](verify_core.py) | 检查循环多项式、原字母复位词、指定子集的精确代价，以及 1313 个小像集系统的 37,902 个非空真子集 |

## 本地复现

安装 [elan](https://github.com/leanprover/elan)。在仓库根目录运行以下命令。Lake 按 `lean-toolchain` 和 `lake-manifest.json` 选择 Lean 4.35.0 及各依赖的版本。Python 部分只使用标准库。

```sh
lake exe cache get
lake build
python verify.py
python verify_core.py
```

用 C++20 编译穷举器。参数为 4 至 9 的单个状态数。以下示例复算九状态，对其余状态数替换参数即可。

```sh
g++ -std=c++20 -O3 verify_joint.cpp -o verify_joint
./verify_joint 9
```

Lean 入口检查主要定理的公理依赖，仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。文稿与形式化使用了 OpenAI Codex，尚未经同行评审，结果的学术优先权有待独立核对。[Lean 入口](CernyBounds.lean) · [持续集成](https://github.com/bottledkzk/cerny-stationary-bounds-lean/actions/workflows/verify.yml)

两份 PDF 直接从上述 Markdown 源稿排印。在装有 Pandoc 和 Chrome、Chromium 或 Edge 的环境中运行以下命令，成品写入 `output/pdf/`。浏览器路径可通过 `PAPER_BROWSER` 指定。本版用思源宋体（Noto Serif SC）显示中文正文，用 Cambria Math 显示公式。

```sh
python paper/build_pdf.py
```

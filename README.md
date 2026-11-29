# 平稳权重下的 Černý 二次界

一个有 $n$ 个状态的完全确定自动机若能被同一个词从所有初始状态送到同一状态，就称为可同步。Černý 猜想断言每个这样的自动机都有长度至多 $(n-1)^2$ 的复位词。**一般猜想仍然开放。** 本仓库用 Lean 4 证明了剩余平稳权重与奇权状态对的两个充分条件，并给出这些估计的适用局限。[近期综述](https://arxiv.org/abs/2608.24245v2)

论文合订本包含主要定理、证明、全部三个技术附录和参考文献。技术附录也可单独下载，内含五个十五状态实例的完整转移与精确距离。[论文 PDF](output/pdf/cerny-stationary-bounds.pdf) · [正文源稿](paper/proof.md) · [技术附录 PDF](output/pdf/cerny-parity-appendix.pdf) · [附录源稿](paper/parity.md)

**定理。** 设每个字母的概率都为正，概率之和为 1。若相应的状态转移矩阵有一个正整数左平稳向量 $u$，某个状态 $q$ 满足

$$
\sum_{x\ne q}u(x)\le n+1,\qquad n\ge9,
$$

则存在长度至多 $(n-1)^2$ 的复位词。特别地，这覆盖了恰有三个状态的平稳权重为 2、其余均为 1 的情形。字母表可以是任意有限大小。所用的基本扩张引理和高代价子集计数来自 Dave Goel 的准欧拉自动机手稿。本仓库用最短扩张词的后缀把每一个超额代价单位分配给一个不同的子集，由此推得上述条件。[上游手稿，第 2 节及推论 5.15](https://hexagonmath.org/pdf/2611.00635v1) · [上游 Lean 源码，固定提交](https://github.com/david44hello/paper_cerny-1969-conjecture-quasi-eulerian/tree/43f4cba51949747059edc0943c50c545bc9cf387/lean)

## 证明与可复算结果

若正整数平稳向量恰有两个奇数坐标，且某个长 $d$ 的词将这两个状态合并，则去掉一个状态后总权重至多为 $2(n-1)$、且 $2^{d+2}\le n+1$ 时，同样有 $\mathrm{rt}(A)\le(n-1)^2$。也可用短词作用于这两个状态所得的状态对组成非二分图来检验。充分条件和一个无法满足其总权重条件的 16 状态实例均有 Lean 证明。补记另给出三个准欧拉配置在更宽距离条件下的书面证明。[奇权状态与二次界](paper/parity.md) · [Lean 证明](CernyBounds/Parity.lean)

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
| [RunLengths.lean](CernyBounds/RunLengths.lean) | 16 状态实例在所有正字母概率下的整数权重限制与精确复位阈值 2 |
| [verify.py](verify.py) | 五个 15 状态实例的合并距离、最短复位词与子集代价，以及三状态双字母表的完整枚举 |

## 本地复现

安装 [elan](https://github.com/leanprover/elan)。在仓库根目录运行以下命令。Lake 按 `lean-toolchain` 和 `lake-manifest.json` 选择 Lean 4.35.0 及各依赖的版本。Python 部分只使用标准库。

```sh
lake exe cache get
lake build
python verify.py
```

Lean 入口检查主要定理的公理依赖，仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。文稿与形式化使用了 OpenAI Codex，尚未经同行评审，结果的学术优先权有待独立核对。[Lean 入口](CernyBounds.lean) · [持续集成](https://github.com/bottledkzk/cerny-stationary-bounds-lean/actions/workflows/verify.yml)

两份 PDF 直接从上述 Markdown 源稿排印。在装有 Pandoc 和 Chrome、Chromium 或 Edge 的环境中运行以下命令，成品写入 `output/pdf/`。浏览器路径可通过 `PAPER_BROWSER` 指定。本版用思源宋体（Noto Serif SC）显示中文正文，用 Cambria Math 显示公式。

```sh
python paper/build_pdf.py
```

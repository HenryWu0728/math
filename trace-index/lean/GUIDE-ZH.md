# Trace Index 形式化导读

原文为 [Canonical powers one step below the extremal trace index](https://github.com/HenryWu0728/math/blob/main/trace-index/trace-index.pdf)，依据 2026 年 12 月 12 日稿。主结论采用第 1 节指定的规范单项式典范模。完整项目的导入入口是 [Manuscript.lean](Manuscript.lean)。复验方式见 [VERIFICATION.md](VERIFICATION.md)，每个声明的跳转位置见 [DECLARATIONS.md](DECLARATIONS.md)。

## 先看主定理

- [Rank.lean](Rank.lean) 的 `theorem_1_1`。设 q≥2，嵌入维数为 q+2，迹指标为 q。证明类型为 2 或 3，类型为 3 当且仅当第 q 次幂同构于极大理想，也等价于以最低正指数 e 对应的单项式平移后得到极大理想。证明 1≤j≤q 时生成元个数为 j+r−1。
- [RingClassification.lean](RingClassification.lean) 的 `theorem_1_2`。给定任意满足模型的数值半群，前述嵌入维数与迹指标条件等价于表 1 的四族参数及生成条件。反向无需输入生成集的极小性、B 或迹指标。[Realize.lean](Realize.lean) 的 `family_unique` 还证明，给出满足限制的参数后，存在唯一相应的数值半群。
- [PowerLaw.lean](PowerLaw.lean) 的 `theorem_5_1`。四行分别给出所有幂次的最小指数集合和首次稳定幂次。B 行的临界情形只保留一个重合的指数。
- [Consequences.lean](Consequences.lean) 的 `actual_iff` 从一次模开始迭代有限和乘积，证明与指数支持描述一致。`series_stable` 将指数层首次稳定与幂级数模的稳定相连。`corollary_5_2` 给出不预设有限迹指标时的同构判据。

## 如何核实命题

[TraceIndex.lean](TraceIndex.lean) 把 H 定义为给定最大自然数缺口的加法幺半群，排除 H=ℕ。伪 Frobenius 数的自然数定义和整数定义通过 `pf_integer` 对齐。论文中给出的规范单项式典范模作为研究对象直接定义，未从一般对偶理论证明其典范性。

[Series.lean](Series.lean) 里的环是任意域上由 H 支持的 Mathlib 形式幂级数子环。极大理想使用正指数部分。[Maps.lean](Maps.lean) 取所有 R 线性映射像的有限和定义迹，利用导子单项式得到乘子描述。[Iso.lean](Iso.lean) 从任意模同构推出阶数集合平移。[Rank.lean](Rank.lean) 允许任意幂级数生成元，通过最小指数上的系数矩阵给出下界，再用有限个平移分解达到下界。

## 对应章节与证明边界

| 章节 | 已经检查的内容 | 补充与边界 |
|---|---|---|
| §2 | 最小逃逸指数、层间分离、混合步长计数、引理 2.2 两分支、例 2.3 | 采用直接计数。[Extremal.lean](Extremal.lean) 的 `extremal_equivalence` 覆盖极端情形 q=v−1 |
| §3 | 负分支纯坐标和端点、正分支逆阶梯函数、两套最大 Apéry 判据及参数必要性 | 正分支以容量不等式替代分段取整公式 |
| §4 | 四族反向极小性和迹覆盖，[Removing.lean](Removing.lean) 的引理 4.1 四个等式，全部有限游程的逐点缺失判据 `minus_trace` 和 `plus_trace` | [Pairs.lean](Pairs.lean) 证明 4.3 的重数下界和双射，[MiddleTrace.lean](MiddleTrace.lean) 证明中段迹公式，[TraceLaw.lean](TraceLaw.lean) 证明 4.4 的基底、两项计数和首次饱和 |
| §5 | 所有最小指数与首次稳定、同构判据 | [Rescaled.lean](Rescaled.lean) 的 `scaled_equiv` 证明非零幂级数重标度下的模同构，`remark_5_3` 验证特征零时第 11 项系数为 −2 |
| §6 | [Fiber.lean](Fiber.lean) 的扭结指数判据和 [NormalForms.lean](NormalForms.lean) 的 B、C 行单项式存活判据 | [FiberShift.lean](FiberShift.lean) 证明无扭结、无损失、稳定次数三者在类型三时等价。[ExactSequence.lean](ExactSequence.lean) 证明推论 6.2 的正次数短正合列，[Cokernel.lean](Cokernel.lean) 处理零次余核。[FiberRing.lean](FiberRing.lean) 给出多项式商环与纤维锥的环同构，详见下文。正则性及 socle 的验证范围见下文 |
| §7 | `escape_bound`、重数下界、边界上的唯一逃逸、首次稳定、各幂生成元计数、类型界与等号，含 [Consequences.lean](Consequences.lean) 的模同构版本 | [Counting.lean](Counting.lean) 的 `Edge.stage_count` 给出滤过基底个数，[StrictBound.lean](StrictBound.lean) 证明推论 7.2。[Manuscript.lean](Manuscript.lean) 给出边界上的维数和乘 X 的单射性。[Extremal.lean](Extremal.lean) 计算第二次幂新增的两个指数 |
| §8 | [Arithmetic.lean](Arithmetic.lean) 的 `theorem_8_1` 在上环指数、正指数幂和提升谓词下给出双向判据 | [EquationEight.lean](EquationEight.lean) 的 `TraceIndex.Series.theorem_8_1` 证明原文式 (8) 的环论等价，支持含 1 的重标度。使用 [Intermediate.lean](Intermediate.lean) 的 Mathlib Jacobson 根与 [Normalization.lean](Normalization.lean) 的上环不变性 |
| 附录 | [Certificates.lean](Certificates.lean) 证明数值界、移除原子与父节点恢复、剩余类前驱检查、平移和冒号的最小元公式 | 没有在 Lean 中重跑 genus 40 普查，也没有独立验证原计算档案的整套输入输出 |

## 商空间与基底

[Coordinates.lean](Coordinates.lean) 用幸存指数上的系数函数作为商空间。对幂级数证明投影满射、核恰为要除去的子模，且通过 `coordinate_dim` 把指数计数转换成域上的维数。[Kernels.lean](Kernels.lean) 把映向 S/mS 的核和被 X 的某个幂消去的元素相联系。[Cokernel.lean](Cokernel.lean) 还给出中段迹公式与首次饱和次数的幂级数版。

## 定义理想

[Rees.lean](Rees.lean) 将实际纤维锥定义为分次环的商。外层变量记录次数，外层支撑有限，内层每一项是幂级数。`fiberIdeal_iff` 证明所除的理想在每次恰为 mKⁱ。多项式环用三个自然数指数的加法幺半群代数表示。在类型二时附加 Z=0。于是 A、D 的三元表示消去 Z 后为原文二元表示。

[ConeShape.lean](ConeShape.lean) 的 `ByRow` 给出四族参数，[ConeRules.lean](ConeRules.lean) 的 `Ban` 给出单项式关系，[ConePolynomial.lean](ConePolynomial.lean) 的 `Relations` 加入 B 行临界点的 Y^(a−1)−X^(a−2)Z。[Presentation.lean](Presentation.lean) 证明任意多项式的约化与核等式。[GradedMap.lean](GradedMap.lean) 构造代入环同态。[FiberRing.lean](FiberRing.lean) 中 `fiber_kernel` 与 `fiber_surjective` 计算其核并证明满射，`fiber_cone_presentation` 给出环同构。

## 正则性与 socle 的证明范围

[RegularX.lean](RegularX.lean) 在实际纤维锥上证明乘 X 为单射当且仅当所有次数无 X 扭结。[Manuscript.lean](Manuscript.lean) 的 `type_three_regular` 给出类型三时与 m∩m²S=m² 以及 ρ=e−2 的等价。`boundary_filtrations` 处理 e=v+2。

[Reduction.lean](Reduction.lean) 的 `artin_iff` 给出模掉 X 后的系数判据。[ConeCriteria.lean](ConeCriteria.lean) 的 `artin_is_reduction` 把该判据和实际纤维锥中的 X 倍元联系起来。[Socle.lean](Socle.lean) 给出被 Y 和 Z 同时消去的元素。无扭结时，类型二的 socle 基底为 Y^ρ，类型三还含 Z。`corollary_6_2_criterion` 证明乘 X 为单射且 socle 由最高纯幂张成当且仅当类型为二。

这些是原文采用的一维分次环判据。这里没有从深度、Krull 维数或有限内射维数等一般定义建立 Cohen–Macaulay、Gorenstein 与这些判据的等价。检查定理时请保留这一区分。

## 正文例子

- [TraceIndex.lean](TraceIndex.lean) 中的 `Example23.composite_start` 证明 25 的唯一起点 23 可以分解。
- [Figure.lean](Figure.lean) 的 `example_4_5` 证明 B、D 的滤过维数逐次相同，迹在第五次幂分离，稳定次数均为 9，扭结不同。
- [Sharp.lean](Sharp.lean) 覆盖例 7.3 的参数族、类型及嵌入维数，并给出每个允许维数上的等号例子。
- [Examples.lean](Examples.lean) 的 Eight、Seventeen 核对例 7.4 的两个方向，Four 检查第 8 节 e=v 时的反例。

## 在 Mac 复验

解压后进入 trace-index-lean 文件夹。先装 Git、elan、Python 3.9 或更高版本。只检查数值半群部分时执行第一组。第二组含全部幂级数论证，首次下载依赖需要联网和额外磁盘空间。

```sh
elan toolchain install leanprover/lean4:v4.19.0
python3 -B verify.py --core --single
```

```sh
elan toolchain install leanprover/lean4:v4.13.0-rc3
lake exe cache get
python3 -B verify.py --single
```

使用默认的 `.lake/packages` 保存依赖，避免移用带有旧目录信息的 Lake 配置缓存。在同一文件夹运行 `lake build Manuscript` 可构建供编辑器使用的逐模块工程。之后执行 `python3 -B checks/compare.py`，可从总入口重新检查 659 条定理的公理集合，并与独立审计日志逐条比较。附带 [原生复核源码](checks/NativeAudit.lean) 和 [逐条输出](checks/native-output.txt)。根目录使用 Lean 4.13.0-rc3。数值部分另用 4.19.0 复验。若需先核对传输完整性，在构建前执行 `shasum -a 256 -c SHA256SUMS`。

包内日志来自 Windows，未在 Mac 上实机复跑。原生构建测试通过本机路径使用相同版本的已缓存依赖，旧版编译器在部分数值证明中会报告未使用变量的提示。使用 `--single` 会按依赖顺序合并标准库源码，幂级数文件单独编译。去掉该选项可逐文件重建。审计所查的三项公理为 propext、Classical.choice 和 Quot.sound。审计通过表示 Lean 接受所写命题的证明，还需独立核对定义、原文解释与研究优先权。

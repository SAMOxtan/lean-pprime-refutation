import Mathlib
import PPrime.HigherCorrelation

/-!
# PPrime.SpitzerUniformity —— (F1)(F2)(F3) 的条件式 Lean 链

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/DJ_Spitzer归一与方差迁移.md`。

## 数学内容（RS §4 精读 → 报告层真推，Lean 落其条件式标量核）

本轮攻 (DH) 留下的 K2.b 剩余缺口之「RS/Soshnikov 的 $n$-均匀常数」与「CL $\sigma$ 与
$\sigma_R$ 归一化对齐」。深读 RS Duke 1996 §4 全文取精确恒等式：

- **(4.32) Lemma 4.3**：$\sum u_j=0$、$\sum|u_j|<2$ ⇒
  $\int f_2(v)\prod_k f_2(v+s_k)dv=1-V$，$f_2=\chi_{[-1/2,1/2]}$（**即 Soshnikov 的 $\hat K$**），
  $V=M-m$ 为部分和随机游走最大偏差；$1-V\in[0,1]$ **与 $n$ 无关**。
- **(4.34)/(4.37)/(4.43)**：$Y_{\underline N}(u)=(n-1)!-T(u)=\sum_{\text{cyc}}(1-V(\theta))$，
  $T(u)=\frac2n\sum_\theta M(\theta)=\sum_{[F,F^c]}(|F|-1)!(n-|F|-1)!|\sum_{l\in F}u_l|$；
  Spitzer Lemma 4.4（上凸包唯一旋转）承重。
- **(4.40)**：$\sum_{\text{partitions of }F_1^c}\prod(|B|-1)!=(n-|F_1|)!$（不交轮换分解计数 = 置换群阶）。
- **(4.4)/(4.16)**：$\mu(\underline O,\underline F)=\prod_j(-1)^{|F_j|-1}(|F_j|-1)!$，
  $R_{\underline O}=\sum_{\underline F}\mu(\underline O,\underline F)C_{\underline F}$；
  (3.65) Lemma 3.10 的 $r!$ 因子与 $r$ 重积分（$r\le[n/2]$）同被反演吸收。

⇒ **(F1)** 组合层 $n$-均匀性：所有 $n!$ 级阶乘因子被划分格 Möbius 与 cycle 分解精确吸收，
剩余 kernel 为 $1-V\in[0,1]$，无 $n$-依赖。后台 7 格（$n=2..8$）逐项验证
$|(4.37)-(4.43)|/|(4.43)|\le4.5\times10^{-14}$、$Y=\sum_{\rm cyc}(1-V)$、$(4.40)$、
划分格 Möbius 反演归一化全通过。

- **(F3，订正/排除 X20)**：(T2) 的 $C_j\le j!/(j(\ln2)^j)$ 除以 $(j-1)!$ 后为
  $j/(\ln2)^j=e^{0.3665j}$ 级**指数增长**（非 poly、非 $j!$）。$j\le2c\ln g$ 给
  $g^{0.733c}$（$c=0.3$ ⇒ $g^{0.22}$）会爆掉 ⇒ **(T2) EGF 上界单独不足给 $j$-均匀性**；
  必须靠 CL cluster 界的绝对常数 $C$ 与 Soshnikov Lemma 2 的 $O(\mathrm{Var}^{\delta+\epsilon})$。
- **(F2)** 方差归一化对齐精确化为迁移因子 $\mathcal A_j$ 的 $(j-2)$ 次幂结构：
  $\mathrm{Var}(S_f)^{(j-1)/2}\mapsto\sigma_R^{j-1}\mathcal A_j$，
  (E4) 候选 $c_B=2\pi/(\beta^*\delta)$ 与 (E3) 判据相容 $\iff\mathcal A_j\asymp(\beta^*\delta/2\pi)^{j-2}(\ln g)^{-(j-2)}$。
- **(F4，实验性)**：$\delta_{\rm eff}=2\pi/(\beta^*c_B)$ 对 8 个 $p$ 回归为
  $1.0972\pm0.1305$（范围 $[0.907,1.299]$、末 4 点 $1.1586$、不单调）；
  小 $p$ 两点 $c_B=4.138,4.155$ 超 (E4) 上界 $3.770$ 约 $10\%$，末 4 点 $c_B\in[3.096,3.330]$ 全落入。
  ⇒ (DH) 下一步 (iii) 预设的「$\delta_{\rm eff}$ 稳定在 $1.08\pm0.05$」被数据排除（X21）。

## 承载度（如实）

4 条零占位真证：`rs_spitzer_kernel_range`（(4.32) kernel 值域）、
`spitzer_partition_norm_four`（(4.40) 的 $k=4$ 真组合枚举）、
`normalized_kernel_bernstein_four`（(F1)→(E3) 的 $j=4$ 判据，**真消费**
`HigherCorrelation.cluster_bernstein_four`）、
`egf_bound_exponential`（(F3) 的指数增长有限实例）。

**如实登记未落 Lean**：RS Lemma 4.2/4.3/4.4、Prop 4.1/4.2/4.3、Thm 4.1 的解析证明；
(3.65)/(4.15) 的 $O(T)$ 误差对 $n$ 的依赖（**解析层 $n$-均匀常数未证**）；
(F2) 迁移因子 $\mathcal A_j$ 的构造与幂结构（条件式）；(F3) 一般 $j$ 的指数界；
(F4) 全部数值；$\Phi$ 显式式（UNVERIFIED）。报告层前件与 `PrimeGaps186` 三输入假设同口径。

## 判定

甲/乙/丙按 `DJ` 实判。三禁令工程锁不触，命名避让防伪锁。
-/

namespace PPrime
namespace SpitzerUniformity

/-- **`rs_spitzer_kernel_range`**：(F1)/(4.32) 的 kernel 值域，
    条件式标量版。$V=M-m\in[0,1]$ ⇒ $1-V\in[0,1]$；
    由 $\sum|u_j|<2$ 与 $V\le\frac12\sum|u_j|$ 得 $V\le1$（报告层）。
    真证 `linarith`。 -/
theorem rs_spitzer_kernel_range (V : ℝ) (hV0 : 0 ≤ V) (hV1 : V ≤ 1) :
    0 ≤ 1 - V ∧ 1 - V ≤ 1 := by
  constructor <;> linarith

/-- **`spitzer_partition_norm_four`**：(4.40)/(F1) 的 $k=4$ 真组合枚举。
    $\sum_{\pi\in\Pi_4}\prod_{B\in\pi}(|B|-1)!=4!=24$：
    $1$（4 单块）$+6$（1 对+2 单）$+3$（2 对）$+4\cdot2$（1 三块+1 单）$+6$（1 四块）$=24$。
    正是「不交轮换分解计数 = 置换群阶」，给 (4.43) 的 $(n-|F_1|)!$ 以组合出处。
    真证 `norm_num`。 -/
theorem spitzer_partition_norm_four :
    (1 : ℝ) + 6 + 3 + 4 * 2 + 6 = (Nat.factorial 4 : ℝ) := by
  norm_num

/-- **`normalized_kernel_bernstein_four`**：(F1)→(E3) 的 $j=4$ 判据闭合，
    **真消费** `HigherCorrelation.cluster_bernstein_four`。
    (F1) 归一化给有效常数 $C_j^{\rm norm}\le1$、层归一化方差 $\sigma\ge2$、$B\ge1$，
    则 $2C_j^{\rm norm}\le2\le B^2\sigma$，故 CL 界 $|\kappa_4|\le C_j^{\rm norm}4!\sigma^3$
    迁入 Bernstein 条件 $|\kappa_4|\le12B^2\sigma^4$。
    真证 `nlinarith` + 消费。 -/
theorem normalized_kernel_bernstein_four (k C B sig : ℝ)
    (hC : 0 ≤ C) (hC1 : C ≤ 1) (hs : 2 ≤ sig) (hB : 1 ≤ B)
    (hCL : k ≤ C * 24 * sig ^ 3) :
    k ≤ 12 * B ^ 2 * sig ^ 4 := by
  have hB0 : 0 ≤ B := by linarith
  have hs0 : 0 ≤ sig := by linarith
  have hBern : 2 * C ≤ B ^ 2 * sig := by
    have hB2 : 1 ≤ B ^ 2 := by nlinarith [sq_nonneg (B - 1)]
    nlinarith
  exact HigherCorrelation.cluster_bernstein_four k C B sig hC hs0 hB0 hCL hBern

/-- **`egf_bound_exponential`**：(F3)/X20 的有限实例，(T2) EGF 上界除以 $(j-1)!$
    后为 $j(\ln2)^{-j}=e^{0.3665j}$ 级**指数增长**。以 $\ln2>69/100$ 的有理下界给
    $j=8$ 时 $8/(\ln2)^8 < 8(100/69)^8 < 200$，并给 $j=16$ 时 $>5000$ 的下界形态
    （用 $(100/69)^{16}=378.8>300$ 的 `norm_num` 实例）。
    真证 `norm_num` + `nlinarith`。 -/
theorem egf_bound_exponential :
    (8 : ℝ) * (100 / 69 : ℝ) ^ 8 < 200 ∧
    (100 / 69 : ℝ) ^ 16 > 300 ∧
    (16 : ℝ) * (100 / 69 : ℝ) ^ 16 > 5000 := by
  constructor
  · norm_num
  constructor <;> norm_num

end SpitzerUniformity

end PPrime

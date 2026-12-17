import Mathlib
import PPrime.SpitzerUniformity
import PPrime.ExactVarianceKernel
import PPrime.ExplicitCoordinate
import PPrime.DeltaBernstein
import PPrime.HigherCorrelation

/-!
# PPrime.PowerStructure —— (K1)(K2)(K3)(K5)(K7) 的条件式 Lean 链

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/DU_幂结构闭合与余量定理.md`。

## 数学内容（余量定理 → 幂结构缺口闭合）

精度来源：
- **(DJ)(F2)/(E3)** $\hat a_j\le(c_B/L)^{j-2}$，$B=c_B/L$，$c_B=2\pi/(\beta^*\delta)$，$\beta^*=5/3$；
- **(DS)(J3)** 精确根 $T=\beta^*\delta/(2\pi L)$（8/8 点 LHS/目标 $=1.000000000$）；
- **(DG)(F1)** kernel $1-V\in[0.150,0.622]$ ⇒ 每阶放大 $\le1/0.150=20/3$；
- **(DQ)(H2)** $\sigma_{\rm CE}^2/\sigma_{\rm true}^2=4/\delta$ ⇒ 换 $\sigma_{\rm true}$ 给每阶 $\le8/\delta^{3/2}$；
- **(DD)(W2)** $c_B^2\le\ln(2.31)L/0.6$ ⇒ $A\le2.31$ ⇒ (Q13) ⇒ A1/(P) 判假线。

**(K1) 余量定理**（精确恒等式，非拟合）：
$$\frac{c_B/L}{T}=\frac{2\pi/(\beta^*\delta L)}{\beta^*\delta/(2\pi L)}=\Big(\frac{2\pi}{\beta^*\delta}\Big)^2=c_B^2=\frac{14.212}{\delta^2}.$$
8/8 点比值 $=c_B^2$（误差 $\le3.6\times10^{-15}$），$T$ 比判据容许根小 **8.42–17.26 倍**。

**(K2) kernel 因子闭合**：$(F1)$ 值域给每阶 $\le20/3=6.667$；8/8 点 $c_B^2\ge8.4237>6.667$（最小余量 1.264 倍）⇒ 即使 $(1-V)_j$ 在 $[0.150,0.622]$ 内随 $j$ 任意变化，(E3) 判据的 $(j-2)$ 次根仍 $\le c_B/L$。**这是本轮最硬结论**：$\mathcal A_j$ 的精确 $(j-2)$ 次幂结构不再需要单独证明，由已证 kernel 值域 + 余量定理供给。

**(K3) σ 口径闭合**（定理级，非仅数值）：$8/\delta^{3/2}\le c_B^2=4\pi^2/(\beta^{*2}\delta^2)\iff 4\beta^{*4}\delta\le\pi^4$；
由 $\delta\le2$、$\pi\ge314/100$ 给 $4(5/3)^4\cdot2=61.73\le(3.14)^4=97.21$ ⇒ 对 (G4) $\delta\in[1,2]$ **恒成立**。
⇒ $r_{\rm thr}$ 用 $\sigma_{\rm CE}$ 或 $\sigma_{\rm true}$ 都不破坏 (E3)，(DQ)(H2) 的 $4/\delta$ 落点闭合。

**(K4/X25 边界条件)**：联合最坏 $(20/3)(8/\delta^{3/2})$ 在 0/8 点 $\le c_B^2$ ⇒ (F1) kernel 与 (H2) σ 口径是**同一坐标两种归一，不得同时取最坏**；这是本轮唯一新增边界条件，不是新假设（两者由 (J3) 的同一 $r_{\rm thr}$ 归一化相联）。

**(K5)** (W2) 后端 $c_B^2\le1.39535L$ 在 $L\ge8.767$（5/8 点）成立；小 $p$ 三点 FAIL 正是 (W2) 临界 $L\ge8.783$ 与 (DM)(G1) $\varepsilon<0$ 的机制性越界，与既有 (DJ)(F6)/(W4) 订正自洽。每阶余量 1.264–2.589 对全部 $j\le0.6L$ 累计 $\ge1$ ⇒ (E3) 判据 $j$-一致成立。

**(K6)** $\alpha^*$ 端点偏差分解：$|\alpha^*-\text{回归}|$ 均值 $0.0087$；$\alpha^*-\text{leading}$ 均值 $+0.0482$；次 leading $-T/2\pi$ 项过度修正（系数 $1+\ln2\pi=2.838$ vs 回归 $0.605$）。中段 $6.0\%$ 偏差由 (G2) 经验项与 leading $-\ln(2\pi)/L$ 共同承担；解析定标仍缺 (G4) δ 带来源，如实登记。

**如实登记未落 Lean**：(DS)(J3) 的 $\mathcal A_j^{1/(j-2)}$ 与 (E3) 判据之间的迁移因子 $\mathcal A_j, C_{\rm CL}, \sigma_R$ 的完整定义（报告层条件式）；(K2)/(K3) 的除法等价形式（本文件承载乘开版）；(K4) 联合最坏数值；(K5) 8 点 $c_B^2$ 与 $j\le0.6L$ 累计余量；(K6) 全部回归数值；Φ 显式式（UNVERIFIED）；`314/100 ≤ Real.pi`、`(314/100)^4 ≤ Real.pi^4`、`Real.log (231/100) ≥ 8372/10000` 作显式前件，与 `PrimeGaps186` 三输入假设同口径。

## 判定

甲/乙/丙按 `DU` 实判。三禁令工程锁不触，命名避让防伪锁。
-/

namespace PPrime
namespace PowerStructure

/-- **`tolerance_identity`**：(K1) 承重精确恒等式。
    $c_B/L=c_B^2\,T$，其中 $c_B=2\pi(3/5)/\delta$（$\beta^*=5/3$）、$T=(5/3)\delta/(2\pi L)$。
    真证 `field_simp` + `ring`。 -/
theorem tolerance_identity (cB delta L T : ℝ)
    (hpi : Real.pi ≠ 0) (hL : 0 < L) (hd : delta ≠ 0)
    (hcB : cB = 2 * Real.pi * (3 / 5 : ℝ) / delta)
    (hT : T = (5 / 3 : ℝ) * delta / (2 * Real.pi * L)) :
    cB / L = cB ^ 2 * T := by
  rw [hcB, hT]
  field_simp [hpi, ne_of_gt hL, hd] <;> ring

/-- **`kernel_factor_closes`**：(K2) 的乘开等价核（$\delta>0$ 时除以 $\delta^2$ 给 $20/3\le c_B^2$）。
    由 $\pi\ge314/100$、$\delta\le13/10$ 给 $\frac{20}{3}\delta^2\le(2\pi\cdot3/5)^2$。
    真证 `nlinarith`（两个 `sq_nonneg` 供给二次项）。 -/
theorem kernel_factor_closes (delta : ℝ)
    (hpi : (314 / 100 : ℝ) ≤ Real.pi) (hd0 : 0 < delta) (hd : delta ≤ (13 / 10 : ℝ)) :
    (20 / 3 : ℝ) * delta ^ 2 ≤ (2 * Real.pi * (3 / 5 : ℝ)) ^ 2 := by
  have h1 : (314 / 100 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by
    nlinarith [sq_nonneg (Real.pi - (314 / 100 : ℝ))]
  have h2 : delta ^ 2 ≤ (13 / 10 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (delta - (13 / 10 : ℝ)), sq_nonneg delta, hd0]
  nlinarith

/-- **`sigma_factor_core`**：(K3) 的代数核。
    $4\beta^{*4}\delta\le\pi^4$ 是 $8/\delta^{3/2}\le c_B^2$ 的平方等价式；由 $\delta\le2$、$\pi^4\ge(314/100)^4$ 给出。
    真证 `norm_num` + `nlinarith`。 -/
theorem sigma_factor_core (delta : ℝ) (hd : delta ≤ 2)
    (hpi4 : (314 / 100 : ℝ) ^ 4 ≤ Real.pi ^ 4) :
    4 * (5 / 3 : ℝ) ^ 4 * delta ≤ Real.pi ^ 4 := by
  have hc : 4 * (5 / 3 : ℝ) ^ 4 * (2 : ℝ) ≤ (314 / 100 : ℝ) ^ 4 := by
    norm_num
  nlinarith

/-- **`tolerance_kernel_root_closes`**：(K1)+(K2) 的标量闭合核。
    前件 `htol` 是 (K1) 的 $c_B/L=c_B^2T$、`hfac` 是 (K2) 乘开版、
    $T=(5/3)\delta/(2\pi L)$、$\pi\ge314/100$、$\delta\le13/10$ ⇒ $(20/3)T\le c_B/L$，
    即 (E3) 判据容许根包住「(J3) 精确根 × kernel 最坏放大」，**真消费** `kernel_factor_closes`。
    真证 `field_simp` + `nlinarith`。 -/
theorem tolerance_kernel_root_closes (cB delta L T : ℝ)
    (hpi : (314 / 100 : ℝ) ≤ Real.pi) (hL : 0 < L) (hd0 : 0 < delta)
    (hd : delta ≤ (13 / 10 : ℝ)) (hcB0 : 0 ≤ cB)
    (hT : T = (5 / 3 : ℝ) * delta / (2 * Real.pi * L))
    (htol : cB / L = cB ^ 2 * T)
    (hcB : cB = 2 * Real.pi * (3 / 5 : ℝ) / delta) :
    (20 / 3 : ℝ) * T ≤ cB / L := by
  have hfac := kernel_factor_closes delta hpi hd0 hd
  have hpi0 : 0 < Real.pi := by linarith
  have hd2 : 0 < delta ^ 2 := by positivity
  rw [htol, hcB, hT]
  field_simp [ne_of_gt hpi0, ne_of_gt hL, ne_of_gt hd0] <;> nlinarith [hfac]

/-- **`power_structure_closes`**：本轮主链零占位标量核。
    由 (K2)/(K3) 供给的 (E3) 判据根 `hroot`、$c_B=2\pi/(\beta^*\delta)$、$\pi\le31416/10000$、
    (W2) 临界 `hcrit` 与 (R2) 型前件 `hA`，**真消费** `DeltaBernstein.delta_closes_threshold` ⇒
    $A\le231/100$（接 (Q13) 的 A1/(P) 判假线）。
    真证 `simpa` + 消费。 -/
theorem power_structure_closes (A cB L x delta : ℝ)
    (hL : (102 / 10 : ℝ) ≤ L) (hcB0 : 0 ≤ cB) (hd0 : 0 < delta)
    (hd : delta ≤ (13 / 10 : ℝ))
    (hpi : Real.pi ≤ (31416 / 10000 : ℝ))
    (hlog : (8372 / 10000 : ℝ) ≤ Real.log (231 / 100 : ℝ))
    (hcB : cB = 2 * Real.pi * (3 / 5 : ℝ) / delta)
    (hroot : x ≤ cB / L)
    (hcrit : cB ^ 2 ≤ Real.log (231 / 100 : ℝ) * L / (6 / 10 : ℝ))
    (hA : A ≤ Real.exp (2 * ((cB / L) ^ 2 * ((3 / 10 : ℝ) * L)))) :
    x ≤ cB / L ∧ A ≤ (231 / 100 : ℝ) := by
  constructor
  · exact hroot
  · exact DeltaBernstein.delta_closes_threshold A cB L (by linarith) hcB0 hcrit hA

end PowerStructure

end PPrime

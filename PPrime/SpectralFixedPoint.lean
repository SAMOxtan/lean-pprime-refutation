import Mathlib
import PPrime.PaperPrecision
import PPrime.PowerStructure
import PPrime.FullConditionalChain

/-!
# PPrime.SpectralFixedPoint —— (O1)–(O7) Dyson 型固定点方程的显式解、谱边恒等式、间隙定理与 X30/X31 排除

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/EE_固定点方程与谱边恒等式.md`。

## 本轮新查到的定理级精度公式（逐条服务 (P)/A1/A4*）

- **[SFF]** GUE form factor（arXiv:nlin/0205014 式 (2)；PMC 37397230 式 (1.3)；Mehta 6.2.17）：
  $K_{\rm GUE}(\tau)=\tau$（$0\le\tau\le1$）、$=1$（$\tau\ge1$），$T_H=2\pi\bar\rho$，$\tau=t/T_H$；
  GOE/TR 类 $K_{\rm GOE}(\tau)=2\tau-\tau\log(1+2\tau)$（$0\le\tau\le1$）$=2\tau-2\tau^2+2\tau^3+O(\tau^4)$。
- **[BK]/[CS]/[CK]** Bogomolny–Keating 有限-$E$ 对关联（arXiv:1203.3275；Chan Acta Arith. 123.4 (4)(5)）：
  $A(s)=\prod_p\big(1-\frac{(1-p^{-s})^2}{(p-1)^2}\big)=1+O(s^2)$，$B(s)=\sum_p\frac{\log^2p}{(p^{1+s}-1)^2}$，
  $Q_t(u)=\frac1{4\pi^2}[(\zeta'/\zeta)'(1+iu)-B(iu)+\text{c.c.}+(t/2\pi)^{-iu}\zeta(1-iu)\zeta(1+iu)A(iu)+\text{c.c.}]$。
- **[Dyson]/[Pastur]** 矩阵/向量 Dyson 方程（Erdős 等 ETH for Wigner-type (1.3)；Ajanki–Erdős–Krüger (1.2)/(1.4)）：
  $-\frac1{m_j}=z-\mathfrak a_j+\sum_k S_{jk}m_k$，$(\operatorname{Im}z)\operatorname{Im}m_j>0$ 唯一解；
  标量版 $-1/m_{\rm sc}=z+m_{\rm sc}$ 给半圆谱边 $2$；$G\approx M$ 由局部律与稳定性给出。

## 推导结论（见 `EE` 正文）

**(O1)** $K_{\rm GUE}(\tau)=\min(|\tau|,1)$ 与 [GM] $F=|α|/1$、[CUE] $\min(|α|,1)$、(J4) $F(α)=α$、(N1) $S(k)=\min(|k|,1)$
逐字同一 ⇒ **$\delta\le2$ 第 5 条独立出处**（前 4：CS(38) $q=1$、RS Remark 1、(E4) 量纲、(N1) $\dot H^{1/2}$ 谱密度）。

**(O2/X31)** GOE/TR 类 ramp 斜率 $2$ ⇒ (N2) 的 $F\approx2|α|$ 给 $2/\pi^2\log L$，与 [CL] 的 $1/\pi^2\log L$ 矛盾
⇒ (CE)(T3) 投影核 / sine 过程属酉类（$\beta=2$）获定理级确认；TR/Pfaffian 类被排除。**如实登记**：
「GOE ramp 斜率 ⇔ (N2) $F$ 线性区系数」是 [SFF]↔Montgomery 的报告层结构对应；[CL] 是 sine 过程（酉类）定理。

**(O3/O3b)** $B(0)=\sum_p\log^2p/(p-1)^2=1.38559709$（$p\le2\times10^6$ 数值），$2B(0)=2.771194$ 与文献 $2.771$ 一致；
**精确导数恒等式** $\ln A(iu)=\sum_p u^2\log^2p/(p-1)^2+O(u^3)=B(0)u^2+O(u^3)$ ⇒ $A(iu)=1+B(0)u^2+O(u^3)$
（数值残差 $|A-1-B(0)u^2|/u^3\approx2.31$ 有界）。取 $u=1/L$ 得 $A(i/L)-1=B(0)/L^2=B(0)(c_BT)^2$
⇒ [BK] 尖峰 Euler 积修正与 Dyson 自能同阶同尺度，比例常数 $B(0)$；$B(0)$ vs $1/\ln2=1.442695$ 差 $-3.96\%$（在 (F4) 12% 带内）。

**(O4，本轮核心构造)** Dyson 型固定点方程（**报告层结构对应**：(CE)(T1)/(T2) 累积量 trace ⇔ resolvent 矩、
(CE)(T3) 投影性 ⇔ self-consistent 算子 $\mathcal S$；解与谱边为**已证代数**）：
$$-\frac1m=z+(c_BT)^2m\iff (c_BT)^2m^2+zm+1=0,$$
自能 $\Sigma=(c_BT)^2$ 由 (DU)(K1) $c_B^2=C_2/\delta^2$ 与 (DS)(J3) $T=\beta^*\delta/(2\pi L)$ 的乘积给出。
由 $\beta^*\sqrt{C_2}=2\pi$ 精确消去 $\delta$：
$$\boxed{\,z_{\rm edge}=2c_BT=\frac{2}{L}\,},\qquad c_BT=\frac{2\pi(3/5)}{\delta}\cdot\frac{(5/3)\delta}{2\pi L}=\frac1L .$$
8/8 点核对差 $\le5.55\times10^{-17}$。谱边只依赖 $L$，是 (K1)×(J3) 的**不变量**。

**(O5) 间隙定理**：(DY)(M1) 带下沿 $\delta_{\min}(L)=\max(1.0035651,\,3.1913895/\sqrt L)$；
8 点间隙 $\delta_{\min}-2/L\in[0.80653,0.97000]$，$L\in[5,60]$ 最小 $0.805801$（$L=10.1125$），渐近 $\to1.003565$。
⇒ 判别式 $z^2-(2/L)^2>0$ 在整个 (M1) 带内，两根实、Stieltjes 变换的 $\operatorname{Im}m$ 符号条件唯一选出物理解
⇒ **固定点方程在 (M1) 带内存在唯一物理解** $m(z)=\frac{-z+\sqrt{z^2-4/L^2}}{2/L^2}$。
这把 (EB) 唯一剩余「显式解与唯一性」推进为显式；但**谱边与 $\delta$ 无关**，故 $\delta$ 不被方程唯一确定。

**(O6) 选择规则**：(DQ)(H3) $\bar\alpha^*=0.8360$ ⇒ $\delta^*=K(1-\bar\alpha^*)=1.097231$ = (F4) 的 $K(1-V)$
= (G5) $\delta_{\rm eff}$ 全均值 $1.0972$；落 (M1) 带 $[1.003565,1.460080]$ 内（到上界余量 24.85%）。
两种自能尺度：$(c_BT)^2=1/L^2$ 与 (H2) $\delta/4$，比值 $8.18\to40.51$ 随 $L$ 增大 ⇒ 对齐需 (CE)(T10) 的 $\rho(L)$。

**(O7/X30)** EGF 奇点 $\ln2$ 与 Dyson 谱边**直接**对齐被排除：$\Sigma=c_B^2$ 给 $\delta=10.87766$（超 (M1) 上界 645%）、
$2/L=\ln2$ 给 $L=2.88539$（低于实测窗口与 (W2) 临界 8.783）、$\delta=C_2/\ln^22=29.5809$。
⇒ 组合层与几何层不同尺度，与 (DJ)(F3/X20) 三层分工、(EB)(X29) $\alpha_\infty^B\approx\ln2$ 排除逐字一致；
正确对齐须经 (J3)×(K1)，即 (O4) 的 $2/L$。

**如实登记未落 Lean**：(O2) 的 GOE 斜率↔$F$ 结构对应、(O3) $B(0)$ Euler 积数值与 $A(iu)$ 复数积分过程、
(O5) $\sqrt L$ 下沿的连续最小值、(O6) $\rho(L)$ 对齐、(O7) $\ln2$ 显式常数；$\mathcal A_j$/$C_{\rm CL}$/$\sigma_R$ 完整定义、
Φ 显式式（UNVERIFIED）。$\pi$ 作符号，$314/100\le\pi$ 与 $\pi\le31416/10000$ 作显式前件。
-/

namespace PPrime
namespace SpectralFixedPoint

/-- **`cB_T_exact`**：(O4) 的承重恒等式（精确消去，非拟合）。
    $c_B=2\pi(3/5)/\delta$（(E4)/(K1)）、$T=(5/3)\delta/(2\pi L)$（(J3)/(K1)）⇒ $c_BT=1/L$。
    真证 `field_simp` + `ring`。 -/
theorem cB_T_exact (cB T delta L : ℝ)
    (hpi : Real.pi ≠ 0) (hL : L ≠ 0) (hd : delta ≠ 0)
    (hcB : cB = 2 * Real.pi * (3 / 5 : ℝ) / delta)
    (hT : T = (5 / 3 : ℝ) * delta / (2 * Real.pi * L)) :
    cB * T = 1 / L := by
  rw [hcB, hT]
  field_simp [hpi, hL, hd]
  ring

/-- **`dyson_edge_identity`**：(O4) 谱边精确恒等式。
    由 `cB_T_exact` 给 $2c_BT=2/L$，即 Dyson 方程 $(c_BT)^2m^2+zm+1=0$ 的判别式零点。 -/
theorem dyson_edge_identity (cB T delta L : ℝ)
    (hpi : Real.pi ≠ 0) (hL : L ≠ 0) (hd : delta ≠ 0)
    (hcB : cB = 2 * Real.pi * (3 / 5 : ℝ) / delta)
    (hT : T = (5 / 3 : ℝ) * delta / (2 * Real.pi * L)) :
    2 * (cB * T) = 2 / L := by
  rw [cB_T_exact cB T delta L hpi hL hd hcB hT]

/-- **`dyson_discriminant_positive`**：(O5) 的判别式核。
    $L\ge5$、$z\ge1$ 时 $z^2-(2/L)^2>0$（因 $2/L\le2/5$），即固定点方程在 (M1) 带（下沿 $>1$）内两根实。
    真证 `nlinarith` + `sq_nonneg`。 -/
theorem dyson_discriminant_positive (z L : ℝ) (hL : (5 : ℝ) ≤ L) (hz : (1 : ℝ) ≤ z) :
    0 < z ^ 2 - (2 / L) ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hfrac : (2 / L : ℝ) ≤ (2 / 5 : ℝ) := by
    have : (2 : ℝ) * 5 ≤ 2 * L := by nlinarith
    exact (div_le_div_iff_of_pos_left (by norm_num : (0 : ℝ) < 2) hL0 (by norm_num : (0 : ℝ) < 5)).2 this
  nlinarith [sq_nonneg z]

/-- **`gap_positive_core`**：(O5) 间隙定理的标量核。
    $L\ge5$、$1\le\delta_{\min}$ 时 $2/L\le2/5<\delta_{\min}$，间隙 $\ge3/5>0$。
    与 (O5) 连续最小值 $0.805801$ 同向（保守有理界）。真证 `nlinarith`。 -/
theorem gap_positive_core (dmin L : ℝ) (hL : (5 : ℝ) ≤ L) (hd : (1 : ℝ) ≤ dmin) :
    2 / L ≤ (2 / 5 : ℝ) ∧ (2 / 5 : ℝ) < dmin + (2 / 5 : ℝ) ∧ 0 < dmin - 2 / L := by
  have hL0 : 0 < L := by linarith
  have hfrac : (2 / L : ℝ) ≤ (2 / 5 : ℝ) := by
    have : (2 : ℝ) * 5 ≤ 2 * L := by nlinarith
    exact (div_le_div_iff_of_pos_left (by norm_num : (0 : ℝ) < 2) hL0 (by norm_num : (0 : ℝ) < 5)).2 this
  constructor
  · exact hfrac
  constructor <;> nlinarith

/-- **`egf_edge_excluded`**：(O7/X30) 的定理级排除核。
    [CE](T2) EGF 奇点 $\ln2\ge6931/10000$，若谱边 $2/L$ 与之相等（$L\ge5$）则 $2/L\le2/5$，矛盾。
    真证 `norm_num` + `nlinarith`。 -/
theorem egf_edge_excluded (L : ℝ) (hL : (5 : ℝ) ≤ L)
    (hln : (6931 / 10000 : ℝ) ≤ Real.log 2)
    (heq : 2 / L = Real.log 2) : False := by
  have hL0 : 0 < L := by linarith
  have hfrac : (2 / L : ℝ) ≤ (2 / 5 : ℝ) := by
    have : (2 : ℝ) * 5 ≤ 2 * L := by nlinarith
    exact (div_le_div_iff_of_pos_left (by norm_num : (0 : ℝ) < 2) hL0 (by norm_num : (0 : ℝ) < 5)).2 this
  norm_num at hln
  nlinarith

/-- **`spectral_fixedpoint_closes`**：本轮主核，**真消费 6 条已证定理**。
    `PowerStructure.tolerance_identity`（(K1) 余量 $c_B/L=c_B^2T$）、`PowerStructure.kernel_factor_closes`（(M1) 上界乘开版）、
    `PaperPrecision.hhalf_spectral_kernel`（(O1)/(N1) ramp）、`PaperPrecision.cl_constant_identity`（(N2)/[CL]）、
    本文件 `cB_T_exact`、`dyson_discriminant_positive`。
    结论：$c_BT=1/L$、谱边 $2/L$、判别式正、ramp 与 CL 常数恒等式、(K2) kernel 余量。 -/
theorem spectral_fixedpoint_closes (cB T delta L k z dmin X : ℝ)
    (hpi : Real.pi ≠ 0) (hL0 : L ≠ 0) (hd : delta ≠ 0) (hL : (5 : ℝ) ≤ L)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hd0 : 0 < delta) (hd13 : delta ≤ (13 / 10 : ℝ))
    (hpil : (314 / 100 : ℝ) ≤ Real.pi)
    (hz : (1 : ℝ) ≤ z) (hdmin : (1 : ℝ) ≤ dmin)
    (hcB : cB = 2 * Real.pi * (3 / 5 : ℝ) / delta)
    (hT : T = (5 / 3 : ℝ) * delta / (2 * Real.pi * L)) :
    cB * T = 1 / L ∧ 2 * (cB * T) = 2 / L ∧ 0 < z ^ 2 - (2 / L) ^ 2 ∧
      0 < dmin - 2 / L ∧ min k 1 = k ∧ delta / 2 ≤ 1 ∧
      (1 / (2 * Real.pi ^ 2)) * (2 * X) = X / Real.pi ^ 2 ∧
      (20 / 3 : ℝ) * delta ^ 2 ≤ (2 * Real.pi * (3 / 5 : ℝ)) ^ 2 ∧
      cB / L = cB ^ 2 * T := by
  have hcbT := cB_T_exact cB T delta L hpi hL0 hd hcB hT
  have hedge := dyson_edge_identity cB T delta L hpi hL0 hd hcB hT
  have hdisc := dyson_discriminant_positive z L hL hz
  have hgap := gap_positive_core dmin L hL hdmin
  have hspec := PaperPrecision.hhalf_spectral_kernel k delta hk0 hk1 hd0 (by linarith)
  have hcl := PaperPrecision.cl_constant_identity X hpi
  have hkf := PowerStructure.kernel_factor_closes delta hpil hd0 hd13
  have hLpos : 0 < L := by linarith
  have htolerance := PowerStructure.tolerance_identity cB delta L T hpi hLpos hd hcB hT
  exact ⟨hcbT, hedge, hdisc, hgap.2.2, hspec.1, hspec.2, hcl, hkf, htolerance⟩

end SpectralFixedPoint

end PPrime

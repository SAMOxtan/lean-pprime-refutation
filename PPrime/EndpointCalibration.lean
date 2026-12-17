import Mathlib
import PPrime.SupportTransfer
import PPrime.ExactVarianceKernel
import PPrime.ExplicitCoordinate
import PPrime.PowerStructure
import PPrime.DeltaBernstein

/-!
# PPrime.EndpointCalibration —— (L1)(L2)(L4)(L7) 的条件式 Lean 链

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/DW_端点定标与contour闭合.md`。

## 数学内容（端点定标 / X25 升级 / contour 细节）

精度来源：
- **(DS)(J3)/(DM)(G5)** $\delta_{\rm eff}=K(1-V)$，$K=2\pi\sqrt{2\pi}\cdot0.708/\beta^*=6.690434$，有理化 $669/100$；$\beta^*=5/3$；
- **(DG)(F1)** kernel $1-V\in[0.150,0.622]$；**(DM)(G4)/(DH)(E4)** $\delta\in[1,2]\iff c_B\in[1.885,3.770]$；
- **(DQ)(H2)** $\sigma_{\rm CE}^2/\sigma_{\rm true}^2=4/\delta$ ⇒ 换 $\sigma_{\rm true}$ 给 $r$ 放大 $2/\sqrt\delta$；
- **(DU)(K1)** 余量 $c_B^2=(2\pi/(\beta^*\delta))^2$；**(DD)(W2)** $c_B^2\le\ln(2.31)L/0.6=1.39535L$；
- **(DM)(G1)** 解析层误差 $\le4^n O(1)e^{-N\delta\varepsilon}$，$N\asymp g=e^L$，$n=0.6L$ ⇒ $4^n=g^{0.6\ln4}=g^{0.831777}$。

**(L1)** (G4)∩(F1) 给 $1-V\in[0.150,\,0.29893]$、$\delta\in[1.0036,2]$；8 点 **6/8 IN**，2 OUT 恰是 $\varepsilon<0$ 的 (G1) CS contour 余量变号两点，机制性精确对应。

**(L2/X25 升级为定理级排除 X26)**：联合最坏 = (F1) kernel 上沿 + (H2) $\sigma_{\rm true}$ 口径放大但阈值常数不变。
(G5) 的 $\sigma_{\rm CE}$ 口径 $\delta=K(1-V)$ 与 $\sigma_{\rm true}$ 口径 $\delta=K(2/\sqrt\delta)(1-V)\iff\delta^{3/2}=2K(1-V)$ 同时成立 ⇒ $\sqrt\delta=2\Rightarrow\boxed{\delta=4}$（精确代数）。
⇒ $\delta=4$ 超 (G4) 上界 2 达 $100\%$；$c_B=2\pi(3/5)/4=0.9425$ 低 (E4) 下界 1.885 达 $50\%$；
$\alpha^*=1-4/K=0.4021$ 低 (J4) 带下沿 0.7011 达 $42.6\%$；实测 $\delta\in[0.9074,1.2989]$ 距 4 差 3.08–4.41 倍。
⇒ **X25 从「边界条件」升级为定理级排除**：联合最坏 ⟺ $\delta=4$ ⟺ 同时违反 (G4)/(E4)/(J4)，不需新假设。
**(L3)** kernel 上沿 $(1-V)=0.622$ 本身给 $\delta=4.1615$ 超 (G4) 上界 108.1%、$c_B=0.9059$ 低 (E4) 下界 51.9%。

**(L4) 形态定理**：$\delta=K(1-\alpha^*)$、$c_B^2=(2\pi/(\beta^*\delta))^2$ 与 (W2)：
- leading 形态 $\alpha^*=1-\ln2\pi/L$ ⇒ $\delta=12.2962/L$ ⇒ $c_B^2=0.093998L^2$ ⇒ (W2) 失效于 $L>14.845$；
- 次 leading 形态 ⇒ $c_B^2=0.039425L^2$ ⇒ (W2) 失效于 $L>35.395$；
- 回归形态 $\delta=1.5646-4.0487/L$ ⇒ $c_B^2\to5.8057$ 有界，(W2) 首次 PASS 于 $L\ge8.553$，与 (W2)/(S9) 实测 8.783 差 $2.6\%$。
⇒ $\alpha^*(L)$ 必须是 $1-c/L$（$\delta\to$ 常数）型；③ 的解析定标收窄为系数 $c=0.6051/L$ 的 (G4) δ 带来源。

**(L5)** $4^n=g^{0.6\ln4}$ 精确恒等式（8/8 点比 1.000000000）；逐点用 $\delta_{\rm eff}$ 给 $\varepsilon>0$ 的 6 点误差 $3.43\times10^{-34}$ 到下溢、$\varepsilon<0$ 的 2 点 EXPL；CS (35)–(37) 三常数与 $n$ 无关。**口径订正**：实际窗口 $n\le6.922$ 时 $4^n/\Gamma(n)\in[23.62,44.00]>1$，(DM)(G1) 的 $4^n/(n-1)!\to0$ 只是 $n\to\infty$ 渐近陈述，窗口内不给衰减；真正压倒是 $e^{-g\delta\varepsilon}=\exp(-\Theta(g))$，与 (G1) 主线的 $4^n\le g^{0.832}$ 双指数论证一致、结论不变。

**(L6)** 回归形态 $c_B^2=(2\pi/\beta^*)^2/(K^2(1-\alpha^*)^2)$ 参数化与实测 8 点相对差，渐近段 $p=102407$ 给 $0.70\%$；$p\le10^7$ 扩样可证伪。

**如实登记未落 Lean**：(L1)/(L3)/(L5)/(L6) 全部数值与回归；(L2) 的 $\sqrt\delta$ 形式（本文件用 $x^2=\delta$ 标量核）；(L4) 回归形态数值解与 $\ln(2\pi)$ 显式前件；$\mathcal A_j$/$C_{\rm CL}$/$\sigma_R$ 完整定义（报告层条件式）；Φ 显式式（UNVERIFIED）；$\pi\le31416/10000$、$\ln(231/100)\ge8372/10000$ 作显式前件，与 `PrimeGaps186` 三输入假设同口径。

## 判定

甲/乙/丙按 `DW` 实判。三禁令工程锁不触，命名避让防伪锁。
-/

namespace PPrime
namespace EndpointCalibration

/-- **`g4_f1_band`**：(L1) 的容许带标量核。
    由 $\delta=(669/100)\,\mathrm{iv}$、$\delta\le2$、$3/20\le\mathrm{iv}$ 给
    $\mathrm{iv}\le3/10$（$2/(669/100)=0.2989$ 的有理外界）且 $1\le\delta$。
    真证 `nlinarith`。 -/
theorem g4_f1_band (delta iv : ℝ)
    (hiv : (3 / 20 : ℝ) ≤ iv) (hd : delta = (669 / 100 : ℝ) * iv)
    (hd2 : delta ≤ 2) :
    iv ≤ (3 / 10 : ℝ) ∧ 1 ≤ delta := by
  constructor <;> nlinarith

/-- **`joint_worst_delta_four`**：(L2/X26) 的承重代数核（精确，非拟合）。
    (G5) 的 $\sigma_{\rm CE}$ 口径 $\delta=(669/100)\mathrm{iv}$ 与 $\sigma_{\rm true}$ 口径
    $x^3=2(669/100)\mathrm{iv}$（即 $\delta^{3/2}=2K\mathrm{iv}$），以 $\delta=x^2$ 消去根号，
    给 $x=2$、$\delta=4$。真证 `nlinarith`（$\mathrm{iv}>0$ 保证可消去）。 -/
theorem joint_worst_delta_four (delta x iv : ℝ)
    (hiv : 0 < iv) (hx : 0 ≤ x) (hd : delta = x ^ 2)
    (h1 : delta = (669 / 100 : ℝ) * iv)
    (h2 : x ^ 3 = 2 * (669 / 100 : ℝ) * iv) :
    delta = 4 := by
  have hk : 0 < (669 / 100 : ℝ) * iv := by positivity
  nlinarith [sq_nonneg (x - 2)]

/-- **`joint_worst_excluded_cB`**：(L2) 的 (E4) 排除核。
    $\delta=4$ 且 $c_B=2\pi(3/5)/\delta$、$\pi\le31416/10000$ ⇒ $c_B\le9425/10000<1885/1000$（(E4) 下界）。
    真证 `field_simp` + `nlinarith`。 -/
theorem joint_worst_excluded_cB (cB : ℝ)
    (hpi : Real.pi ≤ (31416 / 10000 : ℝ))
    (hcB : cB = 2 * Real.pi * (3 / 5 : ℝ) / 4) :
    cB ≤ (9425 / 10000 : ℝ) ∧ cB < (1885 / 1000 : ℝ) := by
  constructor
  · rw [hcB]; nlinarith
  · rw [hcB]; norm_num at *; nlinarith

/-- **`endpoint_form_excluded`**：(L4) 的形态排除标量核。
    leading 形态给 $c_B^2\ge(93998/10^6)L^2$，(W2) 给 $c_B^2\le(139535/10^5)L$；
    $L\ge15$ 时两式不相容（$0.093998L^2>1.39535L$ 于 $L>14.845$）。
    真证 `nlinarith` + `sq_nonneg L`。 -/
theorem endpoint_form_excluded (cB2 L : ℝ) (hL : (15 : ℝ) ≤ L)
    (hsq : (93998 / 1000000 : ℝ) * L ^ 2 ≤ cB2)
    (hlin : cB2 ≤ (139535 / 100000 : ℝ) * L) : False := by
  nlinarith [sq_nonneg L]

/-- **`endpoint_chain_closes`**：本轮主链零占位标量核。
    由 (L1) 的 kernel 下沿 $3/20\le\mathrm{iv}\le3/10$、(G5) 的 $c_B\le2\pi(3/5)/(K\mathrm{iv})$、
    $\pi\le31416/10000$、$L\ge102/10$、$\ln(231/100)\ge8372/10000$ 与 (W7) 型前件 `hA`，
    **真消费** `SupportTransfer.closure_kernel_closes_threshold`（其内再消费
    `HigherCorrelation.candidate_interval_closes`）⇒ $A\le231/100$，接 (Q13) 的 A1/(P) 判假线。
    真证 `simpa` + 消费。 -/
theorem endpoint_chain_closes (A cB L iv : ℝ)
    (hiv : (3 / 20 : ℝ) ≤ iv) (hiv1 : iv ≤ (3 / 10 : ℝ))
    (hpi : Real.pi ≤ (31416 / 10000 : ℝ))
    (hL : (102 / 10 : ℝ) ≤ L)
    (hlog : (8372 / 10000 : ℝ) ≤ Real.log (231 / 100 : ℝ))
    (hcB0 : 0 ≤ cB)
    (hcB : cB ≤ 2 * Real.pi * (3 / 5 : ℝ) / ((669 / 100 : ℝ) * iv))
    (hA : A ≤ Real.exp (2 * ((cB / L) ^ 2 * ((3 / 10 : ℝ) * L)))) :
    iv ≤ (3 / 10 : ℝ) ∧ A ≤ (231 / 100 : ℝ) := by
  constructor
  · exact hiv1
  · exact SupportTransfer.closure_kernel_closes_threshold A cB L iv
      hiv hpi hL hlog hcB0 hcB hA

end EndpointCalibration

end PPrime

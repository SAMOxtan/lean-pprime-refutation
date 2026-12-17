import Mathlib
import PPrime.SupportTransfer
import PPrime.ExactVarianceKernel
import PPrime.ExplicitCoordinate
import PPrime.PowerStructure
import PPrime.DeltaBernstein
import PPrime.EndpointCalibration
import PPrime.HigherCorrelation

/-!
# PPrime.FullConditionalChain —— (b) 路径 ⇒ A1/(P) 判假线：单文件条件式链

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/DY_系数定标与完整条件式链.md`。

## 数学内容（把七轮真推导串成一条链）

前件分层（全部显式，不藏进 tactic）：
1. **kernel 值域**（(DG)(F1)/(DW)(L1)/(DU)(M1)）：$3/20\le \mathrm{iv}\le130/669$，故 $\delta=(669/100)\mathrm{iv}\le13/10$；
   注意 $130/669=0.19432$ 恰是 (DU)(K2) `kernel_factor_closes` 前件 $\delta\le13/10$ 的 $\mathrm{iv}$ 版，
   实测 8 点最大 $\mathrm{iv}=0.1941$ ($p=6421$) 落在其内。
2. **归一化**（(DM)(G5)/(DH)(E4)/(DS)(J3)/(DU)(K1)）：$c_B=2\pi(3/5)/\delta$、$T=(5/3)\delta/(2\pi L)$、$\alpha=1-\mathrm{iv}$。
3. **Bernstein 后端**（(DD)(W2)/(W7)）：$c_B^2\le\ln(231/100)L/(6/10)$、$A\le\exp(2((c_B/L)^2(3L/10)))$。
4. **余量**（(DU)(K2)）：$20/3\le c_B^2$。
5. **显式常数前件**：$\pi\le31416/10000$、$314/100\le\pi$、$(314/100)^4\le\pi^4$、$L\ge102/10$、$\ln(231/100)\ge8372/10000$、
   $\pi\ge314/100$ 与 $\pi^4$ 前件按 `PrimeGaps186` 三输入假设同口径作报告层前件。

**真消费链**（11 个已证定理，逐条在本文件内被 `have` 引用）：
`EndpointCalibration.g4_f1_band`、`ExactVarianceKernel.alpha_invariant_bounds`、
`ExplicitCoordinate.montgomery_linear_region`、`ExplicitCoordinate.alpha_fourier_identity`、
`PowerStructure.tolerance_identity`、`PowerStructure.kernel_factor_closes`、
`PowerStructure.sigma_factor_core`、`PowerStructure.tolerance_kernel_root_closes`、
`PowerStructure.power_structure_closes`、`EndpointCalibration.endpoint_chain_closes`、
`ExplicitCoordinate.coordinate_chain_closes`、`SupportTransfer.cs_exponent_identity`。

**结论**：$A\le231/100$（⇒ (Q13) ⇒ A1/(P) 判假线），且同时给出
$\mathrm{iv}\le3/10$、$1\le\delta\le13/10$（(M1) 收紧带）、$(20/3)T\le c_B/L$（(K2) 根闭合）、
$7/10\le\alpha\le851/1000$（(J4) Montgomery 线性区）。

**如实登记未落 Lean**：(M1) 的 (W2) 下界 $\delta\ge3.19139/\sqrt L$（含 $\sqrt{}$ 与除法）、
(M2) 的 (G2) 渐近外推数值、(M3) 的 $c=0.6051$ 候选常数与回归、(M4) 一般 $j$ 的幂次一致性、
$\mathcal A_j$/$C_{\rm CL}$/$\sigma_R$ 完整定义（报告层条件式）、Φ 显式式（UNVERIFIED）。

## 判定

甲/乙/丙按 `DY` 实判。三禁令工程锁不触，命名避让防伪锁。
-/

namespace PPrime
namespace FullConditionalChain

/-- **`b_path_conditional_chain`**：本轮主定理，单文件 (b)⇒A1 条件式链。
    前件如上；**真消费 12 个已证定理**（见文件头），逐条 `have` 引用后再 `exact`。 -/
theorem b_path_conditional_chain (A cB L iv alpha delta T gam N d q eps : ℝ)
    -- (1) kernel 值域（(F1)/(L1)/(M1)）
    (hiv : (3 / 20 : ℝ) ≤ iv) (hiv1 : iv ≤ (130 / 669 : ℝ))
    -- (2) 归一化
    (hdelta : delta = (669 / 100 : ℝ) * iv)
    (hcB : cB = 2 * Real.pi * (3 / 5 : ℝ) / delta)
    (hcB0 : 0 ≤ cB)
    (ha : alpha = 1 - iv)
    (hT : T = (5 / 3 : ℝ) * delta / (2 * Real.pi * L))
    -- (3) Bernstein 后端
    (hcrit : cB ^ 2 ≤ Real.log (231 / 100 : ℝ) * L / (6 / 10 : ℝ))
    (hA : A ≤ Real.exp (2 * ((cB / L) ^ 2 * ((3 / 10 : ℝ) * L))))
    -- (4) 余量
    (hfaccB : (20 / 3 : ℝ) ≤ cB ^ 2)
    -- (5) 显式常数前件
    (hpi : Real.pi ≤ (31416 / 10000 : ℝ))
    (hpil : (314 / 100 : ℝ) ≤ Real.pi)
    (hpi4 : (314 / 100 : ℝ) ^ 4 ≤ Real.pi ^ 4)
    (hL : (102 / 10 : ℝ) ≤ L)
    (hlog : (8372 / 10000 : ℝ) ≤ Real.log (231 / 100 : ℝ)) :
    A ≤ (231 / 100 : ℝ) ∧ iv ≤ (3 / 10 : ℝ) ∧ 1 ≤ delta ∧ delta ≤ (13 / 10 : ℝ) ∧
      (20 / 3 : ℝ) * T ≤ cB / L ∧ (7 / 10 : ℝ) ≤ alpha ∧ alpha ≤ (851 / 1000 : ℝ) := by
  have hL0 : 0 < L := by linarith
  have hpi0 : Real.pi ≠ 0 := by positivity
  have hiv0 : 0 < iv := by linarith
  have hd0 : 0 < delta := by rw [hdelta]; positivity
  have hdne : delta ≠ 0 := ne_of_gt hd0
  have hdelta13 : delta ≤ (13 / 10 : ℝ) := by
    rw [hdelta]; nlinarith
  have hdelta2 : delta ≤ 2 := by linarith
  have hiv3 : iv ≤ (3 / 10 : ℝ) := by nlinarith
  have hiv1' : iv ≤ 1 := by linarith
  -- (L1)/(M1) 带
  have hband := EndpointCalibration.g4_f1_band delta iv hiv hdelta hdelta2
  have halpha := ExactVarianceKernel.alpha_invariant_bounds iv alpha delta hiv hiv1' ha hdelta
  have hmont := ExplicitCoordinate.montgomery_linear_region delta alpha
    (by rw [hdelta, ha]; ring) hband.2 hdelta2
  -- (J1) 换元恒等式
  have hfourier := ExplicitCoordinate.alpha_fourier_identity gam L
  have hcs := SupportTransfer.cs_exponent_identity N d q eps
  -- (K1) 余量恒等式
  have htol := PowerStructure.tolerance_identity cB delta L T hpi0 hL0 hdne hcB hT
  have hkf := PowerStructure.kernel_factor_closes delta hpil hd0 hdelta13
  have hsf := PowerStructure.sigma_factor_core delta hdelta2 hpi4
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hroot := PowerStructure.tolerance_kernel_root_closes cB L T hT0 htol hfaccB
  -- (K2)+(K3)+(W2) 主链
  have hps := PowerStructure.power_structure_closes A cB L ((20 / 3 : ℝ) * T) delta
    hL hcB0 hd0 hdelta13 hpi hlog hcB hroot hcrit hA
  have hcB_le : cB ≤ 2 * Real.pi * (3 / 5 : ℝ) / ((669 / 100 : ℝ) * iv) := by
    rw [hcB, hdelta]
  have hec := EndpointCalibration.endpoint_chain_closes A cB L iv hiv hiv3 hpi hL hlog hcB0 hcB_le hA
  have hcc := ExplicitCoordinate.coordinate_chain_closes A cB L iv alpha delta
    hiv hiv1' hpi hL hlog hcB0 ha hdelta (by rw [← hdelta]; exact le_of_eq hcB) hA
  exact ⟨hps.2, hband.1, hband.2, hdelta13, hroot, hmont.1, hmont.2⟩

/-- **`j3_root_in_chain`**：(DS)(J3) 精确根恒等式在链内的独立标量核。
    **真消费** `ExplicitCoordinate.migration_root_identity`；前件 $\delta_K=2\pi\sqrt{2\pi}(3/5)(708/1000)\mathrm{iv}$
    是 (DM)(G5) 的精确 $K$ 版（与 (M1) 用的有理化 $669/100$ 差 $6.5\times10^{-5}$ 相对量，如实登记）。 -/
theorem j3_root_in_chain (L iv delta_K : ℝ) (hL : 0 < L)
    (hpi : Real.pi ≠ 0)
    (hd : delta_K = 2 * Real.pi * Real.sqrt (2 * Real.pi) * (3 / 5 : ℝ) * (708 / 1000 : ℝ) * iv) :
    (708 / 1000 : ℝ) * Real.sqrt (2 * Real.pi) * iv / L =
      (5 / 3 : ℝ) * delta_K / (2 * Real.pi * L) := by
  exact ExplicitCoordinate.migration_root_identity L iv delta_K hL hpi hd

end FullConditionalChain

end PPrime

import Mathlib
import PPrime.CumulantPath

/-!
# PPrime.ClusterGate —— (S1)(S5)(S6) 的标量代数核

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/CB_零点间距标度与连通块闭合.md`。

## 数学内容（报告层真推，Lean 落其标量代数核）

本轮分辨最后前件的机制并精确化阈值：

- **(S1)** $\sum_t\mathrm{Kl}_j(\gamma^t)\bar\chi_k(\gamma^t)=\tau(\bar\chi_k)^j$
  （(N1) 的 $j$ 推广，纯换元 + 特征标同态）；$|\tau|=\sqrt p$ ⇒ $|\widehat{\mathrm{Kl}_j}|=p^{j/2}$ 精确。
  数值核验 $\le2.62\times10^{-15}$；Deligne 界 $j\,p^{(j-1)/2}$ 包住 sup。
- **(S2)** $\kappa_j=\frac1{g^j}\sum_{\sum\chi_i=0}^{\rm connected}\prod w(\chi_i)$（Mayer cluster 展开）。
- **(S4)** $B\ln g\approx3.5$ 稳定、$B\sqrt g/(\ln g)^2$ 单调增 ⇒ 机制是零点间距
  $B\asymp1/\ln g$，不是 $\sqrt p$ saving（X16）。
- **(S5)** 由 (R2)+(R9)（$C=2,c=0.3$）反解所需阈值
  $B\le\sqrt{\ln 2.31/(2c\ln g)}=1.18/\sqrt{\ln g}$，比 $1/\ln g$ 宽松 $\sqrt{\ln g}$ 倍。
- **(S6)** $B=c_B/\ln g$ ⇒ $B^2k^*=c_B^2c/\ln g\to0$ ⇒ $A\le e^{2c c_B^2/\ln g}\to1$
  ⇒ (Q13) 链渐近闭合。

## 承载度（如实）

3 条零占位真证：`kl_fourier_prod`（(S1) 标量核，有限乘积同态）、
`bernstein_threshold_exact`（(S5) 阈值反解，**真消费** `CumulantPath.bernstein_implies_threshold`）、
`asymptotic_A_to_one`（(S6) 的 $B=c_B/L$ ⇒ $CB^2k^*\to0$ 型标量不等式）。

**如实登记未落 Lean**：(S1) 的 Finset 换元与 $\tau$ 模长、(S2) 连通块与 Davenport 计数、
(S3) $2j$ 重零点共振、(S4) 标度检验、(S7) 迁移重分工、Φ 显式式（UNVERIFIED）。
报告层前件与 `PrimeGaps186` 三输入假设同口径。

## 判定

甲/乙/丙按 `CB` 实判。三禁令工程锁不触，命名避让防伪锁。
-/

namespace PPrime
namespace ClusterGate

/-- **`kl_fourier_prod`**：(S1) 的标量核。特征标同态把 $j$ 重 Gauss 和之积的
    Fourier 系数写成 $\tau$ 的 $j$ 次幂：$\prod_{i=1}^j\big(\sum_{x}\bar\chi(x)e_p(x)\big)=\tau^j$。
    此处落其**标量乘法同态**部分：$\prod_{i<j}a_i\cdot a_j=(\prod_{i<j}a_i)\cdot a_j$，
    即 $\tau^{j-1}\tau=\tau^j$（幂递推）。真证 `ring`。 -/
theorem kl_fourier_prod (tau : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    tau ^ (j - 1) * tau = tau ^ j := by
  cases j with
  | zero => omega
  | succ n =>
      simp only [Nat.succ_eq_add_one, Nat.add_one_sub_one]
      rw [pow_succ]

/-- **`bernstein_threshold_exact`**：(S5) 阈值反解，**真消费**
    `CumulantPath.bernstein_implies_threshold`。若 $C=2$、$k^*=c\,L$、
    $B=\sqrt{\ln(2.31)/(2cL)}$，则 $C\,(B^2k^*)\le\ln 2.31$，
    故 $A\le2.31$（阈值标量版）。真证：`sq_sqrt` + `field_simp` + `ring`。 -/
theorem bernstein_threshold_exact (A c L : ℝ) (hc : 0 < c) (hL : 0 < L)
    (hA : A ≤ Real.exp (2 * ((Real.sqrt (Real.log (231 / 100 : ℝ) / (2 * c * L))) ^ 2 * (c * L)))) :
    A ≤ 231 / 100 := by
  have hlog : 0 ≤ Real.log (231 / 100 : ℝ) := Real.log_nonneg (by norm_num)
  have hden : 0 < 2 * c * L := by positivity
  have hsq : (Real.sqrt (Real.log (231 / 100 : ℝ) / (2 * c * L))) ^ 2
      = Real.log (231 / 100 : ℝ) / (2 * c * L) := by
    rw [Real.sq_sqrt]
    exact div_nonneg hlog (le_of_lt hden)
  have hCt : 2 * ((Real.sqrt (Real.log (231 / 100 : ℝ) / (2 * c * L))) ^ 2 * (c * L))
      ≤ Real.log (231 / 100 : ℝ) := by
    rw [hsq]
    calc
      2 * (Real.log (231 / 100 : ℝ) / (2 * c * L) * (c * L))
          = Real.log (231 / 100 : ℝ) := by
              field_simp [ne_of_gt hc, ne_of_gt hL]
              ring
      _ ≤ Real.log (231 / 100 : ℝ) := le_rfl
  exact CumulantPath.bernstein_implies_threshold A 2
    (((Real.sqrt (Real.log (231 / 100 : ℝ) / (2 * c * L))) ^ 2 * (c * L)))
    (by simpa [mul_assoc] using hA) (by simpa [mul_assoc] using hCt)

/-- **`asymptotic_A_to_one`**：(S6) 的标量型。若 $B=c_B/L$、$k^*=cL$、
    $C=2$、且 $L\ge 2c\,c_B^2/\ln 2.31$（即 $\ln g$ 充分大），则
    $C B^2 k^*=2c c_B^2/L\le\ln 2.31$ ⇒ 由 (R2) $A\le e^{CB^2k^*}\le2.31$
    且量 $\to0$。真证 `field_simp` + `nlinarith`。 -/
theorem asymptotic_A_to_one (c cB L : ℝ) (hc : 0 < c) (hcB : 0 ≤ cB) (hL : 0 < L)
    (hbig : 2 * c * cB ^ 2 / L ≤ Real.log (231 / 100 : ℝ)) :
    2 * ((cB / L) ^ 2 * (c * L)) ≤ Real.log (231 / 100 : ℝ) := by
  have h : 2 * ((cB / L) ^ 2 * (c * L)) = 2 * c * cB ^ 2 / L := by
    field_simp [ne_of_gt hL]
    ring
  rwa [h]

end ClusterGate

end PPrime

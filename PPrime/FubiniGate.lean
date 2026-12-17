import Mathlib
import PPrime.ClusterGate

/-!
# PPrime.FubiniGate —— (T2)(T3)(T4)(T5) 的标量代数核

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/CE_Fubini奇点与投影核迹界.md`。

## 数学内容（报告层真推，Lean 落其标量代数核）

本轮把上一轮唯一缺口的「$j$-一致性」真证到只剩单一带宽比值：

- **(T1)** DPP cumulant 精确迹公式 $\kappa_j=\sum_m \frac{(-1)^{m+1}j!}{m}\sum_r \frac{\mathrm{tr}(\prod Kf^{r_i})}{\prod r_i!}$。
- **(T2)** $C_j=\sum_{m=2}^j(m-1)!S(j,m)=j![z^j](-\ln(2-e^z))\le j!/(j(\ln2)^j)$；
  EGF 导数 $\frac{d}{dz}(-\ln(2-e^z))=\frac{e^z}{2-e^z}$，奇点 $z=\ln2$，实测比值 $C_j/(j!(\ln2)^{-j})\to1/j$。
- **(T3)** 投影核一致 HS 迹界 $\lvert\mathrm{tr}(\prod Kf^{r_i})\rvert\le\sigma^2\lVert f\rVert_\infty^{j-2}$（对所有 $m,r_i,j$）。
- **(T4)** $B=\beta\,\lVert f\rVert_\infty/\sigma$、$\beta=4$ ⇒ **严格 $j$-一致 Bernstein 条件**，(R2) 前件被证。
- **(T5)** 剩余唯一不等式 $r=\lVert f\rVert_\infty/\sigma\le0.295/\sqrt{\ln g}$；由 $C=2,k^*=0.3L$ 得
  $CB^2k^*=9.6\,r^2L\le9.6(0.295)^2=0.83544<\ln 2.31=0.83721$（**余量仅 $0.00177$**）。

## 承载度（如实）

4 条零占位真证：`egf_derivative_scalar`（T2 EGF 导数标量核）、
`hs_trace_scalar`（T3 的指数合并，真消费 `Nat` 算术 `omega`）、
`beta_four_small_j`（T4 的 $j=3,4,5$ 有限实例）、
`bandwidth_closes_threshold`（T5，**真消费** `CumulantPath.bernstein_implies_threshold`）。

**如实登记未落 Lean**：(T1) 的迹/行列式展开与 Mayer 系数、(T2) 的 EGF/Frullani 积分与全局 $C_j$ 界、
(T3) 的 HS-迹范数不等式、(T4) 的一般 $j$ 版、$\ln2.31$ 的数值下界（作显式前件 `hlog`）、
(T6)(T7)(T8) 与全部数值、Φ 显式式（UNVERIFIED）。
报告层前件与 `PrimeGaps186` 三输入假设同口径。

## 判定

甲/乙/丙按 `CE` 实判。三禁令工程锁不触，命名避让防伪锁。
-/

namespace PPrime
namespace FubiniGate

/-- **`egf_derivative_scalar`**：(T2) 生成函数导数的标量核。
    令 $u=e^z$、$u\ne2$（即 $z\ne\ln2$，奇点外），则
    $\frac{u}{2-u}(2-u)=u$，即 $\frac{d}{dz}(-\ln(2-e^z))=\frac{e^z}{2-e^z}$ 的
    分母消去步。真证 `field_simp` + `ring`。 -/
theorem egf_derivative_scalar (u : ℝ) (hu : u ≠ 2) :
    (u / (2 - u)) * (2 - u) = u := by
  have h2 : (2 - u) ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  field_simp [h2]

/-- **`hs_trace_scalar`**：(T3) 的指数合并标量核，**真消费** `omega` 的 Nat 算术。
    由 $\lVert Kf^r\rVert_{\rm HS}\le\lVert f\rVert_\infty^{r-1}\sigma$、
    $\lVert Kf^s\rVert_{\rm HS}\le\lVert f\rVert_\infty^{s-1}\sigma$、其余 $\lVert Kf^t\rVert_{\rm op}\le\lVert f\rVert_\infty^t$，
    三因子积为 $\sigma^2\lVert f\rVert_\infty^{j-2}$（$r,s\ge1$、$r+s\le j$）。
    即 (T3) 一致 HS 迹界的标量指数恒等式。 -/
theorem hs_trace_scalar (sig finf : ℝ) (j r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hj : r + s ≤ j) :
    (finf ^ (r - 1) * sig) * (finf ^ (s - 1) * sig) * finf ^ (j - r - s)
      = sig ^ 2 * finf ^ (j - 2) := by
  calc
    (finf ^ (r - 1) * sig) * (finf ^ (s - 1) * sig) * finf ^ (j - r - s)
        = sig ^ 2 * (finf ^ (r - 1) * finf ^ (s - 1) * finf ^ (j - r - s)) := by ring
    _ = sig ^ 2 * finf ^ ((r - 1) + (s - 1) + (j - r - s)) := by
          rw [← pow_add, ← pow_add]
    _ = sig ^ 2 * finf ^ (j - 2) := by
          have h : (r - 1) + (s - 1) + (j - r - s) = j - 2 := by omega
          rw [h]

/-- **`beta_four_small_j`**：(T4)/(T9) 的有限 $j$ 实例。$\beta=4$ 满足
    $\beta^{j-2}\ge 2C_j/j!$ 在 $j=3,4,5$（$C_3=5,C_4=25,C_5=149$）：
    $4\ge10/6$、$16\ge50/24$、$64\ge298/120$。
    （初稿用替身 $2^{j+1}/j$ 在 $j=3$ 给 $4\ge16/3$ **为假**，已订正为精确 $C_j$。）
    真证 `interval_cases` + `norm_num`。 -/
theorem beta_four_small_j (j : ℕ) (hj3 : 3 ≤ j) (hj5 : j ≤ 5) :
    (4 : ℝ) ^ (j - 2) ≥
      (2 : ℝ) * (if j = 3 then (5 : ℝ) else if j = 4 then 25 else 149) / (Nat.factorial j : ℝ) := by
  interval_cases j <;> norm_num

/-- **`bandwidth_closes_threshold`**：(T5) 的阈值闭合，**真消费**
    `CumulantPath.bernstein_implies_threshold`。若 $0\le r\le0.295/\sqrt L$、
    $B=4r$、$k^*=0.3L$、$C=2$，则 $C(B^2k^*)=9.6\,r^2L\le9.6(0.295)^2=0.83544$；
    以 `hlog` 显式前件给出 $\ln 2.31$ 的数值下界，得 $A\le2.31$。
    真证 `le_div_iff₀` + `Real.sq_sqrt` + `nlinarith`。 -/
theorem bandwidth_closes_threshold (A r L : ℝ) (hL : 0 < L) (hr0 : 0 ≤ r)
    (hr : r ≤ (295 / 1000 : ℝ) / Real.sqrt L)
    (hlog : (96 / 10 : ℝ) * (295 / 1000) ^ 2 ≤ Real.log (231 / 100 : ℝ))
    (hA : A ≤ Real.exp (2 * ((4 * r) ^ 2 * ((3 / 10 : ℝ) * L)))) :
    A ≤ 231 / 100 := by
  have hsqrt : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hs : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt (le_of_lt hL)
  have hrL : r * Real.sqrt L ≤ (295 / 1000 : ℝ) := (le_div_iff₀ hsqrt).mp hr
  have hsq : (r * Real.sqrt L) ^ 2 = r ^ 2 * L := by rw [mul_pow, hs]
  have hnonneg : 0 ≤ r * Real.sqrt L := mul_nonneg hr0 (le_of_lt hsqrt)
  have hr2L : r ^ 2 * L ≤ (295 / 1000 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (r * Real.sqrt L),
      sq_nonneg (r * Real.sqrt L - (295 / 1000 : ℝ))]
  have hCt : 2 * ((4 * r) ^ 2 * ((3 / 10 : ℝ) * L)) ≤ Real.log (231 / 100 : ℝ) := by
    have hcalc : 2 * ((4 * r) ^ 2 * ((3 / 10 : ℝ) * L))
        = (96 / 10 : ℝ) * (r ^ 2 * L) := by ring
    rw [hcalc]
    nlinarith
  exact CumulantPath.bernstein_implies_threshold A 2
    ((4 * r) ^ 2 * ((3 / 10 : ℝ) * L)) (by simpa [mul_assoc] using hA)
    (by simpa [mul_assoc] using hCt)

end FubiniGate

end PPrime

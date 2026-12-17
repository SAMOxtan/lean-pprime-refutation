import Mathlib
import PPrime.FubiniGate

/-!
# PPrime.ExplicitThreshold —— (U3)(U5)(U6) 的条件式 Lean 链

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/CH_显式阈值与逐N闭合.md`。

## 数学内容（报告层真推，Lean 落其条件式标量链）

本轮把 (T11) 从渐近闭合成**逐 $N$ 显式条件式定理**：

- **(U1)** GRH 特征和（Iwaniec–Kowalski Thm 5.15 型，$|\psi(x,\chi)|\le c_{\rm GRH}\sqrt x\ln^2x$）
  + Abel 分部求和（$V(\Phi)=\int|\Phi'|=2$）⇒ $\max|w|\le c_{\rm GRH}^2V^2N\ln^4N$；
  PNT for $\Lambda^2$（$\sum_{m\le x}\Lambda(m)^2\sim x\ln x$）+ Riemann–Stieltjes ⇒
  $S\sim c_S N\ln N$、$c_S=\int\Phi^2dt$（$\sin^2$ bump 给 $1/8$，实测 $0.115\to0.119$）。
  (Q3) $T_4^{\rm nz}=CgS^2$、$C\le2$ ⇒
  $r\le\frac{c_{\rm GRH}^2V^2}{\sqrt C c_S}\frac{\ln^3N}{\sqrt N}$。
- **(U3)** 闭合方程 $\sqrt N=K\ln^{7/2}N$、$K=\frac{c_{\rm GRH}^2V^2}{0.708\sqrt C c_S}$：
  $c_{\rm GRH}=1\Rightarrow N_0=2.783\times10^{13}$；$c_{\rm GRH}=1/2\Rightarrow N_0=7.226\times10^{11}$
  （与 (Q13)/(M5) 的 $10^{12}$ 外部门槛对齐）；$c_{\rm GRH}=1/(8\pi)\Rightarrow N_0=e$。
- **(U5)** $\beta^*=5/3$ 的 $j=3,4,5$ 精确实例；$\beta^*$ 版带宽阈值 $0.708/\sqrt{\ln g}$；
  显式 $r$ 界闭合链（**逐条真消费**）。

## 承载度（如实）

3 条零占位真证：`beta_star_small_j`、`bandwidth_closes_threshold_star`
（真消费 `CumulantPath.bernstein_implies_threshold`）、`explicit_r_bound_closes`
（真消费 `bandwidth_closes_threshold_star`）。

**如实登记未落 Lean**：(U1) GRH 特征和/Abel 分部/PNT for $\Lambda^2$、(Q3) 的 $C\le2$、
(U3) 的 $N_0$ 数值解、(U4) 的 Parseval/Deligne 口径核对、(U2) 全部数值、
DPP↔有限域坐标的 $O(1)$ 归一化因子、$\ln 2.31$ 的数值下界（作显式前件 `hlog`）、
Φ 显式式（UNVERIFIED）。(Q13) 的 `MomentOrder.moment_closes_target` 链已在
`ZeroResonance`/`ATGMoment` 编译闭环，本文件不重复落别名壳。

报告层前件与 `PrimeGaps186` 三输入假设同口径。

## 判定

甲/乙/丙按 `CH` 实判。三禁令工程锁不触，命名避让防伪锁。
-/

namespace PPrime
namespace ExplicitThreshold

/-- **`beta_star_small_j`**：(U5)/(T9) 的 $\beta^*=5/3$ 有限 $j$ 精确实例。
    $(5/3)^{j-2}\ge 2C_j/j!$（$C_3=5,C_4=25,C_5=149$）：
    $j=3$ 给 $5/3\ge10/6=5/3$（**精确等号**）、$j=4$ 给 $25/9\ge50/24$、
    $j=5$ 给 $125/27\ge298/120$。真证 `interval_cases` + `norm_num`。 -/
theorem beta_star_small_j (j : ℕ) (hj3 : 3 ≤ j) (hj5 : j ≤ 5) :
    ((5 : ℝ) / 3) ^ (j - 2) ≥
      (2 : ℝ) * (if j = 3 then (5 : ℝ) else if j = 4 then 25 else 149)
        / (Nat.factorial j : ℝ) := by
  interval_cases j <;> norm_num

/-- **`bandwidth_closes_threshold_star`**：(U5) $\beta^*=5/3$ 版带宽阈值闭合，
    **真消费** `CumulantPath.bernstein_implies_threshold`。若 $0\le r\le0.708/\sqrt L$、
    $B=(5/3)r$、$k^*=0.3L$、$C=2$，则
    $CB^2k^*=(5/3)^2\cdot0.6\,r^2L\le(5/3)^2\cdot0.6(0.708)^2=0.83544<\ln2.31=0.83721$。
    真证 `le_div_iff₀` + `Real.sq_sqrt` + `nlinarith`。 -/
theorem bandwidth_closes_threshold_star (A r L : ℝ) (hL : 0 < L) (hr0 : 0 ≤ r)
    (hr : r ≤ (708 / 1000 : ℝ) / Real.sqrt L)
    (hlog : ((5 : ℝ) / 3) ^ 2 * (6 / 10 : ℝ) * (708 / 1000) ^ 2
              ≤ Real.log (231 / 100 : ℝ))
    (hA : A ≤ Real.exp (2 * ((((5 : ℝ) / 3) * r) ^ 2 * ((3 / 10 : ℝ) * L)))) :
    A ≤ 231 / 100 := by
  have hsqrt : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hs : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt (le_of_lt hL)
  have hrL : r * Real.sqrt L ≤ (708 / 1000 : ℝ) := (le_div_iff₀ hsqrt).mp hr
  have hsq : (r * Real.sqrt L) ^ 2 = r ^ 2 * L := by rw [mul_pow, hs]
  have hnonneg : 0 ≤ r * Real.sqrt L := mul_nonneg hr0 (le_of_lt hsqrt)
  have hr2L : r ^ 2 * L ≤ (708 / 1000 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (r * Real.sqrt L),
      sq_nonneg (r * Real.sqrt L - (708 / 1000 : ℝ))]
  have hCt : 2 * ((((5 : ℝ) / 3) * r) ^ 2 * ((3 / 10 : ℝ) * L))
      ≤ Real.log (231 / 100 : ℝ) := by
    have hcalc : 2 * ((((5 : ℝ) / 3) * r) ^ 2 * ((3 / 10 : ℝ) * L))
        = ((5 : ℝ) / 3) ^ 2 * (6 / 10 : ℝ) * (r ^ 2 * L) := by ring
    rw [hcalc]
    nlinarith
  exact CumulantPath.bernstein_implies_threshold A 2
    ((((5 : ℝ) / 3) * r) ^ 2 * ((3 / 10 : ℝ) * L))
    (by simpa [mul_assoc] using hA) (by simpa [mul_assoc] using hCt)

/-- **`explicit_r_bound_closes`**：(U1)(U3)(U6) 的**逐 $N$ 显式条件式链**，
    **真消费** `bandwidth_closes_threshold_star`。
    若 (i) GRH 型比值界 $r\le\kappa\,\ln^3N/\sqrt N$（$\kappa=c_{\rm GRH}^2V^2/(\sqrt C c_S)$）、
    (ii) 显式闭合条件 $\kappa\,\ln^{7/2}N\le0.708\sqrt N$（等价 $N\ge N_0$），
    则 $r\le0.708/\sqrt{\ln g}$，进而 (U5) 给 $A\le2.31$，(Q13) 链接到 A1/(P) 判假线。
    真证 `div_le_iff₀` + `div_le_div_of_nonneg_right` + `ring`。 -/
theorem explicit_r_bound_closes (A r kap N L : ℝ)
    (hN : 0 < N) (hL : 0 < L) (hr0 : 0 ≤ r)
    (hclosed : kap * L ^ 3 * Real.sqrt L ≤ (708 / 1000 : ℝ) * Real.sqrt N)
    (hrGRH : r ≤ kap * L ^ 3 / Real.sqrt N)
    (hlog : ((5 : ℝ) / 3) ^ 2 * (6 / 10 : ℝ) * (708 / 1000) ^ 2
              ≤ Real.log (231 / 100 : ℝ))
    (hA : A ≤ Real.exp (2 * ((((5 : ℝ) / 3) * r) ^ 2 * ((3 / 10 : ℝ) * L)))) :
    A ≤ 231 / 100 := by
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have h1 : kap * L ^ 3 / Real.sqrt N ≤ (708 / 1000 : ℝ) / Real.sqrt L := by
    rw [div_le_iff₀ hsN]
    calc
      kap * L ^ 3 = (kap * L ^ 3 * Real.sqrt L) / Real.sqrt L := by
        field_simp [ne_of_gt hsL]
      _ ≤ ((708 / 1000 : ℝ) * Real.sqrt N) / Real.sqrt L :=
        div_le_div_of_nonneg_right hclosed (le_of_lt hsL)
      _ = (708 / 1000 : ℝ) / Real.sqrt L * Real.sqrt N := by ring
  have hr' : r ≤ (708 / 1000 : ℝ) / Real.sqrt L := le_trans hrGRH h1
  exact bandwidth_closes_threshold_star A r L hL hr0 hr' hlog hA

end ExplicitThreshold

end PPrime

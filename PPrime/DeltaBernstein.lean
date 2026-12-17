import Mathlib
import PPrime.CumulantPath

/-!
# PPrime.DeltaBernstein —— (W1)(W2)(W5) 的条件式 Lean 链

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/DD_前件弱化与带宽矩路径.md`。

## 数学内容（报告层真推，Lean 落其条件式标量链）

本轮把 (CY)/(U6) 的「唯一剩余 GRH 前件」从**必要条件**降为**一条充分路径**，
并给出第二条不依赖 GRH 的原生矩路径：

- **(W0)** (CY) 的 GRH 链是 $A\le2.31$ 的**松弛充分条件**：实测 Bernstein 常数
  $B\asymp c_B/\ln g$（(S4)）与 GRH 充分界 $1.181/\sqrt{\ln g}$（(S5)）之比为
  $2.97/\sqrt{\ln g}\to0$，因 (T3) 的 HS 迹不等式丢了 cumulant 的加性相消。
- **(W1)/(W1')** 投影核 DPP cumulant（Costin–Lebowitz / Soshnikov 的 CLT 型结构）
  给 $j$-均匀 Bernstein 条件，**不需要 GRH、不需要 $\lVert f\rVert_\infty$、(T3) 迹不等式**：
  非带限 toy 的相消比 $\bar B/(\lVert f\rVert_\infty/\sigma)=0.05$–$0.13$，
  $\bar B/\sigma\approx0.02$–$0.04$ 与带宽 $\Delta$ 无关（(X18) 排除 $B\asymp C/\Delta$）。
- **(W2)** 临界自洽：$c_B/\Delta\le1.181/\sqrt L$（$\Delta=L=\ln g$）
  $\iff L\ge(c_B/1.181)^2$；$c_B=3.5$ 给 $8.783$，与 (S9) 实测临界 $8.78$ 吻合 $0.03\%$。
- **(W3)** $\beta$-偏移稳健性：零点推离临界线 $\varepsilon=0\to0.10$，
  $\sigma$ 涨 $3.1\times$、$\max|z|$ 涨 $1.8\times$，$\bar B$ 稳定 $0.425\to0.446$
  ⇒ 前件可弱化为零点间距/对关联统计。
- **(W5)** 两条独立供给：(a) GRH 逐点充分条件（(CY)，$N_0=7.061\times10^{12}$）；
  (b) 原生矩/间距统计（本轮，$\ln g\gtrsim8.8$，$N\gtrsim6.6\times10^3$），门槛低 9 个数量级。
  不翻案 (CY) 的任何已证结论。

## 承载度（如实）

2 条零占位真证：`delta_closes_threshold`（**真消费**
`CumulantPath.bernstein_implies_threshold`）、`critical_L_of_cB_3_5`（**真消费**上一条）。

**如实登记未落 Lean**：(W1) 的 Costin–Lebowitz/Soshnikov 定理在 $f=z^2$、$\Delta=\ln g$
坐标的逐字适配与 $j$-均匀常数、(W1')/(W3)/(W6) 全部数值、(W4) 反向边界、
$\ln 2.31$ 的数值下界（作显式前件 `hlog`）、DPP↔有限域坐标对应、Φ 显式式（UNVERIFIED）。
`MomentOrder.moment_closes_target` 链已在 `ZeroResonance`/`ATGMoment` 闭环，不重复落壳。

报告层前件与 `PrimeGaps186` 三输入假设同口径。

## 判定

甲/乙/丙按 `DD` 实判。三禁令工程锁不触，命名避让防伪锁。
-/

namespace PPrime
namespace DeltaBernstein

/-- **`delta_closes_threshold`**：(W1)(W2)(W5) 的**原生矩路径闭合**，
    **真消费** `CumulantPath.bernstein_implies_threshold`。
    设 $C_{\rm BE}=2$、$k^*=0.3L$、$B=c_B/L$（带宽 $\Delta=L=\ln g$ 的 Bernstein 常数）。
    临界条件 $c_B^2\le\ln(2.31)\,L/(6/10)$（即 $L\ge(c_B/1.181)^2$）给
    $2\cdot(B^2k^*)=0.6c_B^2/L\le\ln 2.31$，故 $A\le2.31$，经 (Q13) 接 A1/(P) 判假线。
    真证 `div_le_iff₀` + `field_simp` + `nlinarith`。 -/
theorem delta_closes_threshold (A cB L : ℝ) (hL : 0 < L) (hcB : 0 ≤ cB)
    (hcrit : cB ^ 2 ≤ Real.log (231 / 100 : ℝ) * L / (6 / 10 : ℝ))
    (hA : A ≤ Real.exp (2 * ((cB / L) ^ 2 * ((3 / 10 : ℝ) * L)))) :
    A ≤ 231 / 100 := by
  have hL0 : L ≠ 0 := ne_of_gt hL
  have hCt : 2 * ((cB / L) ^ 2 * ((3 / 10 : ℝ) * L)) ≤ Real.log (231 / 100 : ℝ) := by
    have hcalc : 2 * ((cB / L) ^ 2 * ((3 / 10 : ℝ) * L))
        = (6 / 10 : ℝ) * cB ^ 2 / L := by field_simp [hL0]; ring
    rw [hcalc]
    have hx : (6 / 10 : ℝ) * cB ^ 2 / L ≤ Real.log (231 / 100 : ℝ) := by
      rw [div_le_iff₀ hL]
      nlinarith
    exact hx
  exact CumulantPath.bernstein_implies_threshold A 2
    ((cB / L) ^ 2 * ((3 / 10 : ℝ) * L)) (by simpa [mul_assoc] using hA)
    (by simpa [mul_assoc] using hCt)

/-- **`critical_L_of_cB_3_5`**：(W2) 的显式临界标量，**真消费** `delta_closes_threshold`。
    $c_B=7/2$（(S4) 实测 $c_B\approx3.5$）、$L\ge439/50=8.78$（(S9) 实测临界），
    以 `hlog` 显式前件给 $\ln(2.31)\ge8372/10000$，则
    $(7/2)^2=12.25\le0.8372\cdot8.78/0.6=12.2511$ ⇒ 临界条件成立 ⇒ $A\le2.31$。
    真证 `nlinarith` + `norm_num`。 -/
theorem critical_L_of_cB_3_5 (A L : ℝ) (hL : 439 / 50 ≤ L)
    (hlog : (8372 / 10000 : ℝ) ≤ Real.log (231 / 100 : ℝ))
    (hA : A ≤ Real.exp (2 * ((((7 : ℝ) / 2) / L) ^ 2 * ((3 / 10 : ℝ) * L)))) :
    A ≤ 231 / 100 := by
  have hLp : 0 < L := by nlinarith
  have hcrit : ((7 : ℝ) / 2) ^ 2 ≤ Real.log (231 / 100 : ℝ) * L / (6 / 10 : ℝ) := by
    nlinarith
  exact delta_closes_threshold A (7 / 2) L hLp (by norm_num) hcrit
    (by simpa using hA)

end DeltaBernstein

end PPrime

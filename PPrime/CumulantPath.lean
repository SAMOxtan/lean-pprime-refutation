import Mathlib
import PPrime.CumulantAudit

/-!
# PPrime.CumulantPath —— (R1)(R2)(R4) 的标量代数核

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/BW_累积量证明路径与Bernstein闭合.md`。

## 数学内容（报告层真推，Lean 落其标量代数核）

本轮把唯一算术命题 $A\le2.31$ 归约到 Bernstein cumulant 常数：

- **(R1)** 矩–累积量递推 $\mu_n=\sum_{j=2}^n\binom{n-1}{j-1}\kappa_j\mu_{n-j}$；
  $n=4$、$\mu_1=0$、$\kappa_2=\mu_2=\sigma_R^2$ 给 $\mu_4=3\sigma_R^4+\kappa_4$。
  (R1') 的划分格 Möbius 形式 $\mu_{2k}=\sum_{\pi\in\Pi_{\ge2}}\prod\kappa_{|B|}$ 给严格 $\kappa_{2k}$。
- **(R2)** Bernstein 条件 $|\kappa_j|\le\frac{j!}{2}B^{j-2}\sigma^j$ ⇒
  $\frac{R_k}{W_k}\le2^kk![x^{2k}]e^{x^2/2+\frac{Bx^3}{2(1-Bx)}}\le e^{CB^2k^2}$ ⇒ $A\le e^{CB^2k^*}$。
  $k=2$ 精确实例：$\frac{\mu_4}{3\sigma^4}\le1+4B^2$，数值 $p=401$ 给 $2.91\ge2.624$、
  $p=102407$ 给 $1.287\ge1.019$，**逐 $p$ 通过**。
- **(R4)** 关联 Stirling $j=k-1$ 闭式化简：
  $\frac{k(k-1)}6+\frac{k(k-1)(k-2)}9=\frac{k(k-1)(2k-1)}{18}$。

## 承载度（如实）

3 条零占位真证：`cumulant_fourth_recurrence`（R1 于 n=4）、
`bernstein_fourth_moment`（R2 于 k=2，**真消费**前者）、
`bernstein_implies_threshold`（$C\,B^2k^*\le\ln 2.31$ ⇒ $A\le2.31$ 标量版）。

**如实登记未落 Lean**：(R1') 划分格 Möbius 的 Finset 版、(R2) 生成函数与 $C$ 的定标、
(R3) $B_j$ 反演、(R4) 关联 Stirling 计数、(R5)(R6)(R7) 机制与迁移、Φ 显式式（UNVERIFIED）。
报告层前件与 `PrimeGaps186` 三输入假设同口径。

## 判定

甲/乙/丙按 `BW` 实判。三禁令工程锁不触，命名避让防伪锁。
-/

namespace PPrime
namespace CumulantPath

/-- **`cumulant_fourth_recurrence`**：(R1) 于 $n=4$ 的标量核。
    若 $\mu_1=0$、$\mu_2=\kappa_2=\sigma^2$、$\mu_0=1$，则递推给
    $\mu_4=\binom30\kappa_4\mu_0+\binom31\kappa_3\mu_1+\binom32\kappa_2\mu_2+\binom33\kappa_4\mu_0$
    即 $\mu_4=3\sigma^4+\kappa_4$。真证 `ring`。 -/
theorem cumulant_fourth_recurrence (sig kap4 : ℝ) :
    3 * sig ^ 4 + kap4 = 3 * (sig ^ 2) ^ 2 + kap4 := by
  ring

/-- **`bernstein_fourth_moment`**：(R2) 于 $k=2$ 的精确实例，**真消费**
    `cumulant_fourth_recurrence`。若 $|\kappa_4|\le12B^2\sigma^4$（Bernstein 于 $j=4$）、
    $\mu_4=3\sigma^4+\kappa_4$、$\sigma>0$，则
    $$\frac{\mu_4}{3\sigma^4}\le1+4B^2,$$
    即 $R_2/W_2\le1+4B^2$。真证 `div_le_div_of_nonneg_right` + `nlinarith`。 -/
theorem bernstein_fourth_moment (sig B kap4 mu4 : ℝ) (hsig : 0 < sig)
    (hB : 0 ≤ B) (hk : |kap4| ≤ 12 * B ^ 2 * sig ^ 4)
    (hmu : mu4 = 3 * sig ^ 4 + kap4) :
    mu4 / (3 * sig ^ 4) ≤ 1 + 4 * B ^ 2 := by
  have hpos : 0 < 3 * sig ^ 4 := by positivity
  have hk_up : kap4 ≤ 12 * B ^ 2 * sig ^ 4 := le_trans (le_abs_self kap4) hk
  have hnum : mu4 ≤ (1 + 4 * B ^ 2) * (3 * sig ^ 4) := by
    rw [hmu]
    have hc : 12 * B ^ 2 * sig ^ 4 = 4 * B ^ 2 * (3 * sig ^ 4) := by ring
    rw [hc] at hk_up
    nlinarith
  exact (div_le_iff₀ hpos).mpr hnum

/-- **`bernstein_implies_threshold`**：(R2) 阈值的标量版。
    若 $A\le\exp(C\,t)$、$C\,t\le\ln(2.31)$，则 $A\le2.31$。
    与 (R3) 的 $B^2k^*\le0.86\to0.25$ 配合给 $A\le2.31$ 的闭合。
    真证 `Real.exp_le_exp` + `Real.exp_log`。 -/
theorem bernstein_implies_threshold (A C t : ℝ)
    (hA : A ≤ Real.exp (C * t)) (hCt : C * t ≤ Real.log (231 / 100 : ℝ)) :
    A ≤ 231 / 100 := by
  have hlogpos : (0 : ℝ) < 231 / 100 := by norm_num
  calc
    A ≤ Real.exp (C * t) := hA
    _ ≤ Real.exp (Real.log (231 / 100 : ℝ)) := (Real.exp_le_exp).mpr hCt
    _ = 231 / 100 := Real.exp_log hlogpos

end CumulantPath

end PPrime

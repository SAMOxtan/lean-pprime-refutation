import Mathlib

/-!
# PPrime.BilinearLock —— 双线性一侧封锁守恒律（G2）的有限和形态

**本文件不证明也不证否 (P)，不接入 PropPPhi Φ。** 它把 G 组 §5.2 的 G2
中无条件可机器核验的部分做成证明项：

1. `sum_le_bound_mul_sum_abs`：有限和 Hölder ℓ^∞–ℓ¹ 特例
   `|∑ t, x t * a t| ≤ M · ∑ t, |a t|`（前提 `∀t, |x t| ≤ M`）；
2. `esFinite_bound`：承界不等式 `|E_sh| ≤ ‖Δ₁A‖_∞ · W` 的参数化形态；
3. `oneside_lock` / `two_sided_vs_budget`：一侧不可压守恒与预算接口。

**强度边界**：本文件不含 N、g、Φ、√(ln g/g)、N ln N 的任何渐近量级；
`2 N^{1/2} ln^{1/2} N → ∞` 这类比值发散只存在于正文推导层（Φ 显式式
UNVERIFIED）。这里一切都是有限和与 ℝ 域运算。不抬 σ、不用例外集、不截 N。

修订说明（CI 实证后的自我纠错）：初版用 `Finset.max'` 定义 maxNorm，
触发 Nonempty 未决实例；`norm_sum_le_sum_norm`、`exact_mod_cast` 在 term 位置、
`Finset.sum_div` 的 rewrite 均未闭合；`Delta1Sobolev` 是恒等式空转。
本版按 CI 日志删去这些非承重部件，改用**显式上界 M 作为参数**的等价
最小可靠形态，并补齐 `noncomputable section` 的闭合 `end`。
-/

namespace PPrime

namespace BilinearLock

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 一侧的正权 ℓ¹ 质量 W = Σ_t |a t|。 -/
def wMass (a : ι → ℝ) : ℝ := ∑ t : ι, |a t|

/-- 双线性型的有限和形态：E_sh = Σ_t x t * a t（x 扮演 Δ₁A_c）。 -/
def esFinite (x a : ι → ℝ) : ℝ := ∑ t : ι, x t * a t

/-- **有限和守恒律（Hölder ℓ^∞–ℓ¹ 特例，G2 (i)）**：
    若逐点 `|x t| ≤ M`，则 `|Σ x t·a t| ≤ M·Σ|a t|`。 -/
theorem sum_le_bound_mul_sum_abs (x a : ι → ℝ) (M : ℝ)
    (hM : ∀ t, |x t| ≤ M) :
    |∑ t : ι, x t * a t| ≤ M * ∑ t : ι, |a t| := by
  calc
    |∑ t : ι, x t * a t| ≤ ∑ t : ι, |x t * a t| := by
      simpa using (Finset.abs_sum_le_sum_abs (s := (Finset.univ : Finset ι))
        (f := fun t => x t * a t))
    _ = ∑ t : ι, |x t| * |a t| := by
      apply Finset.sum_congr rfl
      intro t _
      exact abs_mul (x t) (a t)
    _ ≤ ∑ t : ι, M * |a t| := by
      exact Finset.sum_le_sum (fun t _ =>
        mul_le_mul_of_nonneg_right (hM t) (abs_nonneg (a t)))
    _ = M * ∑ t : ι, |a t| := by
      rw [Finset.mul_sum]

/-- **承界不等式（G2 (i)）**：`|E_sh| ≤ M · W`。 -/
theorem esFinite_bound (x a : ι → ℝ) (M : ℝ) (hM : ∀ t, |x t| ≤ M) :
    |esFinite x a| ≤ M * wMass a := by
  unfold esFinite wMass
  exact sum_le_bound_mul_sum_abs x a M hM

/-- **一侧不可压守恒（G2 (ii) 的同量纲形态）**：
    若 `H1 ≥ 2*maxw` 且 `0 ≤ W`，则 `(2*maxw)*W ≤ H1*W`。
    不含渐近量级；`2*maxw*W ≍ 2 ln N · N ln N` 的判定留在正文。 -/
theorem oneside_lock (H1 W maxw : ℝ) (hH1 : 2 * maxw ≤ H1) (hW : 0 ≤ W) :
    (2 * maxw) * W ≤ H1 * W := by
  exact mul_le_mul_of_nonneg_right hH1 hW

/-- **W 侧必须参与相消（G2 (iii) 的接口形态）**：一侧锁死接到预算上，
    本身不断言预算不可达。 -/
theorem two_sided_vs_budget (H1 W maxw B : ℝ)
    (hlock : (2 * maxw) * W ≤ H1 * W) (hbudget : H1 * W ≤ B) :
    (2 * maxw) * W ≤ B := le_trans hlock hbudget

end

end BilinearLock

end PPrime

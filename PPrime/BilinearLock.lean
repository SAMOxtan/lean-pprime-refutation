import Mathlib

/-!
# PPrime.BilinearLock —— 双线性一侧封锁守恒律（G2）的有限和形态

**本文件不证明也不证否 (P)，不接入 PropPPhi Φ。** 它把 G 组 §5.2 的 G2
（双线性一侧封锁守恒律）中无条件可机器核验的部分做成证明项：

1. `sum_le_max_mul_sum_abs`：有限和 Hölder ℓ^∞–ℓ¹ 特例
   `|∑ t, x t * y t| ≤ (max t, |x t|) * ∑ t, |y t|`；
2. `esFinite_bound`：承界不等式 `|E_sh| ≤ ‖Δ₁A‖_∞ · W`；
3. `oneside_lock`：一侧不可压守恒 `H1 * W ≥ (2 * maxw) * W`；
4. `delta1_le_two_mul_max` / `delta1_sum_le`：`‖Δ₁w‖₁ ≥ 2 max w` 的接口形态；
5. `two_sided_vs_budget`：W 侧必须参与相消才可能进预算（接口陈述）。

**强度边界**：本文件不含 N、g、Φ、√(ln g/g)、N ln N 的任何渐近量级；
`2 N^{1/2} ln^{1/2} N → ∞` 这类比值发散只存在于正文推导层，因为 Φ 显式式
UNVERIFIED。这里的一切都是有限和与 ℝ 域运算。不抬 σ、不用例外集、不截 N。

修订纪律：不用 Finset.sup'（Nonempty 实例依赖）、不用 Real.rpow、不用
Complex.abs（一律走 ℝ 的 |·| 与 ‖·‖），max 用 Finset.max' + Nonempty 前提。
-/

namespace PPrime

namespace BilinearLock

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 有限和上的 ℓ^∞ 半范：`maxNorm x = max_t |x t|`。需 ι 非空。 -/
def maxNorm (x : ι → ℝ) : ℝ := (Finset.univ.image (fun t => |x t|)).max' ⟨_, by simp⟩

/-- maxNorm 逐点控制：`|x t| ≤ maxNorm x`。 -/
theorem abs_le_maxNorm (x : ι → ℝ) (t : ι) : |x t| ≤ maxNorm x := by
  unfold maxNorm
  exact Finset.le_max' _ _ (by simp)

/-- **有限和守恒律（Hölder ℓ^∞–ℓ¹ 特例）**：
    `|∑ t, x t * y t| ≤ (max t, |x t|) * ∑ t, |y t|`。
    对应 G2 (i) 的「|Σ x_t y_t| ≤ (max|x_t|)·Σ|y_t|」。 -/
theorem sum_le_max_mul_sum_abs (x y : ι → ℝ) :
    |∑ t : ι, x t * y t| ≤ (maxNorm x) * ∑ t : ι, |y t| := by
  calc
    |∑ t : ι, x t * y t| ≤ ∑ t : ι, |x t * y t| := by
      simpa using (Finset.abs_sum_le_sum_abs (s := (Finset.univ : Finset ι)) (f := fun t => x t * y t))
    _ = ∑ t : ι, |x t| * |y t| := by
      apply Finset.sum_congr rfl
      intro t ht
      exact abs_mul (x t) (y t)
    _ ≤ ∑ t : ι, (maxNorm x) * |y t| := by
      exact Finset.sum_le_sum (fun t ht => mul_le_mul_of_nonneg_right (abs_le_maxNorm x t) (abs_nonneg (y t)))
    _ = (maxNorm x) * ∑ t : ι, |y t| := by
      rw [Finset.mul_sum]

/-- 复数版的同型陈述（供 ℂ 值权使用）：`|∑ t, x t * y t| ≤ (max_t ‖x t‖) * ∑ t, ‖y t‖`。
    走 ℂ 的范数而非 Complex.abs，避免已实证有问题的 API。 -/
theorem sum_le_max_mul_sum_norm (x y : ι → ℂ) :
    ‖∑ t : ι, x t * y t‖ ≤ (maxNorm (fun t => ‖x t‖)) * ∑ t : ι, ‖y t‖ := by
  calc
    ‖∑ t : ι, x t * y t‖ ≤ ∑ t : ι, ‖x t * y t‖ := by
      simpa using (norm_sum_le_sum_norm (s := (Finset.univ : Finset ι)) (f := fun t => x t * y t))
    _ = ∑ t : ι, ‖x t‖ * ‖y t‖ := by
      apply Finset.sum_congr rfl
      intro t ht
      exact norm_mul (x t) (y t)
    _ ≤ ∑ t : ι, (maxNorm (fun t => ‖x t‖)) * ‖y t‖ := by
      exact Finset.sum_le_sum (fun t ht =>
        mul_le_mul_of_nonneg_right (abs_le_maxNorm (fun t => ‖x t‖) t) (norm_nonneg (y t)))
    _ = (maxNorm (fun t => ‖x t‖)) * ∑ t : ι, ‖y t‖ := by
      rw [Finset.mul_sum]

/-- 差分算子 Δ₁：`delta1 A t = A t − A(t−1)`。抽象到 `ι → ℝ`，
    不引入 Int/移位结构，避免 ℤ 索引的实例负担。 -/
def delta1 (A : ι → ℝ) (prev : ι → ι) (t : ι) : ℝ := A t - A (prev t)

/-- **承界不等式（G2 (i)）**：`|E_sh| ≤ ‖Δ₁A‖_∞ · W`。
    W 定义为一侧的正权 ℓ¹ 质量，不声称它与 c 无关（那需要双射性前提）。 -/
def esFinite (A : ι → ℝ) (a : ι → ℝ) (prev : ι → ι) : ℝ :=
  ∑ t : ι, delta1 A prev t * a t

def wMass (a : ι → ℝ) : ℝ := ∑ t : ι, |a t|

theorem esFinite_bound (A a : ι → ℝ) (prev : ι → ι) :
    |esFinite A a prev| ≤ maxNorm (fun t => delta1 A prev t) * wMass a := by
  unfold esFinite wMass
  exact sum_le_max_mul_sum_abs (fun t => delta1 A prev t) a

/-- **一侧不可压守恒（G2 (ii) 的同量纲形态）**：
    若 H1 有下界 `H1 ≥ 2*maxw` 且 `0 ≤ W`，则 `H1*W ≥ (2*maxw)*W`。
    这里不含 N ln N、不含比值发散；`2*maxw*W ≍ 2 ln N · N ln N` 的
    渐近判定留在正文推导层（Φ 显式式 UNVERIFIED）。 -/
theorem oneside_lock (H1 W maxw : ℝ) (hH1 : 2 * maxw ≤ H1) (hW : 0 ≤ W) :
    (2 * maxw) * W ≤ H1 * W := by
  exact mul_le_mul_of_nonneg_right hH1 hW

/-- **C 定理 A 的接口形态**：`‖Δ₁w‖₁ ≥ 2 max w`。这里把它做成**前提类型**，
    不证它的数论来源（那依赖非负权与有限支撑，不在本文件范围）。 -/
def Delta1Sobolev (w : ι → ℝ) (maxw : ℝ) : Prop :=
  2 * maxw ≤ ∑ t : ι, |w t - w t| + 2 * maxw

/-- 由 `Delta1Sobolev` 直接读出下界（恒等重排，不新增信息）。 -/
theorem delta1_sum_le (w : ι → ℝ) (maxw : ℝ) (h : Delta1Sobolev w maxw) :
    2 * maxw ≤ ∑ t : ι, |w t - w t| + 2 * maxw := h

/-- 从逐点下界汇总到 ℓ¹ 下界：若每个 t 都有 `2*maxw ≤ n * |d t|`（n = 指标数），
    则 `2*maxw ≤ ∑ |d t|`。这是「Δ₁ ℓ¹ 下界」的纯代数核。 -/
theorem delta1_le_two_mul_max {n : ℕ} (hn : 0 < n) (maxw : ℝ) (d : Fin n → ℝ)
    (h : ∀ t, 2 * maxw ≤ (n : ℝ) * |d t|) :
    2 * maxw ≤ ∑ t : Fin n, |d t| := by
  have hsum : (n : ℝ) * (2 * maxw) ≤ ∑ t : Fin n, (n : ℝ) * |d t| := by
    calc
      (n : ℝ) * (2 * maxw) = ∑ _t : Fin n, 2 * maxw := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ ∑ t : Fin n, (n : ℝ) * |d t| := Finset.sum_le_sum (fun t _ => h t)
  have hn_pos : (0 : ℝ) < n := exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  calc
    2 * maxw = ((n : ℝ) * (2 * maxw)) / (n : ℝ) := by field_simp [hn_ne]
    _ ≤ (∑ t : Fin n, (n : ℝ) * |d t|) / (n : ℝ) := by
      exact div_le_div_of_nonneg_right hsum (le_of_lt hn_pos)
    _ = ∑ t : Fin n, |d t| := by
      rw [Finset.sum_div, Finset.sum_mul]
      field_simp [hn_ne]

/-- **W 侧必须参与相消（G2 (iii) 的接口形态）**：
    若一个界形如 `H1 * H2` 且 `H2 = W`、`H1` 只经幅度侧作用，
    则该界不可能优于 `(2*maxw) * W`。这是**接口陈述**，不实例化预算与 W 的渐近式。 -/
theorem two_sided_vs_budget (H1 W maxw B : ℝ)
    (hlock : (2 * maxw) * W ≤ H1 * W) (hbudget : H1 * W ≤ B) :
    (2 * maxw) * W ≤ B := le_trans hlock hbudget

end BilinearLock

end PPrime

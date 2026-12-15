import Mathlib

/-!
# PPrime.SparkGate —— 灵感清单三组尝试的恒等式层/验稿层机器化

**本文件不证明也不证否 (P)。** 它只把本轮三组「具体实现」中
真正无条件成立、且可机器核验的两件小事做成零占位证明项：

1. **点子 3（单侧 + 极性）**：Φ≥0 ⇒ a≥0 ⇒ 时域卷积 `convR` 是实数非负和，
   故 `|convR| = convR`、A1 归约为单侧上界，且**归约收益恰为 1 倍**
   （`|Q|≤S` 与 `Q≤S` 等价；三角界不松开任何一步）。
2. **点子 2（四误差平衡术）**：`x/m + m ≥ 2√x` 的代数核是
   `4·x·m² ≤ (x+m²)²`，等价于 `(x−m²)² ≥ 0`；取等当且仅当 `x=m²`。
   这是 (M) 中 `x/m` 与 `m` 在 `m≈√x` 平衡的全部多项式内容。

点子 1（造整数载体）无无条件可形式化的新结论：其五个候选的
赋值/尺寸对账属复算层，已在 `/data/workspace/sparks/S1_整数载体.md` 如实登记，
不在此冒充证明项。

不抬 σ、不用例外集、不截 N；不含浮点、不含算术输入、不含自定义公理。
-/

namespace PPrime

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- 实数权 `a` 在抽象自映射 `σ`（对应 `m ↦ m⁻¹c`）下的时域卷积。 -/
def convR (a : ι → ℝ) (σ : ι → ι) : ℝ := ∑ m, a m * a (σ m)

/-- **单侧性来源**：权非负 ⇒ 卷积实数非负。 -/
theorem convR_nonneg {a : ι → ℝ} (ha : ∀ m, 0 ≤ a m) (σ : ι → ι) :
    0 ≤ convR a σ := by
  unfold convR
  exact Finset.sum_nonneg (fun m _ => mul_nonneg (ha m) (ha (σ m)))

/-- **|Q| = Q**：绝对值在非负和上是恒等。 -/
theorem convR_abs_eq {a : ι → ℝ} (ha : ∀ m, 0 ≤ a m) (σ : ι → ι) :
    |convR a σ| = convR a σ :=
  abs_of_nonneg (convR_nonneg ha σ)

/-- **单侧归约收益恰为 1 倍**：双侧界与单侧界等价，没有多送任何一步不等式。 -/
theorem single_side_no_gain {a : ι → ℝ} (ha : ∀ m, 0 ≤ a m) (σ : ι → ι) (S : ℝ) :
    (|convR a σ| ≤ S) ↔ (convR a σ ≤ S) := by
  rw [convR_abs_eq ha σ]

/-- **四误差平衡的代数核**：`(x/m + m)² ≥ 4x` 的无除法形态，
    等价于 `(x − m²)² ≥ 0`。 -/
theorem balance_poly (x m : ℝ) : 4 * x * m ^ 2 ≤ (x + m ^ 2) ^ 2 := by
  nlinarith [sq_nonneg (x - m ^ 2)]

/-- 平衡取等条件 `x = m²`。 -/
theorem balance_eq_of_sq (x m : ℝ) (h : x = m ^ 2) :
    (x + m ^ 2) ^ 2 = 4 * x * m ^ 2 := by
  rw [h]
  ring

end

end PPrime

import Mathlib

/-!
# PPrime.Compensator —— 「构造补偿式能否消掉缺口」的代数层判据

**本文件不证明也不证否 (P)。** 它把本轮 A/B 组符号推导中真正无条件成立、
且可机器核验的三件小事做成证明项：

1. `gap_formula`：缺口 `ρ = (平凡界)/(预算) = 1/(c₀·plog)`，与权 w 无关；
2. `gap_homogeneous_scale`：齐次缩放（分子分母同乘 λ²）不改变缺口；
3. `unitary_compensator_no_gain`：只依赖逐点模长的补偿读出，在 N-F1 双代入
   两臂上给同值，故不能提供证明链里缺的那一行辐角信息。

`plog` 抽象 `√(ln g/g)`；`c0` 抽象 `C₀`。本文件只用有限和、ℂ 的范数与 ℝ 的域运算，
不引入 ZMod、矩阵、特征值、特征标或任何具体 Φ。
不抬 σ、不用例外集、不截 N；不含自定义公理与占位证明。

修订说明：子智能体草稿中的 `Complex.abs_mul`、`Complex.starRing_star_def`、
`energyReadout_invariant` 等 API 名在 Mathlib v4.20.0 不存在，且多处理证明未闭合；
本版按 CI 实证结果重写为最小可靠形态，只保留三条承重判据。
-/

namespace PPrime

namespace Compensator

open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable section

/-- ℓ² 能量 `S = Σ ‖w n‖²`，扮演 C–S 平凡界。 -/
def energy (w : α → ℂ) : ℝ := ∑ n : α, ‖w n‖ ^ 2

/-- 平凡界即能量。 -/
def trivialBound (w : α → ℂ) : ℝ := energy w

/-- A1 预算 `δ = c₀ · plog · S`。 -/
def deltaOf (w : α → ℂ) (c0 plog : ℝ) : ℝ := c0 * energy w * plog

/-- 缺口比：平凡界 / 预算。 -/
def gapOf (w : α → ℂ) (c0 plog : ℝ) : ℝ := trivialBound w / deltaOf w c0 plog

/-- **缺口闭式**：ρ = 1/(c₀·plog)，与 w 完全无关——齐次性的直接后果。
    这说明缺口不是「某个式子里的一项」，而是界与预算之比。 -/
theorem gap_formula (w : α → ℂ) (c0 plog : ℝ)
    (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (hw : energy w ≠ 0) :
    gapOf w c0 plog = 1 / (c0 * plog) := by
  unfold gapOf trivialBound deltaOf
  field_simp [hc0, hplog, hw]
  ring

/-- 缺口比作为 c₀、plog 的函数（与权无关的口径量）。 -/
def gapRatio (c0 plog : ℝ) : ℝ := 1 / (c0 * plog)

/-- **齐次缩放不改变缺口**：分子与分母同乘 λ² 时 ρ 不变。
    这是「构造参数补缺口」的第一条不可行判据。 -/
theorem gap_homogeneous_scale (c0 plog lam : ℝ)
    (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (hlam : lam ≠ 0) :
    gapRatio c0 (lam ^ 2 * plog / lam ^ 2) = gapRatio c0 plog := by
  unfold gapRatio
  have h2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  field_simp [hc0, hplog, h2]
  ring

/-- 相位盲读出：只吃逐点模长。抽象 |â|、能量、支撑、类平均、赋值型读出。 -/
def PhaseBlind (R : (α → ℂ) → ℝ) : Prop :=
  ∀ x y : α → ℂ, (∀ a, ‖x a‖ = ‖y a‖) → R x = R y

/-- N-F1 双代入抽象：两臂模长数据相同但原值不同。 -/
def NF1Pair (x y : α → ℂ) : Prop :=
  (∀ a, ‖x a‖ = ‖y a‖) ∧ ∃ a, x a ≠ y a

/-- **酉不变补偿无增益**：任何由相位盲读数经任意函数 C 加工得到的补偿，
    在双代入两臂上取同值，故不可能吸收只由辐角造成的差。 -/
theorem unitary_compensator_no_gain
    {R : (α → ℂ) → ℝ} (hR : PhaseBlind R) (C : ℝ → ℝ)
    {x y : α → ℂ} (hp : NF1Pair x y) :
    C (R x) = C (R y) := by
  rw [hR x y hp.1]

end

end Compensator

end PPrime

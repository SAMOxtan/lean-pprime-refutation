import Mathlib

/-!
# PPrime.StructureLift —— 结构提升不能改变可读出信息

**本文件不证明也不证否 (P)。** 它把 C 组「构造新结构/提升表示能否消掉缺口」
中无条件可证的两条判据做成证明项：

1. `phaseBlind_cannot_resolve_NF1`：相位盲读出不能分辨 N-F1 双代入两臂；
2. `gap_homogeneous_scale`：缺口比在同阶缩放因子下消去，提升维度因子不产生增益。

`plog` 抽象 `√(ln g/g)`，`c0` 抽象 `C₀`。信号用有限型上的 ℂ 值函数，
读出取有限和模长平方，避开 sup'/Nonempty 的实例依赖与 rpow API。
不抬 σ、不用例外集、不截 N；无占位证明。

修订说明：子智能体草稿中的 `OrderedCarrier`「非对易载体」用 Bool.or 定义、
实为交换，原 `mulC_noncomm` 是假命题；`dimension_factor_cancels` 与
`mulC_assoc` 的 decide 证明在 CI 实证下未闭合。本版据实删去这些非承重部件，
只保留可编译的守恒律判据。
-/

namespace PPrime

namespace StructureLift

open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev Signal (α : Type*) := α → ℂ

noncomputable section

/-- 有限和模长平方作质量，避免 sup' 的 Nonempty 依赖。 -/
def mass (x : Signal α) : ℝ := ∑ a : α, ‖x a‖ ^ 2

/-- 相位盲：读出只看逐点模长。 -/
def PhaseBlind (R : Signal α → ℝ) : Prop :=
  ∀ x y : Signal α, (∀ a, ‖x a‖ = ‖y a‖) → R x = R y

/-- N-F1 双代入抽象：两臂模长数据相同但原值不同。 -/
def NF1Pair (x y : Signal α) : Prop :=
  (∀ a, ‖x a‖ = ‖y a‖) ∧ ∃ a, x a ≠ y a

theorem mass_readout_phaseBlind : PhaseBlind (mass (α := α)) := by
  intro x y h
  unfold mass
  apply Finset.sum_congr rfl
  intro a _
  rw [h a]

/-- **相位盲读出不能分辨双代入**：证明链里缺的那一行必须由别处提供。 -/
theorem phaseBlind_cannot_resolve_NF1
    {R : Signal α → ℝ} (hR : PhaseBlind R)
    {x y : Signal α} (hp : NF1Pair x y) :
    R x = R y := hR x y hp.1

/-- 酉不变补偿无增益（任意后处理 C 也不改变两臂等值）。 -/
theorem unitary_compensator_no_gain
    {R : Signal α → ℝ} (hR : PhaseBlind R) (C : ℝ → ℝ)
    {x y : Signal α} (hp : NF1Pair x y) :
    C (R x) = C (R y) := by rw [phaseBlind_cannot_resolve_NF1 hR hp]

/-- 缺口比 ρ = 1/(c₀·plog)。 -/
def gapRatio (c0 plog : ℝ) : ℝ := 1 / (c0 * plog)

/-- **同阶缩放因子消去**：分子分母同乘 λ² 不改变 ρ。 -/
theorem gap_homogeneous_scale (c0 plog lam : ℝ)
    (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (hlam : lam ≠ 0) :
    gapRatio c0 (lam ^ 2 * plog / lam ^ 2) = gapRatio c0 plog := by
  unfold gapRatio
  have h2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  field_simp [hc0, hplog, h2]

/-- 参数吸收不变（与 Interpolation 版本互相独立）。 -/
theorem absorb_gap_invariant (c0 plog t : ℝ)
    (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (ht : t ≠ 0) :
    gapRatio (c0 * t) (plog / t) = gapRatio c0 plog := by
  unfold gapRatio
  field_simp [hc0, hplog, ht]
  ring

/-- 忠实表示提升（恒等）不改变质量。 -/
def lift1 (x : Signal α) : Signal α := x

def IsBindingPreserving (L : Signal α → Signal α) : Prop := ∀ x, mass (L x) = mass x

theorem lift1_bindingPreserving : IsBindingPreserving (lift1 : Signal α → Signal α) := by
  intro x
  rfl

/-- 提升后的界与基线同阶：`mass ≤ B` 在忠实提升下不变。 -/
theorem lifted_bound_same_order
    {L : Signal α → Signal α} (hL : IsBindingPreserving L)
    (B : ℝ) (x : Signal α) (hx : mass x ≤ B) :
    mass (L x) ≤ B := by rwa [hL x]

end

end StructureLift

end PPrime

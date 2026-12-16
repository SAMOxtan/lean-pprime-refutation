import Mathlib

/-!
# PPrime.Interpolation —— 连续插值 / 参数吸收不能补上缺口的代数核

**本文件不证明也不证否 (P)。** 它把 B 组「八类构造」里可无条件机器核验的
三条代数判据做成证明项：

1. `rho_theta_indep`：插值参数 θ 的抽象乘性因子 p 在 ρ = 上界/预算中约掉，
   ρ(θ) 与 θ 无关；
2. `absorb_gap_invariant`：把 C₀ 乘 t、plog 除 t 的「参数吸收」是恒等重标号，
   缺口不变；
3. `theta_star_lt_one_is_relaxation`：θ<1 只把预算放大（松弛），不产生相消。

口径：`plog` 抽象 `√(ln g/g)`，`S` 抽象平凡界 `Σ a(m)²`，`c0` 抽象 `C₀`。
为避免 Mathlib v4.20.0 中 `Real.rpow` 相关 API 名不确定，θ 的插值作用被抽象为
**乘性因子** p（θ 的替身）；这保留「插值不移动缺口」的代数核，但不声称已实现
rpow/Riesz–Thorin 插值定理。不抬 σ、不用例外集、不截 N；无占位证明。

修订说明：子智能体草稿中的 `Real.rpow_ne_zero_of_ne_zero`、`Finset.nonneg_sum`、
`le_of_path` 等名不存在，且多处 rpow 不等式参数顺序错误；本版按 CI 实证重写。
-/

namespace PPrime.Interpolation

open scoped BigOperators

noncomputable section

/-- 上界族：`U(p) = B₀·p`，p 抽象插值参数 θ 的乘性作用。 -/
def upperTheta (B0 p : ℝ) : ℝ := B0 * p

/-- 预算族：`δ(p) = c₀·p·S`。 -/
def deltaTheta (c0 p S : ℝ) : ℝ := c0 * p * S

/-- 归一化比 `ρ(p) = U(p)/δ(p)`。 -/
def rhoTheta (B0 c0 p S : ℝ) : ℝ := upperTheta B0 p / deltaTheta c0 p S

/-- **ρ(θ) 与插值参数无关**：p 在分子分母中约掉（代数式，非经验）。 -/
theorem rho_theta_indep (B0 c0 p q S : ℝ)
    (hc0 : c0 ≠ 0) (hS : S ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    rhoTheta B0 c0 p S = rhoTheta B0 c0 q S := by
  unfold rhoTheta upperTheta deltaTheta
  field_simp [hc0, hS, hp, hq]
  ring

/-- ρ 的闭式：`B₀/(c₀·S)`，不含 p。 -/
theorem rho_theta_const (B0 c0 p S : ℝ)
    (hc0 : c0 ≠ 0) (hS : S ≠ 0) (hp : p ≠ 0) :
    rhoTheta B0 c0 p S = B0 / (c0 * S) := by
  unfold rhoTheta upperTheta deltaTheta
  field_simp [hc0, hS, hp]
  ring

/-- 缺口比 `gap = S / (c₀·plog·S)`。 -/
def gap (c0 plog S : ℝ) : ℝ := S / (c0 * plog * S)

/-- **参数吸收不变**：`c₀→c₀t, plog→plog/t` 是恒等重标号，缺口不变。 -/
theorem absorb_gap_invariant (c0 plog S t : ℝ)
    (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (hS : S ≠ 0) (ht : t ≠ 0) :
    gap (c0 * t) (plog / t) S = gap c0 plog S := by
  unfold gap
  field_simp [hc0, hplog, hS, ht]
  ring

/-- 吸收式本身是代数恒等：`(c₀t)(plog/t) = c₀·plog`。 -/
theorem relabel_normalize (c0 plog t : ℝ) (ht : t ≠ 0) :
    (c0 * t) * (plog / t) = c0 * plog := by
  field_simp [ht]
  ring

/-- **θ<1 只松弛预算**：当 `p₁ < p₂`（plog<1 时 θ<1 对应因子变大），
    预算 `c₀·p·S` 变大、上界不会变紧；插值本身不产生相消。 -/
theorem theta_star_lt_one_is_relaxation (c0 S p1 p2 : ℝ)
    (hc0 : 0 < c0) (hS : 0 < S) (hp : p1 < p2) :
    deltaTheta c0 p1 S < deltaTheta c0 p2 S := by
  unfold deltaTheta
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hp hc0) hS

end

end PPrime.Interpolation

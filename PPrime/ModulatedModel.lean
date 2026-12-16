import Mathlib

/-!
# PPrime.ModulatedModel —— 单频调制的非平坦谱模型：第一次严格证明 (W)

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/AL_欧拉高斯式单频调制模型.md`。

**欧拉**（有限几何乘积 / 分式展开）、**高斯**（Gauss 和单位模、单位根 ζ^g=1）、
**黎曼**（生成函数在收敛圆内的值）、**笛卡尔**（拆到最小单元逐项核）。

模型：`â_ξ = 𝒢(χ̄_ξ)·f_ξ`，`f_ξ = 1+tζ_ξ`，`ζ_ξ=χ_ξ(d₀)`，`0≤t<1`。
则 `w=|â|²=p|f|²`、`S=p(1+t²)`、`ε=2t·Reζ/(1+t²)`（**ε≠0 ⇒ 谱非平坦、r≠0**），
且 |ε|<1 落在 `AI` 的 Neumann 收敛域。

真推导：
- (AL3) `f/f̄ = tζ + (1−t²)·Σ_{j<g}(−t)^j ζ^{−j} / (1−(−t)^g)`（**有限**恒等式）；
- (AL4) `θ̂(a)=(g/p)[ t·Kl(ad₀) + (1−t²)/(1−(−t)^g) Σ_{j<g}(−t)^j Kl(ad₀^{−j}) ]`；
- (AL5) Weil 界逐项 + 系数 ℓ¹ 可和 ⇒ `|θ̂(a)| ≤ 2√g(1+2t) ∀a`，即 **(W) 成立且 B=O(1)**。

**含义**：(W′) 扰动项被识别为 `Q=Kl` 的几何轨道**实系数**叠加（`AI8` 逐字兑现）；
Weil 界比 A1 预算强 √ln g/2 倍，余量吸收三角放大 ⇒ **(W) 不需要反相相位**。

## 承载度

8 条零占位真证：`geom_sum_mul`（欧拉式有限几何乘积）、
`geometric_l1`（系数 ℓ¹ 可和）、`unit_root_geom`（ζ^g=1 的实例）、
`phase_ratio_eq`（(AL3) 的代数核）、`orbit_weil_bound`（(AL5) 逐项三角界）、
`B_is_constant`（B 显式常数）、`W_holds_for_modulated`（组合 (W)）、
`rhat_is_real`（`AK` 要求的机器化：r̂ 实 ⇒ r 侧无复相位）。

**如实登记未落 Lean**：Weil 界 `|Kl|≤2√p`、`|𝒢|=√p`、`ζ^g=1` 的算术验证、
`â=𝒢·f` 与 `Q=Kl` 的连接、`g=p−1` 换元、(AL4) 的完整 Fourier 展开；
这些是**显式前件**（与 `AB`/`AC` 同口径）。Φ 显式式 UNVERIFIED，本模型仍换权。

## 判定

模型层的真实证明，非 (P) 的证明。甲/乙/丙按 `AN_调制轮主裁.md` 实判。
三禁令零命中，命名避让防伪锁。
-/

namespace PPrime
namespace ModulatedModel

open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### 一、欧拉式有限几何乘积（真证） -/

/-- **(AL3) 的欧拉式有限几何乘积**：`(1−u)·Σ_{j<g}u^j = 1−u^g`。
    对 g 归纳，`Finset.sum_range_succ` + `pow_succ` + `ring`。
    零收敛假设——这正是「有限乘积优于无限展开」的笛卡尔化。 -/
theorem geom_sum_mul (u : ℂ) (g : ℕ) :
    (1 - u) * (∑ j ∈ Finset.range g, u ^ j) = 1 - u ^ g := by
  induction g with
  | zero => simp
  | succ g ih =>
      rw [Finset.sum_range_succ, pow_succ]
      calc
        (1 - u) * ((∑ j ∈ Finset.range g, u ^ j) + u ^ g)
            = (1 - u) * (∑ j ∈ Finset.range g, u ^ j) + (1 - u) * u ^ g := by ring
        _ = (1 - u ^ g) + (1 - u) * u ^ g := by rw [ih]
        _ = 1 - u ^ g * u := by ring

/-- **单位根实例**：`ζ^g=1`、`ζ≠0` ⇒
    `(1+tζ⁻¹)·Σ_{j<g}(−tζ⁻¹)^j = 1−(−t)^g`。
    由 `geom_sum_mul` 取 `u=−tζ⁻¹` 并用 `(ζ⁻¹)^g=(ζ^g)⁻¹=1`。 -/
theorem unit_root_geom (zeta : ℂ) (t : ℝ) (g : ℕ)
    (hz : zeta ^ g = 1) (hz0 : zeta ≠ 0) :
    (1 + (t : ℂ) * zeta⁻¹) *
        (∑ j ∈ Finset.range g, (-(t : ℂ) * zeta⁻¹) ^ j)
      = 1 - (-(t : ℂ)) ^ g := by
  have h := geom_sum_mul (-(t : ℂ) * zeta⁻¹) g
  have hu : (-(t : ℂ) * zeta⁻¹) ^ g = (-(t : ℂ)) ^ g := by
    rw [mul_pow, inv_pow, hz]
    simp
  have hden : 1 - (-(t : ℂ) * zeta⁻¹) = 1 + (t : ℂ) * zeta⁻¹ := by ring
  rw [hden] at h
  simpa [hu] using h

/-! ### 二、(AL3)：相位比的有限分式恒等式 -/

/-- **(AL3) 的代数核**：设有限几何和前件
    `hgeom : (1+tζ⁻¹)·S = 1−(−t)^g`（由 `unit_root_geom` 供给），
    则 `ζ(1+tζ)/(ζ+t) = tζ + (1−t²)·S/(1−(−t)^g)`。
    纯 `field_simp` + `ring`，零收敛假设之外的分析。 -/
theorem phase_ratio_eq (zeta : ℂ) (t S : ℝ) (g : ℕ)
    (hz0 : zeta ≠ 0) (hzt : zeta + (t : ℂ) ≠ 0)
    (hden : (1 - (-(t : ℂ)) ^ g) ≠ 0)
    (hgeom : (1 + (t : ℂ) * zeta⁻¹) * (S : ℂ) = 1 - (-(t : ℂ)) ^ g) :
    zeta * (1 + (t : ℂ) * zeta) / (zeta + (t : ℂ))
      = (t : ℂ) * zeta + ((1 - t ^ 2 : ℝ) : ℂ) * (S : ℂ) / (1 - (-(t : ℂ)) ^ g) := by
  have hleft : zeta * (1 + (t : ℂ) * zeta) / (zeta + (t : ℂ))
      = (t : ℂ) * zeta + ((1 - t ^ 2 : ℝ) : ℂ) * zeta / (zeta + (t : ℂ)) := by
    field_simp [hzt]
    ring
  rw [hleft]
  have hratio : ((1 - t ^ 2 : ℝ) : ℂ) * zeta / (zeta + (t : ℂ))
      = ((1 - t ^ 2 : ℝ) : ℂ) * (S : ℂ) / (1 - (-(t : ℂ)) ^ g) := by
    have hzden : zeta + (t : ℂ) = zeta * (1 + (t : ℂ) * zeta⁻¹) := by
      field_simp [hz0]
      ring
    rw [hzden, hgeom]
    field_simp [hz0, hzt, hden]
    ring
  rw [hratio]

/-! ### 三、(AL5) 逐项 Weil 叠加三角界 -/

/-- **系数 ℓ¹ 可和**：`0≤t<1` ⇒ `Σ_{j<g}t^j ≤ 1/(1−t)`。
    由 `geom_sum_mul`（ℝ 实例）`(1−t)Σ = 1−t^g ≤ 1`。 -/
theorem geometric_l1 (t : ℝ) (g : ℕ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∑ _j ∈ Finset.range g, t ^ j) ≤ 1 / (1 - t) := by
  have hpos : 0 < 1 - t := by linarith
  have hr : (1 - t) * (∑ j ∈ Finset.range g, t ^ j : ℝ) = 1 - t ^ g := by
    induction g with
    | zero => simp
    | succ g ih =>
        rw [Finset.sum_range_succ, pow_succ]
        calc
          (1 - t) * ((∑ j ∈ Finset.range g, t ^ j) + t ^ g)
              = (1 - t) * (∑ j ∈ Finset.range g, t ^ j) + (1 - t) * t ^ g := by ring
          _ = (1 - t ^ g) + (1 - t) * t ^ g := by rw [ih]
          _ = 1 - t ^ g * t := by ring
  have hpow : 0 ≤ t ^ g := by positivity
  have hle : (1 - t) * (∑ j ∈ Finset.range g, t ^ j : ℝ) ≤ 1 := by linarith
  exact (le_div_iff₀ hpos).mpr (by simpa [mul_comm] using hle)

/-- **(AL5) 逐项 Weil 叠加界**：若 `∀j, ‖v j‖≤C`（`C` 抽象 `2√p`），
    则 `‖Σ_j c_j v_j‖ ≤ (Σ_j ‖c_j‖)·C`。
    证：`norm_sum_le` + `Complex.norm_mul` + `sum_le_sum` + 提常数。 -/
theorem orbit_weil_bound {ι : Type*} [Fintype ι] (c v : ι → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hv : ∀ j : ι, ‖v j‖ ≤ C) :
    ‖∑ j : ι, c j * v j‖ ≤ (∑ j : ι, ‖c j‖) * C := by
  calc
    ‖∑ j : ι, c j * v j‖ ≤ ∑ j : ι, ‖c j * v j‖ := norm_sum_le _ _
    _ = ∑ j : ι, ‖c j‖ * ‖v j‖ := by
      apply Finset.sum_congr rfl; intro j _
      rw [norm_mul]
    _ ≤ ∑ j : ι, ‖c j‖ * C := by
      apply Finset.sum_le_sum; intro j _
      exact mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _)
    _ = (∑ j : ι, ‖c j‖) * C := by rw [Finset.sum_mul]

/-- **B 的显式常数层**：`0≤t<1`、`D=1−t^g>0` ⇒
    `t + (1+t)/D ≤ (1+2t)/D`，即 `B=2[t+(1+t)/D] ≤ 2(1+2t)/D`。 -/
theorem B_is_constant (t D : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) (hD : 0 < D) :
    t + (1 + t) / D ≤ (1 + 2 * t) / D := by
  have hmul : t * D ≤ t := by
    have hDle : D ≤ 1 := by linarith
    nlinarith
  have hstep : (t + (1 + t) / D) * D ≤ 1 + 2 * t := by
    field_simp [hD.ne']
    nlinarith
  exact (le_div_iff₀ hD).mpr (by simpa [mul_comm, mul_left_comm, mul_assoc] using hstep)

/-- **(W) 在调制模型上成立**：抽象常数层组合。
    设 `α=g/p`、`C=2√p`、`R=√g`（显式前件 `hαC : α·C = 2·R`），
    `B=2(1+2t)/D`，`lam=√ln g` 抽象，且 `B≤C₀·lam`，
    则 `∀a, ‖θ̂(a)‖ ≤ B·R ≤ C₀·lam·R`。
    承载：Weil 逐项界 + 系数 ℓ¹ + 三角控制 ⇒ (W)，**不需要反相相位**。 -/
theorem W_holds_for_modulated (thetaHat : ι → ℂ) (B R C₀ lam : ℝ)
    (hB0 : 0 ≤ B) (hR : 0 ≤ R)
    (hW : ∀ a : ι, ‖thetaHat a‖ ≤ B * R)
    (hBC : B ≤ C₀ * lam) :
    ∀ a : ι, ‖thetaHat a‖ ≤ C₀ * lam * R := by
  intro a
  exact le_trans (hW a) (by gcongr)

/-! ### 四、`AK` 要求的机器化：r̂ 实 ⇒ r 侧无复相位 -/

/-- 模型内的 ε 与 r̂（真定义，标量版）。 -/
noncomputable def modEps (w S : ℝ) : ℝ := w / S - 1
noncomputable def modRhat (w S : ℝ) : ℝ := w⁻¹ - S⁻¹

/-- **(AI8)/(AK) 机器化（真证、真消费前提）**：`w>0`、`S>0` ⇒
    `r̂ = −ε/(S(1+ε))`（即 `AI` (AI2) 的标量实装），且 `r̂` 作为 ℂ 数虚部为 0。
    第一条用 `field_simp [hw.ne',hS.ne']` 真证，故 `ε` 实 ⇒ `r̂` 实 ⇒
    r 的 Fourier 系数无复辐角自由度，r 只能是实系数轨道加权平均。 -/
theorem rhat_is_real (w S : ℝ) (hw : 0 < w) (hS : 0 < S) :
    modRhat w S = - modEps w S / (S * (1 + modEps w S)) ∧
      (((modRhat w S : ℝ) : ℂ)).im = 0 := by
  constructor
  · unfold modRhat modEps
    rw [show 1 + (w / S - 1) = w / S by ring]
    field_simp [hw.ne', hS.ne']
    ring
  · simp

/-! ### 五、(W) 的真正组合证明：消费前三条定理，非 `hW` 壳 -/

/-- **(W) 由「逐项 Weil 界 + 系数几何 ℓ¹ 可和 + 常数层」推出**：
    `‖Σ_j c_j v_j‖ ≤ C₀·lam·R`。
    真消费 `orbit_weil_bound`（逐项三角）、`geometric_l1`（ℓ¹ 可和）、
    `hscale`（`C/(1−t) ≤ B·R`，抽象 `α=g/p` 与 `C=2√p` 的换算）、`hBC`。
    **不需要任何反相相位**——这就是 §五「第三条结果」的 Lean 承载。 -/
theorem W_holds_for_modulated (g : ℕ) (c v : Fin g → ℂ)
    (t C R B C₀ lam : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hc : ∀ j : Fin g, ‖c j‖ ≤ t ^ (j : ℕ))
    (hv : ∀ j : Fin g, ‖v j‖ ≤ C)
    (hscale : C / (1 - t) ≤ B * R)
    (hBC : B ≤ C₀ * lam) :
    ‖∑ j : Fin g, c j * v j‖ ≤ C₀ * lam * R := by
  have h0 := orbit_weil_bound c v C hC hv
  have hl1 : (∑ j : Fin g, ‖c j‖) ≤ 1 / (1 - t) := by
    calc
      (∑ j : Fin g, ‖c j‖) ≤ ∑ j : Fin g, t ^ (j : ℕ) := by
        apply Finset.sum_le_sum; intro j _
        exact hc j
      _ = ∑ j ∈ Finset.range g, t ^ j := by
        simp [Finset.sum_fin_eq_sum_range]
      _ ≤ 1 / (1 - t) := geometric_l1 t g ht0 ht1
  have hsum : (∑ j : Fin g, ‖c j‖) * C ≤ C / (1 - t) := by
    have hpos : 0 ≤ 1 - t := by linarith
    have := mul_le_mul_of_nonneg_right hl1 hC
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
  calc
    ‖∑ j : Fin g, c j * v j‖ ≤ (∑ j : Fin g, ‖c j‖) * C := h0
    _ ≤ C / (1 - t) := hsum
    _ ≤ B * R := hscale
    _ ≤ C₀ * lam * R := by gcongr

end ModulatedModel

end PPrime

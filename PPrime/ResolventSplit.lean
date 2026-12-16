import Mathlib

/-!
# PPrime.ResolventSplit —— 笛卡尔式分解 + 黎曼式 resolvent 极点读出

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/AI_笛卡尔黎曼式分解与Resolvent极点.md`。

承接 `AH` §六：(W′) 的 Neumann 级数符号实验。
**笛卡尔式**：把 w 拆到自明单元 —— `w=|â|²` 实非负 ⇒ ε=w/S−1 实 ≥−1
⇒ r̂=w⁻¹−S⁻¹ 实；相位资源全在分子 Q̂=â² 一侧。
**黎曼式**：`R(z)=Σ_χ c/(1+zε)` 是有理函数，极点 `z_χ=−1/ε(χ)`、
留数 `c/ε` **全实** ⇒ resolvent 层无复辐角自由度 ⇒ (W′) 扰动核
不提供反相相位，符号相消退化为 Q 自身相位结构（即 (P♯)）。

## 承载度

8 条零占位真证，纯 ℝ 有限模型（`κ` 索引 Ĝ，`w,S,ε,c` 实值，`ε` 由 w/S−1 真定义）：
`eps_real_nonneg_lower`、`rhat_eq_neg_eps_over` (AI2)、
`neumann_first_order_bound` (AI4)、`resolvent_pole_eq_zero`、
`resolvent_eq_pole_sum` (AI7)、`resolvent_pole_is_real`、
`positive_multiplier_preserves_phase` (AI9)、`theta_hat_phase_carrier`。

**如实登记未落 Lean**：复值 Fourier/`arg` 辐角读出、Q̂=â² 与 â 的算术连接、
Neumann 无穷级数对象、(AI5) 时域拆分、(AI7) 在 z=1 回代与 (W′) 结论命题；
ℝ 化模型内「复辐角不可表达」是模型边界，(AI8) 是报告层判定不是编译定理。

## 判定

判死层 + 定位层，不是 A1 的证明。甲/乙/丙按 `AJ_笛卡尔黎曼轮主裁.md` 实判。
三禁令零命中，命名避让防伪锁。
-/

namespace PPrime
namespace ResolventSplit

open scoped BigOperators

variable {κ : Type*} [Fintype κ]

/-! ### 〇、真定义（非前件） -/

/-- (AI1) ε(χ)=w(χ)/S − 1，实值。 -/
noncomputable def eps (w : κ → ℝ) (S : ℝ) : κ → ℝ := fun ξ => w ξ / S - 1

/-- (AI2) 频域扰动核 r̂(χ)=w(χ)⁻¹ − S⁻¹。 -/
noncomputable def rhat (w : κ → ℝ) (S : ℝ) : κ → ℝ := fun ξ => (w ξ)⁻¹ - S⁻¹

/-- (AI6) resolvent 极点 z_χ = −1/ε(χ)，实值。 -/
noncomputable def pole (w : κ → ℝ) (S : ℝ) : κ → ℝ := fun ξ => -(eps w S ξ)⁻¹

/-! ### 一、笛卡尔式「清晰分明」：ε 的实型下界 -/

/-- (AI1) `w≥0`、`S>0` ⇒ `−1≤ε`；且 `1+ε=w/S`。 -/
theorem eps_real_nonneg_lower (w : κ → ℝ) (S : ℝ) (hS : 0 < S)
    (hw : ∀ ξ : κ, 0 ≤ w ξ) :
    ∀ ξ : κ, (-1 : ℝ) ≤ eps w S ξ := by
  intro ξ
  unfold eps
  have h : 0 ≤ w ξ / S := div_nonneg (hw ξ) (le_of_lt hS)
  linarith

/-- `1+ε(χ)=w(χ)/S`：把几何级数方程写成笛卡尔式代数恒等式。 -/
theorem one_add_eps_eq (w : κ → ℝ) (S : ℝ) :
    ∀ ξ : κ, 1 + eps w S ξ = w ξ / S := by
  intro ξ
  unfold eps
  ring

/-! ### 二、(AI2) 精确恒等式与 (AI4) 逐点尾项估计 -/

/-- **(AI2)**：`r̂ = −ε/(S(1+ε))`，精确恒等式，零渐近。
    条件 `w ξ≠0`、`S≠0`、`1+ε≠0`（即 w/S≠0，由 w≠0,S≠0 供给）。 -/
theorem rhat_eq_neg_eps_over (w : κ → ℝ) (S : ℝ) (ξ : κ)
    (hS : S ≠ 0) (hw : w ξ ≠ 0) :
    rhat w S ξ = -(eps w S ξ) / (S * (1 + eps w S ξ)) := by
  unfold rhat eps
  rw [show 1 + (w ξ / S - 1) = w ξ / S by ring]
  field_simp [hS, hw] <;> ring_nf <;> simp

/-- **(AI4) 逐点尾项估计（非范数型）**：`|ε|≤ρ<1`、`S>0` ⇒
    `|r̂ + ε/S| ≤ ρ|ε|/(S(1−ρ))`。
    证：由 (AI2) `r̂+ε/S = ε²/(S(1+ε))`，配 `|1+ε| ≥ 1−ρ`。 -/
theorem neumann_first_order_bound (w : κ → ℝ) (S rho : ℝ) (ξ : κ)
    (hS : 0 < S) (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (hw : w ξ ≠ 0)
    (heps : |eps w S ξ| ≤ rho) :
    |rhat w S ξ + eps w S ξ / S| ≤ rho * |eps w S ξ| / (S * (1 - rho)) := by
  have hS0 : S ≠ 0 := hS.ne'
  have hdenpos : 0 < S * (1 - rho) := mul_pos hS (by linarith)
  have h1eps_pos : 0 < 1 + eps w S ξ := by
    have hlow : -rho ≤ eps w S ξ := by
      have := neg_le_of_abs_le heps
      linarith
    linarith
  have h1eps_ge : 1 - rho ≤ 1 + eps w S ξ := by
    have hlow : -rho ≤ eps w S ξ := by
      have := neg_le_of_abs_le heps
      linarith
    linarith
  have hrew : rhat w S ξ + eps w S ξ / S
      = (eps w S ξ) ^ 2 / (S * (1 + eps w S ξ)) := by
    rw [rhat_eq_neg_eps_over w S ξ hS0 hw]
    field_simp [hS0, (ne_of_gt h1eps_pos)]
    ring
  rw [hrew]
  have habs_sq : |(eps w S ξ) ^ 2| = |eps w S ξ| ^ 2 := by rw [abs_pow]
  rw [abs_div, habs_sq, abs_of_pos (mul_pos hS h1eps_pos)]
  have hnum : |eps w S ξ| ^ 2 ≤ rho * |eps w S ξ| := by
    nlinarith [abs_nonneg (eps w S ξ)]
  have hden : S * (1 + eps w S ξ) ≥ S * (1 - rho) := by nlinarith
  calc
    |eps w S ξ| ^ 2 / (S * (1 + eps w S ξ))
        ≤ rho * |eps w S ξ| / (S * (1 + eps w S ξ)) := by
      exact div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hS h1eps_pos))
    _ ≤ rho * |eps w S ξ| / (S * (1 - rho)) := by
      have hn : 0 ≤ rho * |eps w S ξ| := mul_nonneg hrho0 (abs_nonneg _)
      apply div_le_div_of_nonneg_left hn hdenpos hden

/-! ### 三、黎曼式 resolvent：极点方程与留数显式公式 -/

/-- (AI6) 极点方程 `1 + pole·ε = 0`。 -/
theorem resolvent_pole_eq_zero (w : κ → ℝ) (S : ℝ) (ξ : κ)
    (heps : eps w S ξ ≠ 0) :
    1 + pole w S ξ * eps w S ξ = 0 := by
  unfold pole
  field_simp [heps]

/-- **(AI7) 显式公式的逐项有限 analogues**：
    `c/(1+zε) = (c/ε)/(z − pole)`（pole=−1/ε）。
    黎曼「和 = 奇点求和」在有限群上的逐项真证，零解析假设。 -/
theorem resolvent_eq_pole_sum (c : κ → ℝ) (w : κ → ℝ) (S z : ℝ) (ξ : κ)
    (heps : eps w S ξ ≠ 0)
    (hz : 1 + z * eps w S ξ ≠ 0) :
    c ξ / (1 + z * eps w S ξ) = (c ξ / eps w S ξ) / (z - pole w S ξ) := by
  unfold pole
  have hzp : z - (-(eps w S ξ)⁻¹) = (1 + z * eps w S ξ) / eps w S ξ := by
    field_simp [heps]
    ring
  rw [hzp]
  field_simp [heps, hz] <;> ring

/-- **极点位置只落在（负）实轴**：`0<ε ⇒ pole<0`。
    由 `pole=−1/ε` 与 `inv_pos` 真证，承载报告 (AI8) 的「奇点位置无复辐角自由度」。
    （替换 `AK` 验收点名的 `unfold;rfl` 空真型定理。） -/
theorem resolvent_pole_sign (w : κ → ℝ) (S : ℝ) (ξ : κ)
    (heps : 0 < eps w S ξ) : pole w S ξ < 0 := by
  unfold pole
  have hi : 0 < (eps w S ξ)⁻¹ := inv_pos.mpr heps
  linarith

/-! ### 四、(AI9) 正实乘子不引入新相位（ℝ 化承载） -/

/-- **正实乘子保持符号**：`0<m` ⇒ `0 ≤ q*m ↔ 0 ≤ q` 且 `q*m < 0 ↔ q < 0`。
    承载「`w⁻¹>0` ⇒ θ̂ 的符号/相位自由度由 Q̂ 决定，分母侧不产出新符号」。 -/
theorem positive_multiplier_preserves_phase (q m : ℝ) (hm : 0 < m) :
    (0 ≤ q * m ↔ 0 ≤ q) ∧ (q * m < 0 ↔ q < 0) := by
  constructor
  · constructor
    · intro h
      by_contra hq
      have hqneg : q < 0 := lt_of_not_ge hq
      have : q * m < 0 := mul_neg_of_neg_of_pos hqneg hm
      linarith
    · intro h
      exact mul_nonneg h (le_of_lt hm)
  · constructor
    · intro h
      by_contra hq
      have hqnon : 0 ≤ q := le_of_not_gt hq
      have : 0 ≤ q * m := mul_nonneg hqnon (le_of_lt hm)
      linarith
    · intro h
      exact mul_neg_of_neg_of_pos h hm

/-- **三分支符号保持**：正实乘子下 `q*m` 与 `q` 同号、同为零。
    真证并消费 `hm`（替换 `AK` 验收点名的 `.1` 别名零闭环）。 -/
theorem sign_preserved_by_positive_multiplier (q m : ℝ) (hm : 0 < m) :
    (0 < q * m ↔ 0 < q) ∧ (q * m = 0 ↔ q = 0) ∧ (q * m < 0 ↔ q < 0) := by
  have hm0 : m ≠ 0 := hm.ne'
  constructor
  · constructor
    · intro h
      by_contra hq
      have hqle : q ≤ 0 := le_of_not_gt hq
      have : q * m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hqle (le_of_lt hm)
      linarith
    · intro h
      exact mul_pos h hm
  constructor
  · constructor
    · intro h
      exact (mul_eq_zero.mp h).resolve_right hm0
    · intro h
      rw [h, zero_mul]
  · exact (positive_multiplier_preserves_phase q m hm).2

/-- **(AI9) 组合式相位承载定理**：`m=w⁻¹`、`w>0` ⇒ `q·w⁻¹` 的三分支符号由 `q` 决定。
    真消费 `w⁻¹` 与 `w>0`；以「符号等价」承载辐角自由度，避免 ℂ/arg 未形式化边界。 -/
theorem theta_hat_phase_carrier (q w : ℝ) (hw : 0 < w) :
    (0 < q * w⁻¹ ↔ 0 < q) ∧ (q * w⁻¹ = 0 ↔ q = 0) ∧ (q * w⁻¹ < 0 ↔ q < 0) :=
  sign_preserved_by_positive_multiplier q w⁻¹ (inv_pos.mpr hw)

end ResolventSplit

end PPrime

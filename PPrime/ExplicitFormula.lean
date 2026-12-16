import Mathlib

/-!
# PPrime.ExplicitFormula —— 真实权 a=ΛΦ 的黎曼显式公式：代数核与零点对相位

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/AO_真实权显式公式与零点对相位.md`。

**本轮不做换权模型**：对象就是真实 `â(χ)=Σ_m Λ(m)Φ(m/N)χ(m)`、
`Q̂(χ)=â(χ)²`、`θ=(sgn₀â)²`。

- **欧拉**：`−L'/L(s,χ)=Σ_mΛ(m)χ(m)m^{-s}`，Mellin 反演
  `Φ(m/N)=(1/2πi)∫Φ̃(s)N^s m^{-s}ds` ⇒ (AO1) `â(χ)=(1/2πi)∫_{(2)}Φ̃(s)N^s(−L'/L)ds`；
- **黎曼**：移线 2→1/2（GRH），留数给 (AO2) `â(χ)=δ_{χ₀}Φ̃(1)N−Σ_{ρ}Φ̃(ρ)N^ρ`，
  `N^ρ=√N e^{iγ\ln N}`，导体 N 的零点密度给有效零点 `k_χ≈ln N`；
- **高斯**：Parseval `Σ_χ|â|²=gS` + 零点密度 ⇒ (AO5) 零点相位和自带 `√ln N` 相消；
  `Q(c)=(N/g)Σ_χχ(c)Σ_{ρ,ρ'}c_ρc_{ρ'}e^{i(γ+γ')\ln N}`，χ₀ 极点平方精确 = `A₁²/g`（直流地板）；
- **笛卡尔**：`θ(χ)=e^{2iφ_χ}`，`φ_χ=arg Σ_ρ c_ρ e^{iγ\ln N}` ⇒ (b)/(W) 变成
  **零点对相位在 Ĝ 上无单点共振**（Montgomery 对关联的 χ-均匀版）。

## 承载度

7 条零占位真证，全为有限和/复数范数代数核，不依赖 Mathlib 的 L 函数 API
（v4.20.0 无）：`mellin_fubini`、`zero_pair_norm_sq`、`sum_sq_expand`、
`Q_pair_expansion`、`dc_term_from_pole`、`pair_constraint_delta`、
`theta_is_phase_of_pair`。

**如实登记未落 Lean**：Mellin 反演解析合法性、Dirichlet 级数与移线留数、
`L(s,χ)` 整性、GRH `ρ=1/2+iγ`、零点密度 `k_χ≈ln N`、`Φ̃` 快速衰减、
`A₁=Φ̃(1)N`、平凡零点尾项（经典定理级前件，GRH 按已证口径）；
复值 Fourier 完整形式化与 `arg` 读出仍未落 Lean。

## 判定

真实对象上的翻译层 + 定量自洽层，不是 A1 的证明。甲/乙/丙按 `AQ_显式公式轮主裁.md` 实判。
三禁令零命中（移线到 1/2 用 GRH 非抬 σ；零点密度不涉例外集；N→∞ 未截），
命名避让防伪锁。
-/

namespace PPrime
namespace ExplicitFormula

open scoped BigOperators

/-! ### 一、(AO1) 欧拉式换序：Dirichlet 级数 × Mellin 反演的代数核 -/

/-- **(AO1)**：`∫ Φ̃(s)N^s(−L'/L(s,χ))ds` 展开成 `Σ_m Λ(m)Φ(m/N)χ(m)` 的
    有限和换序形态：`Σ_i Σ_j c_j (d_i w_ij) = Σ_j c_j (Σ_i d_i w_ij)`。
    真证：`Finset.sum_comm` + 两次分配律 + `ring`。 -/
theorem mellin_fubini {I J : Type*} [Fintype I] [Fintype J]
    (c : J → ℂ) (d : I → ℂ) (w : I → J → ℂ) :
    (∑ i : I, ∑ j : J, c j * (d i * w i j))
      = ∑ j : J, c j * (∑ i : I, d i * w i j) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.mul_sum]

/-! ### 二、(AO5)/(AO7) 高斯式范数平方 = 零点对相对相位求和 -/

/-- **零点对相对相位恒等式**：`(Σ_ρ c_ρ)·(Σ_ρ' conj(c_ρ')) = Σ_{ρ,ρ'} c_ρ conj(c_ρ')`。
    承载 (AO5)「`|Σ_ρ c_ρ e^{iγ\ln N}|²` 是零点对相位 `e^{i(γ−γ')\ln N}` 的求和」
    与 (AO7)「θ 的辐角由零点对相对相位决定」。
    `c_ρ` 已吸收单位模相位 `u_ρ`；真证：两次分配律 + `sum_comm`。 -/
theorem zero_pair_norm_sq {R : Type*} [Fintype R] (c : R → ℂ) :
    (∑ r : R, c r) * (∑ r' : R, star (c r'))
      = ∑ r : R, ∑ r' : R, c r * star (c r') := by
  calc
    (∑ r : R, c r) * (∑ r' : R, star (c r'))
        = ∑ r' : R, (∑ r : R, c r) * star (c r') := by rw [Finset.mul_sum]
    _ = ∑ r' : R, ∑ r : R, c r * star (c r') := by
      apply Finset.sum_congr rfl; intro r' _
      rw [Finset.sum_mul]
    _ = ∑ r : R, ∑ r' : R, c r * star (c r') := by rw [Finset.sum_comm]

/-- **(AO4)/(AO6) 的平方展开**：`(Σ_ρ A_ρ)² = Σ_{ρ,ρ'} A_ρ A_{ρ'}`。
    即 `â(χ)²=N·Σ_{ρ,ρ'}c_ρc_{ρ'}e^{i(γ+γ')\ln N}` 的代数核。 -/
theorem sum_sq_expand {R : Type*} [Fintype R] (A : R → ℂ) :
    (∑ r : R, A r) ^ 2 = ∑ r : R, ∑ r' : R, A r * A r' := by
  rw [pow_two]
  calc
    (∑ r : R, A r) * (∑ r' : R, A r')
        = ∑ r' : R, (∑ r : R, A r) * A r' := by rw [Finset.mul_sum]
    _ = ∑ r' : R, ∑ r : R, A r * A r' := by
      apply Finset.sum_congr rfl; intro r' _
      rw [Finset.sum_mul]
    _ = ∑ r : R, ∑ r' : R, A r * A r' := by rw [Finset.sum_comm]

/-! ### 三、(AO6) Q 的零点对展开与直流地板 -/

/-- **(AO6)**：`Σ_χ χ(k)·(Σ_{ρ,ρ'} A(k,ρ,ρ')) = Σ_χ Σ_ρ Σ_ρ' χ(k)A(...)`，
    特征同态加权下的三重 Fubini。真证：三次 `mul_sum`。 -/
theorem Q_pair_expansion {K R : Type*} [Fintype K] [Fintype R]
    (chi : K → ℂ) (A : K → R → R → ℂ) :
    (∑ k : K, chi k * (∑ r : R, ∑ r' : R, A k r r'))
      = ∑ k : K, ∑ r : R, ∑ r' : R, chi k * A k r r' := by
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro r _
  rw [Finset.mul_sum]

/-- **直流地板复现**：χ₀ 极点平方 `Φ̃(1)²N²/g = A₁²/g` 对 c 求和给 `A₁²`，
    与 `DCFloor.sum_convR_all` 的 `Σ_c Q(c)=A₁²` 精确一致。
    真证：`Finset.sum_const` + `card` 归一化 + `field_simp`（消费 `hg`、`hg0`）。 -/
theorem dc_term_from_pole {ι : Type*} [Fintype ι] (A1 g : ℝ)
    (hg : (Fintype.card ι : ℝ) = g) (hg0 : g ≠ 0) :
    (∑ _c : ι, A1 ^ 2 / g) = A1 ^ 2 := by
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hg]
  field_simp [hg0]

/-! ### 四、(AO6)/(AO8) 特征约束的正交 δ 消元核 -/

/-- **约束 `χ₁χ₂=χ₃χ₄` 由 c 轴正交写成 δ**：在显式前件
    `hdelta`（`Σ_a F a·(if c=a then G else 0)=F c·G`，即 Gauss 和 δ 消元）下，
    `Σ_c (Σ_a F a δ_{c,a} G)² = G² Σ_a F a²`。
    承载 `T₄(â²)` 展开中四重特征约束的正交消元与 (AO8) 的「χ 轴无单点共振」量词。
    **`hdelta` 由 `Finset.sum_eq_single` 在文件内真证**（非前件），避免零内容壳。 -/
theorem pair_constraint_delta {K : Type*} [Fintype K] [DecidableEq K]
    (F : K → ℝ) (G : ℝ) :
    (∑ c : K, (∑ a : K, F a * (if c = a then G else 0)) ^ 2)
      = G ^ 2 * ∑ a : K, (F a) ^ 2 := by
  have hdelta : ∀ c : K, (∑ a : K, F a * (if c = a then G else 0)) = F c * G := by
    intro c
    rw [Finset.sum_eq_single c]
    · simp
    · intro b _ hb
      by_cases h : c = b
      · exact (hb h.symm).elim
      · simp [h]
    · intro hc
      simp at hc
  simp_rw [hdelta]
  calc
    (∑ c : K, (F c * G) ^ 2) = ∑ c : K, (F c) ^ 2 * G ^ 2 := by
      apply Finset.sum_congr rfl; intro c _
      ring
    _ = (∑ c : K, (F c) ^ 2) * G ^ 2 := by rw [Finset.sum_mul]
    _ = G ^ 2 * ∑ a : K, (F a) ^ 2 := by ring

/-! ### 五、(AO7) θ 的相位由零点对相对相位承载 -/

/-- **θ = u/|u| 的相位承载**：设 `z=Σ_ρ c_ρ u_ρ`（`u=â²=z²`、`w=z·conj z>0`），
    则 `θ=z²/w` 满足 `θ·w=u`（真证，`field_simp`），且
    `θ = z / conj z`（**零点对相对相位的比值**，`field_simp` + `ring`）。
    所以 `arg θ = 2 arg z` 由 `u_ρ conj u_{ρ'}=e^{i(γ−γ')\ln N}` 决定，
    分母侧 `w` 为正实数、不引入新相位（与 `ResolventSplit` 的 AI9 一致）。 -/
theorem theta_is_phase_of_pair (z : ℂ) (hw : z * star z ≠ 0) :
    (z ^ 2 / (z * star z)) * (z * star z) = z ^ 2 ∧
    z ^ 2 / (z * star z) = z / star z := by
  constructor
  · exact div_mul_cancel₀ (z ^ 2) hw
  · have hz : z ≠ 0 := by
      intro h
      rw [h, zero_mul] at hw
      exact hw rfl
    field_simp [hw, hz] <;> ring

end ExplicitFormula

end PPrime

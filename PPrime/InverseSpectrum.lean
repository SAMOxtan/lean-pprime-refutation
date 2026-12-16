import Mathlib

/-!
# PPrime.InverseSpectrum —— 逆谱权是权自相关的群环卷积逆；θ̂ = g·(Q ⋆ h)

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/AF_逆谱权与卷积退化.md`。

陶式切入：不扑向 AC-G/AC-NG，先问 `1/|â|²` 到底是什么。
`w=|â|²=b̂`（b 是权自相关）⇒ `1/w` 的 Fourier 逆 `h` 满足 `h∗b=δ/g`（AF3）；
于是 (AF4) `θ̂(a)=g·Σ_c Q(c)h(c+a)` —— 四步 Fubini + 特征同态，零 Weil 输入。

平坦谱 `w≡S` ⇒ `h=δ/S` ⇒ `θ̂=(g/S)Q(−a)`（AF5）：模型可解的真原因。
能量法平凡界 (AF6)：`(Σw²)(Σw⁻²) ≥ g²`，等号 iff w 常数 ——
平坦谱恰是 C–S 最紧情形，仍只给平凡界 g（模型真值 2√g）。

## ℝ 化模型与承载度

`ι` 有限交换**加**群（c 轴）、`κ` 索引 Ĝ，`K : κ → ι → ℝ` 为酉配对实化对称核。
显式前件（有限交换群 Fourier 标准事实，不绑定 Mathlib 对偶群 API 名）：
`hadd`（`K ξ (i+j)=K ξ i·K ξ j`）、`hzero`、`horthK`（ι 轴求和 δ）、
`horthG`（κ 轴求和 δ）、`hg≠0`。

7 条零占位真证：`invSpec_fourier`、`specInv_fourier`、
`theta_hat_eq_conv` (AF4)、`flat_invSpec_is_delta`、`flat_theta_is_Q` (AF5)、
`cs_energy_trivial` (AF6)、`energy_method_trivial_bound`。

**如实登记未落 Lean**：(AF3) 群环卷积逆、(AF7) 扰动核 r 的 Parseval 与 (W′)
符号相消命题、Kantorovich 上界、复值 Fourier 完整形式化、`â` 无零点算术验证。
(AF4) 承载的是有限和代数核，不是 ℓ-adic 层实现。

## 判定

坐标层 + 合并层，不是 A1 的证明。甲/乙/丙按 `AH_逆谱轮主裁.md` 实判。
三禁令零命中，命名避让防伪锁。
-/

namespace PPrime
namespace InverseSpectrum

open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [AddCommGroup ι]

/-! ### 〇、逆谱权与谱逆变换的定义（真定义，非前件） -/

/-- (AF2) 逆谱权 `h(d)=(1/g)Σ_χ w(χ)⁻¹ K(χ,d)`。 -/
noncomputable def invSpec (w : κ → ℝ) (K : κ → ι → ℝ) (g : ℝ) : ι → ℝ :=
  fun d => (1 / g) * ∑ ξ : κ, (w ξ)⁻¹ * K ξ d

/-- (AF1) 谱逆变换 `b(d)=(1/g)Σ_χ w(χ) K(χ,d)`（权自相关的模型）。 -/
noncomputable def specInv (w : κ → ℝ) (K : κ → ι → ℝ) (g : ℝ) : ι → ℝ :=
  fun d => (1 / g) * ∑ ξ : κ, w ξ * K ξ d

/-! ### 一、Fourier 配对（Fubini + δ 消元真证） -/

/-- `Σ_d h(d)·K(ξ,d) = w(ξ)⁻¹`：即 ĥ=w⁻¹，(AF2) 的配对形态。 -/
theorem invSpec_fourier (w : κ → ℝ) (K : κ → ι → ℝ) (g : ℝ)
    (hg : g ≠ 0)
    (horthK : ∀ ξ η : κ, (∑ i : ι, K ξ i * K η i) = if ξ = η then g else 0) :
    ∀ ξ : κ, (∑ d : ι, invSpec w K g d * K ξ d) = (w ξ)⁻¹ := by
  intro ξ
  unfold invSpec
  calc
    (∑ d : ι, ((1 / g) * ∑ η : κ, (w η)⁻¹ * K η d) * K ξ d)
        = ∑ d : ι, ∑ η : κ, (1 / g) * ((w η)⁻¹ * (K η d * K ξ d)) := by
      apply Finset.sum_congr rfl; intro d _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro η _
      ring
    _ = ∑ η : κ, (1 / g) * (w η)⁻¹ * (∑ d : ι, K η d * K ξ d) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro η _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d _
      ring
    _ = (w ξ)⁻¹ := by
      simp_rw [horthK]
      simp [hg, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- `Σ_d b(d)·K(ξ,d) = w(ξ)`：即 b̂=w，(AF1) 的配对形态。 -/
theorem specInv_fourier (w : κ → ℝ) (K : κ → ι → ℝ) (g : ℝ)
    (hg : g ≠ 0)
    (horthK : ∀ ξ η : κ, (∑ i : ι, K ξ i * K η i) = if ξ = η then g else 0) :
    ∀ ξ : κ, (∑ d : ι, specInv w K g d * K ξ d) = w ξ := by
  intro ξ
  unfold specInv
  calc
    (∑ d : ι, ((1 / g) * ∑ η : κ, w η * K η d) * K ξ d)
        = ∑ d : ι, ∑ η : κ, (1 / g) * (w η * (K η d * K ξ d)) := by
      apply Finset.sum_congr rfl; intro d _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro η _
      ring
    _ = ∑ η : κ, (1 / g) * w η * (∑ d : ι, K η d * K ξ d) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro η _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d _
      ring
    _ = w ξ := by
      simp_rw [horthK]
      simp [hg, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      rw [show g * (w ξ * g⁻¹) = (g * g⁻¹) * w ξ by ring]
      simp [hg]

/-! ### 二、(AF4) 精确恒等式：θ̂ = g·(Q ⋆ h) -/

/-- **(AF4)**：`Σ_ξ Q̂(ξ) w(ξ)⁻¹ K(ξ,a) = g·Σ_c Q(c) h(c+a)`，
    其中 `Q̂(ξ)=Σ_c Q(c)K(ξ,c)`。
    证明四步：展开 h 定义 → `Finset.sum_comm` → `hadd` 拆 `K(ξ,c+a)` →
    重新收集。零 Weil 输入、零层论、零 ℓ-adic 封闭性。 -/
theorem theta_hat_eq_conv (w : κ → ℝ) (Q : ι → ℝ) (K : κ → ι → ℝ)
    (g : ℝ) (a : ι) (hg : g ≠ 0)
    (hadd : ∀ (ξ : κ) (i j : ι), K ξ (i + j) = K ξ i * K ξ j) :
    (∑ ξ : κ, (∑ c : ι, Q c * K ξ c) * (w ξ)⁻¹ * K ξ a)
      = g * ∑ c : ι, Q c * invSpec w K g (c + a) := by
  have hright :
      g * (∑ c : ι, Q c * ((1 / g) * ∑ ξ : κ, (w ξ)⁻¹ * K ξ (c + a)))
        = ∑ ξ : κ, ∑ c : ι, Q c * ((w ξ)⁻¹ * (K ξ c * K ξ a)) := by
    calc
      g * (∑ c : ι, Q c * ((1 / g) * ∑ ξ : κ, (w ξ)⁻¹ * K ξ (c + a)))
          = ∑ c : ι, Q c * (∑ ξ : κ, (w ξ)⁻¹ * K ξ (c + a)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro c _
        field_simp [hg]
      _ = ∑ c : ι, ∑ ξ : κ, Q c * ((w ξ)⁻¹ * (K ξ c * K ξ a)) := by
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ξ _
        rw [hadd ξ c a]
      _ = ∑ ξ : κ, ∑ c : ι, Q c * ((w ξ)⁻¹ * (K ξ c * K ξ a)) := by
        rw [Finset.sum_comm]
  calc
    (∑ ξ : κ, (∑ c : ι, Q c * K ξ c) * (w ξ)⁻¹ * K ξ a)
        = ∑ ξ : κ, ∑ c : ι, Q c * ((w ξ)⁻¹ * (K ξ c * K ξ a)) := by
      apply Finset.sum_congr rfl; intro ξ _
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro c _
      ring
    _ = g * ∑ c : ι, Q c * invSpec w K g (c + a) := by
      unfold invSpec
      exact hright.symm

/-! ### 三、平坦谱退化（AF5） -/

/-- **平坦谱 ⇒ h 是点质量**：`w≡S` ⇒ `h(i)=if i=0 then S⁻¹ else 0`。
    证：`h(i)=(1/g)S⁻¹Σ_ξ K ξ i`，而 `Σ_ξ K ξ i = Σ_ξ K ξ 0·K ξ i`（`hzero`）
    = `if 0=i then g else 0`（`horthG`）。 -/
theorem flat_invSpec_is_delta (w : κ → ℝ) (K : κ → ι → ℝ) (g S : ℝ)
    (hg : g ≠ 0)
    (hw : ∀ ξ : κ, w ξ = S)
    (hzero : ∀ ξ : κ, K ξ 0 = 1)
    (horthG : ∀ i j : ι, (∑ ξ : κ, K ξ i * K ξ j) = if i = j then g else 0) :
    ∀ i : ι, invSpec w K g i = if i = 0 then S⁻¹ else 0 := by
  intro i
  unfold invSpec
  simp_rw [hw]
  have horth0 : (∑ ξ : κ, K ξ 0 * K ξ i) = if i = 0 then g else 0 := by
    rw [horthG]
    by_cases hi : i = 0 <;> simp [hi, eq_comm]
  have hK : (∑ ξ : κ, S⁻¹ * K ξ i) = S⁻¹ * (∑ ξ : κ, K ξ 0 * K ξ i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ξ _
    rw [hzero ξ]
    ring
  rw [hK, horth0]
  by_cases hi : i = 0 <;> simp [hi, div_eq_mul_inv, hg, mul_comm, mul_left_comm, mul_assoc]

/-- **(AF5)**：平坦谱 + `hadd` ⇒ `θ̂=(g/S)Q(−a)`。
    由 (AF4)（真证）与 `flat_invSpec_is_delta` 的 δ 消元合成。 -/
theorem flat_theta_is_Q (w : κ → ℝ) (Q : ι → ℝ) (K : κ → ι → ℝ)
    (g S : ℝ) (a : ι) (hg : g ≠ 0) (hS : S ≠ 0)
    (hw : ∀ ξ : κ, w ξ = S)
    (hzero : ∀ ξ : κ, K ξ 0 = 1)
    (horthG : ∀ i j : ι, (∑ ξ : κ, K ξ i * K ξ j) = if i = j then g else 0)
    (hadd : ∀ (ξ : κ) (i j : ι), K ξ (i + j) = K ξ i * K ξ j) :
    (∑ ξ : κ, (∑ c : ι, Q c * K ξ c) * (w ξ)⁻¹ * K ξ a) = (g / S) * Q (-a) := by
  calc
    (∑ ξ : κ, (∑ c : ι, Q c * K ξ c) * (w ξ)⁻¹ * K ξ a)
        = g * ∑ c : ι, Q c * invSpec w K g (c + a) :=
      theta_hat_eq_conv w Q K g a hg hadd
    _ = g * ∑ c : ι, Q c * (if c + a = 0 then S⁻¹ else 0) := by
      apply congrArg (fun z : ℝ => g * z)
      apply Finset.sum_congr rfl; intro c _
      rw [flat_invSpec_is_delta w K g S hg hw hzero horthG (c + a)]
    _ = (g / S) * Q (-a) := by
      have hsum : (∑ c : ι, Q c * (if c + a = 0 then S⁻¹ else 0)) = Q (-a) * S⁻¹ := by
        simp [add_eq_zero_iff_eq_neg]
      rw [hsum]
      field_simp [hS]

/-! ### 四、能量法平凡界（AF6） -/

/-- **(AF6)**：`(card κ)² ≤ (Σw²)(Σw⁻²)`，有限和 Cauchy–Schwarz，
    取 `f=w`、`g=w⁻¹`、`fg=1`。等号 iff w 常数（报告层结论，未落 Lean）。 -/
theorem cs_energy_trivial (w : κ → ℝ) (hw : ∀ ξ : κ, 0 < w ξ) :
    (Fintype.card κ : ℝ) ^ 2 ≤ (∑ ξ : κ, (w ξ) ^ 2) * (∑ ξ : κ, ((w ξ)⁻¹) ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset κ))
      (f := w) (g := fun ξ : κ => (w ξ)⁻¹)
  have h1 : ∀ ξ : κ, w ξ * (w ξ)⁻¹ = 1 := fun ξ => mul_inv_cancel₀ (hw ξ).ne'
  simp_rw [h1] at h
  simpa using h

/-- **能量法平凡界的常数层形态**：`g²≤AB` ⇒ `g≤√(AB)`。
    与 (AF6) 合读：任何只用 ‖Q‖₂、‖h‖₂ 的 C–S 给 `sup|θ̂|≤√(AB)` 且 ≥ g，
    即 (W) 的平凡界；平坦谱恰是等号情形，仍差模型真值 √g/2。 -/
theorem energy_method_trivial_bound (g A B : ℝ) (hg : 0 < g)
    (hcs : g ^ 2 ≤ A * B) :
    g ≤ Real.sqrt (A * B) := by
  have h := Real.sqrt_le_sqrt hcs
  simpa [Real.sqrt_sq_eq_abs, abs_of_pos hg] using h

end InverseSpectrum

end PPrime

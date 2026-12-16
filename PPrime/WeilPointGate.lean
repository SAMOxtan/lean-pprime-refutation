import Mathlib
import PPrime.MomentOrder

/-!
# PPrime.WeilPointGate —— 点态 Weil 界 ⇒ 全阶一致矩 ⇒ 靶子

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/AB_点态Weil界与模型解.md`。

陶式切入：先解可解模型（N=p、â 为 Gauss 和型 ⇒ θ̂=(g/p)Kl(a)、Weil 界给
`|θ̂|≤2√g`），再**把机制抽成一般定理**：

  Parseval `Σ_a U²=gR²` + 点态界 `|U|≤B·R` ⇒ 对所有 k≥1，
  `Σ_a U^{2k} ≤ (B²R²)^{k-1}·gR²` —— 一次提因子，零算术内容。

即：不需要逐阶认证到 `k≈ln g`；**一个点态读出就免费给全阶一致矩**。
再与 `MomentOrder.moment_closes_target` 串接闭合靶子，并把平坦谱下的 A1
归约成同一读出。

## 承载度

5 条零占位真证：`weil_identity_double_sum`（AB1 的正交消元 Fubini 核）、
`weil_point_implies_all_moments`（AB4）、`weil_moment_is_subgaussian`（AB4→(V3)）、
`weil_point_closes_target`（串接 `moment_closes_target`）、
`flat_spectrum_A1_reduction`（AB5+AB6 清分母形态）。

ℝ 化把 `θ̂` 写作实值 `U`；`R` 抽象 RMS、`g` 抽象群大小、`lam` 抽象 `ln g`、
`B` 抽象点态 Weil 常数、`C₀`/`C`/`K` 为常数层。Weil 界 `|Kl|≤2√p`
与模型前件 `â=𝒢(χ̄)` 在报告层显式引入，不冒充已证；复值 Fourier
完整形式化未完成。

## 判定

机制抽象 + 归约层，不是 A1 的证明。甲/乙/丙按 `AD_点态Weil轮主裁.md` 实判。
三禁令零命中，命名避让防伪锁。
-/

namespace PPrime
namespace WeilPointGate

open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-! ### 一、AB1 的正交消元 Fubini 核 -/

/-- **`θ̂ = (g/p)·Kl` 的抽象恒等式**：若 `θ` 是 `ψ` 在 K-基下的展开
    （`hθ`，对应模型里 `θ(ξ)=(1/p)Σ_{u,v} χ̄_ξ(uv)e_p(u+v)` 按纤维 `uv=a` 重排），
    且 `horth` 给 δ 消元（对应 `Σ_ξ χ_ξ(t)=g·1_{t=1}`），则
    `Σ_ξ θ(ξ)K(ξ,j) = (g/p)·ψ(j)` —— (AB1) 的有限和代数核。
    证明：代入 hθ、交换双重和（`Finset.sum_comm`）、用 horth 消元。 -/
theorem weil_identity_double_sum (θ : κ → ℝ) (ψ : ι → ℝ) (K : κ → ι → ℝ)
    (g p : ℝ)
    (hθ : ∀ ξ : κ, θ ξ = (1 / p) * ∑ i : ι, ψ i * K ξ i)
    (horth : ∀ i j : ι, (∑ ξ : κ, K ξ i * K ξ j) = if i = j then g else 0) :
    ∀ j : ι, (∑ ξ : κ, θ ξ * K ξ j) = (g / p) * ψ j := by
  intro j
  simp_rw [hθ]
  calc
    (∑ ξ : κ, ((1 / p) * ∑ i : ι, ψ i * K ξ i) * K ξ j)
        = ∑ ξ : κ, ∑ i : ι, (1 / p) * (ψ i * (K ξ i * K ξ j)) := by
      apply Finset.sum_congr rfl; intro ξ _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      ring
    _ = ∑ i : ι, (1 / p) * ψ i * (∑ ξ : κ, K ξ i * K ξ j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ξ _
      ring
    _ = (g / p) * ψ j := by
      simp_rw [horth]
      simp [div_eq_mul_inv]
      ring

/-! ### 二、AB4：点态界 ⇒ 全阶一致矩（本轮核心） -/

/-- **`weil_point_implies_all_moments`**：Parseval `ΣU²=gR²` 与点态
    `|U|≤B·R` ⇒ 对任意 `k≥1`，`Σ U^{2k} ≤ (B²R²)^{k-1}·gR²`。

    证明只有三步：`U^{2k}=U²·(U²)^{k-1}`（提因子）、
    `(U²)^{k-1}≤(B²R²)^{k-1}`（`pow_le_pow_left₀`）、求和后提常数用 Parseval。
    **零算术内容、对所有 k 一致**，不出现「k≈ln g 阶递推」的困难。 -/
theorem weil_point_implies_all_moments (U : κ → ℝ) (g R B : ℝ) (k : ℕ)
    (hk : 1 ≤ k) (hR : 0 ≤ R) (hB0 : 0 ≤ B)
    (hP : (∑ a : κ, (U a) ^ 2) = g * R ^ 2)
    (hB : ∀ a : κ, |U a| ≤ B * R) :
    (∑ a : κ, (U a) ^ (2 * k)) ≤ (B ^ 2 * R ^ 2) ^ (k - 1) * g * R ^ 2 := by
  have hBR : 0 ≤ B * R := mul_nonneg hB0 hR
  have hpoint : ∀ a : κ, (U a) ^ 2 ≤ B ^ 2 * R ^ 2 := by
    intro a
    have hle : |U a| ≤ B * R := hB a
    have ha : 0 ≤ |U a| := abs_nonneg _
    have hs : |U a| ^ 2 ≤ (B * R) ^ 2 := by
      nlinarith [sq_nonneg (B * R - |U a|)]
    simpa [sq_abs, mul_pow] using hs
  calc
    (∑ a : κ, (U a) ^ (2 * k))
        = ∑ a : κ, (U a) ^ 2 * ((U a) ^ 2) ^ (k - 1) := by
      apply Finset.sum_congr rfl; intro a _
      rw [show 2 * k = 2 + 2 * (k - 1) by omega, pow_add, ← pow_mul]
    _ ≤ ∑ a : κ, (U a) ^ 2 * (B ^ 2 * R ^ 2) ^ (k - 1) := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg (U a)) (hpoint a) (k - 1)) (sq_nonneg (U a))
    _ = (B ^ 2 * R ^ 2) ^ (k - 1) * (∑ a : κ, (U a) ^ 2) := by
      rw [← Finset.sum_mul]
      ring
    _ = (B ^ 2 * R ^ 2) ^ (k - 1) * g * R ^ 2 := by
      rw [hP]
      ring

/-! ### 三、AB4 → (V3) 次高斯型矩界 -/

/-- 若 `B² ≤ C²·lam` 且 `1 ≤ C²·lam`，则 (AB4) 的界自动是 (V3) 形态：
    `Σ U^{2k} ≤ g(C²·lam·R²)^k`。
    即 `B^{2k-2} g R^{2k} ≤ C^{2k}lam^k g R^{2k}`，由常数层的幂单调得。 -/
theorem weil_moment_is_subgaussian (U : κ → ℝ) (g R B C lam : ℝ) (k : ℕ)
    (hk : 1 ≤ k) (hR : 0 ≤ R) (hB0 : 0 ≤ B)
    (hP : (∑ a : κ, (U a) ^ 2) = g * R ^ 2)
    (hB : ∀ a : κ, |U a| ≤ B * R)
    (hlam1 : 1 ≤ C ^ 2 * lam)
    (hBC : B ^ 2 ≤ C ^ 2 * lam) (hg0 : 0 ≤ g) :
    (∑ a : κ, (U a) ^ (2 * k)) ≤ g * (C ^ 2 * lam * R ^ 2) ^ k := by
  have h1 := weil_point_implies_all_moments U g R B k hk hR hB0 hP hB
  have hbase : 0 ≤ B ^ 2 * R ^ 2 := by positivity
  have hClamR : 0 ≤ C ^ 2 * lam * R ^ 2 := by positivity
  have hpow : (B ^ 2 * R ^ 2) ^ (k - 1) ≤ (C ^ 2 * lam * R ^ 2) ^ (k - 1) :=
    pow_le_pow_left₀ hbase (by nlinarith) (k - 1)
  calc
    (∑ a : κ, (U a) ^ (2 * k)) ≤ (B ^ 2 * R ^ 2) ^ (k - 1) * g * R ^ 2 := h1
    _ ≤ (C ^ 2 * lam * R ^ 2) ^ (k - 1) * g * R ^ 2 := by
      gcongr
    _ ≤ g * (C ^ 2 * lam * R ^ 2) ^ k := by
      have hstep : (C ^ 2 * lam * R ^ 2) ^ (k - 1) * R ^ 2
          ≤ (C ^ 2 * lam * R ^ 2) ^ k := by
        calc
          (C ^ 2 * lam * R ^ 2) ^ (k - 1) * R ^ 2
              ≤ (C ^ 2 * lam * R ^ 2) ^ (k - 1) * (C ^ 2 * lam * R ^ 2) := by
            gcongr
            nlinarith [hlam1]
          _ = (C ^ 2 * lam * R ^ 2) ^ k := by
            rw [show k = (k - 1) + 1 by omega]
            simp [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left hstep hg0]

/-! ### 四、串接 `moment_closes_target`：点态界 ⇒ 靶子闭合 -/

/-- **本轮机制定理**：点态 Weil 型界 + 阶数条件 `g ≤ (K²/C²)^k`
    ⇒ `∀a, U(a)^{2k} ≤ (K²·lam·R²)^k`，即开根后 `‖U‖∞ ≤ K√lam·R`。
    由 `weil_moment_is_subgaussian` 供 (V3)，再调
    `MomentOrder.moment_closes_target`。 -/
theorem weil_point_closes_target (U : κ → ℝ) (g R B C lam K : ℝ) (k : ℕ)
    (hk : 1 ≤ k) (hR : 0 ≤ R) (hRpos : 0 < R) (hB0 : 0 ≤ B)
    (hC : 0 < C) (hlam : 0 < lam) (hg0 : 0 ≤ g)
    (hP : (∑ a : κ, (U a) ^ 2) = g * R ^ 2)
    (hB : ∀ a : κ, |U a| ≤ B * R)
    (hlam1 : 1 ≤ C ^ 2 * lam)
    (hBC : B ^ 2 ≤ C ^ 2 * lam)
    (hord : g ≤ (K ^ 2 / C ^ 2) ^ k) :
    ∀ a : κ, (U a) ^ (2 * k) ≤ (K ^ 2 * lam * R ^ 2) ^ k := by
  apply PPrime.MomentOrder.moment_closes_target U g C lam R K k
    hC hlam hRpos (weil_moment_is_subgaussian U g R B C lam k
      hk hR hB0 hP hB hlam1 hBC hg0) hord

/-! ### 五、AB5 + AB6：平坦谱下 A1 归约到点态界 -/

/-- **平坦谱归约**：`S/g ≥ 0`、`R ≥ 0`（R=√g 抽象）、
    `∀c, |Q♯(c)| ≤ (S/g)·B·R`（由 `Q♯=(S/g)θ̂` 与 (AB3) 供给），
    且常数层 `B ≤ C₀·lam`（lam=√ln g 抽象），则
    `∀c, |Q♯(c)| ≤ (S/g)·(C₀·lam·R)` —— 即 A1 预算
    `C₀S√(ln g/g)` 的形态。

    含义：平坦谱 + `(a′)` 成立时，A1 不需要任何矩递推，只需 (W)
    的一个点态读出；`(a′)` 只负责 `(AB5)` 这条归一化接口。 -/
theorem flat_spectrum_A1_reduction (Qs : ι → ℝ) (S g R B C₀ lam : ℝ)
    (hSg : 0 ≤ S / g) (hR : 0 ≤ R)
    (hQ : ∀ c : ι, |Qs c| ≤ (S / g) * B * R)
    (hB : B ≤ C₀ * lam) :
    ∀ c : ι, |Qs c| ≤ (S / g) * (C₀ * lam * R) := by
  intro c
  calc
    |Qs c| ≤ (S / g) * B * R := hQ c
    _ ≤ (S / g) * (C₀ * lam) * R := by gcongr
    _ = (S / g) * (C₀ * lam * R) := by ring

end WeilPointGate

end PPrime

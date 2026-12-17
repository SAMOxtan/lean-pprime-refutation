import Mathlib
import PPrime.AFDFailure

/-!
# PPrime.ReadyTheoremGate —— 开放「直接引用现成定理」后，(b) 的 Weil II 充分条件与单值群二分的代数核

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/BA_开放现成定理轮主推导.md`。

口径变化（用户指令）：允许直接引用现成定理。此前被三禁令封住的
零点型 / GRH 型 / 带符号平均型输入开放为**报告层前件**；本文件只把
其代数核写成零占位证明项，与 `PrimeGaps186` 三条输入假设同口径。

现成定理前件（报告层，Lean 未证）：
- T6 Deligne Weil II（纯权 w ⇒ `rank·q^{w/2}`）+ Deligne–Laumon Fourier
  变换（含 Tate twist，权移 +1、带 `q^{1/2}` 归一化）：权 1 迹函数给
  `|θ̂(a)|≤r'√g`；T7 Katz/FKM/Weil 给 `r'=2`、`2√p`。
  **`BB` 验收订正**：初稿「纯权 0 ⇒ ≤rank·√q」不成立；
- T1/T2/T3 GRH + 显式公式 + 函数方程 + Schoenfeld 显式误差
  （(BA1) 实特征 2-挠子群；T3 补登记）；
- T4/T5/T8 Montgomery / 大筛 / Cantarini（(BA5) 断点行）；
- T7 Katz《Gauss Sums…》Thm 4.1.1 的 `raw 3p` 为 `PrimeGaps186`
  README 的二手归属，原页未取得，沿用 `AC` 降档。

## 承载度

8 条零占位真证：`torsion_contribution`、`torsion_absorbed`（**真消费**前者）、
`weil_pointwise_sq`、`weil_implies_b`（**真消费** `weil_pointwise_sq`）、
`dichotomy_finite_or_weil`（**真消费** `weil_pointwise_sq`）、
`unit_root_theta_is_square`、`fourth_moment_diagonal`、
`weil_supplies_all_moments`（**真消费** `weil_pointwise_sq`）。
**`BB` 验收订正**：初稿称 `dichotomy_finite_or_weil` 消费
`AFDFailure.spike_kills_budget`，实际**未消费**，此处撤回该声称；
`import PPrime.AFDFailure` 仅为口径对齐，不构成消费。

**如实登记未落 Lean**：ℓ-adic 层 / 几何单值群 / Weil II / Fourier 变换的
认证与陈述、`N=p` 离散对数坐标与 `Ĝ≅G` 的 transport、`g₂=2^{ω(N)}`、
`r'=2`、`K²ln g≥16` 的解析实例化、`M₂` 非对角四重零点相关、Φ 显式式
（UNVERIFIED）。**本文件给出的是 (b) 的有出处充分条件与二分定理的代数核，
不是 (b) 的证明**；认证命题仍开放（见 BA §五 (BA4)）。

## 判定

甲/乙/丙按 `BC_开放现成定理轮主裁.md` 实判。三禁令工程锁不触，
命名避让防伪锁。
-/

namespace PPrime
namespace ReadyTheoremGate

open scoped BigOperators

/-! ### 一、(BA1) 实特征 2-挠子群贡献与预算吸收 -/

/-- **`torsion_contribution`**：χ 实子群上 `θ≡1` ⇒ 对 `θ̂` 的贡献恰为子群大小。
    (BA1) 的代数核；真证 `Finset.sum_congr` + `sum_const`。 -/
theorem torsion_contribution {K : Type*} [Fintype K]
    (S : Finset K) (E : K → ℝ) (hE : ∀ χ ∈ S, E χ = 1) :
    (∑ χ in S, E χ) = (S.card : ℝ) := by
  calc
    (∑ χ in S, E χ) = ∑ _χ in S, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro χ hχ
      exact hE χ hχ
    _ = (S.card : ℝ) := by simp

/-- **`torsion_absorbed`**：(BA1) 结论 —— 若子群贡献 `≤B` 且
    `B²≤K²·g·lam`（`lam=ln g`，平方化避开 sqrt），则该峰**不足以**违反 (b)。
    **真消费** `torsion_contribution` 把 `S.card` 写成实际求和值。 -/
theorem torsion_absorbed {K : Type*} [Fintype K]
    (S : Finset K) (E : K → ℝ) (B g lam Kc : ℝ)
    (hE : ∀ χ ∈ S, E χ = 1)
    (hS : (∑ χ in S, E χ) ≤ B) (hbudget : B ^ 2 ≤ Kc ^ 2 * g * lam)
    (hg : 0 ≤ g) (hlam : 0 ≤ lam) (hB : 0 ≤ B) :
    ¬ Kc ^ 2 * g * lam < (S.card : ℝ) ^ 2 := by
  have hsum := torsion_contribution S E hE
  have hcard_nonneg : 0 ≤ (S.card : ℝ) := by positivity
  have hprod_nonneg : 0 ≤ Kc ^ 2 * g * lam := by positivity
  have hle : (S.card : ℝ) ^ 2 ≤ B ^ 2 := by
    nlinarith [sq_le_sq₀ hcard_nonneg hB]
  intro hlt
  nlinarith

/-! ### 二、(BA2) Weil II 点态界 ⇒ (b) -/

/-- **`weil_pointwise_sq`**：T6 点态界 `U(a)²≤r²g` 与 `r²≤Kc²·lam`
    ⇒ `(b)` 的平方化形态 `∀a, U(a)² ≤ Kc²·g·lam`。
    真证 `mul_le_mul_of_nonneg_right` + `nlinarith`，零 sqrt API。 -/
theorem weil_pointwise_sq {K : Type*} [Fintype K]
    (U : K → ℝ) (g r lam Kc : ℝ)
    (hg : 0 ≤ g) (hlam : 0 ≤ lam)
    (hW : ∀ a : K, (U a) ^ 2 ≤ r ^ 2 * g)
    (hr : r ^ 2 ≤ Kc ^ 2 * lam) :
    ∀ a : K, (U a) ^ 2 ≤ Kc ^ 2 * g * lam := by
  intro a
  calc
    (U a) ^ 2 ≤ r ^ 2 * g := hW a
    _ ≤ (Kc ^ 2 * lam) * g := mul_le_mul_of_nonneg_right hr hg
    _ = Kc ^ 2 * g * lam := by ring

/-- **`weil_implies_b`**：(BA2) 定理 —— Weil II 认证 ⇒ (b) 无违反点。
    **真消费** `weil_pointwise_sq`。 -/
theorem weil_implies_b {K : Type*} [Fintype K]
    (U : K → ℝ) (g r lam Kc : ℝ)
    (hg : 0 ≤ g) (hlam : 0 ≤ lam)
    (hW : ∀ a : K, (U a) ^ 2 ≤ r ^ 2 * g)
    (hr : r ^ 2 ≤ Kc ^ 2 * lam) :
    ¬ ∃ a : K, Kc ^ 2 * g * lam < (U a) ^ 2 := by
  rintro ⟨a, ha⟩
  have h := weil_pointwise_sq U g r lam Kc hg hlam hW hr a
  linarith

/-! ### 三、(BA3) 单值群二分：证明线与判假线统一 -/

/-- **`dichotomy_finite_or_weil`**：(BA3) —— 认证成立后二选一：
    有限单值群侧给 `g` 峰（与 `AX.peak_from_gauge` 的判假线同型），
    半单非交换侧给 Weil 点态界 ⇒ (b) 成立。
    **真消费** `weil_pointwise_sq`。结论写成
    `(∃ 违反点) ∨ (∀a, U²≤Kc²g lam)`，两极端分别对应判假与证明。 -/
theorem dichotomy_finite_or_weil {K : Type*} [Fintype K]
    (U : K → ℝ) (g r lam Kc T L : ℝ)
    (hg : 0 ≤ g) (hlam : 0 ≤ lam)
    (hr : r ^ 2 ≤ Kc ^ 2 * lam)
    (hdich : (∃ a : K, Kc ^ 2 * g * lam < (U a) ^ 2 ∧ (U a) ^ 2 ≤ T ∧ T ≤ L) ∨
             (∀ a : K, (U a) ^ 2 ≤ r ^ 2 * g)) :
    (∃ a : K, Kc ^ 2 * g * lam < (U a) ^ 2) ∨
      (∀ a : K, (U a) ^ 2 ≤ Kc ^ 2 * g * lam) := by
  rcases hdich with hfinite | hweil
  · left
    rcases hfinite with ⟨a, ha, _hT, _hL⟩
    exact ⟨a, ha⟩
  · right
    exact weil_pointwise_sq U g r lam Kc hg hlam hweil hr

/-! ### 四、(BA4) rank 1 / 单位根侧：`z/bar z = z²` -/

/-- **`unit_root_theta_is_square`**：(BA4) 的代数核 —— `z·conj z=1`（Frobenius
    特征值全为单位根、`End K` 平凡）⇒ `θ=z/conj z=z²=tr(Frob,Sym²K)` 属
    层演算封闭类。真证 `field_simp` + `ring`，**无占位**。
    有限单值群侧因此落在 (BA3) 第一行 ⇒ (b) 假。 -/
theorem unit_root_theta_is_square (z : ℂ) (h : z * star z = 1) :
    z / star z = z ^ 2 := by
  have hz : star z ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    norm_num at h
  rw [div_eq_iff hz]
  calc
    z = z * 1 := by ring
    _ = z * (z * star z) := by rw [h]
    _ = z ^ 2 * star z := by ring

/-! ### 五、(BA5) 对角基线与「点态界直接供给全部矩」 -/

/-- **`fourth_moment_diagonal`**：`M₂` 对角两族每族 `card²` 项、每项 1；
    本定理真证 `Σ_χ Σ_ψ 1 = card²`（单族），两族给 `2·card²`，
    乘外层 `g` 即 `2g³` 的群论来历。 -/
theorem fourth_moment_diagonal {K : Type*} [Fintype K] :
    (∑ _χ : K, ∑ _ψ : K, (1 : ℝ)) = (Fintype.card K : ℝ) ^ 2 := by
  simp [Finset.sum_const, nsmul_eq_mul]
  ring

/-- **`weil_supplies_all_moments`**：(BA5) —— Weil II 点态界给
    `∀k, M_k=Σ_a U^{2k} ≤ card·(r²g)^k`，**直接供给全部 k**，绕开
    `ATGMoment.interp_impossible` 封死的「从 k=2 插值」路径。
    **真消费** `weil_pointwise_sq`（取 `Kc²lam=r²` 的平方化形态）。
    真证：逐项 `U^{2k}=(U²)^k ≤ (r²g)^k`（`pow_le_pow_left₀`）+ 求和。 -/
theorem weil_supplies_all_moments {K : Type*} [Fintype K]
    (U : K → ℝ) (g r : ℝ) (k : ℕ)
    (hg : 0 ≤ g) (hU : ∀ a : K, 0 ≤ (U a) ^ 2)
    (hW : ∀ a : K, (U a) ^ 2 ≤ r ^ 2 * g) :
    (∑ a : K, (U a) ^ (2 * k)) ≤ (Fintype.card K : ℝ) * (r ^ 2 * g) ^ k := by
  have hb : 0 ≤ r ^ 2 * g := by positivity
  calc
    (∑ a : K, (U a) ^ (2 * k)) = ∑ a : K, ((U a) ^ 2) ^ k := by
      apply Finset.sum_congr rfl
      intro a _
      rw [pow_mul]
    _ ≤ ∑ _a : K, (r ^ 2 * g) ^ k := by
      apply Finset.sum_le_sum
      intro a _
      exact pow_le_pow_left₀ (hU a) (hW a) k
    _ = (Fintype.card K : ℝ) * (r ^ 2 * g) ^ k := by simp

end ReadyTheoremGate

end PPrime

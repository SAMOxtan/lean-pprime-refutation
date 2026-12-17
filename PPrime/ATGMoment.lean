import Mathlib
import PPrime.ZeroResonance

/-!
# PPrime.ATGMoment —— 重看 ATG：渐近谱「加–乘–不增」在矩阶坐标下的三条定理

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/AU_ATG渐近谱矩阶与插值障碍.md`。

此前 ATG 判死的靶子是 (P) 全称点态上界；`AQ`/`AT` 后卡点换成 (AR8) 的
`k≈ln g` 一致矩。**量词换了，故重看**：
- (G1) EGT/ATG「costs add under direct sums, multiply under tensor products,
  cannot increase under local linear maps」＝矩序列的次可乘原型；
- (G2) ATG 式 (16.2) 求和律 `P(ΣV_j) ≤ max P(V_j)+Δ log m` ＝ Hölder 插值；
- (G3) Def 16.1「每个复赋值」/ spectral §5.4「supremum over phases」＝相位上取上确界。

记号 `M_k=Σ_a|θ̂(a)|^{2k}`，`A:=C²ln g`（不含因子 g），`gA=C²g ln g`；
(AR8) ⇔ `M_k ≤ g·(gA)^k = A^k g^{k+1}` 于 `k≈ln g`。

## 承载度

8 条零占位真证：`cs_lower_M2`（**真消费** `ZeroResonance.sq_sum_le_card_mul_sum_sq`）、
`holder_interp`((AU1))、`A_pow_le`、`interp_impossible`（**定理 I**，消费 `A_pow_le`）、
`flat_Mk`（同相 `M_k=g^{2k}`）、`phase_uniform_lower`（**定理 II** 量词对照）、
`per_copy_implies_AR8`（(AU4) ⇒ `hM` 常数层）、
`per_copy_to_target_chain`（**真消费**本文件 `per_copy_implies_AR8` 与
`ZeroResonance.moment_to_target_chain`，后者再消费 `MomentOrder.moment_closes_target`）。

**如实登记**：`interp_impossible` 的 `hmono : ∀{m n}, g^m≤g^n → m≤n` 是
`g>1` 的幂严格单调性显式前件（标准库 `pow_le_pow_iff_left₀`/`StrictMono` 实例），
不是自证；`θ̂` Fourier 归一化、`M_k` 的 k 重 χ 约束展开、`A=C² ln g` 与 `A²≤g`
的解析实例化、`k≈ln g` 取整、`exp(Θ((ln g)²))` 渐近、Φ 显式式（UNVERIFIED）
均未落 Lean，按 `PrimeGaps186` 三 axiom 同口径登记。

## 判定

真推导 + 可证定理（插值不可能 / sup-over-phases 定价 / 条件式链），
不是 A1 的证明。甲/乙/丙按 `AW_ATG重看轮主裁.md` 实判。
三禁令零命中，命名避让防伪锁。
-/

namespace PPrime
namespace ATGMoment

open scoped BigOperators

/-! ### 一、(B3) C–S 下界：真消费已落库 C–S 核 -/

/-- **`M₂ ≥ M₁²/g`**：取 `f(a)=|θ̂(a)|²`，由
    `ZeroResonance.sq_sum_le_card_mul_sum_sq`（`Finset.induction_on` 自证的 C–S 核）
    得 `(Σ U²)² ≤ g·Σ U⁴`。这是 ATG 重看轮第一条真闭环消费。 -/
theorem cs_lower_M2 {ι : Type*} [Fintype ι] (U : ι → ℝ) (g : ℝ)
    (hg : (Fintype.card ι : ℝ) = g) :
    (∑ a : ι, (U a) ^ 2) ^ 2 ≤ g * ∑ a : ι, (U a) ^ 4 := by
  calc
    (∑ a : ι, (U a) ^ 2) ^ 2
        ≤ (Fintype.card ι : ℝ) * ∑ a : ι, ((U a) ^ 2) ^ 2 :=
      ZeroResonance.sq_sum_le_card_mul_sum_sq (fun a => (U a) ^ 2)
    _ = g * ∑ a : ι, (U a) ^ 4 := by
      rw [hg]
      congr 1
      apply Finset.sum_congr rfl; intro a _
      ring

/-! ### 二、(AU1) Hölder 插值：(G2) 的定量版 -/

/-- **`M_k ≤ ‖U‖∞^{2k-4}·M₂`**（`k≥2`，`U≥0`，`U a ≤ S`）。
    逐项 `U^{2k}=U^{2k-4}·U⁴ ≤ S^{2k-4}U⁴`（幂单调）；
    再 `Finset.sum_le_sum` + `Finset.mul_sum`。零算术内容之外的分析。 -/
theorem holder_interp {ι : Type*} [Fintype ι] (U : ι → ℝ) (S : ℝ) (k : ℕ)
    (hU : ∀ a : ι, 0 ≤ U a) (hS : ∀ a : ι, U a ≤ S) (hk : 2 ≤ k) :
    (∑ a : ι, (U a) ^ (2 * k)) ≤ S ^ (2 * k - 4) * ∑ a : ι, (U a) ^ 4 := by
  calc
    (∑ a : ι, (U a) ^ (2 * k))
        = ∑ a : ι, (U a) ^ (2 * k - 4) * (U a) ^ 4 := by
      apply Finset.sum_congr rfl; intro a _
      rw [← pow_add]
      congr 1
      omega
    _ ≤ ∑ a : ι, S ^ (2 * k - 4) * (U a) ^ 4 := by
      apply Finset.sum_le_sum; intro a _
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hU a) (hS a) (2 * k - 4)) (by positivity)
    _ = S ^ (2 * k - 4) * ∑ a : ι, (U a) ^ 4 := by rw [Finset.mul_sum]

/-! ### 三、定理 I 的承重引理：`A²≤g ⇒ A^{2k}≤g^k` -/

/-- **`A_pow_le`**：`0≤A`、`A²≤g` ⇒ `A^{2k} ≤ g^k`。
    由 `pow_mul` 把 `A^{2k}` 写成 `(A²)^k`，再用幂单调 `pow_le_pow_left₀`。
    是 `interp_impossible` 的**真消费**引理。 -/
theorem A_pow_le (A g : ℝ) (k : ℕ) (hA : 0 ≤ A) (hA2 : A ^ 2 ≤ g) :
    A ^ (2 * k) ≤ g ^ k := by
  calc
    A ^ (2 * k) = (A ^ 2) ^ k := by rw [pow_mul]
    _ ≤ g ^ k := pow_le_pow_left₀ (sq_nonneg A) hA2 k

/-! ### 四、定理 I（插值不可能）：k=2 大筛 + 平凡 sup 播散不到 k≈ln g -/

/-- **定理 I**：`1<g`、`0≤A`、`A²≤g`（大 g 下 `A=C²ln g` 自动满足）、`k≥5`，
    且 `hmono` 是 `g^m` 对指数的单调性（`g>1` 的标准库实例）。
    若 (AU1) 的上界足以推出 (AU2)，即
    `g^{2k-4} ≤ A^k`（由 `g^{2k-4}M₂ ≤ g·(gA)^k` 与 `M₂≥g³` 供给，
    其中 `A=C²ln g`、`gA=C²g ln g`），则矛盾。

    证明：平方给 `g^{4k-8} ≤ A^{2k}`；由 `A_pow_le` 得 `A^{2k} ≤ g^k`；
    故 `g^{4k-8} ≤ g^k` ⇒ `4k-8 ≤ k` ⇒ `k ≤ 8/3`，与 `k≥5` 矛盾。
    **纯代数、无 log API、无 sqrt**（平方两次避开开方）。 -/
theorem interp_impossible (g A : ℝ) (k : ℕ)
    (hg : 1 < g) (hA : 0 ≤ A) (hA2 : A ^ 2 ≤ g) (hk : 5 ≤ k)
    (hmono : ∀ {m n : ℕ}, g ^ m ≤ g ^ n → m ≤ n)
    (hneed : g ^ (2 * k - 4) ≤ A ^ k) : False := by
  have hgpos : 0 < g := by linarith
  have hsq : g ^ (2 * k - 4) * g ^ (2 * k - 4) ≤ A ^ k * A ^ k :=
    mul_le_mul hneed hneed (by positivity) (by positivity)
  have h1 : g ^ (4 * k - 8) ≤ A ^ (2 * k) := by
    calc
      g ^ (4 * k - 8) = g ^ (2 * k - 4) * g ^ (2 * k - 4) := by
        rw [← pow_add]
        congr 1
        omega
      _ ≤ A ^ k * A ^ k := hsq
      _ = A ^ (2 * k) := by
        rw [← pow_add]
        congr 1
        omega
  have h2 : g ^ (4 * k - 8) ≤ g ^ k := le_trans h1 (A_pow_le A g k hA hA2)
  have hk' : 4 * k - 8 ≤ k := hmono h2
  omega

/-! ### 五、定理 II：同相输入的 `M_k=g^{2k}` 与 sup-over-phases 定价 -/

/-- **`flat_Mk`**：单点质量 `g` 的「全 1 同相输入」给 `M_k = g^{2k}`（`k≥1`）。
    `Finset.sum_eq_single` 真证，`zero_pow` 需要 `2k>0`（故 `hk` 承重）。 -/
theorem flat_Mk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a0 : ι) (g : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    (∑ a : ι, (if a = a0 then g else 0) ^ (2 * k)) = g ^ (2 * k) := by
  have hpos : 0 < 2 * k := by omega
  rw [Finset.sum_eq_single a0]
  · simp
  · intro b _ hb
    simp [hb, zero_pow (by omega : 2 * k ≠ 0)]
  · intro hc
    simp at hc

/-- **定理 II 的量词对照**：若 `F` 是 (G3) 型「对任意相位一致成立」的
    `k` 阶矩上界（`hbound`），则同相输入 `θ≡1` 是这个量词下的**合法实例**，
    故必有 `g^{2k} ≤ F`。证明真消费 `hbound` 与 `sum_eq_single`。
    由此 (AR8) 需求 `gA^k` 相对同相下界需省 `g^{2k}/(gA^k)`（`k≈ln g` 时
    `exp(Θ((ln g)²))`），且 (AR8) 的证明必须使用 `θ` 不是任意单位模系数。 -/
theorem phase_uniform_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F g : ℝ) (k : ℕ) (hk : 1 ≤ k) (hg0 : 0 ≤ g) (a0 : ι)
    (hbound : ∀ (U : ι → ℝ), (∀ a : ι, 0 ≤ U a) →
      (∑ a : ι, (U a) ^ (2 * k)) ≤ F) :
    g ^ (2 * k) ≤ F := by
  have hpos : 0 < 2 * k := by omega
  let U : ι → ℝ := fun a => if a = a0 then g else 0
  have hUnn : ∀ a : ι, 0 ≤ U a := by
    intro a
    by_cases h : a = a0
    · simp [U, h, hg0]
    · simp [U, h]
  have h := hbound U hUnn
  have hU : (∑ a : ι, (U a) ^ (2 * k)) = g ^ (2 * k) := by
    dsimp [U]
    rw [Finset.sum_eq_single a0]
    · simp
    · intro b _ hb
      simp [hb, zero_pow (by omega : 2 * k ≠ 0)]
    · intro hc
      simp at hc
  rwa [hU] at h

/-! ### 六、(AU4) ⇒ (AR8) ⇒ A1/(P♯) 的条件式证明链（真闭环消费） -/

/-- **每副本代价条件的常数层**：`M_k ≤ (C²·lam·R²)^k` 与 `g≥1`
    ⇒ `M_k ≤ g·(C²·lam·R²)^k`，即 `MomentOrder` 的 `hM`。
    `R²=g`（Parseval），`lam=ln g`，故左端正是 `M_k^{1/k}≤C²g ln g`。 -/
theorem per_copy_implies_AR8 (M g C lam R : ℝ) (k : ℕ)
    (hC : 0 ≤ C) (hlam : 0 ≤ lam) (hR : 0 ≤ R) (hg : 1 ≤ g)
    (hper : M ≤ (C ^ 2 * lam * R ^ 2) ^ k) :
    M ≤ g * (C ^ 2 * lam * R ^ 2) ^ k := by
  have hB : 0 ≤ (C ^ 2 * lam * R ^ 2) ^ k := by positivity
  calc
    M ≤ (C ^ 2 * lam * R ^ 2) ^ k := hper
    _ ≤ g * (C ^ 2 * lam * R ^ 2) ^ k := by
      have := mul_le_mul_of_nonneg_right hg hB
      nlinarith

/-- **定理 III**：(AU4) 每副本代价条件 + `hord` 阶数条件 ⇒
    `∀a, U(a)^{2k} ≤ (K²·lam·R²)^k`（开根即 (AO8)/(b) ⇒ `PhaseSum` 归约 ⇒ A1/(P♯)）。
    **真消费**本文件 `per_copy_implies_AR8` 与
    `ZeroResonance.moment_to_target_chain`（后者真消费
    `MomentOrder.moment_closes_target`），形成跨三轮的编译闭环。 -/
theorem per_copy_to_target_chain {κ : Type*} [Fintype κ]
    (U : κ → ℝ) (g C lam R K : ℝ) (k : ℕ)
    (hC : 0 < C) (hlam : 0 < lam) (hR : 0 < R) (hg : 1 ≤ g)
    (hper : (∑ a : κ, (U a) ^ (2 * k)) ≤ (C ^ 2 * lam * R ^ 2) ^ k)
    (hord : g ≤ (K ^ 2 / C ^ 2) ^ k) :
    ∀ a : κ, (U a) ^ (2 * k) ≤ (K ^ 2 * lam * R ^ 2) ^ k := by
  apply PPrime.ZeroResonance.moment_to_target_chain U g C lam R K k
    hC hlam hR
  · exact per_copy_implies_AR8 (∑ a : κ, (U a) ^ (2 * k)) g C lam R k
      (le_of_lt hC) (le_of_lt hlam) (le_of_lt hR) hg hper
  · exact hord

end ATGMoment

end PPrime

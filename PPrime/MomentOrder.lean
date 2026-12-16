import Mathlib

/-!
# PPrime.MomentOrder —— 关联和判据的效力：4 阶不足，2k 阶（k≈ln g）才是靶子

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/V_关联和与矩阶定价.md`。

上一轮留下的下一步是「算 θ 的 4 阶关联和，看 O(g²) 随机型还是 O(g³) 结构化」。
本轮先核算**这个判据的效力**：4 阶关联和 `T₄` 满足
`Σ_a|û|⁴ = g·T₄`，`T₄≈2‖u‖₂⁴`（随机型）⇒ `sup ≤ 2^{1/4}g^{3/4}`，
而目标 `sup ≤ K√ln g·RMS = K g^{1/2}√ln g`，差 `g^{1/4}/√ln g` —— **幂次差**。
一般 2k 阶矩给 `sup ≤ g^{1/(2k)}·C√k·‖u‖₂`；要 `g^{1/(2k)}` 是常数需 `k ≳ ln g`。

于是「4 阶关联和」是**必要不充分**止损信号，真判据是 `k≈ln g` 阶一致矩。

## 本文件真证的内容（ℝ 化，清分母版，无 rpow / 无 log API）

`moment_point_bound`、`moment_order_price`、`fourth_moment_insufficient`、
`moment_closes_target`、`k1_parseval_no_spike` 全部零占位真证，只用
`Finset.single_le_sum`、`mul_pow`、`mul_le_mul_right`、`ring`、`field_simp`、`positivity`。
ℝ 化把 `|û|` 写成实值 `U`；`g` 为群大小抽象、`lam` 抽象 `ln g`、`R` 抽象 RMS、
`C` 为 Λ 型常数、`K` 为目标常数。

(V1)(V2) 的有限和 Fubini 展开是报告层完整推导，未落 Lean（与上轮
`fubini_weight` 同型，四重 `Finset.sum_comm` + 点态 `ring`，可枚举工程量）。

## 判定

判据层，不是 A1 的证明。甲/乙/丙按 `W_关联和轮主裁.md` 实判。
三禁令零命中，命名避让防伪锁。
-/

namespace PPrime
namespace MomentOrder

open scoped BigOperators

variable {κ : Type*} [Fintype κ]

/-! ### 一、偶次幂非负 + 单点矩界 -/

/-- `2k` 为偶数 ⇒ `U b ^(2*k) ≥ 0`。 -/
theorem even_pow_nonneg (U : κ → ℝ) (k : ℕ) (b : κ) :
    0 ≤ (U b) ^ (2 * k) := by
  rw [show 2 * k = k + k by omega]
  rw [pow_add]
  exact mul_self_nonneg _

/-- **矩 → 逐点**：`Σ_a U^{2k} ≤ g·B^k` ⇒ `∀a, U(a)^{2k} ≤ g·B^k`。
    由偶次幂非负经 `Finset.single_le_sum` 一步得，零算术内容。 -/
theorem moment_point_bound (U : κ → ℝ) (g B : ℝ) (k : ℕ)
    (hM : (∑ a, (U a) ^ (2 * k)) ≤ g * B ^ k) :
    ∀ a, (U a) ^ (2 * k) ≤ g * B ^ k := by
  intro a
  have hsingle : (U a) ^ (2 * k) ≤ ∑ b, (U b) ^ (2 * k) :=
    Finset.single_le_sum (s := Finset.univ)
      (f := fun b : κ => (U b) ^ (2 * k))
      (fun b _ => even_pow_nonneg U k b) (Finset.mem_univ a)
  exact le_trans hsingle hM

/-! ### 二、矩阶定价：k 必须达到 ln g 量级 -/

/-- 因子分解恒等式：`(K²·lam·R²)^k = (K²/C²)^k · (C²·lam·R²)^k`。 -/
theorem factor_moment (C lam R K : ℝ) (k : ℕ) (hC : 0 < C) :
    (K ^ 2 * lam * R ^ 2) ^ k =
      (K ^ 2 / C ^ 2) ^ k * (C ^ 2 * lam * R ^ 2) ^ k := by
  calc
    (K ^ 2 * lam * R ^ 2) ^ k =
        ((K ^ 2 / C ^ 2) * (C ^ 2 * lam * R ^ 2)) ^ k := by
      congr 1
      field_simp [hC.ne']
      ring
    _ = (K ^ 2 / C ^ 2) ^ k * (C ^ 2 * lam * R ^ 2) ^ k := by rw [mul_pow]

/-- **矩阶定价定理**：设次高斯型矩界 `Σ_a U^{2k} ≤ g·(C²·lam·R²)^k`，
    目标幅度平方 `H²=K²·lam·R²`。若 k 阶矩足以把逐点界压到 `H^{2k}`，
    即 `g·(C²lamR²)^k ≤ (K²lamR²)^k`，则

        g ≤ (K²/C²)^k .

    清分母写法避开了 log API：`g^{1/k} ≤ K²/C²` 即 `k ≳ ln g / ln(K²/C²)`。
    这就是 `g^{1/(2k)}` 被压成常数所需的**阶数**，不是经验匹配。 -/
theorem moment_order_price (g C lam R K : ℝ) (k : ℕ)
    (hC : 0 < C) (hlam : 0 < lam) (hR : 0 < R)
    (h : g * (C ^ 2 * lam * R ^ 2) ^ k ≤ (K ^ 2 * lam * R ^ 2) ^ k) :
    g ≤ (K ^ 2 / C ^ 2) ^ k := by
  have hBpos : 0 < (C ^ 2 * lam * R ^ 2) ^ k := by positivity
  rw [factor_moment C lam R K k hC] at h
  exact (mul_le_mul_right hBpos).mp h

/-! ### 三、4 阶不足（上一轮口径的 Lean 形态） -/

/-- **4 阶矩不蕴含目标**：若群大小超过 `(K²/C²)²`（常数级的平方），
    则 `(K²lamR²)² < g·(C²lamR²)²`，即 k=2 的矩界
    `Σ_a U⁴ ≤ g(C²lamR²)²` 与「目标幅度被超出」相容 —— 4 阶关联和
    **判不出也无以推出** `‖û‖∞ ≤ K√lam·R`。与 `U` 主裁 §六.1 的订正对应。 -/
theorem fourth_moment_insufficient (g C lam R K : ℝ)
    (hC : 0 < C) (hlam : 0 < lam) (hR : 0 < R)
    (hg : (K ^ 2 / C ^ 2) ^ 2 < g) :
    (K ^ 2 * lam * R ^ 2) ^ 2 < g * (C ^ 2 * lam * R ^ 2) ^ 2 := by
  have hBpos : 0 < (C ^ 2 * lam * R ^ 2) ^ 2 := by positivity
  rw [factor_moment C lam R K 2 hC]
  exact mul_lt_mul_of_pos_right hg hBpos

/-! ### 四、矩阶条件 + 次高斯矩 ⇒ 靶子闭合 -/

/-- 若阶数条件 `g ≤ (K²/C²)^k` 成立（k≈ln g），且 `2k` 阶矩满足
    次高斯型界，则每个点的 `2k` 次幂被目标幅度的 `2k` 次幂控制：
    `∀a, U(a)^{2k} ≤ (K²·lam·R²)^k`。开 `2k` 次根即
    `|U(a)| ≤ K√lam·R`（差常数因子 `g^{1/(2k)}≈√e`，已吸收进 K）。
    这是 (V3)+(V4) 的 Lean 形态。 -/
theorem moment_closes_target (U : κ → ℝ) (g C lam R K : ℝ) (k : ℕ)
    (hC : 0 < C) (hlam : 0 < lam) (hR : 0 < R)
    (hM : (∑ a, (U a) ^ (2 * k)) ≤ g * (C ^ 2 * lam * R ^ 2) ^ k)
    (hord : g ≤ (K ^ 2 / C ^ 2) ^ k) :
    ∀ a, (U a) ^ (2 * k) ≤ (K ^ 2 * lam * R ^ 2) ^ k := by
  intro a
  have hp := moment_point_bound U g (C ^ 2 * lam * R ^ 2) k hM a
  rw [factor_moment C lam R K k hC]
  exact le_trans hp (mul_le_mul_of_nonneg_right hord (by positivity))

/-! ### 五、k=1（Parseval 层）不能排除单点离群 -/

/-- `Σ_a U(a)² = g·R²` 且某点 `H ≤ |U(a₀)|` ⇒ `H² ≤ g R²`。
    取 `H=K√(lam)·R` 时该必要条件恒满足（只要 `K²lam ≤ g`），
    故 Parseval/`k=1` 矩在量词上不可能排除单点共振。
    与 `IntermediateBridge.parseval_cannot_exclude_spike` 同型、此处独立复证，
    使「k=1 零信息 → k=2 必要不充分 → k≈ln g 才是判据」三段在同一文件内闭合。 -/
theorem k1_parseval_no_spike (U : κ → ℝ) (g R H : ℝ) (hH : 0 ≤ H)
    (hP : (∑ a, (U a) ^ 2) = g * R ^ 2)
    (a0 : κ) (hspike : H ≤ |U a0|) :
    H ^ 2 ≤ g * R ^ 2 := by
  have hsingle : (U a0) ^ 2 ≤ ∑ a, (U a) ^ 2 :=
    Finset.single_le_sum (s := Finset.univ)
      (f := fun a : κ => (U a) ^ 2)
      (fun a _ => sq_nonneg (U a)) (Finset.mem_univ a0)
  rw [hP] at hsingle
  nlinarith [sq_abs (U a0)]

end MomentOrder

end PPrime

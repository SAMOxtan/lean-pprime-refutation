import Mathlib
import PPrime.MomentOrder

/-!
# PPrime.ZeroResonance —— 零点共振、对角主导与 χ-大筛归约

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/AR_零点共振对角主导与大筛归约.md`。

承接 `AQ` §五两条真实算术估计。**本轮订正前轮 (AO5)**：
Parseval + Riemann–von Mangoldt **不是**「强制零点相位和自带 √ln N 相消」
（`(ln N)²` 是「完全同相锁定」的极端值，随机/对角主导相位已给 `Θ(ln N)`），
而是**认证「对角主导 / 交叉项 χ 平均消失 + 常数匹配」**。

- **黎曼**：零点计数写成 Stieltjes 积分 `Σ_ρ f(γ)= (ln N/2π)∫f +O(lnln N)`；
- **高斯**：`|Σ_ρ c_ρ u_ρ|²` 分裂为 `diag + off`，C–S 有限和形态；
- **欧拉**：`(χ₁χ₂=χ₃χ₄)` 配对 δ 消元给随机型系数 2 的群论来历；
- **笛卡尔**：每步拆到自明单元并核层属（模方层 vs 绝对辐角层）。

## 承载度

10 条零占位真证：`sum_product_split`、`diag_is_modulus_layer`、
`pair_delta_internal`、`group_cancel_right`、`T4_offdiag_small_bound`、
`structural_IP_lower`、`sq_sum_le_card_mul_sum_sq`、`zeros_sup_le_moment`、
`offdiag_mean_zero_implies_diag_equality`、
`moment_to_target_chain`（**真消费** `PPrime.MomentOrder.moment_closes_target`，形成闭环）。

**如实登记未落 Lean**：Riemann–von Mangoldt Stieltjes 形式、Montgomery 对关联
`off_χ=o(ln N)`、(AR6) 完整四重 Fourier 展开与 χ 约束求和、`I(χ)` 显式估计、
`Φ̃` L² 常数 `C_Φ`、(AR8) 的 k 重矩陈述；GRH/零点计数/Φ 四条为经典定理级或
显式前件。复值 Fourier 完整形式化与 `arg` 读出仍未落 Lean。

## 判定

证明层 + 订正层，不是 A1 的证明。甲/乙/丙按 `AT_零点共振轮主裁.md` 实判。
三禁令零命中，命名避让防伪锁。
-/

namespace PPrime
namespace ZeroResonance

open scoped BigOperators

/-! ### 一、(AR3) 高斯式平方和分裂：diag + off -/

/-- **双和分裂恒等式**（(AR3) 的代数核）：
    `Σ_{r,r'} A(r,r') = Σ_r A(r,r) + Σ_{r,r'} [r≠r'] A(r,r')`。
    逐项 `by_cases` + `Finset.sum_add_distrib`，真证无前件。 -/
theorem sum_product_split {R : Type*} [Fintype R] [DecidableEq R]
    (A : R → R → ℂ) :
    (∑ r : R, ∑ r' : R, A r r')
      = (∑ r : R, A r r)
        + ∑ r : R, ∑ r' : R, (if r = r' then 0 else A r r') := by
  have hsplit : ∀ r : R, (∑ r' : R, A r r')
      = A r r + ∑ r' : R, (if r = r' then 0 else A r r') := by
    intro r
    calc
      (∑ r' : R, A r r')
          = ∑ r' : R, ((if r = r' then A r r' else 0)
              + (if r = r' then 0 else A r r')) := by
        apply Finset.sum_congr rfl; intro r' _
        by_cases h : r = r'
        · simp [h]
        · simp [h]
      _ = (∑ r' : R, (if r = r' then A r r' else 0))
            + ∑ r' : R, (if r = r' then 0 else A r r') := by
        rw [Finset.sum_add_distrib]
      _ = A r r + ∑ r' : R, (if r = r' then 0 else A r r') := by
        congr 1
        simp
  calc
    (∑ r : R, ∑ r' : R, A r r')
        = ∑ r : R, (A r r + ∑ r' : R, (if r = r' then 0 else A r r')) := by
      apply Finset.sum_congr rfl; intro r _
      rw [hsplit r]
    _ = (∑ r : R, A r r)
          + ∑ r : R, ∑ r' : R, (if r = r' then 0 else A r r') := by
      rw [Finset.sum_add_distrib]

/-- **对角项属模方层**：单位模相位 `u_r·conj(u_r)=1` 时
    `Σ_r c_r·conj(c_r)·(u_r·conj u_r) = Σ_r c_r·conj(c_r)`，
    即对角项**与相位 u 无关**（`AQ` 分层诊断的 Lean 承载：
    相对相位只供给模方层，不供给绝对辐角）。 -/
theorem diag_is_modulus_layer {R : Type*} [Fintype R]
    (c u : R → ℂ) (hu : ∀ r : R, u r * star (u r) = 1) :
    (∑ r : R, c r * star (c r) * (u r * star (u r)))
      = ∑ r : R, c r * star (c r) := by
  apply Finset.sum_congr rfl; intro r _
  rw [hu r, mul_one]

/-! ### 二、(AR2) 欧拉式配对 δ 消元与群消元 -/

/-- **配对 δ 内部真证**（非前件）：
    `Σ_c (Σ_a F_a δ_{c,a})(Σ_b G_b δ_{c,b}) = Σ_a F_a G_a`。
    承载 (AR6) 中 `χ₁χ₂=χ₃χ₄` 约束在配对解上的消元核。 -/
theorem pair_delta_internal {K : Type*} [Fintype K] [DecidableEq K]
    (F G : K → ℝ) :
    (∑ c : K,
        (∑ a : K, F a * (if c = a then 1 else 0))
          * (∑ b : K, G b * (if c = b then 1 else 0)))
      = ∑ a : K, F a * G a := by
  have hdelta : ∀ c : K,
      (∑ a : K, F a * (if c = a then 1 else 0)) = F c := by
    intro c
    rw [Finset.sum_eq_single c]
    · simp
    · intro b _ hb
      by_cases h : c = b
      · exact (hb h.symm).elim
      · simp [h]
    · intro hc
      simp at hc
  have hdelta' : ∀ c : K,
      (∑ b : K, G b * (if c = b then 1 else 0)) = G c := by
    intro c
    rw [Finset.sum_eq_single c]
    · simp
    · intro b _ hb
      by_cases h : c = b
      · exact (hb h.symm).elim
      · simp [h]
    · intro hc
      simp at hc
  simp_rw [hdelta, hdelta']

/-- **约束群消元**：`χ₁·χ₂=χ₃·χ₂ ⇒ χ₁=χ₃`。
    两类配对解（Ĝ 交换群）给随机型系数 2 的群论来历。 -/
theorem group_cancel_right {K : Type*} [Group K] (x z y : K)
    (h : x * y = z * y) : x = z := by
  calc
    x = (x * y) * y⁻¹ := by simp
    _ = (z * y) * y⁻¹ := by rw [h]
    _ = z := by simp

/-! ### 三、(AR7) 判据定理 A/B 的 ℝ 核 -/

/-- **定理 A（随机型）**：`T=2D²+E`，`|E|≤D²` ⇒ `|T|≤3D²`。
    即四重非配对共振被压到不超过对角项时，落在 `V/X/Y` 的随机型量级
    （仍需 `k≈ln g` 一致矩，见 `moment_to_target_chain`）。 -/
theorem T4_offdiag_small_bound (D E : ℝ) (hD : 0 ≤ D) (hE : |E| ≤ D ^ 2) :
    |2 * D ^ 2 + E| ≤ 3 * D ^ 2 := by
  calc
    |2 * D ^ 2 + E| ≤ |2 * D ^ 2| + |E| := abs_add _ _
    _ = 2 * D ^ 2 + |E| := by rw [abs_of_nonneg (by positivity)]
    _ ≤ 3 * D ^ 2 := by linarith

/-- **定理 B（结构型）**：`g·D² ≤ T` ⇒ `IP(Q)=(T/g³)/(D/g)² ≥ 1/g²`。
    承载「结构型共振 ⇒ `IP(Q)` 有下界 ⇒ (P♯) 高斯平坦性失败」；
    **撤回**初稿「⇒ A1 假」的越界强结论（见 AR §三）。 -/
theorem structural_IP_lower (T D g : ℝ) (hD : 0 < D) (hg : 0 < g)
    (hg1 : 1 ≤ g) (hT : g * D ^ 2 ≤ T) :
    1 / g ^ 2 ≤ (T / g ^ 3) / (D / g) ^ 2 := by
  have hsimp : (T / g ^ 3) / (D / g) ^ 2 = T / (g * D ^ 2) := by
    field_simp [hD.ne', hg.ne']
    ring
  rw [hsimp]
  apply (le_div_iff₀ (mul_pos hg (sq_pos_of_pos hD))).2
  have hg2pos : 0 < g ^ 2 := sq_pos_of_pos hg
  have hg2 : 1 ≤ g ^ 2 := by nlinarith [sq_nonneg (g - 1), mul_self_nonneg g]
  have hinv : 1 / g ^ 2 ≤ 1 := (div_le_iff₀ hg2pos).2 (by simpa using hg2)
  have hgd : 0 ≤ g * D ^ 2 := by positivity
  calc
    (1 / g ^ 2) * (g * D ^ 2) ≤ 1 * (g * D ^ 2) :=
      mul_le_mul_of_nonneg_right hinv hgd
    _ = g * D ^ 2 := by ring
    _ ≤ T := hT

/-! ### 四、(AR4) 临界线积分落层：C–S 有限和形态 -/

/-- **Cauchy–Schwarz 核**：`(Σ f)² ≤ card·Σ f²`。
    承载 (AR4) 的 `‖R‖₂/√g=O(√N ln² N)`（RMS 层），
    并给「`I` 项单独超预算 ⇒ 必须与 `Q^{zp}` 相消」的必要条件。 -/
theorem sq_sum_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i : ι, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (f i) ^ 2 := by
  classical
  have haux : ∀ (s : Finset ι),
      (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          Finset.card_insert_of_notMem ha]
        have hn : 0 ≤ (s.card : ℝ) := by positivity
        have hsq : 0 ≤ ((s.card : ℝ) * f a - ∑ i ∈ s, f i) ^ 2 := sq_nonneg _
        by_cases hn0 : (s.card : ℝ) = 0
        · have hs_empty : s = ∅ := by
            exact Finset.card_eq_zero.mp (by exact_mod_cast hn0)
          subst s
          simp
        · have hnpos : 0 < (s.card : ℝ) := lt_of_le_of_ne hn (Ne.symm hn0)
          have hmul : (s.card : ℝ) * (2 * f a * (∑ i ∈ s, f i))
              ≤ (s.card : ℝ) * ((s.card : ℝ) * (f a) ^ 2 + ∑ i ∈ s, (f i) ^ 2) := by
            nlinarith
          have h2faS : 2 * f a * (∑ i ∈ s, f i)
              ≤ (s.card : ℝ) * (f a) ^ 2 + ∑ i ∈ s, (f i) ^ 2 :=
            (mul_le_mul_left hnpos).mp hmul
          have hcard1 : (↑(s.card + 1) : ℝ) = (s.card : ℝ) + 1 := by norm_num
          rw [hcard1]
          nlinarith [h2faS, ih]
  simpa using haux (Finset.univ)

/-! ### 五、(AR8) sup 端与矩阶链 -/

/-- **(AR8) sup 端核**：非负 `U` 的 `2k` 次幂逐点不超过全局 `2k` 阶矩和。
    零算术内容但承载「矩界 ⇒ 逐点界」的量词方向（k>0 保证非平凡）。 -/
theorem zeros_sup_le_moment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : ι → ℝ) (k : ℕ) (hU : ∀ i : ι, 0 ≤ U i) :
    ∀ a : ι, (U a) ^ (2 * k) ≤ ∑ b : ι, (U b) ^ (2 * k) := by
  intro a
  exact Finset.single_le_sum (s := Finset.univ)
    (f := fun b : ι => (U b) ^ (2 * k))
    (fun b _ => pow_nonneg (hU b) _) (Finset.mem_univ a)

/-- **(AR8) ⇒ 靶子的闭环消费**：把零点绝对辐角的 `k≈ln g` 一致矩
    （`hM`，`2k` 阶矩满足次高斯型界）与阶数条件 `hord` 喂给
    `PPrime.MomentOrder.moment_closes_target`，真消费前轮已落库定理，
    得 `∀a, U(a)^{2k} ≤ (K²·lam·R²)^k`（开根即 (AO8)/(b)）。
    这是 (AR8) ⇒ A1/(P♯) 条件式证明链的 Lean 端。 -/
theorem moment_to_target_chain {κ : Type*} [Fintype κ]
    (U : κ → ℝ) (g C lam R K : ℝ) (k : ℕ)
    (hC : 0 < C) (hlam : 0 < lam) (hR : 0 < R)
    (hM : (∑ a, (U a) ^ (2 * k)) ≤ g * (C ^ 2 * lam * R ^ 2) ^ k)
    (hord : g ≤ (K ^ 2 / C ^ 2) ^ k) :
    ∀ a : κ, (U a) ^ (2 * k) ≤ (K ^ 2 * lam * R ^ 2) ^ k :=
  PPrime.MomentOrder.moment_closes_target U g C lam R K k
    hC hlam hR hM hord

/-! ### 六、(AR5) 订正式恒等式：交叉项 χ 平均消失 ⇒ 对角主导 -/

/-- **(AR5)**：若 `z_χ = diag_χ + off_χ` 且 `Σ_χ off_χ = 0`，
    则 `Σ_χ z_χ = Σ_χ diag_χ`，即 χ 平均上**对角项完全承载质量**。
    把 (AO5) 从「强制相消」订正为「认证对角主导 / 交叉项 χ 平均消失」的
    精确恒等式形态（与 Montgomery diagonal term 恒等式级对接）。 -/
theorem offdiag_mean_zero_implies_diag_equality {K : Type*} [Fintype K]
    (z d o : K → ℝ) (hsplit : ∀ χ : K, z χ = d χ + o χ)
    (ho : ∑ χ : K, o χ = 0) :
    (∑ χ : K, z χ) = ∑ χ : K, d χ := by
  calc
    (∑ χ : K, z χ) = ∑ χ : K, (d χ + o χ) := by
      apply Finset.sum_congr rfl; intro χ _
      rw [hsplit χ]
    _ = (∑ χ : K, d χ) + (∑ χ : K, o χ) := by rw [Finset.sum_add_distrib]
    _ = ∑ χ : K, d χ := by rw [ho, add_zero]

end ZeroResonance

end PPrime

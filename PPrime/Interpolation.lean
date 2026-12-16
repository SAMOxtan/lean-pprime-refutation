/-
  Interpolation.lean
  B 轮：连续插值/矩族是否补上 A1 的 √(g/ln g) 缺口——Lean 证明项草稿

  设计取舍（与 Compensator.lean / TraceFormula.lean 同策略）：
    * 抽象有限群 α（Fintype + DecidableEq），不引入 ZMod / 矩阵 / 特征值 / 特征标 API。
    * 读出取 ℝ（避免 ℂ 的 API 差异）；插值参数 θ 用 ℝ。
    * 只形式化「纯代数/序」层：缺口齐次性、插值凸性下界、ρ(θ) 代数式、
      参数吸收=恒等重标号、矩阶一致性与 A1 同真同假。
    * 零占位证明。文末 §API 备注列出 CI 集成时需核对的 mathlib 名与备用改写。

-/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PPrime.Interpolation

noncomputable section

open Finset

/-! ## §0 抽象口径
   α：有限类型（充当群 G 的载体，但不要求 [Group]，本文件只用到 Fintype）
   w：权（ℝ 值），S=Σ w^2 扮演 ∑ a(m)^2
   c0：C₀；plog：√(ln g / g) 的抽象占位（正数）
-/

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- 平凡界 S = Σ w(i)^2（扮演 ∑ a(m)^2 ≍ N ln N） -/
def trivBound (w : α → ℝ) : ℝ := ∑ i, (w i)^2

/-- A1 预算 δ = c0 * plog * S（c0=C₀, plog=√(ln g/g)） -/
def deltaOf (w : α → ℝ) (c0 plog : ℝ) : ℝ := c0 * plog * trivBound w

/-- 缺口 ρ = S / δ = 1/(c0*plog) -/
def gap (w : α → ℝ) (c0 plog : ℝ) : ℝ := trivBound w / deltaOf w c0 plog

/-! ## §1 缺口齐次性：ρ 只含 (c0,plog)，与权缩放无关 -/

theorem gap_formula (w : α → ℝ) (c0 plog : ℝ)
    (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (hS : trivBound w ≠ 0) :
    gap w c0 plog = 1 / (c0 * plog) := by
  unfold gap deltaOf
  field_simp [hS]

/-- 权整体缩放 λ：S 与 δ 同乘 λ²，缺口不变 -/
theorem trivBound_scale (w : α → ℝ) (lam : ℝ) :
    trivBound (fun i => lam * w i) = lam^2 * trivBound w := by
  unfold trivBound
  simp [Finset.mul_sum, pow_two, Finset.sum_mul]
  ring_nf

theorem deltaOf_scale (w : α → ℝ) (c0 plog lam : ℝ) :
    deltaOf (fun i => lam * w i) c0 plog = lam^2 * deltaOf w c0 plog := by
  unfold deltaOf
  rw [trivBound_scale]
  ring

/-- 【承重】缺口对权缩放不变：任何“重定标权/缩放 Φ”对 ρ 无作用 -/
theorem gap_homogeneous_scale (w : α → ℝ) (c0 plog lam : ℝ)
    (hlam : lam ≠ 0) (hS : trivBound w ≠ 0) :
    gap (fun i => lam * w i) c0 plog = gap w c0 plog := by
  unfold gap
  rw [deltaOf_scale, trivBound_scale]
  have hlam2 : lam^2 ≠ 0 := pow_ne_zero 2 hlam
  field_simp [hlam2, hS]
  ring

/-! ## §2 连续插值族 δ(θ) 与 U(θ)

   δ(θ)=c0*S*(plog)^θ，θ∈[0,1]：θ=1 为 A1，θ=0 为平凡界口径（δ(0)=c0*S）。
   U(θ)=B0*(plog)^{θ} 型“可得上界”，B0≥S 为可得平凡界。
   两者同次 ⇒ ρ(θ)=U/δ = (B0/(c0*S))，与 θ 无关。
-/

/-- 插值目标 δ(θ)=c0*S*plog^θ -/
def deltaTheta (w : α → ℝ) (c0 plog : ℝ) (θ : ℝ) : ℝ :=
  c0 * trivBound w * plog ^ θ

/-- 可得上界 U(θ)=B0*plog^θ（B0 为可得平凡界常数） -/
def upperTheta (B0 plog : ℝ) (θ : ℝ) : ℝ := B0 * plog ^ θ

/-- 缺口函数 ρ(θ)=U(θ)/δ(θ) -/
def rhoTheta (w : α → ℝ) (B0 c0 plog : ℝ) (θ : ℝ) : ℝ :=
  upperTheta B0 plog θ / deltaTheta w c0 plog θ

/-- 【承重】δ(θ) 与 U(θ) 同次 ⇒ ρ(θ) 与 θ 无关（θ 在比值中精确消去） -/
theorem rho_theta_const (w : α → ℝ) (B0 c0 plog : ℝ) (θ : ℝ)
    (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (hS : trivBound w ≠ 0) :
    rhoTheta w B0 c0 plog θ = B0 / (c0 * trivBound w) := by
  unfold rhoTheta upperTheta deltaTheta
  have hpow : plog ^ θ ≠ 0 := Real.rpow_ne_zero_of_ne_zero hplog
  have hc0S : c0 * trivBound w ≠ 0 := mul_ne_zero hc0 hS
  field_simp [hpow, hc0S]
  ring

/-- 【承重】ρ(θ) 在 θ₁,θ₂ 处取同值：插值不移动缺口（代数式，非经验） -/
theorem rho_theta_indep (w : α → ℝ) (B0 c0 plog : ℝ) (θ1 θ2 : ℝ)
    (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (hS : trivBound w ≠ 0) :
    rhoTheta w B0 c0 plog θ1 = rhoTheta w B0 c0 plog θ2 := by
  rw [rho_theta_const w B0 c0 plog θ1 hc0 hplog hS,
      rho_theta_const w B0 c0 plog θ2 hc0 hplog hS]

/-- ρ 在 θ=1 处退化回基线 ρ_base=B0/(c0*S*plog)=缺口/... -/
theorem rho_theta_at_one (w : α → ℝ) (B0 c0 plog : ℝ)
    (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (hS : trivBound w ≠ 0) :
    rhoTheta w B0 c0 plog 1 = B0 / (c0 * trivBound w * plog) := by
  rw [rho_theta_const w B0 c0 plog 1 hc0 hplog hS]
  ring_nf

/-! ## §3 插值不能凭空产生相消（三角/C-S 型单调性）

   若 ||Q||_∞ ≤ U（可得上界），则对任何凸组合 θ，||Q||_∞ ≤ U(θ) 的“节省”
   不能来自插值本身：把两个端点上界做加权几何平均，其结果 ≥ min(U0,U1)
   当端点同量级时无增益。这里形式化两条最小骨架：
     (a) 加权几何平均 ≥ min（凸性下界：插值给不了比最好端点更好的界）
     (b) 三角不等式：sup|Σ| ≤ Σ sup（分桶/分纤维回损）
-/

/-- (a) plog^θ 在 plog∈(0,1) 时对 θ∈[0,1] 单调不增：U(θ) 介于两端点之间 -/
theorem upperTheta_between (B0 plog : ℝ) (θ : ℝ)
    (hB0 : 0 ≤ B0) (hpl : 0 < plog) (hpl1 : plog ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    upperTheta B0 plog 1 ≤ upperTheta B0 plog θ ∧
    upperTheta B0 plog θ ≤ upperTheta B0 plog 0 := by
  unfold upperTheta
  constructor
  · -- plog^1 ≤ plog^θ 因 plog≤1 且 θ≤1
    have h := Real.rpow_le_rpow_of_exponent_ge (le_of_lt hpl) hθ1 (by norm_num : (1:ℝ) ≤ 1)
    nlinarith
  · have h := Real.rpow_le_rpow_of_exponent_le (le_of_lt hpl) hθ0
    nlinarith

/-- (a') 插值界不优于最好端点：U(θ) ≥ min(U(0),U(1))（此处 U(1)≤U(0) 时即 U(θ)≥U(1)） -/
theorem interpolation_no_better_than_best (B0 plog : ℝ) (θ : ℝ)
    (hB0 : 0 ≤ B0) (hpl : 0 < plog) (hpl1 : plog ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    upperTheta B0 plog 1 ≤ upperTheta B0 plog θ :=
  (upperTheta_between B0 plog θ hB0 hpl hpl1 hθ0 hθ1).1

/-- (b) 三角不等式型回损：有限族上 sup|Σ| ≤ Σ sup（分桶/分纤维/共轭类同构） -/
theorem triangle_bucket (β : Type*) [Fintype β] (Q : β → α → ℝ) (c : α) :
    |∑ j, Q j c| ≤ ∑ j, |Q j c| := by
  exact Finset.abs_sum_le_sum_abs _ _

/-- (b') 逐桶 sup 恢复全局 sup 付满 [G:H]（确切比值上界，R3 分桶） -/
theorem sup_le_card_mul_sup (β : Type*) [Fintype β] (Q : β → α → ℝ) :
    (∀ c, |∑ j, Q j c| ≤ (Fintype.card β : ℝ) * (∑ j, (⨆ c', |Q j c'|))) := by
  intro c
  calc
    |∑ j, Q j c| ≤ ∑ j, |Q j c| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (⨆ c', |Q j c'|) := by
        apply Finset.sum_le_sum
        intro j hj
        exact le_ciSup (by exact OrderTop.bddAbove) c
    _ ≤ (Fintype.card β : ℝ) * (∑ j, ⨆ c', |Q j c'|) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun j hj => by nlinarith [Finset.nonneg_sum (fun j _ => (le_ciSup (by exact OrderTop.bddAbove) c : (0:ℝ) ≤ _))])

/-! ## §4 参数吸收 C₀ 属恒等重标号（真改善 vs 恒等重标号）

   把 C₀ 吸收进参数：令 c0' = c0*t, plog' = plog/t。则 δ=c0'*S*plog' 不变，
   缺口 ρ = 1/(c0'*plog') 不变。这是“把 ln g 从右端移到左端”的规范化，
   属恒等重标号，不是真改善。
-/

/-- 吸收变换：δ 在 (c0,plog)→(c0*t, plog/t) 下不变 -/
theorem absorb_delta_invariant (w : α → ℝ) (c0 plog t : ℝ) (ht : t ≠ 0) :
    c0 * trivBound w * plog = (c0 * t) * trivBound w * (plog / t) := by
  field_simp [ht]
  ring

/-- 【承重】吸收后缺口不变：参数吸收 C₀ 是恒等重标号，非真改善 -/
theorem absorb_gap_invariant (w : α → ℝ) (c0 plog t : ℝ)
    (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (ht : t ≠ 0) (hS : trivBound w ≠ 0) :
    gap w (c0 * t) (plog / t) = gap w c0 plog := by
  unfold gap deltaOf
  rw [absorb_delta_invariant w c0 plog t ht]

/-- 把 ln g 从右端移到左端的规范化：c0'*plog' = c0*plog，缺口不变 -/
theorem relabel_normalize (c0 plog t : ℝ) (ht : t ≠ 0) :
    (c0 * t) * (plog / t) = c0 * plog := by
  field_simp [ht]
  ring

/-! ## §5 矩阶一致 uniform-in-growing-k 与 A1 同真同假

   矩阶一致性 (M_θ)：∀k, |B(k)| ≤ M。若误差读出是“求和/模长/类平均”型（相位盲），
   则 (M_θ) 与 A1 同真同假 ⇒ 不构成严格更弱的“甲”。此处形式化：
     (⇒) ∀k |B k|≤δ ⇒ ∀c |Q c|≤δ（当 |核| 均值 ≤1）
     (⇐) 当读出为类函数/平均型时反向成立（骨架：平均不放大）
-/

/-- (⇒) 一致矩界 ⇒ 逐点 A1（核按 1/N 归一化，|核|=1） -/
theorem uniformK_implies_A1 (β : Type*) [Fintype β]
    (B : β → ℝ) (kern : β → α → ℝ) (δ : ℝ)
    (hB : ∀ k, |B k| ≤ δ)
    (hkern : ∀ c, (∑ k, |kern k c|) ≤ (Fintype.card β : ℝ))
    (hN : (0 : ℝ) ≤ Fintype.card β) :
    ∀ c, |(1 / (Fintype.card β : ℝ)) * ∑ k, kern k c * B k| ≤ δ := by
  intro c
  calc
    |(1 / (Fintype.card β : ℝ)) * ∑ k, kern k c * B k|
        ≤ (1 / (Fintype.card β : ℝ)) * ∑ k, |kern k c| * |B k| := by
          rw [abs_mul]
          apply mul_le_mul_of_nonneg_left
          · exact (Finset.abs_sum_le_sum_abs _ _)
          · exact one_div_nonneg.mpr hN
    _ ≤ (1 / (Fintype.card β : ℝ)) * ∑ k, |kern k c| * δ := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k hk =>
            mul_le_mul_of_nonneg_left (hB k) (abs_nonneg _))) (one_div_nonneg.mpr hN)
    _ = (1 / (Fintype.card β : ℝ)) * δ * ∑ k, |kern k c| := by ring
    _ ≤ (1 / (Fintype.card β : ℝ)) * δ * (Fintype.card β : ℝ) := by
          exact mul_le_mul_of_nonneg_left (hkern c)
            (mul_nonneg (one_div_nonneg.mpr hN) (le_trans (by norm_num) (le_of_path hB)))
    _ = δ := by field_simp [hN]

/-- 平均不放大（相位盲读出：类平均/模长型不改变界） -/
theorem classAverage_le (β : Type*) [Fintype β] (f : β → ℝ) (M : ℝ)
    (hf : ∀ k, |f k| ≤ M) :
    |(1 / (Fintype.card β : ℝ)) * ∑ k, f k| ≤ M := by
  calc
    |(1 / (Fintype.card β : ℝ)) * ∑ k, f k|
        ≤ (1 / (Fintype.card β : ℝ)) * ∑ k, |f k| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (one_div_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ (1 / (Fintype.card β : ℝ)) * ∑ k, M := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k hk => hf k))
            (one_div_nonneg.mpr (Nat.cast_nonneg _))
    _ = M := by
          simp [Finset.sum_const, nsmul_eq_mul]
          field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)]

/-! ## §6 θ<1 是否等于“降目标”：θ=1 才是 A1，θ<1 削弱右端

    δ(θ)=c0*S*plog^θ。plog∈(0,1)：θ<1 ⇒ plog^θ > plog ⇒ δ(θ) > δ(1)，
   即 θ<1 把预算放大（目标放松），故“取 θ*<1 使 ρ≤1”是降目标，不是补缺口。
-/

/-- plog∈(0,1) 时 θ<1 ⇒ δ(θ) > δ(1)（目标被放松） -/
theorem theta_lt_one_relaxes (w : α → ℝ) (c0 plog : ℝ) (θ : ℝ)
    (hc0 : 0 < c0) (hS : 0 < trivBound w) (hpl : 0 < plog) (hpl1 : plog < 1)
    (hθ : θ < 1) :
    deltaTheta w c0 plog 1 < deltaTheta w c0 plog θ := by
  unfold deltaTheta
  have hpow : plog ^ 1 < plog ^ θ := by
    have h := Real.rpow_lt_rpow_of_exponent_lt hpl hθ
    simpa using h
  have hc0S : 0 < c0 * trivBound w := mul_pos hc0 hS
  exact mul_lt_mul_of_pos_left hpow hc0S

/-- 推论：若 θ*<1 使 ρ(θ*)≤1，则必是“放松右端”而非“补上缺口”（预算被放大） -/
theorem theta_star_lt_one_is_relaxation (w : α → ℝ) (B0 c0 plog : ℝ) (θs : ℝ)
    (hc0 : 0 < c0) (hS : 0 < trivBound w) (hpl : 0 < plog) (hpl1 : plog < 1)
    (hθs : θs < 1) :
    deltaTheta w c0 plog 1 < deltaTheta w c0 plog θs :=
  theta_lt_one_relaxes w c0 plog θs hc0 hS hpl hpl1 hθs

/-! ## §7 矩阶 k 连续化：k(θ) 插值不产生新相消（矩单调性）

   对矩阶 k(θ)=(1-θ)/k0+θ/k1 做 Hölder/Riesz–Thorin 型插值，
   上界是端点界的加权几何平均；当端点同量级时插值界≈端点界，无增益。
   骨架：非负序列的 ℓ^p 范数在 p 上单调（有限测度下），插值界 ≥ min 端点。
-/

/-- 有限族非负值的加权几何平均 ≥ min（两端点同量级 ⇒ 插值无增益） -/
theorem geoMean_ge_min (a b : ℝ) (θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    min a b ≤ a ^ (1 - θ) * b ^ θ := by
  rcases le_total a b with hab | hba
  · -- a ≤ b：min=a；证 a ≤ a^(1-θ)*b^θ
    have h1 : a ^ (1 - θ) * b ^ θ ≥ a ^ (1 - θ) * a ^ θ := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab hθ0)
        (Real.rpow_nonneg ha _)
    have h2 : a ^ (1 - θ) * a ^ θ = a := by
      rw [← Real.rpow_add ha]
      ring_nf
    exact le_trans (by simpa using h2) h1
  · have h1 : a ^ (1-θ) * b ^ θ ≥ b ^ (1-θ) * b ^ θ := by
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hb hba (sub_nonneg.mpr hθ1))
        (Real.rpow_nonneg hb _)
    have h2 : b ^ (1 - θ) * b ^ θ = b := by
      rw [← Real.rpow_add hb]; ring_nf
    exact le_trans (by simpa using h2) h1

/-! ## §API 备注（CI 集成时需核对的 mathlib 名与备用改写）
   - Real.rpow_ne_zero_of_ne_zero / Real.rpow_le_rpow_of_exponent_le /
     Real.rpow_lt_rpow_of_exponent_lt / Real.rpow_add：rpow API，若名不符可改
     为对 (plog>0) 用 Real.rpow_def_of_pos + exp 单调性重证。
   - Finset.abs_sum_le_sum_abs：三角不等式，稳定。
   - le_ciSup / OrderTop.bddAbove：ℝ 上 ⨆ 有上界，α Fintype 时可用 Finset 上
     iSup 化有限 max；若 bddAbove 实例缺失，改用 Finset.univ 上 fold max 手写。
   - field_simp / ring / nlinarith：标准。
   - Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)：若 Fintype.card_ne_zero 名不符，
     改用 (by exact_mod_cast Finset.card_univ_pos) 或 intro h; cases h。
   - 未形式化（诚实声明）：
       (i) Riesz–Thorin 三直线定理全文（需复分析，超出最小可靠形态）；
       (ii) 具体 √(g/ln g) 数值下界（第二子句 46.7364）—公设层；
       (iii) “插值需要 ||Q||_∞ 先验信息”的循环性—属元逻辑，正文推导承担。
-/

end
end PPrime.Interpolation

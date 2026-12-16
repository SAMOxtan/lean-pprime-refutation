import Mathlib
/-!
# PPrime.Interpolation —— 连续插值/矩族不能补上缺口的公式层判据
**不证明也不证否 (P)。** 用抽象同次因子 q(θ)>0 取代 rpow：δ(θ)=C₀S·q(θ)、
U(θ)=B₀·q(θ) ⇒ ρ(θ)=B₀/(C₀S) 与 θ 无关；参数吸收是恒等重标号；
θ<1 放松右端；分桶/平均型读出付满基数；矩阶一致性与 A1 同真同假（平均不放大）。
-/
noncomputable section
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

def trivBound (w : α → ℝ) : ℝ := ∑ i, (w i) ^ 2
def deltaOf (w : α → ℝ) (c0 plog : ℝ) : ℝ := c0 * plog * trivBound w
def gap (w : α → ℝ) (c0 plog : ℝ) : ℝ := trivBound w / deltaOf w c0 plog

theorem gap_formula (w : α → ℝ) (c0 plog : ℝ)
    (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (hS : trivBound w ≠ 0) :
    gap w c0 plog = 1 / (c0 * plog) := by
  unfold gap deltaOf
  field_simp [hc0, hplog, hS]

theorem trivBound_scale (w : α → ℝ) (lam : ℝ) :
    trivBound (fun i => lam * w i) = lam ^ 2 * trivBound w := by
  unfold trivBound
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi; ring

theorem deltaOf_scale (w : α → ℝ) (c0 plog lam : ℝ) :
    deltaOf (fun i => lam * w i) c0 plog = lam ^ 2 * deltaOf w c0 plog := by
  unfold deltaOf; rw [trivBound_scale]; ring

theorem gap_homogeneous_scale (w : α → ℝ) (c0 plog lam : ℝ)
    (hlam : lam ≠ 0) (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (hS : trivBound w ≠ 0) :
    gap (fun i => lam * w i) c0 plog = gap w c0 plog := by
  have hS2 : trivBound (fun i => lam * w i) ≠ 0 := by
    rw [trivBound_scale]; exact mul_ne_zero (pow_ne_zero 2 hlam) hS
  rw [gap_formula w c0 plog hc0 hplog hS,
      gap_formula (fun i => lam * w i) c0 plog hc0 hplog hS2]

/-- 连续插值族：q 抽象 plog^θ 型同次因子（只要求非零，不引入 rpow API）。 -/
def deltaTheta (w : α → ℝ) (c0 : ℝ) (q : ℝ → ℝ) (θ : ℝ) : ℝ :=
  c0 * trivBound w * q θ
def upperTheta (B0 : ℝ) (q : ℝ → ℝ) (θ : ℝ) : ℝ := B0 * q θ
def rhoTheta (w : α → ℝ) (B0 c0 : ℝ) (q : ℝ → ℝ) (θ : ℝ) : ℝ :=
  upperTheta B0 q θ / deltaTheta w c0 q θ

/-- 【承重·同次律】δ(θ) 与 U(θ) 同次 ⇒ ρ(θ) 与 θ 精确无关。 -/
theorem rho_theta_const (w : α → ℝ) (B0 c0 : ℝ) (q : ℝ → ℝ) (θ : ℝ)
    (hc0 : c0 ≠ 0) (hS : trivBound w ≠ 0) (hq : q θ ≠ 0) :
    rhoTheta w B0 c0 q θ = B0 / (c0 * trivBound w) := by
  unfold rhoTheta upperTheta deltaTheta
  field_simp [hc0, hS, hq]
  ring

theorem rho_theta_indep (w : α → ℝ) (B0 c0 : ℝ) (q : ℝ → ℝ) (θ1 θ2 : ℝ)
    (hc0 : c0 ≠ 0) (hS : trivBound w ≠ 0) (hq1 : q θ1 ≠ 0) (hq2 : q θ2 ≠ 0) :
    rhoTheta w B0 c0 q θ1 = rhoTheta w B0 c0 q θ2 := by
  rw [rho_theta_const w B0 c0 q θ1 hc0 hS hq1,
      rho_theta_const w B0 c0 q θ2 hc0 hS hq2]

/-- 参数吸收 = 恒等重标号。 -/
theorem absorb_delta_invariant (w : α → ℝ) (c0 plog t : ℝ) (ht : t ≠ 0) :
    c0 * trivBound w * plog = (c0 * t) * trivBound w * (plog / t) := by
  field_simp [ht]; ring

theorem absorb_gap_invariant (w : α → ℝ) (c0 plog t : ℝ)
    (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (ht : t ≠ 0) (hS : trivBound w ≠ 0) :
    gap w (c0 * t) (plog / t) = gap w c0 plog := by
  rw [gap_formula w (c0*t) (plog/t) (mul_ne_zero hc0 ht) (div_ne_zero hplog ht) hS,
      gap_formula w c0 plog hc0 hplog hS]
  field_simp [ht]
  ring

theorem relabel_normalize (c0 plog t : ℝ) (ht : t ≠ 0) :
    (c0 * t) * (plog / t) = c0 * plog := by field_simp [ht]; ring

/-- θ<1 是放松右端：q 变大即预算变大，不是补缺口。 -/
theorem theta_lt_one_relaxes (w : α → ℝ) (c0 : ℝ) (q : ℝ → ℝ) (θs : ℝ)
    (hc0 : 0 < c0) (hS : 0 < trivBound w) (hq : q 1 < q θs) :
    deltaTheta w c0 q 1 < deltaTheta w c0 q θs := by
  unfold deltaTheta
  exact mul_lt_mul_of_pos_left hq (mul_pos hc0 hS)

theorem theta_star_lt_one_is_relaxation (w : α → ℝ) (B0 c0 : ℝ) (q : ℝ → ℝ) (θs : ℝ)
    (hc0 : 0 < c0) (hS : 0 < trivBound w) (hq : q 1 < q θs) :
    deltaTheta w c0 q 1 < deltaTheta w c0 q θs :=
  theta_lt_one_relaxes w c0 q θs hc0 hS hq

/-- 三角型回损：分桶/纤维化/共轭类分解只给 Σ sup。 -/
theorem triangle_bucket (β : Type*) [Fintype β] (Q : β → α → ℝ) (c : α) :
    |∑ j, Q j c| ≤ ∑ j, |Q j c| := Finset.abs_sum_le_sum_abs _ _

theorem sup_le_card_mul_sup (β : Type*) [Fintype β] (Q : β → α → ℝ) (M : ℝ)
    (hM : ∀ j c, |Q j c| ≤ M) :
    ∀ c, |∑ j, Q j c| ≤ (Fintype.card β : ℝ) * M := by
  intro c
  calc
    |∑ j, Q j c| ≤ ∑ j, |Q j c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, M := Finset.sum_le_sum (fun j hj => hM j c)
    _ = (Fintype.card β : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- 平均不放大：类平均/模长型读出不改变界（(M_θ) 与 A1 同真同假的骨架）。 -/
theorem classAverage_le (β : Type*) [Fintype β] [Nonempty β] (f : β → ℝ) (M : ℝ)
    (hf : ∀ k, |f k| ≤ M) :
    |(1 / (Fintype.card β : ℝ)) * ∑ k, f k| ≤ M := by
  calc
    |(1 / (Fintype.card β : ℝ)) * ∑ k, f k|
        ≤ (1 / (Fintype.card β : ℝ)) * ∑ k, |f k| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (one_div_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ (1 / (Fintype.card β : ℝ)) * ∑ k, M := by
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun k hk => hf k)) (one_div_nonneg.mpr (Nat.cast_nonneg _))
    _ = M := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Fintype.card β : ℝ) ≠ 0 := by
            exact_mod_cast Fintype.card_ne_zero
          field_simp [hcard]

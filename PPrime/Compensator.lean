import Mathlib
/-!
# PPrime.Compensator —— 补偿式 C(c;θ) 的「缺口刚性」机器化判据
**不证明也不证否 (P)。** 纯公式层：ρ=S/δ=1/(C₀·plog) 与权无关；齐次缩放、
参数吸收均不改变 ρ；相位盲读出不能分辨 N-F1 双代入；唯一可写的非酉不变类是
加性扭转，但其前件与 A1 同真同假。
-/
noncomputable section
open Finset
namespace Compensator
variable {α : Type*} [Fintype α] [DecidableEq α]

def energy (w : α → ℝ) : ℝ := ∑ n, |w n| ^ 2
def deltaOf (w : α → ℝ) (c0 plog : ℝ) : ℝ := c0 * plog * energy w
def gapOf (w : α → ℝ) (c0 plog : ℝ) : ℝ := energy w / deltaOf w c0 plog

theorem gap_formula (w : α → ℝ) (c0 plog : ℝ)
    (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (hS : energy w ≠ 0) :
    gapOf w c0 plog = 1 / (c0 * plog) := by
  unfold gapOf deltaOf
  field_simp [hc0, hplog, hS]
  ring

theorem energy_scale (w : α → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) :
    energy (fun n => lam * w n) = lam ^ 2 * energy w := by
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [abs_mul, abs_of_nonneg hlam]
  ring

theorem deltaOf_scale (w : α → ℝ) (c0 plog lam : ℝ) (hlam : 0 ≤ lam) :
    deltaOf (fun n => lam * w n) c0 plog = lam ^ 2 * deltaOf w c0 plog := by
  unfold deltaOf
  rw [energy_scale w lam hlam]
  ring

theorem gap_homogeneous_scale (w : α → ℝ) (c0 plog lam : ℝ)
    (hlam : 0 < lam) (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (hS : energy w ≠ 0) :
    gapOf (fun n => lam * w n) c0 plog = gapOf w c0 plog := by
  have hS2 : energy (fun n => lam * w n) ≠ 0 := by
    rw [energy_scale w lam (le_of_lt hlam)]
    exact mul_ne_zero (pow_ne_zero 2 (ne_of_gt hlam)) hS
  rw [gap_formula w c0 plog hc0 hplog hS,
      gap_formula (fun n => lam * w n) c0 plog hc0 hplog hS2]

/-- 补偿式缺口：Q = C + R，ρ(C)=Σ|Q−C|/δ。 -/
def rhoComp (Q C : α → ℝ) (delta : ℝ) : ℝ := (∑ c, |Q c - C c|) / delta

theorem rho_comp_cancel (Q : α → ℝ) (delta : ℝ) (hdelta : delta ≠ 0) :
    rhoComp Q Q delta = 0 := by unfold rhoComp; simp [hdelta]
theorem rho_comp_eq_base (Q : α → ℝ) (delta : ℝ) :
    rhoComp Q (fun _ => 0) delta = (∑ c, |Q c|) / delta := by unfold rhoComp; simp
theorem rho_comp_nonneg (Q C : α → ℝ) (delta : ℝ) (hdelta : 0 < delta) :
    0 ≤ rhoComp Q C delta := by
  unfold rhoComp
  exact div_nonneg (Finset.sum_nonneg (fun c hc => abs_nonneg _)) (le_of_lt hdelta)

/-- 相位盲读出：只看逐点模长。抽象 |â|/Σ/能量/支撑/类平均/赋值/高度型读出。 -/
def PhaseBlind (R : (α → ℝ) → ℝ) : Prop :=
  ∀ x y : α → ℝ, (∀ a, |x a| = |y a|) → R x = R y

theorem energy_readout_phaseBlind : PhaseBlind energy := by
  intro x y h; unfold energy
  apply Finset.sum_congr rfl
  intro a ha; rw [h a]

structure NF1Pair (x y : α → ℝ) : Prop where
  sameAbs : ∀ a, |x a| = |y a|
  differs : ∃ a, x a ≠ y a

theorem phaseBlind_cannot_resolve_NF1 {R : (α → ℝ) → ℝ} (hR : PhaseBlind R)
    {x y : α → ℝ} (hp : NF1Pair x y) : R x = R y := hR x y hp.sameAbs

/-- 酉不变补偿不改变缺口：由相位盲读出 R 经 φ 构造的补偿，在 N-F1 两臂取同值，
    因此不提供证明链缺失的那一行相位信息。 -/
theorem unitary_compensator_no_gain
    {R : (α → ℝ) → ℝ} (hR : PhaseBlind R) (φ : ℝ → ℝ)
    (Q₁ Q₂ : α → ℝ) (hQ : ∀ a, |Q₁ a| = |Q₂ a|) :
    φ (R Q₁) = φ (R Q₂) := by rw [hR Q₁ Q₂ hQ]

/-- 加性扭转：唯一可写的非酉不变补偿类（显式依赖 c 的加性身份）。
    存在性假设成立时给出相位敏感读出；报告判定其前件与 A1 同真同假。 -/
def additiveTwist (w : α → ℝ) (shift : α → α → α) (c n : α) : ℝ :=
  w n * w (shift c n)

theorem exists_phaseSensitive_readout (shift : α → α → α)
    (h : ∃ (x y : α → ℝ), (∀ a, |x a| = |y a|) ∧
      ∃ c, (∑ n, x n * x (shift c n)) ≠ (∑ n, y n * y (shift c n))) :
    ¬ ∀ c, PhaseBlind (fun z => ∑ n, z n * z (shift c n)) := by
  intro hall
  rcases h with ⟨x, y, hxy, c, hc⟩
  exact hc (hall c x y hxy)

end Compensator
end

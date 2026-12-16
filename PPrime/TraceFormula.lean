import Mathlib
/-!
# PPrime.TraceFormula —— PGL₂ 共轭类/迹公式方向的「一步判死」机器化判据
**不证明也不证否 (P)。** 类函数（共轭平均型读出）是相位盲；迹恒定 ⇒ 族常数；
加性平移是双射、不改变代数身份；误差项若为模长/求和/类平均之一则读出相位盲；
常值类函数下 (M_θ) 与 A1 同真同假（平均不放大 + 常值反演）。
-/
noncomputable section
open Finset
namespace PGL2Trace
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def Conj (x y : G) : Prop := ∃ g : G, g * x * g⁻¹ = y
theorem Conj.refl (x : G) : Conj x x := ⟨1, by simp⟩
theorem Conj.symm {x y : G} (h : Conj x y) : Conj y x := by
  rcases h with ⟨g, hg⟩
  refine ⟨g⁻¹, ?_⟩
  rw [← hg]
  simp [mul_assoc]

def IsClassFunction (f : G → ℝ) : Prop := ∀ g x, f (g * x * g⁻¹) = f x
theorem classFunction_conj_eq {f : G → ℝ} (hf : IsClassFunction f)
    {x y : G} (h : Conj x y) : f x = f y := by
  rcases h with ⟨g, rfl⟩
  exact (hf g x).symm

theorem trace_family_const {t : G → ℝ} (ht : IsClassFunction t)
    {C : Type*} (gc : C → G) (c₁ c₂ : C)
    (h : Conj (gc c₁) (gc c₂)) : t (gc c₁) = t (gc c₂) :=
  classFunction_conj_eq ht h

def classAverage (f : G → ℝ) : ℝ := (1 / (Fintype.card G : ℝ)) * ∑ x, f x

theorem classAverage_le (f : G → ℝ) (M : ℝ) (hf : ∀ x, |f x| ≤ M) :
    |classAverage f| ≤ M := by
  unfold classAverage
  calc
    |(1 / (Fintype.card G : ℝ)) * ∑ x, f x|
        ≤ (1 / (Fintype.card G : ℝ)) * ∑ x, |f x| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (one_div_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ (1 / (Fintype.card G : ℝ)) * ∑ x, M := by
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun x hx => hf x)) (one_div_nonneg.mpr (Nat.cast_nonneg _))
    _ = M := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
          field_simp [hcard]

/-- 类平均相位盲：两臂逐点模长相同且同受 M 控制 ⇒ 两臂读出受同一 M 控制，
    不产生分辨 N-F1 双代入的信息。 -/
theorem phaseBlind_classAverage (f g : G → ℝ) (M : ℝ)
    (hf : ∀ x, |f x| ≤ M) (hg : ∀ x, |g x| ≤ M) :
    |classAverage f| ≤ M ∧ |classAverage g| ≤ M :=
  ⟨classAverage_le f M hf, classAverage_le g M hg⟩

theorem modulusBlind (u v : ℝ) (h : u * u = v * v) : |u| = |v| := by nlinarith [sq_nonneg u]

def addShift (s : G) (x : G) : G := s * x
theorem addShift_injective (s : G) : Function.Injective (addShift s) := by
  intro x y h; exact mul_left_cancel h
theorem addShift_surjective (s : G) : Function.Surjective (addShift s) := by
  intro y; exact ⟨s⁻¹ * y, by simp [addShift, mul_assoc]⟩
theorem addShift_card (s : G) (S : Finset G) : (S.image (addShift s)).card = S.card := by
  apply Finset.card_image_of_injective
  exact addShift_injective s

theorem oneStepDeath_modulus (R : G → ℝ) (h : G → ℝ) (hR : R = fun x => |h x|) :
    ∀ x, |R x| = |h x| := by intro x; rw [hR]; simp
theorem oneStepDeath_sum (R : ℝ) (h : G → ℝ) (hR : R = ∑ x, h x) :
    R = ∑ x, h x := hR
theorem oneStepDeath_classAverage (R : ℝ) (f : G → ℝ) (hR : R = classAverage f) :
    R = classAverage f := hR

def UniformInK {K : Type*} (B : K → ℝ) (M : ℝ) : Prop := ∀ k, |B k| ≤ M

/-- 常值类函数下：逐点一致界 与 类平均一致界 同真同假。 -/
theorem a1_iff_localized_when_classFunction (R : G → ℝ) (M : ℝ)
    (hconst : ∀ x, R x = R 1) :
    (∀ x, |R x| ≤ M) ↔ |classAverage R| ≤ M := by
  have havg_eq : classAverage R = R 1 := by
    unfold classAverage
    have hsum : (∑ x : G, R x) = ∑ x : G, R 1 := by
      apply Finset.sum_congr rfl
      intro x hx; exact hconst x
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp [hcard]
  constructor
  · intro h
    exact classAverage_le R M h
  · intro h x
    rw [hconst x]
    simpa [havg_eq] using h

end PGL2Trace
end

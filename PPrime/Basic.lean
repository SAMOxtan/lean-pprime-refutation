import Mathlib

/-!
# PPrime.Basic —— 有限群上的卷积、未归一化 ℓ² 范数、点质量

本文件只做**定义与初等恒等式**，不含任何命题 (P′) 的陈述、不含任何浮点数值、
不含任何公理 / sorry / 构造性模型。所有对象对任意有限群 `G` 成立。
-/

namespace PPrime

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G] [Group G]

/-- 群代数卷积，逐字对应 `Σ_{ab=c} α_a β_b`。 -/
def conv (α β : G → ℂ) (c : G) : ℂ :=
  ∑ a : G, ∑ b : G, if a * b = c then α a * β b else 0

/-- 未归一化 ℓ² 范数 `‖α‖₂ = sqrt(Σ_a ‖α_a‖²)`。 -/
def l2 (α : G → ℂ) : ℝ := Real.sqrt (∑ a : G, ‖α a‖ ^ 2)

/-- 点质量 `δ_a`。 -/
def delta (a : G) : G → ℂ := fun x => if x = a then 1 else 0

/-- 两个点质量的卷积仍是点质量：`δ_a ⋆ δ_b = δ_{a*b}` 在 `c = a*b` 处取 1。 -/
lemma conv_delta (a b : G) : conv (delta a) (delta b) (a * b) = 1 := by
  classical
  unfold conv delta
  calc
    (∑ x : G, ∑ y : G,
        if x * y = a * b then (if x = a then (1 : ℂ) else 0) * (if y = b then 1 else 0) else 0)
        = (∑ y : G, if a * y = a * b then (if y = b then (1 : ℂ) else 0) else 0) := by
          apply Finset.sum_eq_single a
          · intro x _ hx
            simp [hx]
          · simp
    _ = 1 := by
          apply Finset.sum_eq_single b
          · intro y _ hy
            have hxy : a * y ≠ a * b := by
              intro h
              apply hy
              calc
                y = a⁻¹ * (a * y) := by simp
                _ = a⁻¹ * (a * b) := by rw [h]
                _ = b := by simp
            simp [hxy]
          · simp

/-- 点质量的卷积取模长为 1。 -/
lemma conv_delta_norm (a b : G) : ‖conv (delta a) (delta b) (a * b)‖ = 1 := by
  rw [conv_delta]
  norm_num

/-- 点质量的 ℓ² 范数为 1。 -/
lemma l2_delta (a : G) : l2 (delta a) = 1 := by
  classical
  simp [l2, delta]

end PPrime

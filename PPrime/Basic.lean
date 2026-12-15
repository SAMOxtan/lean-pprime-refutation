import Mathlib

/-!
# PPrime.Basic —— 有限群上的卷积、未归一化 ℓ² 范数、点质量

本文件只做**定义与初等恒等式**，不含 (P′) 的陈述、不含浮点数值、
不含任何公理、占位证明或构造性模型。所有对象对任意有限群 `G` 成立。

`conv` 用标准重编号 `b = a⁻¹c` 写出；`convLiteral` 是 `Σ_{ab=c}` 的逐字双重和形式，
`conv_eq_literal` 证明二者相等，故 (P′) 的逐字语义没有改动。
-/

namespace PPrime

open scoped BigOperators

noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G] [Group G]

/-- 群代数卷积，`Σ_{ab=c} α_a β_b` 的标准重编号形式。 -/
def conv (α β : G → ℂ) (c : G) : ℂ :=
  ∑ a : G, α a * β (a⁻¹ * c)

/-- `Σ_{a} Σ_{b} [ab=c] α_a β_b`，(P′) 左端的逐字双重和形式。 -/
def convLiteral (α β : G → ℂ) (c : G) : ℂ :=
  ∑ a : G, ∑ b : G, if a * b = c then α a * β b else 0

/-- 两种写法相等：对固定 `a`，内层和在 `b = a⁻¹c` 处取唯一非零项。 -/
lemma conv_eq_literal (α β : G → ℂ) (c : G) :
    convLiteral α β c = conv α β c := by
  classical
  unfold convLiteral conv
  apply Finset.sum_congr rfl
  intro a _
  calc
    (∑ b : G, if a * b = c then α a * β b else 0)
        = ∑ b : G, if b = a⁻¹ * c then α a * β (a⁻¹ * c) else 0 := by
            apply Finset.sum_congr rfl
            intro b _
            by_cases h : a * b = c
            · have hb : b = a⁻¹ * c := by
                calc
                  b = a⁻¹ * (a * b) := by simp
                  _ = a⁻¹ * c := by rw [h]
              simp [h, hb]
            · have hb : b ≠ a⁻¹ * c := by
                intro hb
                apply h
                rw [hb]
                simp
              simp [h, hb]
    _ = α a * β (a⁻¹ * c) := by simp

/-- 未归一化 ℓ² 范数 `‖α‖₂ = sqrt(Σ_a ‖α_a‖²)`。 -/
def l2 (α : G → ℂ) : ℝ := Real.sqrt (∑ a : G, ‖α a‖ ^ 2)

/-- 点质量 `δ_a`。 -/
def delta (a : G) : G → ℂ := fun x => if x = a then 1 else 0

/-- 两个点质量的卷积在 `c = a*b` 处取 1：`δ_a ⋆ δ_b` 仍是点质量。 -/
lemma conv_delta (a b : G) : conv (delta a) (delta b) (a * b) = 1 := by
  classical
  have hiff (x : G) : x⁻¹ * (a * b) = b ↔ x = a := by
    constructor
    · intro h
      have h1 : a * b = x * b := by
        calc
          a * b = x * (x⁻¹ * (a * b)) := by simp
          _ = x * b := by rw [h]
      exact (mul_right_cancel h1).symm
    · intro h
      rw [h]
      simp
  simp [conv, delta, hiff]

/-- 逐字双重和形式下同一条恒等式。 -/
lemma convLiteral_delta (a b : G) : convLiteral (delta a) (delta b) (a * b) = 1 := by
  rw [conv_eq_literal, conv_delta]

/-- 点质量的卷积取模长为 1。 -/
lemma conv_delta_norm (a b : G) : ‖conv (delta a) (delta b) (a * b)‖ = 1 := by
  rw [conv_delta]
  norm_num

/-- 点质量的 ℓ² 范数为 1。 -/
lemma l2_delta (a : G) : l2 (delta a) = 1 := by
  classical
  simp only [l2, delta]
  rw [Finset.sum_eq_single a]
  · norm_num
  · intro x _ hx
    simp [hx]
  · simp

end

end PPrime

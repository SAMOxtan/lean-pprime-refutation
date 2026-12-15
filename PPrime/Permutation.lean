import PPrime.Relation

/-!
# PPrime.Permutation —— 置换矩阵结构、C–S 基线与 (P) 缺口的精确标尺

等价转换研究给出的关键结构：对每个 `c`，`A_c(m,n)=𝟙[mn=c]` 是**置换矩阵**，
其置换为 `σ_c(m)=m⁻¹·c`（交换群下自反）；故 `‖A_c‖_{2→2}=1`。
(P) 的全部内容就是：在这族 `g` 个置换矩阵上，把二次型 `⟨a,A_c a⟩`
从谱范数给的平凡界 `‖a‖₂²` 压到 `C₀‖a‖₂²·√(ln g)/√g`。

本文件给出该平凡界的**零 sorry Lean 证明项** `conv_le_l2_sq`（C–S + 置换和相等），
它把 (P) 主不等式必须节省的因子钉死为 `√(g/ln g)` 量级：
任何声称推进 (P) 的证明，都必须在这条基线之后多给出那个因子。

## 归属与禁令
属「(P) 的证明链：主不等式 A1 的基线层」，是标尺不是推进。
零 sorry、零自定义公理；不抬 σ、不用例外集、不截 N。
-/

namespace PPrime

open scoped BigOperators

noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G] [CommGroup G]

/-- `σ_c(m)=m⁻¹·c` 是 `G` 上的置换（交换群下为对合）。 -/
def sigma (c : G) : G ≃ G where
  toFun := fun m => m⁻¹ * c
  invFun := fun m => m⁻¹ * c
  left_inv := by
    intro m
    simp [mul_comm, mul_left_comm, mul_assoc]
  right_inv := by
    intro m
    simp [mul_comm, mul_left_comm, mul_assoc]

/-- 置换和相等：`Σ_m ‖a(m⁻¹c)‖² = Σ_m ‖a(m)‖²`。 -/
theorem sum_norm_sq_sigma (a : G → ℂ) (c : G) :
    (∑ m : G, ‖a (m⁻¹ * c)‖ ^ 2) = ∑ m : G, ‖a m‖ ^ 2 := by
  classical
  simpa [sigma] using (Equiv.sum_comp (sigma c) (fun m : G => ‖a m‖ ^ 2))

/-- **C–S 基线（T1 屏障的 Lean 证明项）**：
    对任意 `a : G → ℂ` 与任意 `c`，`‖conv a a c‖ ≤ Σ_m ‖a m‖²`。
    证法：三角不等式 → `2xy ≤ x²+y²` → `σ_c` 置换使两个平方和相等。
    取等情形即 `a` 与 `A_c a` 同相对齐；这正是 (P) 必须排除的情形。 -/
theorem conv_le_l2_sq (a : G → ℂ) (c : G) :
    ‖conv a a c‖ ≤ ∑ m : G, ‖a m‖ ^ 2 := by
  classical
  unfold conv
  calc
    ‖∑ m : G, a m * a (m⁻¹ * c)‖ ≤ ∑ m : G, ‖a m * a (m⁻¹ * c)‖ := by
      exact norm_sum_le _ _
    _ = ∑ m : G, ‖a m‖ * ‖a (m⁻¹ * c)‖ := by
      apply Finset.sum_congr rfl
      intro m _
      rw [norm_mul]
    _ ≤ ∑ m : G, (‖a m‖ ^ 2 + ‖a (m⁻¹ * c)‖ ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro m _
      nlinarith [sq_nonneg (‖a m‖ - ‖a (m⁻¹ * c)‖)]
    _ = ∑ m : G, ‖a m‖ ^ 2 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_add_distrib, sum_norm_sq_sigma]
      ring

/-- (P) 主不等式与平凡界的归一化比值定义（标尺，不是定理）。
    `GapP = ‖conv a a c‖ / Σ‖a‖²`；`conv_le_l2_sq` 给 `GapP ≤ 1`，
    (P) 要求 `GapP ≤ C₀√(ln g)/√g`，二者相差 `√(g/ln g)` 量级。 -/
noncomputable def gapP (a : G → ℂ) (c : G) : ℝ :=
  if h : (∑ m : G, ‖a m‖ ^ 2) = 0 then 0
  else ‖conv a a c‖ / (∑ m : G, ‖a m‖ ^ 2)

/-- `GapP ≤ 1` 的编译证明项。 -/
theorem gapP_le_one (a : G → ℂ) (c : G) : gapP a c ≤ 1 := by
  classical
  unfold gapP
  by_cases h : (∑ m : G, ‖a m‖ ^ 2) = 0
  · simp [h]
  · simp only [h, ↓reduceDIte]
    have hpos : 0 < ∑ m : G, ‖a m‖ ^ 2 := by
      have hn : 0 ≤ ∑ m : G, ‖a m‖ ^ 2 := by positivity
      exact lt_of_le_of_ne' hn h
    rw [div_le_iff₀ hpos]
    simpa using conv_le_l2_sq a c

end

end PPrime

import PPrime.OrbitSplit

/-!
# PPrime.Energy4 —— ℓ∞ ⟹ ℓ² 能量的单向蕴含（验稿协议层）

S₄ᵃ 是逐点 ℓ∞ 口径；算术组合/谱图文献常先降到 ℓ² 能量。
本文件把两者关系钉死为单向：逐点界 ⇒ 能量界，反向不成立。
故能量层面的任何结论只能作 S₄ᵃ 的必要条件检验，不能充当证明。

配套恒等式 `energy4_offdiag_decomp` 按 c=1 拆出主项，主项由 `orbit_one_inv`
为 `‖Σ_m a(m)a(m⁻¹)‖²`（组D 原稿误写 `‖Σ_m a(m)²‖²`，已撤回）。

零占位证明、零自定义公理；不抬 σ、不用例外集、不截 N。
-/

namespace PPrime

open scoped BigOperators

noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G] [CommGroup G]

/-- 主项分离恒等式。 -/
theorem energy4_offdiag_decomp (a : G → ℂ) :
    (∑ c : G, ‖conv a a c‖ ^ 2)
      = ‖∑ m : G, a m * a m⁻¹‖ ^ 2 +
        ∑ c ∈ (Finset.univ.erase 1 : Finset G), ‖conv a a c‖ ^ 2 := by
  classical
  rw [← Finset.sum_erase_add _ _ (by simp : (1 : G) ∈ (Finset.univ : Finset G))]
  rw [add_comm]
  congr 1
  rw [orbit_one_inv]

/-- **ℓ∞ ⟹ ℓ² 能量（单向）**：逐点界 B 推出非对角能量 ≤ (g−1)B²。 -/
theorem offdiag_le {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ c : G, c ≠ 1 → ‖conv a a c‖ ≤ B) :
    ∑ c ∈ (Finset.univ.erase 1 : Finset G), ‖conv a a c‖ ^ 2
      ≤ ((Fintype.card G : ℝ) - 1) * B ^ 2 := by
  classical
  calc
    ∑ c ∈ (Finset.univ.erase 1 : Finset G), ‖conv a a c‖ ^ 2
        ≤ ∑ _ ∈ (Finset.univ.erase 1 : Finset G), B ^ 2 := by
            apply Finset.sum_le_sum
            intro c hc
            have hc1 : c ≠ 1 := by simpa using (Finset.mem_erase.1 hc).1
            have hn : 0 ≤ ‖conv a a c‖ := norm_nonneg _
            have hb := h c hc1
            nlinarith [sq_nonneg (B - ‖conv a a c‖)]
    _ = ((Fintype.card G : ℝ) - 1) * B ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : ((Finset.univ.erase (1 : G)) : Finset G).card =
                Fintype.card G - 1 := by simp
            rw [hcard]
            have hle : (1 : ℕ) ≤ Fintype.card G := Nat.succ_le_of_lt Fintype.card_pos
            rw [Nat.cast_sub hle]
            norm_num
            ring

/-- 代入 S₄ᵃ 形态的推论（仍单向）：只用于证伪，不充当证明。 -/
theorem offdiag_le_of_S4a (a : G → ℂ) (C₀ : ℝ) (hC : 0 ≤ C₀)
    (h : ∀ c : G, c ≠ 1 →
      ‖conv a a c‖ ≤ C₀ * (∑ m : G, ‖a m‖ ^ 2) * Real.sqrt
        (Real.log (Fintype.card G : ℝ) / Fintype.card G)) :
    ∑ c ∈ (Finset.univ.erase 1 : Finset G), ‖conv a a c‖ ^ 2
      ≤ ((Fintype.card G : ℝ) - 1) *
          (C₀ * (∑ m : G, ‖a m‖ ^ 2) * Real.sqrt
            (Real.log (Fintype.card G : ℝ) / Fintype.card G)) ^ 2 := by
  apply offdiag_le _ h
  positivity

end

end PPrime

import PPrime.OrbitSplit

/-!
# PPrime.Energy4 —— S₄ᵃ 的 ℓ²-能量口径与「ℓ∞ ⟹ 能量」单向蕴含（组D新增，验稿协议层）

算术组合/谱图文献论证非对角卷积时，几乎都先降到 ℓ² 能量 Σ_c |Q(c)|² 再做谱或能量论证；S₄ᵃ 是 ℓ∞ 口径。
本文件把两者关系钉死为一条单向蕴含，防止跨领域搬运时倒用：

  offdiag_le：若 ∀ c ≠ 1, ‖conv a a c‖ ≤ B（B ≥ 0），则 Σ_{c≠1} ‖conv a a c‖² ≤ (g−1)·B²。
  反向不成立：能量小不推出逐点小。故任何在能量层面拿到的界，只能作为 S₄ᵃ 的必要条件检验，不能充当证明。

配套恒等式 energy4_offdiag_decomp：Σ_c ‖conv a a c‖² = ‖Σ_m a(m)²‖² + Σ_{c≠1} ‖conv a a c‖²，
即“主项 + 非对角能量”，与口径文件 §五“c=1 左端恒为 0，全部内容在 g−1 个非单位元处”逐字对齐。

证明体无占位、无自定义公理、无判定式计算。不抬 σ、不用例外集、不截 N。
-/

namespace PPrime

open scoped BigOperators

noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G] [CommGroup G]

/-- 主项分离恒等式：按 c = 1 拆出首项，首项由 orbit_one 等于 ‖Σ_m a(m)²‖²。 -/
theorem energy4_offdiag_decomp (a : G → ℂ) :
    (∑ c : G, ‖conv a a c‖ ^ 2)
      = ‖∑ m : G, a m * a m‖ ^ 2 + ∑ c ∈ (Finset.univ.erase 1 : Finset G), ‖conv a a c‖ ^ 2 := by
  rw [← Finset.sum_erase_add (s := (Finset.univ : Finset G)) (x := (1 : G))
        (f := fun c => ‖conv a a c‖ ^ 2) (by simp)]
  congr 1
  rw [orbit_one]

/-- **ℓ∞ ⟹ ℓ² 能量（单向）**：逐点界 B 推出非对角能量 ≤ (g−1)B²。 -/
theorem offdiag_le {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ c : G, c ≠ 1 → ‖conv a a c‖ ≤ B) :
    ∑ c ∈ (Finset.univ.erase 1 : Finset G), ‖conv a a c‖ ^ 2
      ≤ ((Fintype.card G : ℝ) - 1) * B ^ 2 := by
  have hcard : ((Finset.univ.erase (1 : G)) : Finset G).card = Fintype.card G - 1 := by simp
  calc
    ∑ c ∈ (Finset.univ.erase 1 : Finset G), ‖conv a a c‖ ^ 2
        ≤ ∑ _ ∈ (Finset.univ.erase 1 : Finset G), B ^ 2 := by
            apply Finset.sum_le_sum
            intro c hc
            exact sq_le_sq' (by linarith [norm_nonneg (conv a a c)])
              (h c (Finset.mem_erase.1 hc).1)
    _ = ((Fintype.card G : ℝ) - 1) * B ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
            have hpos : 0 < Fintype.card G := Fintype.card_pos
            push_cast
            ring_nf
            nlinarith

/-- 代入 S₄ᵃ 形态的推论（仍单向）：若逐点界取 C₀·‖a‖₂²·√(ln g/g)，则非对角能量
    ≤ (g−1)·C₀²·‖a‖₂⁴·(ln g/g) < C₀²‖a‖₂⁴ ln g。此式只用于证伪：任何路线若在能量层面
    给出比它更强的下界，即与 S₄ᵃ 矛盾。 -/
theorem offdiag_le_of_S4a (a : G → ℂ) (C₀ : ℝ) (hC : 0 ≤ C₀)
    (h : ∀ c : G, c ≠ 1 →
      ‖conv a a c‖ ≤ C₀ * (∑ m : G, ‖a m‖ ^ 2) * Real.sqrt
        (Real.log (Fintype.card G : ℝ) / Fintype.card G)) :
    ∑ c ∈ (Finset.univ.erase 1 : Finset G), ‖conv a a c‖ ^ 2
      ≤ ((Fintype.card G : ℝ) - 1) * C₀ ^ 2 * (∑ m : G, ‖a m‖ ^ 2) ^ 2 *
          (Real.log (Fintype.card G : ℝ) / Fintype.card G) := by
  set g := (Fintype.card G : ℝ)
  have hg : 0 < g := Nat.cast_pos.2 Fintype.card_pos
  have hB : 0 ≤ C₀ * (∑ m : G, ‖a m‖ ^ 2) * Real.sqrt (Real.log g / g) :=
    mul_nonneg (mul_nonneg hC (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (Real.sqrt_nonneg _)
  have h' := offdiag_le (G := G) hB h
  calc
    ∑ c ∈ (Finset.univ.erase 1 : Finset G), ‖conv a a c‖ ^ 2 ≤ (g - 1) *
        (C₀ * (∑ m : G, ‖a m‖ ^ 2) * Real.sqrt (Real.log g / g)) ^ 2 := by
          convert h' using 2 <;> simp [g]
    _ = (g - 1) * C₀ ^ 2 * (∑ m : G, ‖a m‖ ^ 2) ^ 2 * (Real.log g / g) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (Real.log_nonneg
            (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Fintype.card_ne_zero (α := G)))) hg)]
          ring

end

end PPrime

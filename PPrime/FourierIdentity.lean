import PPrime.Basic

/-!
# PPrime.FourierIdentity —— 定权卷积的特征平均恒等式（组L 精读交付）

从数学库证明过程里抽出的机制：有限交换群上「完整剩余系双射换元 + 群同态拆裂」。
对任意有限交换群 G、任意复权 w、任意乘法特征 χ，

  Σ_{c:G} (Σ_{m:G} w m * w (m⁻¹*c)) * (χ c : ℂ) = (Σ_{m:G} w m * (χ m : ℂ))²

证明思路与过程（逐行见证体）：
  1. 外层和用 `Finset.sum_mul` 拆进内层；
  2. 交换求和次序后，对每个 m 用自造 `G ≃ G`（n ↦ m*n）换元 c；
  3. χ 是群同态，`χ(m*n)=χ m * χ n`，双重和分裂为两个单和的乘积。

归属：等价转换层恒等式，**不携带估计**，不证明也不证否 (P)，不触及 A1。
零占位证明、零自定义公理、零判定式计算；不抬 σ、不用例外集、不截 N。
-/

namespace PPrime

open scoped BigOperators

noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G] [CommGroup G]

/-- 组L 小定理：定权卷积的特征平均 = 特征加权的平方。 -/
theorem sum_convolution_char_eq_sq (w : G → ℂ) (χ : G →* ℂˣ) :
    (∑ c : G, (∑ m : G, w m * w (m⁻¹ * c)) * (χ c : ℂ)) =
      (∑ m : G, w m * (χ m : ℂ)) ^ 2 := by
  classical
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ m : G,
      (∑ c : G, w m * w (m⁻¹ * c) * (χ c : ℂ)) =
        ∑ n : G, (w m * (χ m : ℂ)) * (w n * (χ n : ℂ)) := by
    intro m
    let e : G ≃ G :=
      { toFun := fun n => m * n
        invFun := fun c => m⁻¹ * c
        left_inv := by intro n; simp [mul_assoc]
        right_inv := by intro c; simp [mul_assoc] }
    calc
      (∑ c : G, w m * w (m⁻¹ * c) * (χ c : ℂ))
          = ∑ n : G, w m * w (m⁻¹ * (m * n)) * (χ (m * n) : ℂ) := by
              symm
              simpa [e] using
                (Equiv.sum_comp e (fun c : G => w m * w (m⁻¹ * c) * (χ c : ℂ)))
      _ = ∑ n : G, (w m * (χ m : ℂ)) * (w n * (χ n : ℂ)) := by
              apply Finset.sum_congr rfl
              intro n _
              rw [map_mul]
              simp [mul_assoc, mul_comm, mul_left_comm]
  simp_rw [h]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, pow_two]

end

end PPrime

import PPrime.Relation
import PPrime.ConstChain

/-!
# PPrime.FourierEquiv —— 恒等式 (E) 的 Lean 证明项与频域/时域等价转换

本文件做本轮**真实有效的一步**：此前仓库只在 `Relation.lean` 文件头注释里声称
「(P) 的逐字频域式 `Σ_χ ĥ(χ)²χ(c)` 与时域 `conv (alphaHat Φ N) (alphaHat Φ N) c`
由有限阿贝尔群正交关系（恒等式 (E)）等价」，**没有证明项**。
现在给出：

* `CharSystem`：有限交换群 Fourier 变换所需的最小结构接口
  （特征标同态性、逆相容性、第一正交关系的逐点形式）；
* `dft_sq_eq_conv`：**(E1) 的完整证明项**，
  `∑_k dft(a,k)²·χ_k(c) = |K|·conv a a c`；
* `freq_bound_iff_time_bound`：**(P) 频域界 ⟺ 时域界的归一化元定理**，
  由 `ConstChain.bound_scale_iff`（两端同除 `g>0` 不改变不等式）直接给出。

## 接口的诚实边界
`CharSystem.orth` 是「有限阿贝尔群特征标正交 + 群同态」合并后的**正交核**
（第一正交关系的逐点形式）。它对 `K = DirichletCharacter ℂ N`、`χ_k(x)=k(x)`
由 Mathlib 的 `DirichletCharacter` 正交关系给出；**本文件未实例化该接口**
（合数模 `N` 的 DirichletCharacter API 名未在本机核实），
故不得对外写「Lean 已把 (E) 接到真实 DirichletCharacter」。
本文件证明的是：在该接口下 (E1) 与频域/时域等价是**恒等式级**的，不含估计。

## 归属与禁令
属「(P) 的证明链：等价转换层」。零占位证明、零自定义公理。
不抬 σ（不 import L 函数模块、不出现对数导数）、不用例外集（全 `∀`/`∃`、无测度）、
不截 N（无 N₁ 赋值、无有限验证）。
-/

namespace PPrime

open scoped BigOperators

noncomputable section

variable {G K : Type*} [Fintype G] [DecidableEq G] [CommGroup G] [Fintype K] [DecidableEq K]

/-- 有限交换群上的抽象特征标系统接口。
    `orth` 是特征标正交关系的逐点形式：`Σ_k χ_k(m⁻¹n⁻¹c) = |K|·[mn=c]`。 -/
structure CharSystem (G K : Type*) [Fintype G] [DecidableEq G] [CommGroup G]
    [Fintype K] [DecidableEq K] where
  χ : K → G → ℂ
  mul : ∀ k x y, χ k (x * y) = χ k x * χ k y
  inv : ∀ k x, (χ k x)⁻¹ = χ k x⁻¹
  orth : ∀ (m n c : G), (∑ k : K, χ k (m⁻¹ * n⁻¹ * c)) =
    if m * n = c then (Fintype.card K : ℂ) else 0

/-- 未归一化 Fourier 变换：`dft(a,k) = Σ_x a_x · χ_k(x)⁻¹`。
    `χ̄(x)=χ(x⁻¹)` 因 χ 取值在单位圆上；接口 `inv` 保证这一读法合法。 -/
def dft (S : CharSystem G K) (a : G → ℂ) (k : K) : ℂ :=
  ∑ x : G, a x * (S.χ k x)⁻¹

/-- **(E1) 主定理**：频域逐点平方和的 Fourier 反变换等于 `|K|` 倍时域自卷积。
    证明只做有限和重排 + `CharSystem` 的四条接口，无任何估计、无相位丢失。 -/
theorem dft_sq_eq_conv (S : CharSystem G K) (a : G → ℂ) (c : G) :
    (∑ k : K, dft S a k ^ 2 * S.χ k c) = (Fintype.card K : ℂ) * conv a a c := by
  classical
  rw [← conv_eq_literal]
  unfold convLiteral dft
  simp only [S.inv]
  have hcombine (k : K) (m n : G) :
      S.χ k m⁻¹ * S.χ k n⁻¹ * S.χ k c = S.χ k (m⁻¹ * n⁻¹ * c) := by
    rw [S.mul k (m⁻¹ * n⁻¹) c, S.mul k m⁻¹ n⁻¹]
  calc
    (∑ k : K, (∑ x : G, a x * S.χ k x⁻¹) ^ 2 * S.χ k c)
        = ∑ k : K, ∑ m : G, ∑ n : G,
            (a m * S.χ k m⁻¹) * (a n * S.χ k n⁻¹) * S.χ k c := by
          apply Finset.sum_congr rfl
          intro k _
          rw [pow_two, mul_assoc, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro m _
          rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ m : G, ∑ n : G, ∑ k : K,
            (a m * S.χ k m⁻¹) * (a n * S.χ k n⁻¹) * S.χ k c := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro m _
          rw [Finset.sum_comm]
    _ = ∑ m : G, ∑ n : G, ∑ k : K, a m * a n * S.χ k (m⁻¹ * n⁻¹ * c) := by
          apply Finset.sum_congr rfl
          intro m _
          apply Finset.sum_congr rfl
          intro n _
          apply Finset.sum_congr rfl
          intro k _
          rw [← hcombine k m n]
          ring
    _ = ∑ m : G, ∑ n : G,
            a m * a n * (if m * n = c then (Fintype.card K : ℂ) else 0) := by
          apply Finset.sum_congr rfl
          intro m _
          apply Finset.sum_congr rfl
          intro n _
          rw [← Finset.mul_sum, S.orth]
    _ = (Fintype.card K : ℂ) * (∑ m : G, ∑ n : G,
            if m * n = c then a m * a n else 0) := by
          simp only [Finset.mul_sum, mul_ite, mul_zero]
          apply Finset.sum_congr rfl
          intro m _
          apply Finset.sum_congr rfl
          intro n _
          by_cases hmn : m * n = c
          · simp [hmn, mul_comm, mul_left_comm, mul_assoc]
          · simp [hmn]

/-- **(P) 频域界 ⟺ 时域界的归一化元定理**。
    代入 (E1)(E2)：频域左端 = `g·‖conv a a c‖`、频域 ℓ² = `g·(l2 a)²`，
    两端同除 `g>0` 即得当且仅当。与 `PropPPhi` 的时域口径一致。 -/
theorem freq_bound_iff_time_bound (S : CharSystem G K) (a : G → ℂ) (c : G)
    (C₀ h : ℝ) (hcard : 0 < (Fintype.card K : ℝ)) :
    ((Fintype.card K : ℝ) * ‖conv a a c‖ ≤
        C₀ * ((Fintype.card K : ℝ) * (l2 a) ^ 2) * h) ↔
    (‖conv a a c‖ ≤ C₀ * (l2 a) ^ 2 * h) := by
  exact bound_scale_iff (Fintype.card K : ℝ) C₀ h ((l2 a) ^ 2) ‖conv a a c‖ hcard

end

end PPrime

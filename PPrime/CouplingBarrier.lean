import Mathlib

/-!
# PPrime.CouplingBarrier —— 双变量乘法相位的混合差分判别（恒等式层与验稿层）

**本文件为恒等式层与验稿层，不证明也不证否 (P)。**

## 口径

把 (F) 的相位 `e_N(k n₁ n₂)` 抽象成「加法特征 + 双线性配对」接口：
有限交换加法群 `A` 上，`ψ : A → ℂ` 满足 `ψ (x+y)=ψ x·ψ y` 与
`ψ (-x)=conj(ψ x)`（单位圆取值）；`pair : A → A → A` 抽象 `n₁·n₂`，
满足左右加性。定义

* `phase S n₁ n₂ = ψ (pair n₁ n₂)`；
* `dphase S n₁ n₂ h₁ h₂` = 乘积型混合二阶差分
  `phase(n₁+h₁,n₂+h₂)·conj(phase(n₁+h₁,n₂))·conj(phase n₁(n₂+h₂))·phase n₁ n₂`。

## 本文件定理（全部零占位证明）

1. `psi_zero`：`ψ 0 = 1`；
2. `psi_mul_neg`：`ψ x · ψ (-x) = 1`；
3. `psi_conj`：`conj(ψ x) = ψ (-x)`；
4. **`coupling_survives_mixed_diff`**：`dphase S n₁ n₂ h₁ h₂ = ψ (pair h₁ h₂)`——
   混合差分**不消灭**耦合，只把它平移成仅依赖步长 `h₁,h₂` 的常数；
5. **`coupling_nontrivial`**：若 `ψ(pair h₁ h₂) ≠ 1`，则 `dphase ≠ 1`
   （即相位不可分离成 `f(n₁)g(n₂)` 的判别式）。

这是「配对类型」瓶颈的机器化：`∂²(n₁n₂)/∂n₁∂n₂ = 1` 使可分离秩下界为 2。
不含估计、不含浮点、不含算术输入；不抬 σ、不用例外集、不截 N。
-/

namespace PPrime

noncomputable section

variable {A : Type*} [AddCommGroup A]

/-- 抽象「加法特征 + 双线性配对」接口。 -/
structure PhaseSystem (A : Type*) [AddCommGroup A] where
  /-- 加法特征取值。 -/
  ψ : A → ℂ
  /-- 加法性。 -/
  ψ_add : ∀ x y : A, ψ (x + y) = ψ x * ψ y
  /-- 取负即共轭（单位圆取值）。 -/
  ψ_neg : ∀ x : A, ψ (-x) = starRingEnd ℂ (ψ x)
  /-- 单位模长（用于推出 `ψ 0 ≠ 0`）。 -/
  ψ_norm : ∀ x : A, ‖ψ x‖ = 1
  /-- 双线性配对（抽象 `n₁·n₂`）。 -/
  pair : A → A → A
  /-- 左加性。 -/
  pair_add_left : ∀ x y z : A, pair (x + y) z = pair x z + pair y z
  /-- 右加性。 -/
  pair_add_right : ∀ x y z : A, pair x (y + z) = pair x y + pair x z

/-- `ψ 0 = 1`。 -/
theorem psi_zero (S : PhaseSystem A) : S.ψ (0 : A) = 1 := by
  have hne : S.ψ (0 : A) ≠ 0 := by
    intro h0
    have hn := S.ψ_norm (0 : A)
    rw [h0, norm_zero] at hn
    norm_num at hn
  have h' : S.ψ (0 : A) = S.ψ (0 : A) * S.ψ (0 : A) := by
    simpa using S.ψ_add (0 : A) (0 : A)
  have h'' : S.ψ (0 : A) * 1 = S.ψ (0 : A) * S.ψ (0 : A) := by
    rw [mul_one, h']
  exact (mul_left_cancel₀ hne h'').symm

/-- `ψ x · ψ (-x) = 1`。 -/
theorem psi_mul_neg (S : PhaseSystem A) (x : A) : S.ψ x * S.ψ (-x) = 1 := by
  rw [← S.ψ_add, add_neg_cancel, psi_zero]

/-- `conj(ψ x) = ψ (-x)`。 -/
theorem psi_conj (S : PhaseSystem A) (x : A) :
    starRingEnd ℂ (S.ψ x) = S.ψ (-x) :=
  (S.ψ_neg x).symm

/-- 双变量相位。 -/
def phase (S : PhaseSystem A) (n₁ n₂ : A) : ℂ := S.ψ (S.pair n₁ n₂)

/-- 乘积型混合二阶差分。 -/
def dphase (S : PhaseSystem A) (n₁ n₂ h₁ h₂ : A) : ℂ :=
  phase S (n₁ + h₁) (n₂ + h₂) * starRingEnd ℂ (phase S (n₁ + h₁) n₂) *
    starRingEnd ℂ (phase S n₁ (n₂ + h₂)) * phase S n₁ n₂

/-- **主恒等式**：混合差分不消灭耦合，只把它平移到步长上。 -/
theorem coupling_survives_mixed_diff (S : PhaseSystem A)
    (n₁ n₂ h₁ h₂ : A) :
    dphase S n₁ n₂ h₁ h₂ = S.ψ (S.pair h₁ h₂) := by
  let a : A := S.pair n₁ n₂
  let b : A := S.pair n₁ h₂
  let c : A := S.pair h₁ n₂
  let d : A := S.pair h₁ h₂
  have hp1 : S.pair (n₁ + h₁) (n₂ + h₂) = a + b + c + d := by
    dsimp [a, b, c, d]
    rw [S.pair_add_left, S.pair_add_right, S.pair_add_right]
    abel
  have hp2 : S.pair (n₁ + h₁) n₂ = a + c := by
    dsimp [a, c]
    rw [S.pair_add_left]
  have hp3 : S.pair n₁ (n₂ + h₂) = a + b := by
    dsimp [a, b]
    rw [S.pair_add_right]
  unfold dphase phase
  rw [hp1, hp2, hp3]
  change _ = S.ψ d
  simp_rw [psi_conj S]
  have hmerge : ∀ x y : A, S.ψ x * S.ψ y = S.ψ (x + y) :=
    fun x y => (S.ψ_add x y).symm
  rw [hmerge (a + b + c + d) (-(a + c))]
  rw [hmerge ((a + b + c + d) + (-(a + c))) (-(a + b))]
  rw [hmerge (((a + b + c + d) + (-(a + c))) + (-(a + b))) a]
  congr 1
  abel

/-- **判别引理**：耦合非平凡则差分不为 1（即相位不可分离）。 -/
theorem coupling_nontrivial (S : PhaseSystem A) (h₁ h₂ : A)
    (h : S.ψ (S.pair h₁ h₂) ≠ 1) :
    dphase S 0 0 h₁ h₂ ≠ 1 := by
  rw [coupling_survives_mixed_diff]
  exact h

end

end PPrime

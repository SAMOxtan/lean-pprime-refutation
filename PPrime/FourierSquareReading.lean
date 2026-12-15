import Mathlib

/-!
# PPrime.FourierSquareReading —— â(χ)² 的读法裁定（恒等式层与验稿层）

**本文件为恒等式层与验稿层，不证明也不证否 (P)。**

`P_精准定义` 里的 `ĥ²` 有两种表面读法，本文件把二者分开，并给出
「什么时候相等、什么时候必不相等」的精确条件；不改动 `PropPPhi Φ` 的任何陈述。

特征标走**接口形态**（与 `FourierEquiv.CharSystem` 同风格）：
`Char` 只要求乘法性与「共轭=取逆」（单位圆取值的全部用途），
正交关系 `orth` 作为显式假设给出。这样不依赖 `G →* ℂˣ` 的 `Fintype` 实例
（有限群的特征标群在 Mathlib 中无现成 `Fintype`），也不假设 `conj χ = χ⁻¹` 这类
需要单位圆定理的事实。

记（有限交换群 `G`，ℂ 值权 `a`）：
* `hat a χ = â(χ) = Σ_m a(m) * conj(χ m)`；
* `hatSq a χ = â(χ)²`；
* `absSq a χ = â(χ)·â(χ⁻¹)`（由 `hconj` 这就是 `|â(χ)|²`）。

本文件定理：
1. `hat_inv_eq`：`â(χ⁻¹) = Σ_m a(m⁻¹)·conj(χ m)`；
2. `absSq_eq_hatSq_of_invariant`：a 反演不变 ⇒ 两种读法重合；
3. `hatSq_ne_absSq_of_invNeg`：a 反演反对称且 `â(χ) ≠ 0` ⇒ 两种读法必不相等
   （这是「不等」的正面区分定理，不是数值反例）；
4. `sum_hatSq_char_eq_card_mul_conv`：`Σ_χ â(χ)²·χ(c) = |G|·conv a a c`。

不含估计、不含浮点、不含算术输入；不抬 σ、不用例外集、不截 N。
-/

namespace PPrime

open scoped BigOperators

noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G] [CommGroup G]

/-- 特征标接口：乘法性 + 共轭=取逆（单位圆取值）。
    与 `FourierEquiv.CharSystem` 同风格，不实例化、不引公理。 -/
structure Char (G : Type*) [CommGroup G] where
  /-- 特征标取值。 -/
  χ : G → ℂ
  /-- 同态性：`χ (m*n) = χ m * χ n`。 -/
  mul : ∀ m n : G, χ (m * n) = χ m * χ n
  /-- 单位圆取值：`conj(χ m) = (χ m)⁻¹`。 -/
  hconj : ∀ m : G, starRingEnd ℂ (χ m) = (χ m)⁻¹

/-- 特征标取逆：`χ⁻¹(m) = χ(m⁻¹)`。 -/
def Char.inv (χ : Char G) : Char G where
  χ := fun m => χ.χ (m⁻¹)
  mul := by
    intro m n
    calc
      χ.χ ((m * n)⁻¹) = χ.χ (n⁻¹ * m⁻¹) := by rw [mul_inv_rev]
      _ = χ.χ n⁻¹ * χ.χ m⁻¹ := χ.mul n⁻¹ m⁻¹
      _ = χ.χ m⁻¹ * χ.χ n⁻¹ := mul_comm _ _
  hconj := by
    intro m
    rw [χ.hconj]
    rw [show (χ.χ (m⁻¹))⁻¹ = χ.χ m by
          rw [← χ.hconj m]
          exact (inv_eq_of_mul_eq_one_left (by
            rw [← χ.mul]
            simp))]

/-- `â(χ) = Σ_m a(m) * conj(χ m)`。 -/
def hat (a : G → ℂ) (χ : Char G) : ℂ :=
  ∑ m : G, a m * starRingEnd ℂ (χ.χ m)

/-- 读法 A：逐点平方 `â(χ)²`。 -/
def hatSq (a : G → ℂ) (χ : Char G) : ℂ := hat a χ ^ 2

/-- 读法 B：`â(χ)·â(χ⁻¹)`，即 `|â(χ)|²`。 -/
def absSq (a : G → ℂ) (χ : Char G) : ℂ := hat a χ * hat a (Char.inv χ)

/-- 反演换元：`Σ_m f(m⁻¹) = Σ_m f(m)`。 -/
lemma sum_inv_g (f : G → ℂ) : (∑ m : G, f (m⁻¹)) = ∑ m : G, f m := by
  classical
  let e : G ≃ G :=
  { toFun := fun x => x⁻¹
    invFun := fun x => x⁻¹
    left_inv := by intro x; simp
    right_inv := by intro x; simp }
  simpa [e] using (Equiv.sum_comp e f)

/-- 单位圆上取值：共轭即逆，故 `conj(χ (m⁻¹)) = χ m`。 -/
lemma char_conj_inv_eq_self (χ : Char G) {m : G} :
    starRingEnd ℂ (χ.χ (m⁻¹)) = χ.χ m := by
  rw [χ.hconj]
  rw [inv_eq_of_mul_eq_one_left (by
    rw [← χ.mul]
    simp)]

/-- **裁定 1**：`â(χ⁻¹) = Σ_m a(m⁻¹)·conj(χ m)`。 -/
theorem hat_inv_eq (a : G → ℂ) (χ : Char G) :
    hat a (Char.inv χ) = ∑ m : G, a (m⁻¹) * starRingEnd ℂ (χ.χ m) := by
  classical
  unfold hat
  simp only [Char.inv]
  calc
    (∑ m : G, a m * starRingEnd ℂ (χ.χ (m⁻¹)))
        = (∑ m : G, a (m⁻¹) * starRingEnd ℂ (χ.χ (m⁻¹⁻¹))) := by
            exact sum_inv_g (fun m : G => a m * starRingEnd ℂ (χ.χ (m⁻¹)))
    _ = ∑ m : G, a (m⁻¹) * starRingEnd ℂ (χ.χ m) := by
            apply Finset.sum_congr rfl
            intro m _
            rw [inv_inv]

/-- **裁定 2**：a 反演不变（`∀ m, a m = a m⁻¹`）⇒ 两种读法重合。 -/
theorem absSq_eq_hatSq_of_invariant (a : G → ℂ) (χ : Char G)
    (hinv : ∀ m : G, a m = a (m⁻¹)) :
    absSq a χ = hatSq a χ := by
  unfold absSq hatSq hat
  rw [hat_inv_eq]
  calc
    (∑ m : G, a (m⁻¹) * starRingEnd ℂ (χ.χ m))
        = ∑ m : G, a m * starRingEnd ℂ (χ.χ m) := by
            rw [← sum_inv_g (fun m => a m * starRingEnd ℂ (χ.χ m))]
            apply Finset.sum_congr rfl
            intro m _
            rw [hinv m]
    _ = (∑ m : G, a m * starRingEnd ℂ (χ.χ m)) ^ 2 := by
            rw [pow_two]

/-- 反演反对称权 ⇒ `â(χ⁻¹) = -â(χ)`。 -/
theorem hat_inv_eq_neg (a : G → ℂ) (χ : Char G)
    (hneg : ∀ m : G, a (m⁻¹) = -a m) :
    hat a (Char.inv χ) = -hat a χ := by
  rw [hat_inv_eq]
  unfold hat
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [hneg, neg_mul]

/-- **裁定 3**：反演反对称且 `â(χ) ≠ 0` ⇒ 两种读法不相等。 -/
theorem hatSq_ne_absSq_of_invNeg (a : G → ℂ) (χ : Char G)
    (hneg : ∀ m : G, a (m⁻¹) = -a m) (hne : hat a χ ≠ 0) :
    hatSq a χ ≠ absSq a χ := by
  unfold absSq hatSq
  rw [hat_inv_eq_neg a χ hneg]
  intro h
  have hsq : (hat a χ) ^ 2 = 0 := by
    have hneg2 : (hat a χ) ^ 2 = -(hat a χ) ^ 2 := by
      simpa [pow_two] using h
    have hmul : (2 : ℂ) * (hat a χ) ^ 2 = 0 := by
      calc
        (2 : ℂ) * (hat a χ) ^ 2 = (hat a χ) ^ 2 + (hat a χ) ^ 2 := by ring
        _ = 0 := by
          rw [hneg2]
          ring
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  exact hne (pow_eq_zero hsq)

/-- **裁定 4（主恒等式）**：`Σ_χ â(χ)²·χ(c) = |G|·conv a a c`。
    `χs` 是特征标的有限指标集；`orth` 是特征第一正交关系的逐点形式
    （与 `CharSystem.orth` 同风格）；`hcard` 把指标集基数对回 `|G|`。 -/
theorem sum_hatSq_char_eq_card_mul_conv
    (a : G → ℂ) (c : G)
    {K : Type*} [Fintype K] [DecidableEq K]
    (χs : K → Char G)
    (orth : ∀ t : G, (∑ k : K, starRingEnd ℂ (χs k).χ t * (χs k).χ c) =
      if t = c then (Fintype.card K : ℂ) else 0)
    (hcard : Fintype.card K = Fintype.card G) :
    (∑ k : K, hatSq a (χs k) * (χs k).χ c) =
      (Fintype.card G : ℂ) * conv a a c := by
  classical
  unfold hatSq hat conv
  have hexpand : ∀ k : K,
      (∑ m : G, a m * starRingEnd ℂ ((χs k).χ m)) ^ 2 * (χs k).χ c
        = ∑ m : G, ∑ n : G,
            a m * a n * (starRingEnd ℂ ((χs k).χ (m * n)) * (χs k).χ c) := by
    intro k
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro n _
    rw [(χs k).mul, map_mul (starRingEnd ℂ)]
    ring
  simp_rw [hexpand]
  -- 重排：Σ_k Σ_m Σ_n → Σ_m Σ_n Σ_k
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [orth (m * n)]
  -- 只剩 m*n = c 的项，即 n = m⁻¹*c
  by_cases hmn : m * n = c
  · simp [hmn, hcard]
    congr 1
    rw [show n = m⁻¹ * c by
          calc
            n = m⁻¹ * (m * n) := by simp [mul_assoc]
            _ = m⁻¹ * c := by rw [hmn]]
    ring
  · simp [hmn]

end

end PPrime

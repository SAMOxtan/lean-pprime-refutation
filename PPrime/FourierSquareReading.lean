import Mathlib

/-!
# PPrime.FourierSquareReading —— â(χ)² 的读法裁定（恒等式层与验稿层）

**本文件为恒等式层与验稿层，不证明也不证否 (P)。**

`P_精准定义` 里的 `ĥ²` 有两种表面读法，本文件把二者分开，并给出
「什么时候相等、什么时候必不相等」的精确条件；不改动 `PropPPhi Φ` 的任何陈述。

记（有限交换群 `G`，ℂ 值权 `a`）：
* `hat a χ = â(χ) = Σ_m a(m) * conj(χ m)`；
* `hatSq a χ = â(χ)²`；
* `absSq a χ = â(χ)·â(χ⁻¹)`（因 χ 取值在单位圆上，这就是 `|â(χ)|²`）。

本文件定理：
1. `hat_inv_eq`：`â(χ⁻¹) = Σ_m a(m⁻¹)·conj(χ m)`；
2. `absSq_eq_hatSq_of_invariant`：a 反演不变 ⇒ 两种读法重合；
3. `hatSq_ne_absSq_of_invNeg`：a 反演反对称且 `â(χ) ≠ 0` ⇒ 两种读法必不相等
   （这是「不等」的正面区分定理，不是数值反例）；
4. `sum_hatSq_char_eq_card_mul_conv`：`Σ_χ â(χ)²·χ(c) = |G|·conv a a c`，
   即归一化后 `(1/|G|)Σ_χ â(χ)²χ(c) = (a*a)(c)`。

不含估计、不含浮点、不含算术输入；不抬 σ、不用例外集、不截 N。
-/

namespace PPrime

open scoped BigOperators

noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G] [CommGroup G]

/-- `â(χ) = Σ_m a(m) * conj(χ m)`。 -/
def hat (a : G → ℂ) (χ : G →* ℂˣ) : ℂ :=
  ∑ m : G, a m * starRingEnd ℂ (χ m : ℂ)

/-- 读法 A：逐点平方 `â(χ)²`。 -/
def hatSq (a : G → ℂ) (χ : G →* ℂˣ) : ℂ := hat a χ ^ 2

/-- 读法 B：`â(χ)·â(χ⁻¹)`，即 `|â(χ)|²`。 -/
def absSq (a : G → ℂ) (χ : G →* ℂˣ) : ℂ := hat a χ * hat a χ⁻¹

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
lemma char_conj_inv_eq_self {χ : G →* ℂˣ} {m : G} :
    starRingEnd ℂ (χ (m⁻¹) : ℂ) = (χ m : ℂ) := by
  change (starRingEnd ℂ (((χ (m⁻¹) : ℂˣ) : ℂ))) = (χ m : ℂ)
  rw [show (χ (m⁻¹) : ℂˣ) = (χ m)⁻¹ by simp]
  simp

/-- **裁定 1**：`â(χ⁻¹) = Σ_m a(m⁻¹)·conj(χ m)`。 -/
theorem hat_inv_eq (a : G → ℂ) (χ : G →* ℂˣ) :
    hat a χ⁻¹ = ∑ m : G, a (m⁻¹) * starRingEnd ℂ (χ m : ℂ) := by
  classical
  unfold hat
  have hconj : ∀ m : G,
      starRingEnd ℂ (((χ⁻¹ : G →* ℂˣ) m) : ℂ) = (χ m : ℂ) := by
    intro m
    simp
  simp_rw [hconj]
  calc
    (∑ m : G, a m * (χ m : ℂ))
        = (∑ m : G, (fun x => a (x⁻¹) * (χ (x⁻¹) : ℂ)) m⁻¹) := by
            exact (sum_inv_g (fun m : G => a (m⁻¹) * (χ (m⁻¹) : ℂ))).symm
    _ = ∑ m : G, a (m⁻¹) * starRingEnd ℂ (χ m : ℂ) := by
            apply Finset.sum_congr rfl
            intro m _
            congr 1
            exact char_conj_inv_eq_self

/-- **裁定 2**：a 反演不变（`∀ m, a m = a m⁻¹`）⇒ 两种读法重合。 -/
theorem absSq_eq_hatSq_of_invariant (a : G → ℂ) (χ : G →* ℂˣ)
    (hinv : ∀ m : G, a m = a (m⁻¹)) :
    absSq a χ = hatSq a χ := by
  unfold absSq hatSq hat
  rw [hat_inv_eq]
  apply Finset.sum_congr rfl
  intro m _
  rw [← hinv m]
  ring

/-- 反演反对称权 ⇒ `â(χ⁻¹) = -â(χ)`。 -/
theorem hat_inv_eq_neg (a : G → ℂ) (χ : G →* ℂˣ)
    (hneg : ∀ m : G, a (m⁻¹) = -a m) :
    hat a χ⁻¹ = -hat a χ := by
  rw [hat_inv_eq]
  unfold hat
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [hneg, neg_mul]

/-- **裁定 3**：反演反对称且 `â(χ) ≠ 0` ⇒ 两种读法不相等。 -/
theorem hatSq_ne_absSq_of_invNeg (a : G → ℂ) (χ : G →* ℂˣ)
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
        _ = 0 := by rw [hneg2]; ring
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  exact hne (pow_eq_zero hsq)

/-- **裁定 4（主恒等式）**：`Σ_χ â(χ)²·χ(c) = |G|·conv a a c`。
    `orth` 是特征第一正交关系的逐点形式（与 `CharSystem.orth` 同风格）；
    `hcard` 把特征群基数对回 `|G|`。 -/
theorem sum_hatSq_char_eq_card_mul_conv
    (a : G → ℂ) (c : G)
    (orth : ∀ t : G, (∑ χ : G →* ℂˣ, starRingEnd ℂ ((χ t) : ℂ) * (χ c : ℂ)) =
      if t = c then (Fintype.card (G →* ℂˣ) : ℂ) else 0)
    (hcard : Fintype.card (G →* ℂˣ) = Fintype.card G) :
    (∑ χ : G →* ℂˣ, hatSq a χ * (χ c : ℂ)) =
      (Fintype.card G : ℂ) * conv a a c := by
  classical
  unfold hatSq hat conv
  have hexpand : ∀ χ : G →* ℂˣ,
      (∑ m : G, a m * starRingEnd ℂ (χ m : ℂ)) ^ 2 * (χ c : ℂ)
        = ∑ m : G, ∑ n : G,
            a m * a n * (starRingEnd ℂ ((χ (m * n)) : ℂ) * (χ c : ℂ)) := by
    intro χ
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    rw [map_mul]
    exact (map_mul (starRingEnd ℂ) (χ m : ℂ) (χ n : ℂ)).symm
  simp_rw [hexpand]
  -- 重排：Σ_χ Σ_m Σ_n → Σ_m Σ_n Σ_χ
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
    ring_nf
    congr 1
    rw [show n = m⁻¹ * c by
          calc
            n = m⁻¹ * (m * n) := by simp
            _ = m⁻¹ * c := by rw [hmn]]
    ring
  · simp [hmn]

end

end PPrime

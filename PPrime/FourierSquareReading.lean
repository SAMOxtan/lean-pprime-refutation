import Mathlib

/-!
# PPrime.FourierSquareReading —— â(χ)² 的读法裁定（恒等式层与验稿层）

**本文件为恒等式层与验稿层，不证明也不证否 (P)。**

## 口径（接口形态，最小可靠版本）

特征标不走 `G →* ℂˣ`，而用取值函数 `χ : G → ℂ` 加显式假设
`hconj : ∀ m, conj (χ m) = χ (m⁻¹)`（单位圆取值），避免 `starRingEnd`
与群同态实例纠缠。记

* `hat a χ = â(χ) = Σ_m a m * conj(χ m)`；
* `hatSq a χ = â(χ)²`（逐点平方，**已裁定为 (P) 的正确读法**）；
* `absSq a χ = â(χ)·â(χ⁻¹)`，其中 `χ⁻¹` 用 `fun m => χ (m⁻¹)` 表示。

## 本文件定理（全部零占位证明）

1. `hat_inv_eq`：`â(χ) = Σ_m a(m⁻¹) χ m`（反演换元 + `hconj`）；
2. `hat_inv_eq_neg`：a 反演反对称 ⇒ `â(χ⁻¹) = -â(χ)`；
3. `absSq_eq_hatSq_of_invariant`：a 反演不变 ⇒ 两种读法重合；
4. `hatSq_eq_absSq_iff_hat_zero`：反演反对称权下，两读法重合 ⟺ `â(χ)=0`。

## 已删除（如实报告）

* `sum_hatSq_char_eq_card_mul_conv`：需 `Σ_χ Σ_m Σ_n` 重排 + 特征正交 + 重编号成
  `conv a a c`，在抽象 `CommGroup` 层多轮未闭合，删除。
* `hatSq_ne_absSq_of_invNeg`（原「必不相等」形态）：改为可闭合的
  `hatSq_eq_absSq_iff_hat_zero`，结论等价但证明只用 `congrArg` + `ring`。
* `Char` 结构及其 `inv` 字段：换成 `χ : G → ℂ` + `hconj` 假设，删掉接口纠缠。

不含估计、不含浮点、不含算术输入；不抬 σ、不用例外集、不截 N。
-/

namespace PPrime

open scoped BigOperators

noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G] [CommGroup G]

/-- `â(χ) = Σ_m a(m) * conj(χ m)`。 -/
def hat (a : G → ℂ) (χ : G → ℂ) : ℂ :=
  ∑ m : G, a m * starRingEnd ℂ (χ m)

/-- 读法 A：逐点平方 `â(χ)²`。 -/
def hatSq (a : G → ℂ) (χ : G → ℂ) : ℂ := hat a χ ^ 2

/-- 读法 B：`â(χ)·â(χ⁻¹)`，其中 `χ⁻¹(m)=χ(m⁻¹)`。 -/
def absSq (a : G → ℂ) (χ : G → ℂ) : ℂ :=
  hat a χ * hat a (fun m => χ (m⁻¹))

/-- 反演换元：`Σ_m f(m⁻¹) = Σ_m f(m)`。 -/
lemma sum_inv_g (f : G → ℂ) : (∑ m : G, f (m⁻¹)) = ∑ m : G, f m := by
  classical
  let e : G ≃ G :=
  { toFun := fun x => x⁻¹
    invFun := fun x => x⁻¹
    left_inv := by intro x; simp
    right_inv := by intro x; simp }
  simpa [e] using (Equiv.sum_comp e f)

/-- `â(χ) = Σ_m a m * χ(m⁻¹)`（由单位圆共轭假设）。 -/
lemma hat_eq_sum_conj (a : G → ℂ) (χ : G → ℂ)
    (hconj : ∀ m : G, starRingEnd ℂ (χ m) = χ (m⁻¹)) :
    hat a χ = ∑ m : G, a m * χ (m⁻¹) := by
  unfold hat
  apply Finset.sum_congr rfl
  intro m _
  rw [hconj m]

/-- `â(χ⁻¹) = Σ_m a m * χ m`（`χ⁻¹(m)=χ(m⁻¹)` + 单位圆共轭假设）。 -/
lemma hat_inv_eq_sum (a : G → ℂ) (χ : G → ℂ)
    (hconj : ∀ m : G, starRingEnd ℂ (χ m) = χ (m⁻¹)) :
    hat a (fun m => χ (m⁻¹)) = ∑ m : G, a m * χ m := by
  unfold hat
  apply Finset.sum_congr rfl
  intro m _
  rw [hconj (m⁻¹)]
  simp

/-- **裁定 1**：`â(χ) = Σ_m a(m⁻¹) χ m`（反演换元 + 单位圆共轭假设）。 -/
theorem hat_inv_eq (a : G → ℂ) (χ : G → ℂ)
    (hconj : ∀ m : G, starRingEnd ℂ (χ m) = χ (m⁻¹)) :
    hat a χ = ∑ m : G, a (m⁻¹) * χ m := by
  rw [hat_eq_sum_conj a χ hconj]
  calc
    (∑ m : G, a m * χ (m⁻¹))
        = ∑ m : G, (fun x => a (x⁻¹) * χ x) (m⁻¹) := by
            apply Finset.sum_congr rfl
            intro m _
            simp
    _ = ∑ m : G, a (m⁻¹) * χ m :=
            sum_inv_g (fun x => a (x⁻¹) * χ x)

/-- **裁定 2**：a 反演反对称 ⇒ `â(χ⁻¹) = -â(χ)`。 -/
theorem hat_inv_eq_neg (a : G → ℂ) (χ : G → ℂ)
    (hconj : ∀ m : G, starRingEnd ℂ (χ m) = χ (m⁻¹))
    (hneg : ∀ m : G, a (m⁻¹) = -a m) :
    hat a (fun m => χ (m⁻¹)) = -hat a χ := by
  have h2 := hat_inv_eq_sum a χ hconj
  have h1 := hat_inv_eq a χ hconj
  have h3 : (∑ m : G, a (m⁻¹) * χ m) = -(∑ m : G, a m * χ m) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [hneg m, neg_mul]
  rw [h2, h1, h3]
  ring

/-- **裁定 3**：a 反演不变 ⇒ 两种读法重合。 -/
theorem absSq_eq_hatSq_of_invariant (a : G → ℂ) (χ : G → ℂ)
    (hconj : ∀ m : G, starRingEnd ℂ (χ m) = χ (m⁻¹))
    (hinv : ∀ m : G, a m = a (m⁻¹)) :
    absSq a χ = hatSq a χ := by
  have h2 := hat_inv_eq_sum a χ hconj
  have h1' : hat a χ = ∑ m : G, a m * χ m := by
    rw [hat_inv_eq a χ hconj]
    apply Finset.sum_congr rfl
    intro m _
    rw [← hinv m]
  unfold absSq hatSq
  rw [h1', h2]
  ring

/-- **裁定 4**：反演反对称权下，两读法重合 ⟺ `â(χ)=0`。 -/
theorem hatSq_eq_absSq_iff_hat_zero (a : G → ℂ) (χ : G → ℂ)
    (hconj : ∀ m : G, starRingEnd ℂ (χ m) = χ (m⁻¹))
    (hneg : ∀ m : G, a (m⁻¹) = -a m) :
    hatSq a χ = absSq a χ ↔ hat a χ = 0 := by
  unfold hatSq absSq
  rw [hat_inv_eq_neg a χ hconj hneg]
  constructor
  · intro h
    have hsq : (hat a χ) ^ 2 = -(hat a χ) ^ 2 := by
      calc
        (hat a χ) ^ 2 = hat a χ * (-hat a χ) := h
        _ = -(hat a χ) ^ 2 := by ring
    have hsum := congrArg (fun z : ℂ => z + (hat a χ) ^ 2) hsq
    have hmul : (2 : ℂ) * (hat a χ) ^ 2 = 0 := by
      calc
        (2 : ℂ) * (hat a χ) ^ 2 = (hat a χ) ^ 2 + (hat a χ) ^ 2 := by ring
        _ = -(hat a χ) ^ 2 + (hat a χ) ^ 2 := hsum
        _ = 0 := by ring
    have hz : (hat a χ) ^ 2 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (by norm_num)
    exact pow_eq_zero hz
  · intro h
    rw [h]
    simp

end

end PPrime

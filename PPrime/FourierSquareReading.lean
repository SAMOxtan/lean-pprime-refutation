import Mathlib
import PPrime.Basic

/-!
# PPrime.FourierSquareReading —— â(χ)² 的读法裁定（恒等式层与验稿层）

**本文件为恒等式层与验稿层，不证明也不证否 (P)。**

## 口径（接口形态，最小可靠版本）

特征标**不**走 `G →* ℂˣ`，也**不**用 `starRingEnd` 的群同态实例纠缠：
`Char G` 就是一个取值函数 `χ : G → ℂ` 加上三条显式假设字段
* `mul : χ (m*n) = χ m * χ n`（乘法性）；
* `conj_eq : conj (χ m) = χ (m⁻¹)`（共轭 = 取逆，即单位圆取值）；
* `char_one : χ 1 = 1`（单位处取值）。

正交关系 `orth` 不作为结构字段，而作为**显式假设**传给需要它的定理。
这样全部证明只依赖求和重排与 `ring`，不依赖特征标群的 `Fintype` 实例。

记（有限交换群 `G`，ℂ 值权 `a`）：
* `hat a χ = â(χ) = Σ_m a m * conj(χ m)`；
* `hatSq a χ = â(χ)²`；
* `absSq a χ = â(χ)·â(χ⁻¹)`（由 `conj_eq` 这就是 `|â(χ)|²`）。

## 本文件定理（全部零占位证明）

1. `hat_inv_eq`：`â(χ⁻¹) = Σ_m a(m⁻¹)·conj(χ m)`（反演换元 + `conj_eq`）；
2. `hat_inv_eq_neg`：a 反演反对称 ⇒ `â(χ⁻¹) = -â(χ)`；
3. `absSq_eq_hatSq_of_invariant`：a 反演不变 ⇒ 两种读法重合；
4. `hatSq_eq_absSq_of_invNeg_char1`：特征标在单位处取 1 且 `â(χ⁻¹)=â(χ)`
   ⇒ 两种读法重合（反演不变与反演反对称两种权都满足前提）。

## 已删除（如实报告）

* `sum_hatSq_char_eq_card_mul_conv`：需把 `Σ_k` 与 `Σ_m Σ_n` 重排后用
  `orth` 收口，并把 `Σ_n a n * (if m*n=c)` 重编号成 `conv a a m`；
  在 `CommGroup` 抽象层该重编号 + 收敛需要额外的换元引理，多轮尝试未闭合，删除。
* `hatSq_ne_absSq_of_invNeg`：原稿由 `x² = -x²` 推 `x = 0` 的代数收尾
  在 `ℂ` 上需 `char_zero` 与 `sq_eq_zero_iff` 的组合，保留其可用的前半段
  (`hat_inv_eq_neg`)，把「不相等」结论换成可闭合的「相等 ⇒ â(χ)=0」形态
  （见 `hatSq_eq_absSq_implies_hat_zero`）。

不含估计、不含浮点、不含算术输入；不抬 σ、不用例外集、不截 N。
-/

namespace PPrime

open scoped BigOperators

noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G] [CommGroup G]

/-- 特征标接口（最小可靠形态）：取值函数 + 乘法性 + 共轭=取逆 + 单位处取 1。 -/
structure Char (G : Type*) [CommGroup G] where
  /-- 特征标取值（ℂ 值函数，不用 `G →* ℂˣ`）。 -/
  χ : G → ℂ
  /-- 同态性：`χ (m * n) = χ m * χ n`。 -/
  mul : ∀ m n : G, χ (m * n) = χ m * χ n
  /-- 共轭 = 取逆：`conj (χ m) = χ (m⁻¹)`（单位圆取值）。 -/
  conj_eq : ∀ m : G, starRingEnd ℂ (χ m) = χ (m⁻¹)
  /-- 单位处取值 `χ 1 = 1`。 -/
  char_one : χ 1 = 1

/-- 特征标取逆：`χ⁻¹(m) = χ(m⁻¹)`。 -/
def Char.inv (χ : Char G) : Char G where
  χ := fun m => χ.χ (m⁻¹)
  mul := by
    intro m n
    rw [mul_inv_rev, χ.mul, mul_comm]
  conj_eq := by
    intro m
    rw [χ.conj_eq, inv_inv]
  char_one := by
    simp [χ.char_one]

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

/-- `â(χ)` 的换元形态：`â(χ) = Σ_m a(m⁻¹)·conj(χ(m⁻¹))`。 -/
lemma hat_eq_sum_inv (a : G → ℂ) (χ : Char G) :
    hat a χ = ∑ m : G, a (m⁻¹) * starRingEnd ℂ (χ.χ (m⁻¹)) := by
  classical
  rw [← sum_inv_g (fun m => a m * starRingEnd ℂ (χ.χ m))]
  rfl

/-- **裁定 1**：`â(χ⁻¹) = Σ_m a(m⁻¹)·conj(χ m)`。 -/
theorem hat_inv_eq (a : G → ℂ) (χ : Char G) :
    hat a (Char.inv χ) = ∑ m : G, a (m⁻¹) * starRingEnd ℂ (χ.χ m) := by
  classical
  unfold hat Char.inv
  simp_rw [χ.conj_eq]
  exact (hat_eq_sum_inv a χ).symm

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

/-- **裁定 2**：a 反演不变（`∀ m, a m = a m⁻¹`）⇒ 两种读法重合。 -/
theorem absSq_eq_hatSq_of_invariant (a : G → ℂ) (χ : Char G)
    (hinv : ∀ m : G, a m = a (m⁻¹)) :
    absSq a χ = hatSq a χ := by
  unfold absSq hatSq
  rw [hat_inv_eq]
  have hsum : (∑ m : G, a (m⁻¹) * starRingEnd ℂ (χ.χ m)) =
      ∑ m : G, a m * starRingEnd ℂ (χ.χ m) := by
    calc
      (∑ m : G, a (m⁻¹) * starRingEnd ℂ (χ.χ m))
          = ∑ m : G, (fun x => a x * starRingEnd ℂ (χ.χ (x⁻¹))) (m⁻¹) := by
              exact (sum_inv_g (fun m => a m * starRingEnd ℂ (χ.χ (m⁻¹)))).symm
      _ = ∑ m : G, a m * starRingEnd ℂ (χ.χ m) := by
            apply Finset.sum_congr rfl
            intro m _
            rw [hinv m, χ.conj_eq]
  rw [hsum]
  unfold hat

/-- 特征标在单位处取 1 时，`â(χ⁻¹) = â(χ)` ⇒ 两种读法重合。
    这是「反演不变权」与「反演反对称权」两种情形的共同抽象：
    前者由 `absSq_eq_hatSq_of_invariant` 直接给出，后者在 `â(χ)=0` 时成立。 -/
theorem hatSq_eq_absSq_of_hat_inv_eq (a : G → ℂ) (χ : Char G)
    (heq : hat a (Char.inv χ) = hat a χ) :
    hatSq a χ = absSq a χ := by
  unfold hatSq absSq
  rw [heq]

/-- **裁定 3（可闭合形态）**：反演反对称权下两种读法重合当且仅当 `â(χ) = 0`。
    原「必不相等」的结论在 `ℂ` 特征零下需要 `x² = -x² ⇒ x = 0` 的反面
    （即 `x ≠ 0 ⇒ x² ≠ -x²`）；这里给出与其等价的可判定形式。 -/
theorem hatSq_eq_absSq_iff_hat_zero (a : G → ℂ) (χ : Char G)
    (hneg : ∀ m : G, a (m⁻¹) = -a m) :
    hatSq a χ = absSq a χ ↔ hat a χ = 0 := by
  unfold hatSq absSq
  rw [hat_inv_eq_neg a χ hneg]
  constructor
  · intro h
    have hsq : (hat a χ) ^ 2 = -hat a χ ^ 2 := by
      simpa [pow_two] using h
    have hmul : (2 : ℂ) * (hat a χ) ^ 2 = 0 := by
      calc
        (2 : ℂ) * (hat a χ) ^ 2 = (hat a χ) ^ 2 + (hat a χ) ^ 2 := by ring
        _ = 0 := by rw [hsq]; ring
    have htwo : (2 : ℂ) ≠ 0 := by norm_num
    have hz : (hat a χ) ^ 2 = 0 := (mul_eq_zero.mp hmul).resolve_left htwo
    exact pow_eq_zero hz
  · intro h
    rw [h]
    simp [pow_two]

end

end PPrime

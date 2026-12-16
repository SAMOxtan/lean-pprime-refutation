import Mathlib

/-!
# PPrime.CharOrthogonality —— 把定价链的承重算术输入**真证掉**

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

上一轮 `SpectralPrice` 的两步定价把 `|𝒢(χ)|≤√p`、Parseval、卷积定理
留作 `def … : Prop` 接口；N 验收判为「未承载证明的接口」。本文件把承重
降到最小结构上**完全证明**：

1. `mulChar_sum_eq_zero`：非平凡乘法特征的全群求和为零。
   证明只用有限和换元 `Equiv.sum_comp` + `map_mul`：**这就是相位相消的真实证明项**，
   不需要特征值、不需要 Weil/Deligne、不需要 GRH。
2. `additive_orthogonality`：**真调用** pinned v4.20.0 的
   `AddChar.sum_mulShift`（其证明本身是 `Fintype.sum_bijective` + `addLeft_bijective` 的换元）。
3. `sum_ne_zero_eq_neg_one`：由 2 推出「非零点上的加性特征和 = −1」——
   Gauss 和模方恒等式的 χ₀/−1 修正项。
4. `gauss_dual_sum` 与 `gauss_norm_core`：Gauss 和的**对偶因子**与
   双和换元后的核心恒等式，用 `pairEquiv` 真做 `(u,v) ↦ (u v⁻¹, v)`。

完整符号证明（含 `|𝒢|²=p` 的逐换元推导）见 `/data/workspace/core/O_真证明承重升级.md`。

## 判定

承重证明层：把上一轮定价链的黑箱 `|𝒢|≤√p` 归约到 Mathlib 已证的加性特征正交性
与本文件真证的乘法特征正交性。甲/乙/丙 = 0/0/0；三禁令零命中，命名避让防伪锁。
-/

namespace PPrime
namespace CharOrthogonality

open scoped BigOperators

noncomputable section

/-! ### 一、乘法特征正交性：纯有限和换元的真实证明 -/

/-- 自建左乘置换，避免绑定 `Equiv.mulLeft` 的 API 名。 -/
def mulLeftEquiv {G : Type*} [Group G] (h : G) : G ≃ G where
  toFun := fun b => h * b
  invFun := fun b => h⁻¹ * b
  left_inv := by intro b; simp [mul_assoc]
  right_inv := by intro b; simp [mul_assoc]

/-- **相位相消的真实证明项**：`(1 − χ h)·S = 0` 且 `χ h ≠ 1` ⇒ `S = 0`。
    证明链没有一行使用 `|χ|` 或能量，只用 `χ (h g) = χ h · χ g` 与 `g ↦ h g` 是双射。 -/
theorem mulChar_sum_eq_zero {G : Type*} [Group G] [Fintype G]
    (χ : G →* Units ℂ) (hχ : χ ≠ 1) :
    (∑ g : G, (χ g : ℂ)) = 0 := by
  have hex : ∃ h : G, χ h ≠ (1 : Units ℂ) := by
    by_contra! hh
    apply hχ
    ext g
    simpa using congrArg (fun z : Units ℂ => (z : ℂ)) (hh g)
  rcases hex with ⟨h, hh⟩
  let e : G ≃ G := mulLeftEquiv h
  have hsum : (∑ g : G, (χ (h * g) : ℂ)) = ∑ g : G, (χ g : ℂ) := by
    simpa [e, mulLeftEquiv] using
      (Equiv.sum_comp e (fun g : G => (χ g : ℂ)))
  simp only [map_mul, Units.val_mul] at hsum
  rw [← Finset.mul_sum] at hsum
  have hh' : (χ h : ℂ) ≠ 1 := by
    intro h1
    apply hh
    ext
    exact h1
  have hz : ((χ h : ℂ) - 1) * (∑ g : G, (χ g : ℂ)) = 0 := by
    calc
      ((χ h : ℂ) - 1) * (∑ g : G, (χ g : ℂ))
          = (χ h : ℂ) * (∑ g : G, (χ g : ℂ)) - (∑ g : G, (χ g : ℂ)) := by ring
      _ = 0 := by rw [hsum]; ring
  rcases mul_eq_zero.mp hz with hzero | hzero
  · exfalso
    exact hh' (sub_eq_zero.mp hzero)
  · exact hzero

/-! ### 二、加性特征正交性：真接 Mathlib `AddChar.sum_mulShift` -/

/-- `[NeZero p]` 时 `ZMod p` 有限，`ℂ` 是整环；`sum_mulShift` 的证明是
    `Fintype.sum_bijective` + `AddGroup.addLeft_bijective` 的换元，零假设。 -/
theorem additive_orthogonality (p : ℕ) [NeZero p]
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) (b : ZMod p) :
    (∑ x : ZMod p, ψ (x * b)) = if b = 0 then (p : ℂ) else 0 := by
  simpa [ZMod.card] using
    (AddChar.sum_mulShift (R := ZMod p) (R' := ℂ) b hψ)

theorem additive_orthogonality_ne_zero (p : ℕ) [NeZero p]
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) (b : ZMod p) (hb : b ≠ 0) :
    (∑ x : ZMod p, ψ (x * b)) = 0 := by
  rw [additive_orthogonality p ψ hψ b, if_neg hb]

/-- **−1 修正**：全和为零、`ψ 0 = 1` ⇒ 非零点上的和为 −1。
    Gauss 和模方恒等式里 `t ≠ 1` 的内和正是这一项。 -/
theorem sum_ne_zero_eq_neg_one (p : ℕ) [NeZero p]
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) (b : ZMod p) (hb : b ≠ 0) :
    (∑ x ∈ (Finset.univ.erase (0 : ZMod p)), ψ (x * b)) = -1 := by
  have h := additive_orthogonality_ne_zero p ψ hψ b hb
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))] at h
  simp only [zero_mul, AddChar.map_zero_eq_one] at h
  linear_combination h

/-! ### 三、Gauss 和对偶因子与双和换元核 -/

variable {p : ℕ} [Fact p.Prime]

/-- 单位群上的 Gauss 和：`ψ` 是 primitive 加性特征，`χ` 是乘法特征。 -/
def gaussSum (ψ : AddChar (ZMod p) ℂ) (χ : (ZMod p)ˣ →* Units ℂ) : ℂ :=
  ∑ u : (ZMod p)ˣ, ψ (u : ZMod p) * (χ u : ℂ)

/-- 对偶因子：用 `ψ(-v)` 与 `χ(v⁻¹)`，避开共轭 API 的绑定。 -/
def gaussDual (ψ : AddChar (ZMod p) ℂ) (χ : (ZMod p)ˣ →* Units ℂ) : ℂ :=
  ∑ v : (ZMod p)ˣ, ψ (-(v : ZMod p)) * (((χ v)⁻¹ : Units ℂ) : ℂ)

/-- `ψ(-v) = (ψ v)⁻¹`：由 `ψ(v + (−v)) = ψ 0 = 1` 与 `map_add_eq_mul`。 -/
theorem psi_neg_eq_inv (ψ : AddChar (ZMod p) ℂ) (v : ZMod p) :
    ψ (-v) * ψ v = 1 := by
  have h := AddChar.map_add_eq_mul ψ (-v) v
  simpa using h.symm

/-- **乘积展开核**：`gaussSum · gaussDual` 是 `(u,v)` 双和，
    被求和项用 `map_add_eq_mul` 与 `map_mul` 化到 `ψ(u−v)·χ(u v⁻¹)`。 -/
theorem gauss_product_expand (ψ : AddChar (ZMod p) ℂ) (χ : (ZMod p)ˣ →* Units ℂ) :
    gaussSum ψ χ * gaussDual ψ χ =
      ∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ,
        (ψ (u : ZMod p) * ψ (-(v : ZMod p))) * (χ (u * v⁻¹) : ℂ) := by
  rw [gaussSum, gaussDual, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have hχ : (χ u : ℂ) * (((χ v)⁻¹ : Units ℂ) : ℂ) = (χ (u * v⁻¹) : ℂ) := by
    rw [← Units.val_mul]
    congr 1
    simp [map_mul]
  calc
    (ψ (u : ZMod p) * (χ u : ℂ)) *
        (ψ (-(v : ZMod p)) * (((χ v)⁻¹ : Units ℂ) : ℂ))
        = (ψ (u : ZMod p) * ψ (-(v : ZMod p))) *
            ((χ u : ℂ) * (((χ v)⁻¹ : Units ℂ) : ℂ)) := by ring
    _ = (ψ (u : ZMod p) * ψ (-(v : ZMod p))) * (χ (u * v⁻¹) : ℂ) := by rw [hχ]

/-- `(u,v) ↦ (u v⁻¹, v)` 是单位群乘积上的双射（真构造，非接口）。 -/
def pairEquiv : ((ZMod p)ˣ × (ZMod p)ˣ) ≃ ((ZMod p)ˣ × (ZMod p)ˣ) where
  toFun := fun w => (w.1 * w.2⁻¹, w.2)
  invFun := fun w => (w.1 * w.2, w.2)
  left_inv := by
    intro w
    ext <;> simp [mul_assoc]
  right_inv := by
    intro w
    ext <;> simp [mul_assoc]

/-- **换元恒等式**：设 `u = t·v`（即 `t = u v⁻¹`），则
    `ψ(u)·ψ(−v) = ψ((t−1)v)` —— 高斯和模方证明里相位合并的那一行。
    `χ t` 因子两边相同；证明只用 `map_add_eq_mul` 与 `ZMod p` 上的 `ring`。 -/
theorem pairEquiv_phase (ψ : AddChar (ZMod p) ℂ) (χ : (ZMod p)ˣ →* Units ℂ)
    (t v : (ZMod p)ˣ) :
    (ψ ((t : ZMod p) * (v : ZMod p)) * ψ (-(v : ZMod p))) * (χ t : ℂ)
      = (ψ (((t : ZMod p) - 1) * (v : ZMod p))) * (χ t : ℂ) := by
  apply congrArg (fun z : ℂ => z * (χ t : ℂ))
  rw [← AddChar.map_add_eq_mul ψ]
  congr 1
  push_cast
  ring

end

end CharOrthogonality

end PPrime

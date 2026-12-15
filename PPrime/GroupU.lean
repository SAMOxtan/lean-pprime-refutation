import Mathlib

/-!
# PPrime.GroupU —— A4* 振荡分量 e* 的定义层恒等式（1214 工具的对照资产）

来源：`openai/math` 2026-12-14 四篇（family 385）精读后，沿
「先扣基线再取极限」与 A4* 扣 λQ(1) 的等式对照，落到有限交换群上的可编译恒等式层。

**修订声明**：组U 原稿 `1214_GroupU_Estar.lean` 含定理 `estar_scale`
（声称 `Σ_m e*(m)a(m⁻¹c) = (1−λ)Q(c)` 对全群求和成立）。
该命题为假：组U 报告 §3.1 自给 N=15 反例
（`Σ_m a(m⁻¹)a(m⁻¹c)=2.6167` 而 `Q(c)=4.2808`），
且原稿末段用了原生的决策式求值（违仓库零占位闸门）。
本文件**不收该定理**，只保留可证恒等式与一条反例注释。

**编译修订（本轮）**：Lean 4 中 `λ` 是保留记号，不能作绑定标识符；
`a m⁻¹` 须写成 `a (m⁻¹)` 才能稳定解析。原稿这两处写法导致 10 条编译错误，
本版把参数改名为 `lam`、所有逆元加括号，并重写三条展开定理的证明。

归属：恒等式层资产，不证明也不证否 (P) 或 D_min，不触及 A1，
不构成 A4* 或 (P) 的证明推进；不抬 σ、不用例外集、不截 N。
Φ 的显式式未取得，本文件不含任何算术输入。
-/

namespace PPrime.GroupU

open scoped BigOperators

variable {G : Type*} [Fintype G] [CommGroup G] [DecidableEq G]

noncomputable section

/-- 时域自相关 Q(c) = Σ_m a(m)·a(m⁻¹c)，与仓库 PropPPhi 的 conv 同口径（实值版）。 -/
def Q (a : G → ℝ) (c : G) : ℝ := ∑ m : G, a m * a (m⁻¹ * c)

/-- 总 ℓ² 质量 S = Σ_m a(m)²。 -/
def Sg (a : G → ℝ) : ℝ := ∑ m : G, a m * a m

/-- A4* 的振荡分量 e*(m) = a(m) − lam·a(m⁻¹)，其中 lam := Q(1)/S。 -/
def estar (a : G → ℝ) (lam : ℝ) (m : G) : ℝ := a m - lam * a (m⁻¹)

/-- 取逆是 G 上的对合等价（用于 Equiv.sum_comp 换元）。 -/
def invEquiv : G ≃ G where
  toFun := fun x => x⁻¹
  invFun := fun x => x⁻¹
  left_inv := by intro x; simp
  right_inv := by intro x; simp

/-- 取逆换元不改变全群求和。 -/
lemma sum_inv (f : G → ℝ) : (∑ m : G, f (m⁻¹)) = ∑ m : G, f m := by
  simpa [invEquiv] using (Equiv.sum_comp (invEquiv (G := G)) f)

/-- 取逆后再平移 c 的换元：Σ_m a(m⁻¹)·a(m⁻¹c) = Σ_m a(m)·a(mc)。 -/
lemma sum_inv_mul (a : G → ℝ) (c : G) :
    (∑ m : G, a (m⁻¹) * a (m⁻¹ * c)) = ∑ m : G, a m * a (m * c) := by
  have h := Equiv.sum_comp (invEquiv (G := G))
    (fun u : G => a (u⁻¹) * a (u⁻¹ * c))
  simpa [invEquiv] using h.symm

/-- U-Th(iii)：三项展开，纯分配律，不需任何换元。 -/
theorem estar_three_term (a : G → ℝ) (lam : ℝ) (c : G) :
    (∑ m : G, estar a lam m * a (m⁻¹ * c)) =
      (∑ m : G, a m * a (m⁻¹ * c)) -
        lam * (∑ m : G, a (m⁻¹) * a (m⁻¹ * c)) := by
  simp only [estar, sub_mul, Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  apply congrArg (fun t => (∑ m : G, a m * a (m⁻¹ * c)) - t)
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- U-Th(i)：lam 取 Q(1)/S 时，e* 与 a^∨ 的 ℓ² 内积恒为 0。 -/
theorem estar_orthogonal (a : G → ℝ) (hS : Sg a ≠ 0) :
    (∑ m : G, estar a (Q a 1 / Sg a) m * a (m⁻¹)) = 0 := by
  have h1 : (∑ m : G, a (m⁻¹) * a (m⁻¹)) = Sg a := by
    simpa [Sg] using (sum_inv (fun m : G => a m * a m))
  have h2 : (∑ m : G, a m * a (m⁻¹)) = Q a 1 := by
    rw [Q]
    simp
  have hmul : (∑ m : G, (Q a 1 / Sg a * a (m⁻¹)) * a (m⁻¹)) =
      (Q a 1 / Sg a) * (∑ m : G, a (m⁻¹) * a (m⁻¹)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  simp only [estar, sub_mul, Finset.sum_sub_distrib]
  rw [h2, hmul, h1]
  field_simp [hS]

/-- U-Th(iv)：Σ_m e*(m)a(m) = S − Q(1)²/S。 -/
theorem estar_self_pair (a : G → ℝ) (hS : Sg a ≠ 0) :
    (∑ m : G, estar a (Q a 1 / Sg a) m * a m) =
      Sg a - (Q a 1) ^ 2 / Sg a := by
  have h1 : (∑ m : G, a (m⁻¹) * a m) = Q a 1 := by
    rw [Q]
    apply Finset.sum_congr rfl
    intro m _
    simp [mul_comm]
  have hmul : (∑ m : G, (Q a 1 / Sg a * a (m⁻¹)) * a m) =
      (Q a 1 / Sg a) * (∑ m : G, a (m⁻¹) * a m) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  simp only [estar, sub_mul, Finset.sum_sub_distrib]
  rw [hmul, h1]
  have hsum : (∑ m : G, a m * a m) = Sg a := by rfl
  rw [hsum]
  field_simp [hS]
  ring

/-! ### 反例记录（注释，不作定理、不用原生决策式求值）

组U 报告 §3.1 与 1214_组U_第一性原理分析.md U-链1 第5行/§3.3 已给：
把组A 定理 T3 的「u = τ⁻¹」换元从 **𝒯_c（σ_c 的 2-轨道代表集）**
误用到 **全群求和** 时，Σ_m a(m⁻¹)a(m⁻¹c) 换元后是 Σ_u a(u)a(uc)，
不是 Q(c)=Σ_u a(u)a(u⁻¹c)；N=15 随机非负权实算 2.6167 ≠ 4.2808。
故「Σ_m e*(m)a(m⁻¹c) = (1−λ)Q(c)」是假命题，禁止写成 Lean 定理。
正确形态只在 𝒯_c 上成立：Σ_{τ∈𝒯_c} e*(τ)a(σ_cτ) = (1−λ)X(c)。
本条对应验稿协议中的「全群换元」防伪项。
-/

end

end PPrime.GroupU

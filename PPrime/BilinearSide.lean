import Mathlib
import PPrime.Permutation

/-!
# PPrime.BilinearSide —— W 侧 ℓ¹ 守恒与实值读出的取等律

**本文件不证明也不证否 (P)，不接入 PropPPhi Φ。** 它把本轮 I/J 组
「让双线性型 W 侧带符号相消」的三个构造式失败后定位到的**统一诊断**
做成无条件可机器核验的证明项：

1. `l1_conservation`：`t ↦ c·t⁻¹` 是 G 上的对合置换 ⇒
   `Σ_t a(c·t⁻¹) = Σ_t a t`，与 c 无关。这是 J 组三个带符号构造式
   （J1 差分符号 / J2 乘性相位 / J3 带符号第二矩）全部退化的**共同原因**，
   也解释 I 组 M1 的「B(k)∈ℝ 只给 1 bit 辐角」为何不足以移动平凡界。
2. `const_signed_readout_eq`：若 λ 为常数实数且 a ≥ 0，则
   `|Σ_t λ·a(c·t⁻¹)| = |λ|·W`，即低散度（ν≤1）读出**取等**，不产生相消。

**强度边界**：两条都是恒等式层/守恒律层。不含 N ln N、√(ln g/g)、
Φ 的任何性质（Φ 显式式 UNVERIFIED）、也不含「唯一信息源」这类元逻辑断言
（J 组已撤回其全称形式：Legendre 符号型符号源不触三禁令但属循环）。
不抬 σ、不用例外集、不截 N。

复用 `PPrime.sigma`（`Permutation.lean` 中已实证的 `m ↦ m⁻¹·c` 对合）
与 `Equiv.sum_comp`（仓库多处实证），不引入新 API。
-/

namespace PPrime

namespace BilinearSide

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G] [CommGroup G]

noncomputable section

/-- **ℓ¹ 守恒**：W = Σ_t a(c·t⁻¹) 与 c 无关（对合换元）。
    这是「W 侧不可压」的机器化形态。 -/
theorem l1_conservation (a : G → ℝ) (c : G) :
    (∑ t : G, a (c * t⁻¹)) = ∑ t : G, a t := by
  classical
  simpa [PPrime.sigma, mul_comm] using (Equiv.sum_comp (PPrime.sigma c) a)

/-- **低散度读出取等**：λ 为常数实数、a ≥ 0 ⇒ 读出恰为 |λ|·W，无相消。
    对应 J 组「ν(R)≤1 的读出族不能把界压到 < c₁·W」的可证特例。 -/
theorem const_signed_readout_eq (a : G → ℝ) (ha : ∀ t, 0 ≤ a t) (lam : ℝ) (c : G) :
    |∑ t : G, lam * a (c * t⁻¹)| = |lam| * ∑ t : G, a t := by
  rw [← Finset.mul_sum, abs_mul, l1_conservation a c]
  have hsum : 0 ≤ ∑ t : G, a t := Finset.sum_nonneg (fun t _ => ha t)
  rw [abs_of_nonneg hsum]

end

end BilinearSide

end PPrime

import Mathlib

/-!
# PPrime.BridgeGate —— 两篇 12/14 论文与本项目卡点之间的「接口桥」

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。** 它把 B3 报告七条符号级搭桥里
唯一**无条件、可零占位形式化**的两条共同内核机器化：

- **paper3（Absolute spectral height inequalities on P¹）** Thm 3.1：
  「(3.1) 可行 ⟺ 无线质量 > M/2」，balance condition `mass(ℓ) ≤ ½(Σ_v n_v w_v + R(a))`；
- **paper4（Simultaneous adelic comparison and arithmetic tensor geometry）** §1.2
  「cost of a record」`c_Π = Π(T') − Π(T) ≥ 0`（对新增指标求和复原 T）、
  `Σ_p E_{λ,p}|c_{P_λ} − c_H| ≤ λ(h_∞(T)+h_∞(T'))`（先取绝对值再平均）；

对应本项目：
- `DCFloor.necessary_of_a1_shape` / `abs_mass_le_sqrt_necessary` 的直流地板
  `Σ_c Q(c) = A₁²` 与「权近似正交于平凡特征」；
- V2 / `OffdiagMean` 的「相消量恒被自身 ℓ² 代价吞掉」`|Q_β − Q| ≤ ‖Δ_β‖₂S`。

**判定**：这两条是**同构复述 / 接口层**，不是证明机制；七条桥中桥 2 断在分层轴正交
（ν(t) 赋值 vs k 傅里叶频率），桥 3 是「把辐角 sup 掉」而非读辐角，桥 4 的
Null profiles 零点 vanish 触「不抬 σ」，桥 6 的「角度」是凸几何方向 ≠ 复相位 arg â，
桥 7 的 `β` 相位不变已由 `ATGDec14.beta_phase_invariant` 机器化。
B3 的 **S3（angle_not_phase）是 `True := trivial` 空真陈述，本文件不落库**；
S2 草版 `increment_deviation_le` 的 `by linarith` 漏了增量上界前提，本文件
补成显式 `hbound` 并收紧为 `≤ cost`。

零占位证明、零自定义公理；不抬 σ、不用例外集、不截 N。
-/

namespace PPrime

namespace BridgeGate

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}

/-- **半总质量无溢出**：paper3「No line may carry more than half the total」的
    平凡推论，也是直流地板 `A₁²/g` 不溢出的抽象形态。 -/
theorem half_mass_no_overflow (mass : ι → ℝ) (total : ℝ)
    (h : ∀ i, mass i ≤ total / 2) (i : ι) :
    mass i ≤ total - mass i := by
  have hi := h i
  linarith

/-- **单线质量 ≤ 其余线质量之和**：把上一条与全和守恒
    `Σ_i mass i = total` 接起来（对应 `Σ_c Q(c)=A₁²` 的全和层）。 -/
theorem half_mass_le_complement (mass : ι → ℝ) (total : ℝ)
    (htotal : (∑ i, mass i) = total) (h : ∀ i, mass i ≤ total / 2) (i : ι) :
    mass i ≤ ∑ j in (Finset.univ : Finset ι).erase i, mass j := by
  have herase := Finset.sum_erase_add (s := (Finset.univ : Finset ι))
    (a := i) (f := mass) (by simp)
  have hcomp : (∑ j in (Finset.univ : Finset ι).erase i, mass j) =
      total - mass i := by
    rw [htotal] at herase
    linarith
  rw [hcomp]
  exact half_mass_no_overflow mass total h i

/-- 抽象「记录增量系统」：paper4 cost of a record 的无条件内核。
    `recover_extend` = 「对新增指标求和复原 T」；
    `val_recover_le` = Def 1.2(ii) 积分映射不增值。 -/
structure IncrementSystem (α : Type*) where
  val : α → ℝ
  extend : α → α
  recover : α → α
  recover_extend : ∀ x, recover (extend x) = x
  val_recover_le : ∀ x, val (recover x) ≤ val x

/-- **增量非负**：`c_Π ≥ 0`。本项目 V2 的 `|Q_β−Q| ≤ ‖Δ_β‖₂S` 是其实例语境。 -/
theorem increment_nonneg (S : IncrementSystem α) (x : α) :
    0 ≤ S.val (S.extend x) - S.val x := by
  have h := S.val_recover_le (S.extend x)
  rw [S.recover_extend] at h
  linarith

/-- **增量偏差被代价吞掉**：paper4「先取绝对值再平均」的抽象形态。
    与 B3 草版的区别：必须显式给 `hbound`（增量 ≤ cost），
    仅凭 `val_recover_le` 只有下界、给不出绝对值上界；结论也收紧为 `≤ cost`。 -/
theorem increment_deviation_le (S : IncrementSystem α) (x x' : α) (cost : ℝ)
    (hbound : ∀ y, S.val (S.extend y) - S.val y ≤ cost) :
    |(S.val (S.extend x) - S.val x) - (S.val (S.extend x') - S.val x')| ≤ cost := by
  have hxlo := increment_nonneg S x
  have hx'lo := increment_nonneg S x'
  have hxhi := hbound x
  have hx'hi := hbound x'
  rw [abs_le]
  constructor <;> linarith

/-- **零代价即无新信息**：代价为 0 时增量恒为 0。
    对应「相消量被自身范数代价吞掉」的零代价极限，接口层，不含算术语义。 -/
theorem increment_eq_zero_of_cost_zero (S : IncrementSystem α) (x : α)
    (hbound : ∀ y, S.val (S.extend y) - S.val y ≤ 0) :
    S.val (S.extend x) - S.val x = 0 := by
  have hlo := increment_nonneg S x
  have hhi := hbound x
  linarith

end

end BridgeGate

end PPrime

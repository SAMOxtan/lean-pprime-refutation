import Mathlib
import PPrime.DCFloor

/-!
# PPrime.CoreReduction —— 把 hLower 归约到参与率与一条弱算术门槛

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。** 它把 M 报告里「下一步 = 补
`A₁≍N`、`S≍N ln N` 两条双边渐近」压缩成**一条单边门槛**，并把整条推导链机器化。

记号（沿用 `DCFloor`）：`mass a = A₁`、`energy a = S`、`convR a c = Q(c)`、
`g = Fintype.card G`，`h = √(ln g/g)`，`K = (g−1)C₀h`。

定义 **参与率** `𝓟 := A₁²/S`（ℓ¹²/ℓ²²，a≥0 时等于 effective support size）。
则 `DCFloor.dcFloor_contradicts_lower` 的显式前提
```
hLower : S·(1+K) < A₁²
```
等价于 `𝓟 > 1+K`，而 `g≤N`、`ln g≤ln N` 给 `1+K ≤ 1+C₀√(N ln N)`。
弱算术输入链（组Y 实证：v4.20.0 有 `vonMangoldt_le_log` / `vonMangoldt_apply_prime`，
但 `PrimeCounting.lean` 无 π 下界）：
```
0≤a≤B  ⟹  S ≤ B·A₁                        （energy_le_bound_mul_mass，零占位）
S ≤ B·A₁, A₁>0, B>0  ⟹  A₁/B ≤ 𝓟         （participation_ge_mass_div_bound，零占位）
A₁/B > 1+K  ⟹  hLower                      （hLower_of_weak_input，零占位）
```
其中 `B = M·ln N`（`Λ≤ln N`、`Φ≤M`），`A₁/B` 的下界只需「I=(N/3,2N/3) 中素数计数
≥ cN/ln N + Φ 在某子区间有正下界」——**弱于 Chebyshev/PNT 的 ψ(x)≍x**，且
`√N/(ln N)^{3/2}→∞` 保证门槛对大 N 闭合。

**判定**：这是把「核心」从三条渐近压到一条计数下界，且链上除算术输入外全部零占位；
但它仍是**必要条件层 / 显式前提型**：不缩 `√(g/ln g)` 缺口，不改 (P)/A1/A4* 真值状态，
甲/乙/丙 = 0/0/0。三禁令零命中，命名避让防伪锁（`not_P` / `PropPPhi` 不出现）。
-/

namespace PPrime
namespace CoreReduction

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G] [CommGroup G]

noncomputable section

/-- 参与率 `𝓟 = A₁²/S`。 -/
def participation (a : G → ℝ) : ℝ :=
  (DCFloor.mass a) ^ 2 / DCFloor.energy a

/-- **逐点上界给能量上界**：`0≤a≤B ⟹ S ≤ B·A₁`。
    这是组Y「`S≤(M ln N)·A₁`」的抽象接口层（取 `B=M ln N`）：
    逐点 `(a m)²≤B·a m`，求和后用 `Finset.mul_sum` 收口。
    不需要 Λ/Φ 的具体定义，不需要 PNT。 -/
theorem energy_le_bound_mul_mass (a : G → ℝ) (B : ℝ)
    (hnonneg : ∀ m : G, 0 ≤ a m) (hle : ∀ m : G, a m ≤ B) :
    DCFloor.energy a ≤ B * DCFloor.mass a := by
  classical
  unfold DCFloor.energy DCFloor.mass
  calc
    (∑ m : G, (a m) ^ 2) ≤ ∑ m : G, B * a m := by
      apply Finset.sum_le_sum
      intro m _
      have h0 := hnonneg m
      have hB := hle m
      have hprod : a m * (a m - B) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h0 (sub_nonpos.mpr hB)
      nlinarith
    _ = B * (∑ m : G, a m) := by
      rw [Finset.mul_sum]

/-- **hLower 的参与率改写**：`S>0` 时 `S·(1+K)<A₁² ⟺ 1+K<𝓟`。
    纯除法代数（`lt_div_iff₀`），不含任何算术量级。 -/
theorem hLower_iff_participation_gt (a : G → ℝ) (C0 h : ℝ)
    (hS : 0 < DCFloor.energy a) :
    DCFloor.energy a * (1 + ((Fintype.card G : ℝ) - 1) * C0 * h) < (DCFloor.mass a) ^ 2
      ↔ 1 + ((Fintype.card G : ℝ) - 1) * C0 * h < participation a := by
  unfold participation
  constructor
  · intro hh
    rw [lt_div_iff₀ hS]
    nlinarith
  · intro hp
    have hh := (lt_div_iff₀ hS).mp hp
    nlinarith

/-- **参与率下界**：`S≤B·A₁`、`A₁>0`、`B>0` ⟹ `A₁/B ≤ 𝓟`。
    这就是「有效支撑至少 `A₁/B`」的零占位形态。 -/
theorem participation_ge_mass_div_bound (a : G → ℝ) (B : ℝ)
    (hS : 0 < DCFloor.energy a) (hM : 0 < DCFloor.mass a) (hB : 0 < B)
    (hE : DCFloor.energy a ≤ B * DCFloor.mass a) :
    DCFloor.mass a / B ≤ participation a := by
  unfold participation
  rw [le_div_iff₀ hS]
  have hcoef : 0 ≤ DCFloor.mass a / B := le_of_lt (div_pos hM hB)
  have hmul := mul_le_mul_of_nonneg_left hE hcoef
  calc
    (DCFloor.mass a / B) * DCFloor.energy a
        ≤ (DCFloor.mass a / B) * (B * DCFloor.mass a) := hmul
    _ = (DCFloor.mass a) ^ 2 := by
      field_simp [ne_of_gt hB]
      ring

/-- **弱算术输入 ⇒ hLower**：把上两条与门槛 `A₁/B > 1+K` 接起来。
    「核心」现在只是**一条**单边不等式，不再是两条双边渐近。 -/
theorem hLower_of_weak_input (a : G → ℝ) (C0 h B : ℝ)
    (hS : 0 < DCFloor.energy a) (hM : 0 < DCFloor.mass a) (hB : 0 < B)
    (hE : DCFloor.energy a ≤ B * DCFloor.mass a)
    (hthr : 1 + ((Fintype.card G : ℝ) - 1) * C0 * h < DCFloor.mass a / B) :
    DCFloor.energy a * (1 + ((Fintype.card G : ℝ) - 1) * C0 * h) < (DCFloor.mass a) ^ 2 := by
  have hp1 : DCFloor.mass a / B ≤ participation a :=
    participation_ge_mass_div_bound a B hS hM hB hE
  exact (hLower_iff_participation_gt a C0 h hS).2 (lt_of_lt_of_le hthr hp1)

/-- **整链闭环（显式前提型）**：(P) 第一子句 + 弱算术输入（含门槛）⇒ False。
    链上除 `hE`/`hthr` 两个算术输入接口外全部零占位；
    与 `DCFloor.dcFloor_contradicts_lower` 同构，但把 `hLower` 的前提压到
    「`S≤B·A₁` + 一条门槛」，可由素数计数下界与 Φ 子区间正下界供给。
    **不是** `¬ PropPPhi Φ` 形态，不改 (P) 真值状态判定。 -/
theorem weak_input_contradicts (a : G → ℝ) (C0 h B : ℝ)
    (hg : 1 < Fintype.card G)
    (hS : 0 < DCFloor.energy a) (hM : 0 < DCFloor.mass a) (hB : 0 < B)
    (hE : DCFloor.energy a ≤ B * DCFloor.mass a)
    (hthr : 1 + ((Fintype.card G : ℝ) - 1) * C0 * h < DCFloor.mass a / B)
    (hA1 : ∀ c : G, c ≠ (1 : G) → |DCFloor.convR a c| ≤ C0 * DCFloor.energy a * h) :
    False :=
  DCFloor.dcFloor_contradicts_lower a C0 h hg hA1
    (hLower_of_weak_input a C0 h B hS hM hB hE hthr)

end

end CoreReduction

end PPrime

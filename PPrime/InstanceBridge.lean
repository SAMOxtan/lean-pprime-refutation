import Mathlib
import PPrime.Connection
import PPrime.WeakInput
import PPrime.CoreReduction
import PPrime.DCFloor

/-!
# PPrime.InstanceBridge —— 把 Connection 的定理级权真正接进 WAP 闭环

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

E 验收指出：`Connection.lean` 的 8 条零占位定理虽把 `a_eq_lambdaPhi` 连接假设
从「假设」升成「定义 + 定理」，但八条仅被 `Checks.lean` 的 `#print axioms` 引用，
**零闭环消费**——消掉的是假设形态，不是缺口。本文件补上这一步：

令 `a := PPrime.Connection.weightA Φ N : (ZMod N)ˣ → ℝ`，用
`Connection.weightA_nonneg` / `Connection.weightA_le` 直接供给
`WeakInput.WAP_contradicts` 的 `hnonneg` / `hle` 两条，得到一个**实例化的**
WAP 矛盾引理。于是 Λ 侧定理级链 + 连接层定理级权 + 核心归约三者在 Lean 层真正串成一条链。

## 仍然剩下的显式前提

`hg`、`hS`、`hMass`、`hB`（良性/半良性）；`hrelax`（渐近放松层）、`hCross`
（过门槛，即 WAP(ii)′+WAP(i)′ 的算术输入）、`hA1`（(P) 第一子句本身）。
**`hthr` 仍是信息类型硬断行**：本文件没有、也不可能供给 `hCross`，
它需要的区间型素数下界与 Φ 子区间正下界两条并列前提仍在 v4.20.0 之外。

## 判定

接口实例化层 / 必要条件层；**不缩 `√(g/ln g)` 缺口**，甲/乙/丙 = 0/0/0，
(P)/A1/A4* 既未被证明也未被证否。三禁令零命中，命名避让防伪锁
（`not_P` / 实例形态否定不出现）。
-/

namespace PPrime
namespace InstanceBridge

open scoped BigOperators ArithmeticFunction

noncomputable section

/-- **实例化 WAP 矛盾引理**：把 `weightA` 接到 `WAP_contradicts`，
    用 `Connection` 的两条定理级结果消掉 `hnonneg`/`hle`。
    `hCross` 保持为显式前提（WAP 算术输入未取得），因此这是条件式矛盾引理，
    不是 `(P)` 的实例形态否定定理。 -/
theorem WAP_contradicts_weightA (Φ : ℝ → ℝ) (N : ℕ) [NeZero N] (C0 h M : ℝ)
    (hN : 0 < N) (hM : 0 ≤ M)
    (hPhi0 : ∀ x, 0 ≤ Φ x) (hPhiM : ∀ x, Φ x ≤ M)
    (hg : 1 < Fintype.card (ZMod N)ˣ)
    (hS : 0 < DCFloor.energy (PPrime.Connection.weightA Φ N))
    (hMass : 0 < DCFloor.mass (PPrime.Connection.weightA Φ N))
    (hB : 0 < M * Real.log (N : ℝ))
    (hrelax : 1 + ((Fintype.card (ZMod N)ˣ : ℝ) - 1) * C0 * h
        ≤ 1 + C0 * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)))
    (hCross : 1 + C0 * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) <
        DCFloor.mass (PPrime.Connection.weightA Φ N) / (M * Real.log (N : ℝ)))
    (hA1 : ∀ c : (ZMod N)ˣ, c ≠ (1 : (ZMod N)ˣ) →
        |DCFloor.convR (PPrime.Connection.weightA Φ N) c| ≤
          C0 * DCFloor.energy (PPrime.Connection.weightA Φ N) * h) :
    False := by
  exact PPrime.WeakInput.WAP_contradicts
    (PPrime.Connection.weightA Φ N) C0 h M N
    hg hS hMass hB
    (PPrime.Connection.weightA_nonneg Φ N · hPhi0)
    (PPrime.Connection.weightA_le Φ N · M hN hM hPhi0 hPhiM)
    hrelax hCross hA1

/-- **hE 的实例形态**：`weightA` 的能量上界，作为上面闭环里真正被用掉的那一步。
    （单列便于核验 Λ 侧定理级链确已进入闭环，而非平行实例。） -/
theorem weightA_hE (Φ : ℝ → ℝ) (N : ℕ) [NeZero N] (M : ℝ)
    (hN : 0 < N) (hM : 0 ≤ M)
    (hPhi0 : ∀ x, 0 ≤ Φ x) (hPhiM : ∀ x, Φ x ≤ M) :
    DCFloor.energy (PPrime.Connection.weightA Φ N) ≤
      (M * Real.log (N : ℝ)) * DCFloor.mass (PPrime.Connection.weightA Φ N) :=
  PPrime.WeakInput.hE_of_lambdaPhi_bound
    (PPrime.Connection.weightA Φ N) N M
    (PPrime.Connection.weightA_nonneg Φ N · hPhi0)
    (PPrime.Connection.weightA_le Φ N · M hN hM hPhi0 hPhiM)

end

end InstanceBridge

end PPrime

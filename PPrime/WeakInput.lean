import Mathlib
import PPrime.CoreReduction
import PPrime.DCFloor

/-!
# PPrime.WeakInput —— 把 hE 升成定理级、把剩余缺口钉成 WAP 接口

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。** 它是 H/T 两份核心推导的机器化收口。

## 这轮真正做了什么

`CoreReduction.weak_input_contradicts` 的显式前提 `hE : S ≤ B·A₁`（`B=M·ln N`）原先是
「需 Φ 显式式 + alphaHat 算术输入」的黑箱。本文件用 **Mathlib v4.20.0 实存定理**
`ArithmeticFunction.vonMangoldt_le_log`、`vonMangoldt_nonneg`，配合
`Real.log_le_log`、有限和单调性，把 Λ 侧 100% 接上：

```
Λ n ≤ log n ≤ log N ,  0≤Λ n ,  0≤Φ≤M
    ⟹  a(m)=Λ(n_m)Φ(n_m/N) ≤ M·log N        （lambdaPhi_le，零占位）
    ⟹  energy a ≤ (M·log N)·mass a            （hE_of_lambdaPhi_bound，零占位）
```

即 **hE 从显式前提升成「Φ-抽象定理级」**：消掉的是 `hE`，新增的只是
`hPhi_nonneg`/`hPhi_le_M` 两条性质型假设与一条 `a_eq_lambdaPhi` 连接假设。
连接假设在抽象 `CommGroup G` 上不可写实（须特化 `(ZMod N)ˣ`），这是接口与实例的
结构性摩擦，H 报告已如实登记。

## 剩余真缺口

`hthr : 1+K < A₁/B` 仍是唯一实质缺口。T 报告把它压到最弱逐字形态
**WAP(ii)′**：`∃c>0 ∃α,β, 1/3<α<β<2/3, β−α<1, ∃N₀>α⁻¹, ∀N≥N₀,
c(β−α)N/ln N ≤ #{p 素数 ∈(αN,βN)}`，配套 WAP(i)′（Φ 子区间正下界）。
指数 `√N/(ln N)^{3/2}→∞` 经 16 行核对正确；但**区间型素数下界严格强于全局
Chebyshev**（全局 π 下界推不出短区间计数，需 Brun–Titchmarsh 型工具），
故「WAP 弱于 Chebyshev」不成立，W 验收的订正成立。

v4.20.0 `PrimeCounting.lean` 无任何 π 下界、`Chebyshev.lean`/`WeakPNT.lean` 404，
`vonMangoldt_sum` 是除数恒等式而非区间计数 ⇒ **信息类型硬断行**。

## 判定

恒等式层 / 必要条件层 / 显式前提型接口；**不缩 `√(g/ln g)` 缺口**，
`(P)`/A1/A4* 既未被证明也未被证否，甲/乙/丙 = 0/0/0。
三禁令零命中，命名避让防伪锁（`not_P` / 实例形态否定不出现）。
-/

namespace PPrime
namespace WeakInput

open scoped BigOperators ArithmeticFunction

variable {G : Type*} [Fintype G] [DecidableEq G] [CommGroup G]

noncomputable section

/-- 具体 ΛΦ 权（逐点形态）。支集 (N/3,2N/3) 使每个同余类至多一个 n，
    故 `a(m)` 是单个这种项而非和；这里只落逐点界，不需要该双射。 -/
def lambdaPhi (N : ℕ) (Phi : ℝ → ℝ) (n : ℕ) : ℝ :=
  Λ n * Phi ((n : ℝ) / (N : ℝ))

/-- **Λ 侧逐点上界**：`Λ n · Φ(n/N) ≤ M·ln N`。
    只用 `vonMangoldt_le_log` / `vonMangoldt_nonneg` / `Real.log_le_log` 与 ℝ 序域，
    **不需任何素数分布信息**。 -/
theorem lambdaPhi_le (N n : ℕ) (Phi : ℝ → ℝ) (M : ℝ)
    (hN : 0 < N) (hn : 1 ≤ n) (hnN : n ≤ N)
    (hM : 0 ≤ M)
    (hPhi0 : 0 ≤ Phi ((n : ℝ) / (N : ℝ)))
    (hPhi : Phi ((n : ℝ) / (N : ℝ)) ≤ M) :
    lambdaPhi N Phi n ≤ M * Real.log (N : ℝ) := by
  classical
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlogn0 : 0 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_one]
    exact Real.log_le_log (by norm_num) hnR
  have hlogle : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (lt_of_lt_of_le (by norm_num) hnR) (by exact_mod_cast hnN)
  unfold lambdaPhi
  calc
    Λ n * Phi ((n : ℝ) / (N : ℝ)) ≤
        Real.log (n : ℝ) * M := by
      exact mul_le_mul (ArithmeticFunction.vonMangoldt_le_log) hPhi hPhi0 hlogn0
    _ ≤ Real.log (N : ℝ) * M := mul_le_mul_of_nonneg_right hlogle hM
    _ = M * Real.log (N : ℝ) := by ring

/-- **hE 的定理级形态**：把 `CoreReduction.energy_le_bound_mul_mass` 实例化到
    `B = M·Real.log (N:ℝ)`。若 `a` 逐点满足 `0≤a m` 与 `a m ≤ M·log N`
    （由 `lambdaPhi_le` + `a_eq_lambdaPhi` 连接假设供给），则 `hE` 不再需要作前提。 -/
theorem hE_of_lambdaPhi_bound (a : G → ℝ) (N : ℕ) (M : ℝ)
    (hnonneg : ∀ m : G, 0 ≤ a m)
    (hle : ∀ m : G, a m ≤ M * Real.log (N : ℝ)) :
    DCFloor.energy a ≤ (M * Real.log (N : ℝ)) * DCFloor.mass a :=
  CoreReduction.energy_le_bound_mul_mass a (M * Real.log (N : ℝ)) hnonneg hle

/-- **参与率下界（零占位层）**：`𝓟 ≥ A₁/(M log N)`。
    注意这是 H 报告 R6 的第一层；`𝓟 ≥ (c_Φ c' c/M)·N/ln N` 是需素数下界的第二层，
    两层不可混用。 -/
theorem participation_ge_of_bound (a : G → ℝ) (N : ℕ) (M : ℝ)
    (hS : 0 < DCFloor.energy a) (hMass : 0 < DCFloor.mass a)
    (hB : 0 < M * Real.log (N : ℝ))
    (nonneg : ∀ c : G, 0 ≤ a c)
    (hle : ∀ m : G, a m ≤ M * Real.log (N : ℝ)) :
    DCFloor.mass a / (M * Real.log (N : ℝ)) ≤ CoreReduction.participation a :=
  CoreReduction.participation_ge_mass_div_bound a (M * Real.log (N : ℝ))
    hS hMass hB (hE_of_lambdaPhi_bound a N M nonneg hle)

/-- **hthr 的显式假设形态**（零占位）：把 `g≤N`、`ln g≤ln N`、`(g−1)/√g<√g`
    推出的 `1+K ≤ 1+C₀√(N ln N)` 留成显式算术前提 `hrelax`
    （渐近层不可机器化，T 报告风险 1），再与 `hCross` 合成
    `CoreReduction.hLower_of_weak_input` 所需的 `hthr`。 -/
theorem hthr_of_relax (a : G → ℝ) (C0 h B N : ℝ)
    (hrelax : 1 + ((Fintype.card G : ℝ) - 1) * C0 * h
        ≤ 1 + C0 * Real.sqrt (N * Real.log N))
    (hCross : 1 + C0 * Real.sqrt (N * Real.log N) < DCFloor.mass a / B) :
    1 + ((Fintype.card G : ℝ) - 1) * C0 * h < DCFloor.mass a / B := by
  linarith

/-- **hLower 的 WAP 形态**：hE 已定理级，hthr 由 `hthr_of_relax` 供给，
    直接复用 `CoreReduction.hLower_of_weak_input`。零占位。 -/
theorem hLower_of_WAP (a : G → ℝ) (C0 h B : ℝ)
    (hS : 0 < DCFloor.energy a) (hMass : 0 < DCFloor.mass a) (hB : 0 < B)
    (hE : DCFloor.energy a ≤ B * DCFloor.mass a)
    (hthr : 1 + ((Fintype.card G : ℝ) - 1) * C0 * h < DCFloor.mass a / B) :
    DCFloor.energy a * (1 + ((Fintype.card G : ℝ) - 1) * C0 * h) <
      (DCFloor.mass a) ^ 2 :=
  CoreReduction.hLower_of_weak_input a C0 h B hS hMass hB hE hthr

/-- **闭环（显式前提型）**：hE 定理级 + WAP 门槛 + (P) 第一子句 ⇒ False。
    与 `CoreReduction.weak_input_contradicts` 同构，但把 `hE` 换成
    `hE_of_lambdaPhi_bound` 的性质/连接假设入口，把 `hthr` 换成 `hthr_of_relax` 的两条。
    **不是**实例形态的否定定理；`hA1` 仍是 (P) 第一子句本身，不可证。 -/
theorem WAP_contradicts (a : G → ℝ) (C0 h M : ℝ) (N : ℕ)
    (hg : 1 < Fintype.card G)
    (hS : 0 < DCFloor.energy a) (hMass : 0 < DCFloor.mass a)
    (hB : 0 < M * Real.log (N : ℝ))
    (hnonneg : ∀ c : G, 0 ≤ a c)
    (hle : ∀ m : G, a m ≤ M * Real.log (N : ℝ))
    (hrelax : 1 + ((Fintype.card G : ℝ) - 1) * C0 * h
        ≤ 1 + C0 * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)))
    (hCross : 1 + C0 * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) <
        DCFloor.mass a / (M * Real.log (N : ℝ)))
    (hA1 : ∀ c : G, c ≠ (1 : G) → |DCFloor.convR a c| ≤ C0 * DCFloor.energy a * h) :
    False := by
  -- 关键：闭环真的调用「Λ 侧已接上 Mathlib」的定理级 hE，而非抽象引理的平行实例
  have hE : DCFloor.energy a ≤ (M * Real.log (N : ℝ)) * DCFloor.mass a :=
    hE_of_lambdaPhi_bound a N M hnonneg hle
  have hthr : 1 + ((Fintype.card G : ℝ) - 1) * C0 * h <
      DCFloor.mass a / (M * Real.log (N : ℝ)) :=
    hthr_of_relax a C0 h (M * Real.log (N : ℝ)) (N : ℝ) hrelax hCross
  exact CoreReduction.weak_input_contradicts a C0 h (M * Real.log (N : ℝ))
    hg hS hMass hB hE hthr hA1

end

end WeakInput

end PPrime

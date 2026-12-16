import Mathlib
import PPrime.WeakInput

/-!
# PPrime.ChebWindow —— hCross 构造链：中心二项式路的第一步与合成骨架

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

`WeakInput.WAP_contradicts` 的显式前提
`hCross : 1 + C0√(N ln N) < mass a/(M ln N)` 此前被 T/U 判为需要
「区间型素数下界 WAP(ii)′，严格强于全局 Chebyshev，属公开未解的信息类型硬断行」。

F 报告翻案：本项目窗口 `I_N=(N/3,2N/3)` 是**固定比例长度 Θ(N)**，而非 o(N) 短区间；
「区间型严格强于全局」只对短区间成立。比例窗口的 Λ 质量下界是初等定理，
核心是 pinned v4.20.0 已有的 `Nat.four_pow_lt_mul_centralBinom`：
`4^n < n·binom(2n,n)` ⇒ 取对数 ⇒ Legendre 展开 ⇒ `ψ(2n)−ψ(n) ≥ n·log4 − O(√n log²n)`。
故 WAP(ii)′ 降为**工程量**，唯一外部算术输入只剩 WAP(i)′（Φ 子区间正下界）。

本文件落两件：
1. `four_pow_log_lower`：**真接上** `Nat.four_pow_lt_mul_centralBinom` 的实数对数形态；
2. `window_mass_lower_of_binom` / `mass_lower_of_window` / `hCross_of_dominance` /
   `hCross_of_chain`：从窗口 Λ 质量下界到 `hCross` 的**合成骨架**，纯代数零占位。

## 诚实登记：仍留作显式前提的部分

- `hleg`：Legendre 展开上界 `log binom(2n,n) ≤ W + E`（中心二项式 → Λ 区间质量）；
- 单位类转换 `Σ_{gcd(n,N)>1}Λ(n) = O(ω(N)log²N)` 与 `weightA` 的连接；
- WAP(i)′：Φ 在子区间有正下界 `m>0`（Φ 显式式 UNVERIFIED，**唯一外部输入**）；
- `hdom` / `hrelax`：渐近层，T 报告风险 1，不可机器化。

F 报告估计全部零占位落地约 14–18 条自建引理、2–4 人周工程量；
`Chebyshev.psi` 命名空间在 v4.20.0 不存在，ψ/θ 须自建。本文件不冒充已完成该工程量。

## 判定

构造骨架层 / 必要条件层；不缩 `√(g/ln g)` 缺口，甲/乙/丙 = 0/0/0，
(P)/A1/A4* 既未被证明也未被证否。三禁令零命中，命名避让防伪锁。
-/

namespace PPrime
namespace ChebWindow

open scoped BigOperators

noncomputable section

/-- **第一步（真接 pinned API）**：`4^n < n·centralBinom n` 的实数对数形态。
    `Nat.four_pow_lt_mul_centralBinom` 在 v4.20.0 `Mathlib/Data/Nat/Choose/Central.lean` 逐字在库。 -/
theorem four_pow_log_lower (n : ℕ) (hn : 4 ≤ n) :
    (n : ℝ) * Real.log 4 < Real.log (n : ℝ) + Real.log (Nat.centralBinom n : ℝ) := by
  have hnat : 4 ^ n < n * Nat.centralBinom n := Nat.four_pow_lt_mul_centralBinom n hn
  have hcast : (4 : ℝ) ^ n < (n : ℝ) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (4 : ℝ) ^ n := pow_pos (by norm_num) _
  have hlog := Real.log_lt_log hpos hcast
  have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hcpos : (Nat.centralBinom n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.centralBinom_ne_zero n)
  rw [Real.log_pow, Real.log_mul hnpos hcpos] at hlog
  simpa [mul_comm] using hlog

/-- **第二步（骨架）**：把 Legendre 展开上界 `hleg` 与第一步合成，
    得比例窗口 Λ 质量 `W` 的下界 `n·log4 − log n − E ≤ W`。
    `hleg` 即 F 报告 Step 3 要自建的那条；此处显式登记为前提，不冒充已证。 -/
theorem window_mass_lower_of_binom (n : ℕ) (hn : 4 ≤ n) (W E : ℝ)
    (hleg : Real.log (Nat.centralBinom n : ℝ) ≤ W + E) :
    (n : ℝ) * Real.log 4 - Real.log (n : ℝ) - E ≤ W := by
  have h1 := four_pow_log_lower n hn
  linarith

/-- **Φ 侧传递**：`m ≥ 0` 时，窗口质量下界经 Φ 子区间正下界传给 `A₁`。
    WAP(i)′ 的作用在 Lean 层就是这一句 `hm` + `hW`。 -/
theorem mass_lower_of_window (m N A1 W : ℝ)
    (hm : 0 ≤ m) (hW : m * W ≤ A1) (hwin : N ≤ W) :
    m * N ≤ A1 := by
  have hmN : m * N ≤ m * W := mul_le_mul_of_nonneg_left hwin hm
  exact le_trans hmN hW

/-- **纯代数合成**：把 `hCross` 归约成「`A₁` 压过 `(M log N)(1+C₀√(N log N))」一句。
    `lt_div_iff₀` 正向使用，无渐近假设。 -/
theorem hCross_of_dominance (C0 M N A1 : ℝ)
    (hB : 0 < M * Real.log N)
    (hdom : (M * Real.log N) * (1 + C0 * Real.sqrt (N * Real.log N)) < A1) :
    1 + C0 * Real.sqrt (N * Real.log N) < A1 / (M * Real.log N) := by
  rw [lt_div_iff₀ hB]
  simpa [mul_comm] using hdom

/-- **修复 G 验收第 3 条（第二条零闭环消费）**：不再把 Φ 侧质量下界算出后丢掉。
    从 `hA1 : m·N ≤ A₁` 与结构化比值前提
    `hscale : (M log N)(1+C₀√(N log N)) < m·N` 直接得 `hCross`。
    相比 `hCross_of_dominance`，`hdom` 的「对 A₁ 的整句假设」被拆成
    「Φ 侧下界 × 渐近比值」，前者由 Step 3 供给、后者才是渐近层。 -/
theorem hCross_of_mass_lower (C0 M N A1 m : ℝ)
    (hB : 0 < M * Real.log N)
    (hA1 : m * (N : ℝ) ≤ A1)
    (hscale : (M * Real.log N) * (1 + C0 * Real.sqrt (N * Real.log N)) < m * (N : ℝ)) :
    1 + C0 * Real.sqrt (N * Real.log N) < A1 / (M * Real.log N) := by
  rw [lt_div_iff₀ hB]
  simpa [mul_comm] using lt_of_lt_of_le hscale hA1

/-- **完整链骨架（修复版）**：窗口下界 → Φ 传递 → 比值 → hCross。
    `mass_lower_of_window` 的产出被 `lt_of_lt_of_le` **真实消费**，
    不再是 `hCross_of_dominance` 的别名。`hscale` 是渐近层显式前提
    （T 报告风险 1）：把 `≈(mκ/M)·√N/(ln N)^{3/2}→∞` 的闭合留成一句，不机器化。 -/
theorem hCross_of_chain (C0 M N A1 W m : ℝ)
    (hB : 0 < M * Real.log N)
    (hm : 0 ≤ m)
    (hlegW : (N : ℝ) ≤ W)
    (hW : m * W ≤ A1)
    (hscale : (M * Real.log N) * (1 + C0 * Real.sqrt (N * Real.log N)) < m * (N : ℝ)) :
    1 + C0 * Real.sqrt (N * Real.log N) < A1 / (M * Real.log N) := by
  have hA1 : m * (N : ℝ) ≤ A1 := mass_lower_of_window m (N : ℝ) A1 W hm hW hlegW
  exact hCross_of_mass_lower C0 M N A1 m hB hA1 hscale

end

end ChebWindow

end PPrime

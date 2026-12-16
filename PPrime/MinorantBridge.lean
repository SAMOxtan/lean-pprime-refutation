import Mathlib

/-!
# MinorantBridge · PrimeGaps186 / short_gaps 三套机制的方向性判定（零占位）

对应 `/data/workspace/core/I1_PrimeGaps186精读.md`、`I2_PrimeGaps搭桥推导.md`。

本文件只机器化**方向与守恒形态**，不证明也不证否 (P) / (P♯)，不实例化 hCross。
三条项目 axiom（kloosterman3_bound / kloosterman2_correlation_bound /
physical_integral_bounds）按仓库「零自定义公理」验收**不引入**。

结论（I2）：
- prime minorant `ϱ = P − 𝔟`（𝔟≥0）只给上界型控制，与 hCross Step2 需的 Λ 质量下界方向相反；
- 稠密可分的 `f·g=t³` 分裂在代数层只给乘积上界，与 Step3 的「素因子尾部⇒质量和上界」同型；
- 双侧界等价两条单侧界之合取，单侧归约收益 1.000 倍（与 SparkGate.single_side_no_gain 同判）。
-/

namespace PPrime

namespace MinorantBridge

/-- **B1**：minorant 逐点不超过素数指示量。
    原文 ϱ=1 于素数、ϱ≤0 于合数，故 ϱ ≤ 1_P。 -/
theorem minorant_le_primeIndicator (n : ℕ) (ϱ : ℕ → ℝ)
    (hϱ_prime : ∀ p, Nat.Prime p → ϱ p = 1)
    (hϱ_comp : ∀ n, ¬ Nat.Prime n → ϱ n ≤ 0) :
    ϱ n ≤ (if Nat.Prime n then (1 : ℝ) else 0) := by
  by_cases hp : Nat.Prime n
  · simp [hp, hϱ_prime n hp]
  · simpa [hp] using hϱ_comp n hp

/-- **B3 形态（方向反的守恒式）**：ϱ = 1_P − 𝔟 且 𝔟≥0 ⇒ ϱ ≤ 1_P。
    即「非负余项只从素数指示量往下减」，这是 I2 桥1 主断行的代数核。 -/
theorem minorant_sub_le_primeIndicator (n : ℕ) (ϱ 𝔟 : ℕ → ℝ)
    (hϱ : ϱ n = (if Nat.Prime n then (1 : ℝ) else 0) - 𝔟 n)
    (hb : 0 ≤ 𝔟 n) :
    ϱ n ≤ (if Nat.Prime n then (1 : ℝ) else 0) := by
  linarith [hϱ, hb]

/-- **B2 / B3 求和版**：任意非负权 w 下 minorant 求和 ≤ 素数指示量求和。
    因此由 minorant 得到的估计恒为**上界型**。 -/
theorem minorant_sub_sum_le (I : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (ϱ 𝔟 : ℕ → ℝ)
    (hϱ : ∀ n, ϱ n = (if Nat.Prime n then (1 : ℝ) else 0) - 𝔟 n)
    (hb : ∀ n, 0 ≤ 𝔟 n) :
    (∑ n in I, ϱ n * w n) ≤ ∑ n in I, (if Nat.Prime n then (1 : ℝ) else 0) * w n := by
  exact Finset.sum_le_sum (fun n _hn =>
    mul_le_mul_of_nonneg_right (minorant_sub_le_primeIndicator n ϱ 𝔟 (hϱ n) (hb n)) (hw n))

/-- **上界型假设不蕴含下界型结论**：显式逻辑模型（不冒充任何算术事实）。
    量化 I2 的判定「桥1 方向反，不能替代中心二项式引擎」。 -/
theorem upper_not_implies_lower :
    ∃ (f U : ℕ → ℝ) (L : ℝ), (∀ n, f n ≤ U n) ∧ ¬ (L ≤ f 0) := by
  refine ⟨(fun _ => (0 : ℝ)), (fun _ => (1 : ℝ)), (1 : ℝ), ?_, ?_⟩
  · intro n; norm_num
  · norm_num

/-- **B4 形态**：稠密可分 Prop 2.3 的 `f(p)·g(p)=p³` 分裂在代数层只给乘积上界。
    与 Step3 的「素因子尾部 ⇒ Λ 质量和上界」同为上界型推理，不产生窗内 Λ 下界。 -/
theorem split_only_upper (f g t A B : ℝ)
    (hfg : f * g = t ^ 3) (hf : f ≤ A) (hg : g ≤ B)
    (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) :
    t ^ 3 ≤ A * B := by
  calc
    t ^ 3 = f * g := by rw [hfg]
    _ ≤ A * B := mul_le_mul hf hg hg0 (le_trans hf0 hf)

/-- **单侧归约收益 1.000 倍（抽象版）**：双侧界恰等价于两条单侧界之合取，
    条件数不减。与 `SparkGate.single_side_no_gain`（convR 非负特例）同判不矛盾。 -/
theorem abs_le_iff_two_sided {ι : Type*} (f : ι → ℝ) (B : ℝ) :
    (∀ c, |f c| ≤ B) ↔ (∀ c, f c ≤ B ∧ -f c ≤ B) := by
  constructor
  · intro h c
    constructor
    · exact le_trans (le_abs_self (f c)) (h c)
    · exact le_trans (neg_le_abs (f c)) (h c)
  · intro h c
    rw [abs_le]
    constructor <;> linarith [(h c).1, (h c).2]

end MinorantBridge

end PPrime

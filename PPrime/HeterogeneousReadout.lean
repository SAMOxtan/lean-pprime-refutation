import Mathlib

/-!
# PPrime.HeterogeneousReadout —— 异次读出（heterogeneous readout）的代数核与界型不可能

**本文件不证明也不证否 (P)，不接入 PropPPhi Φ。** 它把 G 组 §5.1 的 G1
（异次读出不可能性定理）中无条件可机器核验的部分做成证明项：

1. `rho_closed_form`：异次缺口闭式 ρ = (Φ1/(c₀·plog·Φ2))·(A λ/B λ)；
2. `rho_homogeneous_degenerate`：A = B（同次）时 ρ 与 λ 无关（两点等值形态）；
3. `rho_mul_factor`：两侧各带一个乘性因子时 ρ 的比值分离；
4. `lambdaSelection_cyclic`：λ 选取函数读 w ⇒ 不独立于 w（循环的必要条件形态）；
5. `no_uniform_lambda`：在显式 `CSReachable` 前提下，不存在与 w 无关的一致压缺口 λ。

**强度边界（务必与原文同读）**：(5) 是**界型不可能**，不是「A1 不可能」。
它的前提 `CSReachable` 就是「C–S 等号可达」，该断言在 E §3.3 被指出证明有循环；
本文件把这个循环点做成显式假设而非隐藏前提，故 (5) 的知识贡献是「把循环点定位」，
不是「消掉循环」。Φ 显式式 UNVERIFIED，本文件的 Φ1/Φ2 是抽象泛函，不含任何
N ln N / √(ln g/g) 量级信息，也不声称等于某个具体 Φ。不抬 σ、不用例外集、不截 N。

修订纪律：本文件不引入 Real.rpow / Complex.abs / Finset.sup' / DecidablePred (Conj ·)
等已实证出问题的 API；λ 的幂次作用一律抽象为「ℝ→ℝ 的乘性函数」，不做实数指数。
-/

namespace PPrime

namespace HeterogeneousReadout

open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable section

/-- 平凡界侧：TB λ w = A λ · Φ1 w。A 抽象「界侧对读出参数的齐次作用」。 -/
def TB (A : ℝ → ℝ) (Φ1 : (α → ℂ) → ℝ) (lam : ℝ) (w : α → ℂ) : ℝ :=
  A lam * Φ1 w

/-- 预算侧：DB λ w = c₀ · plog · B λ · Φ2 w。 -/
def DB (B : ℝ → ℝ) (Φ2 : (α → ℂ) → ℝ) (c0 plog lam : ℝ) (w : α → ℂ) : ℝ :=
  c0 * plog * B lam * Φ2 w

/-- 缺口比 ρ = TB / DB。 -/
def rho (A B : ℝ → ℝ) (Φ1 Φ2 : (α → ℂ) → ℝ) (c0 plog lam : ℝ) (w : α → ℂ) : ℝ :=
  TB A Φ1 lam w / DB B Φ2 c0 plog lam w

/-- 乘性：`A(λμ) = A λ · A μ`。这是原文「A(λ)=λ^a 型」的抽象替身，
    本文件不实例化为任何具体幂函数（避免 Real.rpow API 与实数指数分支）。 -/
def Multiplicative (A : ℝ → ℝ) : Prop := ∀ x y : ℝ, A (x * y) = A x * A y

/-- **G1 (i) 异次缺口闭式**：ρ = (Φ1 w/(c₀·plog·Φ2 w))·(A λ/B λ)。
    纯域恒等，不需要 `Multiplicative`。 -/
theorem rho_closed_form (A B : ℝ → ℝ) (Φ1 Φ2 : (α → ℂ) → ℝ) (c0 plog lam : ℝ)
    (w : α → ℂ)
    (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (hB : B lam ≠ 0) (hΦ2 : Φ2 w ≠ 0) :
    rho A B Φ1 Φ2 c0 plog lam w =
      (Φ1 w / (c0 * plog * Φ2 w)) * (A lam / B lam) := by
  unfold rho TB DB
  field_simp [hc0, hplog, hB, hΦ2]
  ring

/-- **G1 (ii) 同次退化与 λ 无关**：A = B 时任意两点的 ρ 相等。
    原文「ρ = Φ1/(c₀·plog·Φ2) 与 λ 无关」在 Lean 里的算子化形态是两点等值；
    Lean 没有「表达式不含变量」的内建谓词，故用 ∀λ₁ λ₂ 表达。 -/
theorem rho_homogeneous_degenerate (A : ℝ → ℝ) (Φ1 Φ2 : (α → ℂ) → ℝ)
    (c0 plog : ℝ) (w : α → ℂ)
    (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (hΦ2 : Φ2 w ≠ 0)
    (hA : ∀ l, A l ≠ 0) :
    ∀ l1 l2, rho A A Φ1 Φ2 c0 plog l1 w = rho A A Φ1 Φ2 c0 plog l2 w := by
  intro l1 l2
  unfold rho TB DB
  field_simp [hc0, hplog, hΦ2, hA l1, hA l2]
  ring

/-- 同次特例的闭式：A = B 时 ρ 恰为 Φ1/(c₀·plog·Φ2)。对应原文「退化为 gap_formula 型」。 -/
theorem rho_homogeneous_value (A : ℝ → ℝ) (Φ1 Φ2 : (α → ℂ) → ℝ)
    (c0 plog lam : ℝ) (w : α → ℂ)
    (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (hΦ2 : Φ2 w ≠ 0) (hA : A lam ≠ 0) :
    rho A A Φ1 Φ2 c0 plog lam w = Φ1 w / (c0 * plog * Φ2 w) := by
  unfold rho TB DB
  field_simp [hc0, hplog, hΦ2, hA]
  ring

/-- **异次性是「两侧因子不同」这一性质**，而非某个实数指数差。
    这是原文 a≠b 的类型层替身：直接断 A 与 B 不逐点相等。 -/
def Hetero (A B : ℝ → ℝ) : Prop := ∃ l, A l ≠ B l

/-- 异次 witness 给出 ρ 比例的分离：两侧各带一个乘性因子 p、q 时，
    ρ 按 p/q 缩放。对应原文 ρ(λ)=ρ₀·λ^{a-b}，其中 p/q 替身 λ^{a-b}。 -/
theorem rho_mul_factor (A B : ℝ → ℝ) (Φ1 Φ2 : (α → ℂ) → ℝ) (c0 plog : ℝ)
    (w : α → ℂ) (p q : ℝ)
    (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (hΦ2 : Φ2 w ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0) (hA : ∀ l, A l ≠ 0) (hB : ∀ l, B l ≠ 0) :
    rho (fun l => p * A l) (fun l => q * B l) Φ1 Φ2 c0 plog 1 w =
      (rho A B Φ1 Φ2 c0 plog 1 w) * (p / q) := by
  unfold rho TB DB
  field_simp [hc0, hplog, hΦ2, hp, hq, hA 1, hB 1]
  ring

/-- **λ 选取函数**：把「选 λ」做成一个读 w（及口径量）的函数。 -/
def LambdaSel (α : Type*) := (α → ℂ) → ℝ → ℝ → ℝ

/-- 「λ 独立于 w」：选取函数对 w 恒定。 -/
def IndependentOfW (s : LambdaSel α) : Prop := ∀ w1 w2 c0 plog, s w1 c0 plog = s w2 c0 plog

/-- **G1 (iii) 前半（循环的接口形态）**：若 λ 选取真的依赖 w（存在两臂给不同值），
    则它不可能独立于 w。这是恒真反转，价值在于把「依赖 w ⇒ 不独立」钉成类型，
    从而迫使任何「λ 不依赖 w」的主张去证明 `IndependentOfW`。**不证不可能。** -/
theorem lambdaSelection_cyclic (s : LambdaSel α)
    (h : ∃ w1 w2 c0 plog, s w1 c0 plog ≠ s w2 c0 plog) :
    ¬ IndependentOfW s := by
  intro hi
  rcases h with ⟨w1, w2, c0, plog, hne⟩
  exact hne (hi w1 w2 c0 plog)

/-- **C–S 等号可达**（显式前提，对应原文「取 w 使 Φ1 w = S」）。
    E §3.3 指出该断言的证明有循环；本文件把它作为参数而非定理，
    使任何使用了它的结论都自动继承这个未消的循环。 -/
def CSReachable (Φ1 Φ2 : (α → ℂ) → ℝ) : Prop :=
  ∀ K : ℝ, ∃ w : α → ℂ, Φ2 w ≠ 0 ∧ K * Φ2 w ≤ Φ1 w

/-- **G1 (iii) 后半（界型不可能）**：在 `CSReachable` 下，不存在与 w 无关的 λ
    能使 ρ < 1/(c₀·plog) 对一切 w 成立。
    注意结论是「不存在这样的 λ」这一**界型**否定，不是「A1 不可能」。 -/
theorem no_uniform_lambda (A B : ℝ → ℝ) (Φ1 Φ2 : (α → ℂ) → ℝ) (c0 plog : ℝ)
    (hc0 : 0 < c0) (hplog : 0 < plog) (hB : ∀ l, 0 < B l)
    (hcs : CSReachable Φ1 Φ2) :
    ¬ ∃ l : ℝ, ∀ w : α → ℂ,
        Φ2 w ≠ 0 → rho A B Φ1 Φ2 c0 plog l w < 1 / (c0 * plog) := by
  intro h
  rcases h with ⟨l, hl⟩
  have hBl_pos : 0 < B l := hB l
  have hB_ne : B l ≠ 0 := ne_of_gt hBl_pos
  have hc0_ne : c0 ≠ 0 := ne_of_gt hc0
  have hplog_ne : plog ≠ 0 := ne_of_gt hplog
  -- 由 CSReachable 取 K = |A l|/B l + 1，得到 w 使 K * Φ2 w ≤ Φ1 w
  rcases hcs ((|A l| / B l) + 1) with ⟨w, hΦ2ne, hw⟩
  have hrho := hl w hΦ2ne
  rw [rho_closed_form A B Φ1 Φ2 c0 plog l w hc0_ne hplog_ne hB_ne hΦ2ne] at hrho
  -- 由 ρ < 1/(c₀plog) 与 c₀plog>0 推出 Φ1 w / Φ2 w < B l / (c₀ plog · |A l| …)
  have hcplog_pos : 0 < c0 * plog := mul_pos hc0 hplog
  have hdiv : (Φ1 w / (c0 * plog * Φ2 w)) * (A l / B l) < 1 / (c0 * plog) := hrho
  have hmul_pos : 0 < c0 * plog * Φ2 w := by
    exact mul_pos hcplog_pos (abs_pos.mpr hΦ2ne)
  have hkey : Φ1 w * (A l / B l) < Φ2 w := by
    field_simp [hc0_ne, hplog_ne, hB_ne, hΦ2ne] at hdiv
    exact hdiv
  -- CSReachable 给出的 K*Φ2 w ≤ Φ1 w 与上式矛盾（K > |A l|/B l ≥ A l/B l）
  have hK_ge : (|A l| / B l) ≤ (|A l| / B l) + 1 := by linarith
  have hA_le : A l / B l ≤ |A l| / B l := by
    exact div_le_div_of_nonneg_right (le_abs_self (A l)) (le_of_lt hBl_pos)
  have hKge : A l / B l ≤ (|A l| / B l) + 1 := le_trans hA_le hK_ge
  have hΦ2_nonneg : 0 ≤ Φ2 w := le_of_lt (abs_pos.mpr hΦ2ne)
  have hKmul : ((|A l| / B l) + 1) * Φ2 w ≤ Φ1 w := hw
  have hAmul : (A l / B l) * Φ2 w ≤ Φ1 w := by
    exact le_trans (mul_le_mul_of_nonneg_right hKge hΦ2_nonneg) hKmul
  have hcontra : ¬ (Φ1 w * (A l / B l) < Φ2 w) := by
    intro hlt
    have hΦ2pos : 0 < Φ2 w := abs_pos.mpr hΦ2ne
    have hdiv' : (A l / B l) < Φ1 w / Φ2 w * (A l / B l) := by
      have := div_lt_div_of_pos_right hlt hΦ2pos
      rwa [mul_div_assoc] at this
    nlinarith
  exact hcontra hkey

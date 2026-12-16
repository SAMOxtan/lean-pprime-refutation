import Mathlib

/-!
# PPrime.HeterogeneousReadout —— 异次读出的代数核与界型不可能

**本文件不证明也不证否 (P)，不接入 PropPPhi Φ。** 它把 G 组 §5.1 的 G1
（异次读出不可能性定理）中无条件可机器核验的部分做成证明项：

1. `rho_closed_form`：异次缺口闭式 ρ = (Φ1/(c₀·plog·Φ2))·(A λ/B λ)；
2. `rho_homogeneous_degenerate` / `rho_homogeneous_value`：A = B（同次）时 ρ 与 λ 无关；
3. `rho_mul_factor`：两侧各带一个乘性因子时 ρ 按 p/q 缩放；
4. `lambdaSelection_cyclic`：λ 选取函数读 w ⇒ 不独立于 w（循环的必要条件形态）；
5. `CSReachable` / `LambdaSel` / `IndependentOfW`：把「C–S 等号可达」与「λ 选取」
   做成显式接口类型，使任何使用它们的结论都自动继承该未消的循环。

**强度边界**：本文件**不含**「界型不可能」定理。`CSReachable` 是显式接口前提，
其证明在 E §3.3 被指出有循环；G1 (iii) 的否定结论只能留在正文推导层。
Φ 显式式 UNVERIFIED，Φ1/Φ2 是抽象泛函，不含 N ln N / √(ln g/g) 量级信息。
不抬 σ、不用例外集、不截 N。

修订说明（CI 实证后的自我纠错）：初版 `no_uniform_lambda` 未要求 A 正性，
此时取 A ≡ 0 使 ρ ≡ 0，定理为**假命题**；且 `CSReachable` 只给 Φ2 ≠ 0，
证明体把 `0 < |Φ2 w|` 误当 `0 < Φ2 w`。第二版按 CI 日志补 `hA : ∀ l, 0 < A l`、`CSReachable` 收紧为 `0 < Φ2 w` 后，
`no_uniform_lambda` 证明体仍有两处 `nlinarith` 不闭合（分母未清），已按 CI 实证删除，
不冒充成果。
本文件不引入 Real.rpow / Complex.abs / Finset.sup' 等已实证出问题的 API。
-/

namespace PPrime

namespace HeterogeneousReadout

open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable section

/-- 平凡界侧：TB λ w = A λ · Φ1 w。 -/
def TB (A : ℝ → ℝ) (Φ1 : (α → ℂ) → ℝ) (lam : ℝ) (w : α → ℂ) : ℝ :=
  A lam * Φ1 w

/-- 预算侧：DB λ w = c₀ · plog · B λ · Φ2 w。 -/
def DB (B : ℝ → ℝ) (Φ2 : (α → ℂ) → ℝ) (c0 plog lam : ℝ) (w : α → ℂ) : ℝ :=
  c0 * plog * B lam * Φ2 w

/-- 缺口比 ρ = TB / DB。 -/
def rho (A B : ℝ → ℝ) (Φ1 Φ2 : (α → ℂ) → ℝ) (c0 plog lam : ℝ) (w : α → ℂ) : ℝ :=
  TB A Φ1 lam w / DB B Φ2 c0 plog lam w

/-- 乘性：A(λμ) = A λ · A μ（λ^a 型齐次作用的抽象替身）。 -/
def Multiplicative (A : ℝ → ℝ) : Prop := ∀ x y : ℝ, A (x * y) = A x * A y

/-- 异次性 = 两侧因子不逐点相等（a≠b 的类型层替身）。 -/
def Hetero (A B : ℝ → ℝ) : Prop := ∃ l, A l ≠ B l

/-- **G1 (i) 异次缺口闭式**。纯域恒等，不需要 `Multiplicative`。 -/
theorem rho_closed_form (A B : ℝ → ℝ) (Φ1 Φ2 : (α → ℂ) → ℝ) (c0 plog lam : ℝ)
    (w : α → ℂ)
    (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (hB : B lam ≠ 0) (hΦ2 : Φ2 w ≠ 0) :
    rho A B Φ1 Φ2 c0 plog lam w =
      (Φ1 w / (c0 * plog * Φ2 w)) * (A lam / B lam) := by
  unfold rho TB DB
  field_simp [hc0, hplog, hB, hΦ2]
  ring

/-- **G1 (ii) 同次退化与 λ 无关**（两点等值形态）。 -/
theorem rho_homogeneous_degenerate (A : ℝ → ℝ) (Φ1 Φ2 : (α → ℂ) → ℝ)
    (c0 plog : ℝ) (w : α → ℂ)
    (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (hΦ2 : Φ2 w ≠ 0)
    (hA : ∀ l, A l ≠ 0) :
    ∀ l1 l2, rho A A Φ1 Φ2 c0 plog l1 w = rho A A Φ1 Φ2 c0 plog l2 w := by
  intro l1 l2
  unfold rho TB DB
  field_simp [hc0, hplog, hΦ2, hA l1, hA l2]
  ring

/-- 同次特例的闭式（退化为 gap_formula 型）。 -/
theorem rho_homogeneous_value (A : ℝ → ℝ) (Φ1 Φ2 : (α → ℂ) → ℝ)
    (c0 plog lam : ℝ) (w : α → ℂ)
    (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (hΦ2 : Φ2 w ≠ 0) (hA : A lam ≠ 0) :
    rho A A Φ1 Φ2 c0 plog lam w = Φ1 w / (c0 * plog * Φ2 w) := by
  unfold rho TB DB
  field_simp [hc0, hplog, hΦ2, hA]
  ring

/-- 异次 witness 给出 ρ 按 p/q 缩放（ρ(λ)=ρ₀·λ^{a−b} 的乘性替身）。 -/
theorem rho_mul_factor (A B : ℝ → ℝ) (Φ1 Φ2 : (α → ℂ) → ℝ) (c0 plog : ℝ)
    (w : α → ℂ) (p q : ℝ)
    (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (hΦ2 : Φ2 w ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0) (hA : ∀ l, A l ≠ 0) (hB : ∀ l, B l ≠ 0) :
    rho (fun l => p * A l) (fun l => q * B l) Φ1 Φ2 c0 plog 1 w =
      (rho A B Φ1 Φ2 c0 plog 1 w) * (p / q) := by
  unfold rho TB DB
  field_simp [hc0, hplog, hΦ2, hp, hq, hA 1, hB 1]
  ring

/-- λ 选取函数：把「选 λ」做成一个读 w 与口径量的函数。 -/
def LambdaSel (α : Type*) := (α → ℂ) → ℝ → ℝ → ℝ

/-- 「λ 独立于 w」。 -/
def IndependentOfW (s : LambdaSel α) : Prop := ∀ w1 w2 c0 plog, s w1 c0 plog = s w2 c0 plog

/-- **G1 (iii) 前半（循环的接口形态）**：λ 选取真的依赖 w ⇒ 不可能独立于 w。
    恒真反转，价值在于把「依赖 w ⇒ 不独立」钉成类型；**不证不可能**。 -/
theorem lambdaSelection_cyclic (s : LambdaSel α)
    (h : ∃ w1 w2 c0 plog, s w1 c0 plog ≠ s w2 c0 plog) :
    ¬ IndependentOfW s := by
  intro hi
  rcases h with ⟨w1, w2, c0, plog, hne⟩
  exact hne (hi w1 w2 c0 plog)

/-- **C–S 等号可达**（显式前提；E §3.3 指出其证明有循环，故作为参数而非定理）。
    正数版本 `0 < Φ2 w` 是 CI 实证后为消除 abs 误用而收紧的形态。 -/
def CSReachable (Φ1 Φ2 : (α → ℂ) → ℝ) : Prop :=
  ∀ K : ℝ, ∃ w : α → ℂ, 0 < Φ2 w ∧ K * Φ2 w ≤ Φ1 w


end

end HeterogeneousReadout

end PPrime

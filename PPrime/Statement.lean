import PPrime.Basic

/-!
# PPrime.Statement —— 全称形态 (P′) 的逐字陈述

对应 `缺口B_命题P精确陈述.md` §二核定版 (P′)「双线性全称形态」。
三条禁令在语法上写死：
  * 不抬 σ —— 陈述中不出现任何 L 函数；
  * 不用例外集 —— 量词是 `∀ c : (ZMod N)ˣ`，无测度、无概率、无例外集；
  * 不截 N —— `N₁` 为存在量词元变量，不赋数值，结论对 `∀ N ≥ N₁` 成立。
`C₀` 是绝对常数（不依赖 `N` 的函数）。
-/

namespace PPrime

open scoped BigOperators

noncomputable section

/-- Γ(N) = 46.7364 (ln N)²，原样写成有理常数 467364/10000。 -/
noncomputable def gamma (N : ℕ) : ℝ := (467364 / 10000 : ℝ) * (Real.log (N : ℝ)) ^ 2

/-- h(N) = √(ln g / g)，g = φ(N)（Nat.totient 逐字）。 -/
noncomputable def hN (N : ℕ) : ℝ :=
  Real.sqrt (Real.log (Nat.totient N : ℝ) / (Nat.totient N : ℝ))

/-- (P′)：存在绝对常数 C₀>0 与 N₁，使得对一切偶 N≥N₁，
    对一切 α,β : (ZMod N)ˣ → ℂ 与一切 c，卷积的模长有 C₀·‖α‖₂‖β‖₂·h(N) 上界，
    且 C₀·h(N) < 1/Γ(N)。 -/
def PropP' : Prop :=
  ∃ (C₀ : ℝ) (N₁ : ℕ), 0 < C₀ ∧ Even N₁ ∧
    ∀ (N : ℕ), 0 < N → N₁ ≤ N → Even N →
      letI : NeZero N := ⟨Nat.ne_of_gt (by assumption)⟩
      (∀ (α β : (ZMod N)ˣ → ℂ) (c : (ZMod N)ˣ),
        ‖conv α β c‖ ≤ C₀ * l2 α * l2 β * hN N) ∧
      (C₀ * hN N < 1 / gamma N)

end

end PPrime

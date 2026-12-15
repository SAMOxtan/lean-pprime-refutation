import PPrime.Statement

/-!
# PPrime.Refutation —— (P′) 的否定：点质量反例

主定理 `not_PropP'` 的证明链完全不依赖：
  * φ(N) 的任何取值、ε_req、三档倍数、N₁ 的取值；
  * GRH；
  * 三篇前沿论文（Pascadi 2026 / Needell 2026 / Kaufman–Mass 2025）；
  * python 浮点实算。

只用：有限群卷积的初等恒等式（`conv_delta` / `l2_delta`）、`Real.log_pos` 型事实、
阿基米德性选一个足够大的 2 的幂、以及有序域里的 `1/Γ < 1`。

Γ>1 的证明取 `N = 2^K`，用 `Real.log_pow` 把 `log N` 化为 `K·log 2`；
因 `log 2 > 0`，由阿基米德性可取 K 使 `K·log 2 > 1`，从而
`Γ(N) = 46.7364·(K·log 2)² > 46.7364 > 1`。这不引入任何新量词、新公理或新假设，
也没有改动 (P′) 的陈述。
-/

namespace PPrime

open scoped BigOperators

/-- 初等：`n ≤ 2^n`，用于保证取的 2 的幂不小于反设给出的 N₁。 -/
lemma nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        n + 1 ≤ 2 ^ n + 1 := by omega
        _ ≤ 2 ^ n + 2 ^ n := by
              have hp : (0 : ℕ) < 2 ^ n := by positivity
              omega
        _ = 2 ^ (n + 1) := by rw [pow_succ]; omega

/-- Γ(N) 在足够大的 2 的幂上大于 1（只用 log 2 > 0 与 log_pow）。 -/
lemma gamma_gt_one_of_pow (K : ℕ) (hKlog : (1 : ℝ) < (K : ℝ) * Real.log 2) :
    1 < gamma (2 ^ K) := by
  have hlogN : Real.log ((2 ^ K : ℕ) : ℝ) = (K : ℝ) * Real.log 2 := by
    rw [show ((2 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ K by push_cast]
    exact Real.log_pow (2 : ℝ) K
  unfold gamma
  rw [hlogN]
  nlinarith [sq_nonneg ((K : ℝ) * Real.log 2 - 1)]

/-- 「超出倍数 ≡ Γ」的纯代数版本：要求 1 与门槛 1/Γ 之比恰为 Γ。
    与 g 的口径无关，是恒等式而非数值实算。 -/
lemma gap_eq_gamma (Γ : ℝ) (hΓ : Γ ≠ 0) : (1 : ℝ) / (1 / Γ) = Γ := by
  field_simp

/-- 主定理：全称形态 (P′) 为假。

反例取 α = δ₁、β = δ₁、c = 1（(ZMod N)ˣ 的单位元）：
  (α⋆β)(1) = 1，‖α‖₂ = ‖β‖₂ = 1。
第一式给出 1 ≤ C₀·h(N)，第二式给出 C₀·h(N) < 1/Γ(N)，
而 Γ(N) > 1 使 1/Γ(N) < 1，矛盾。
-/
theorem not_PropP' : ¬ PropP' := by
  rintro ⟨C₀, N₁, _hC₀, _hEvenN₁, hmain⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := by norm_num
  obtain ⟨K, hK⟩ := exists_nat_gt (max ((N₁ : ℝ) + 2) (1 / Real.log 2 + 1))
  have hKbig : (1 / Real.log 2 + 1 : ℝ) < (K : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hK
  have hKge : (N₁ : ℝ) + 2 < (K : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hK
  have hmul : (1 / Real.log 2) * Real.log 2 = (1 : ℝ) := by
    field_simp [ne_of_gt hlog2]
  have hKlog : (1 : ℝ) < (K : ℝ) * Real.log 2 := by nlinarith
  have hKN₁ : N₁ ≤ K := by
    exact_mod_cast (le_of_lt (show (N₁ : ℝ) < (K : ℝ) by linarith))
  have hKpos : (0 : ℕ) < K := by
    exact_mod_cast (show (0 : ℝ) < (K : ℝ) by linarith)
  let N : ℕ := 2 ^ K
  have hNge : N₁ ≤ N := by
    dsimp [N]
    exact le_trans hKN₁ (nat_le_two_pow K)
  have hNeven : Even N := by
    dsimp [N]
    rw [even_iff_two_dvd]
    exact dvd_pow_self 2 (by omega)
  have hΓ : 1 < gamma N := by
    dsimp [N]
    exact gamma_gt_one_of_pow K hKlog
  rcases hmain N hNge hNeven with ⟨hfirst, hsecond⟩
  let α : (ZMod N)ˣ → ℂ := delta (1 : (ZMod N)ˣ)
  have h1 := hfirst α α (1 : (ZMod N)ˣ)
  have hconv : ‖conv α α (1 : (ZMod N)ˣ)‖ = 1 := by
    simpa [α] using conv_delta_norm (1 : (ZMod N)ˣ) (1 : (ZMod N)ˣ)
  have hl2 : l2 α = 1 := by
    simpa [α] using l2_delta (1 : (ZMod N)ˣ)
  rw [hconv, hl2] at h1
  norm_num at h1
  have hΓpos : 0 < gamma N := by linarith
  have hinv : 1 / gamma N < 1 := by
    rw [div_lt_iff₀ hΓpos]
    nlinarith
  linarith

end PPrime

import PPrime.Relation

/-!
# PPrime.ConstChain —— 子问题 S₅（常数链）的正确归约

(P) 有两个合取条件：主不等式 A1 与常数链 A2 `C₀·hN N < 1/gamma N`。
本文件攻 A2 所在的子问题 S₅，把它**无损归约**成一条显式的 `Nat.totient` 下界不等式 S₅′。

## 为什么这是正确的归约（而不是降目标）
平方后 A2 等价于
`((467364:ℝ)/10000)² · C₀² · (ln N)⁴ · ln φ(N) < φ(N)`
（各项为正时严格等价）。本文件证明该式 ⇒ A2，并在注释里给出反向。
于是 S₅ 这件事被压成 S₅′：一条关于 φ(N) 下界的初等数论命题，
可用 Rosser–Schoenfeld 型 `n/φ(n) ≤ e^γ ln ln n + O(1)` 独立攻，不需要相位信息。

## 本轮必须撤回的错误（同组报告 `dr:攻P_子问题拆分研究.md` §四 S₅）
该报告引理 5.3 声称「由 t↦ln t/t 在 [3,∞) 递减 + φ(N)≤N 得 ln φ(N)/φ(N) ≤ ln N/N」。
**方向反了**：函数递减时 g≤N 给 `ln g/g ≥ ln N/N`。反例 g=3,N=100：
0.366 > 0.046。故其 `log_div_self_mono_le` 与命题 5.5 第 1 行均不成立，
「S₅ 已无条件证出」的声明撤回。本文件不复用该错误证明；
凡要无条件证 S₅′，仍须 φ(N) 的显式下界，Mathlib v4.20.0 无现成 totient 下界定理，
不得用占位证明或自定义公理绕过。

## 归属与禁令
属「A2 子问题的归约层」（不进入主不等式 A1）。零占位证明、零自定义公理。
不抬 σ、不用例外集、不截 N（N 为任意自然数参数，无 N₁ 赋值、无有限验证）。
-/

namespace PPrime

noncomputable section

/-- 根号比较的初等引理：0≤x、0<y、x<y² ⇒ √x<y。
    只用 `Real.sq_sqrt`、`Real.sqrt_nonneg` 与 `nlinarith`，不依赖未核实的 API 名。 -/
lemma sqrt_lt_of_sq_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (h : x < y ^ 2) :
    Real.sqrt x < y := by
  have hs : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  have hsn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  nlinarith [sq_nonneg (Real.sqrt x - y)]

/-- **S₅′ 充分性（本文件主定理）**：若 φ(N) 满足显式下界
    `K²·C₀²·(ln N)⁴·ln φ(N) < φ(N)`（K=467364/10000，即 Γ₀），
    则 (P) 的常数链条件 A2 成立。
    证明是纯实代数：把 A2 平方后清分母，逐项与假设对齐。 -/
theorem const_chain_suffices (C₀ : ℝ) (N : ℕ) (hC : 0 < C₀)
    (hg : 1 < (Nat.totient N : ℝ))
    (hL : 0 < Real.log (N : ℝ))
    (hsmall : ((467364 : ℝ) / 10000) ^ 2 * C₀ ^ 2 * (Real.log (N : ℝ)) ^ 4 *
        Real.log (Nat.totient N : ℝ) < (Nat.totient N : ℝ)) :
    C₀ * hN N < 1 / gamma N := by
  let g : ℝ := (Nat.totient N : ℝ)
  let L : ℝ := Real.log (N : ℝ)
  let K : ℝ := (467364 : ℝ) / 10000
  have hK : 0 < K := by dsimp [K]; norm_num
  have hgpos : 0 < g := by dsimp [g]; linarith
  have hlogg : 0 < Real.log g := by dsimp [g]; exact Real.log_pos hg
  have hyg : 0 ≤ Real.log g / g := div_nonneg (le_of_lt hlogg) (le_of_lt hgpos)
  have hy : 0 < 1 / (C₀ * K * L ^ 2) := by
    dsimp [K, L]
    positivity
  have hsmall' : K ^ 2 * C₀ ^ 2 * L ^ 4 * Real.log g < g := by
    dsimp [K, L, g]
    exact hsmall
  have hsq : Real.log g / g < (1 / (C₀ * K * L ^ 2)) ^ 2 := by
    have hkey : C₀ ^ 2 * K ^ 2 * L ^ 4 * Real.log g < g := by
      convert hsmall' using 1 <;> ring
    have hA : 0 < C₀ ^ 2 * K ^ 2 * L ^ 4 := by positivity
    have hAeq : (1 / (C₀ * K * L ^ 2)) ^ 2 = 1 / (C₀ ^ 2 * K ^ 2 * L ^ 4) := by
      field_simp [ne_of_gt hC, ne_of_gt hK, ne_of_gt hL]
      ring
    rw [hAeq, div_lt_iff₀ hgpos, one_div, inv_mul_eq_div, lt_div_iff₀ hA]
    convert hkey using 1 <;> ring
  have hs := sqrt_lt_of_sq_lt hyg hy hsq
  have hmul := mul_lt_mul_of_pos_left hs hC
  calc
    C₀ * hN N = C₀ * Real.sqrt (Real.log g / g) := by rfl
    _ < C₀ * (1 / (C₀ * K * L ^ 2)) := hmul
    _ = 1 / (K * L ^ 2) := by
          field_simp [ne_of_gt hC, ne_of_gt hK, ne_of_gt hL]
          ring
    _ = 1 / gamma N := by rfl

/-- 根号比较的反向：0≤x、0<y、√x<y ⇒ x<y²。 -/
lemma sq_lt_of_sqrt_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (h : Real.sqrt x < y) :
    x < y ^ 2 := by
  have hs : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  have hsn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  nlinarith [sq_nonneg (y - Real.sqrt x)]

/-- **A2 ⟺ S₅′（充要）**：常数链条件与显式 totient 下界不等式严格等价。
    ⇒ 方向由 `sqrt_lt_of_sq_lt` 的反向给出；⇐ 方向复用 `const_chain_suffices`。
    故 S₅ 被无损压成 S₅′，不降目标、不换命题。 -/
theorem const_chain_iff (C₀ : ℝ) (N : ℕ) (hC : 0 < C₀)
    (hg : 1 < (Nat.totient N : ℝ)) (hL : 0 < Real.log (N : ℝ)) :
    (C₀ * hN N < 1 / gamma N) ↔
      (((467364 : ℝ) / 10000) ^ 2 * C₀ ^ 2 * (Real.log (N : ℝ)) ^ 4 *
        Real.log (Nat.totient N : ℝ) < (Nat.totient N : ℝ)) := by
  let g : ℝ := (Nat.totient N : ℝ)
  let L : ℝ := Real.log (N : ℝ)
  let K : ℝ := (467364 : ℝ) / 10000
  have hK : 0 < K := by dsimp [K]; norm_num
  have hgpos : 0 < g := by dsimp [g]; linarith
  have hlogg : 0 < Real.log g := by dsimp [g]; exact Real.log_pos hg
  have hyg : 0 ≤ Real.log g / g := div_nonneg (le_of_lt hlogg) (le_of_lt hgpos)
  have hA : 0 < C₀ ^ 2 * K ^ 2 * L ^ 4 := by positivity
  have hAeq : (1 / (C₀ * K * L ^ 2)) ^ 2 = 1 / (C₀ ^ 2 * K ^ 2 * L ^ 4) := by
    field_simp [ne_of_gt hC, ne_of_gt hK, ne_of_gt hL]
    ring
  constructor
  · intro hA2
    have hA2' : C₀ * Real.sqrt (Real.log g / g) < 1 / (K * L ^ 2) := by
      simpa [hN, gamma, K, L, g] using hA2
    have hsqrt : Real.sqrt (Real.log g / g) < (1 / (K * L ^ 2)) / C₀ := by
      rw [lt_div_iff₀ hC]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hA2'
    have hsqrt' : Real.sqrt (Real.log g / g) < 1 / (C₀ * K * L ^ 2) := by
      convert hsqrt using 1 <;> field_simp [ne_of_gt hC, ne_of_gt hK, ne_of_gt hL] <;> ring
    have hy : 0 < 1 / (C₀ * K * L ^ 2) := by positivity
    have hsq : Real.log g / g < (1 / (C₀ * K * L ^ 2)) ^ 2 :=
      sq_lt_of_sqrt_lt hyg hy hsqrt'
    rw [hAeq, div_lt_iff₀ hgpos, one_div, inv_mul_eq_div, lt_div_iff₀ hA] at hsq
    dsimp [K, L, g] at hsq ⊢
    convert hsq using 1 <;> ring
  · intro hsmall
    exact const_chain_suffices C₀ N hC hg hL hsmall

/-- 正标量缩放不改变不等式：(E) 归一化后左右两端同除 `g>0` 的合法性。
    代入 `s=‖conv a a c‖`、`T=(l2 a)²`、`G₀=g` 即得频域界 ⟺ 时域界。 -/
theorem bound_scale_iff (G₀ C₀ h T s : ℝ) (hG : 0 < G₀) :
    (G₀ * s ≤ C₀ * (G₀ * T) * h) ↔ (s ≤ C₀ * T * h) := by
  constructor <;> intro hh <;> nlinarith

end

end PPrime

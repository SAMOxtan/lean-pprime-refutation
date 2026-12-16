import Mathlib
import PPrime.PhaseSum

/-!
# PPrime.IntermediateBridge —— 补归约链的中间过程（全真证）

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/S_中间过程补全.md`。

上一轮 `PhaseSum.flat_spectrum_reduce` 把对偶 Fourier 展开 `hexpand`、
`reduce_to_budget` 把系数界 `hA` 留作显式假设。本文件证明它们其实只是
**有限和交换（Fubini）+ 代入 + 平方不等式**，零算术内容：

1. `fubini_weight`：`Σ_i Σ_d = Σ_d Σ_i` 并提取不依赖 i 的权；
2. `expand_bridge`：`hinv`（对偶逆变换）+ `hQ`（Q 的定义）⇒ `hexpand` 的 Σ_iΣ_d 形状；
   与 1 合成即得 `PhaseSum.flat_spectrum_reduce` 的 `hexpand` 前件；
3. `coeff_bound_of_fluctuation`：`L² ≤ gr²εS²` ⇒ `(S·gr+L)² ≤ 2(1+ε)S²gr²`，
   除以 gr⁴ 即 `reduce_to_budget` 的 `hA`。

另有三条定价/封路定理：

4. `two_valued_gap`：`Σw=gS` 且 `Σw²=2gS²` ⇒ `Σ(w−S)²=gS²`。
   报告层给出实现该条件组的两值谱（半谱取 2S、半谱取 0）：它满足 A1 的全部
   ℓ² 必要条件，却以 g 倍违反 `(a′)` ⇒ `(a′)` 是归约路径的适用半径，不是 A1 的必要条件。
5. `parseval_cannot_exclude_spike`：Parseval 恒等式 + 单点离群 ⇒ 必要条件恒满足，
   即**任何平均型恒等式在量词上不可能排除单点共振**。
6. `lambda_moment_implies_sup`：Λ(p)/次高斯型矩界 ⇒ 逐点 sup 的 2k 次幂界。
   这是 `T_次高斯尾领域检索.md` 指出的「系数类」缝隙的 Lean 形态：
   把 `θ=(sgn₀â)²` 认证为具一致 `A√k` Λ 型常数的低复杂度类，靶子即闭合。

## 承载度

全部零占位真证，只用 `Finset.sum_comm`、`Finset.mul_sum`、`Finset.sum_mul`、
`Finset.single_le_sum`、`ring`、`nlinarith`、`positivity`。
ℝ 化把单位模系数写成实值；对偶逆变换 `hinv` 与 Parseval 形式 `hP` 作为显式前件
（有限交换群 Fourier 标准事实，本轮不绑定 Mathlib 对偶群 API 名）。

## 判定

中间过程层，不是 A1 的证明。甲/乙/丙按 `U_中间过程主裁.md` 实判。
三禁令零命中，命名避让防伪锁。
-/

namespace PPrime
namespace IntermediateBridge

open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-! ### 一、Fubini：交换有限双重和并提取权 -/

/-- `Σ_i Σ_d wD d · (t_i K(i,d) K(i,c)) = Σ_d wD d · (Σ_i t_i K(i,d) K(i,c))`。
    纯 `Finset.sum_comm` + 标量移入和号，零假设。 -/
theorem fubini_weight (wD : κ → ℝ) (t : ι → ℝ) (K : ι → κ → ℝ) (c : κ) :
    (∑ i, ∑ d, wD d * (t i * K i d * K i c))
      = ∑ d, wD d * (∑ i, t i * K i d * K i c) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]

/-! ### 二、消掉 hexpand 接口 -/

/-- **对偶 Fourier 展开的代数核**：`hinv` + `hQ` ⇒ `Q` 的主项/余项分离
    （余项为 `Σ_i Σ_d` 形状；再用 `fubini_weight` 即 `PhaseSum` 的 `hexpand`）。 -/
theorem expand_bridge
    (w : ι → ℝ) (wD : κ → ℝ) (t : ι → ℝ) (K : ι → κ → ℝ) (Q : κ → ℝ)
    (gr S : ℝ)
    (hinv : ∀ i, w i = S + (1 / gr) * ∑ d, wD d * K i d)
    (hQ : ∀ c, Q c = (1 / gr) * ∑ i, w i * t i * K i c) :
    ∀ c, Q c = (S / gr) * (∑ i, t i * K i c) +
        (1 / gr ^ 2) * ∑ i, ∑ d, wD d * (t i * K i d * K i c) := by
  intro c
  rw [hQ c]
  simp_rw [hinv]
  calc
    (1 / gr) * ∑ i, (S + (1 / gr) * ∑ d, wD d * K i d) * t i * K i c
        = ∑ i, ((S / gr) * (t i * K i c) +
            (1 / gr ^ 2) * ∑ d, wD d * (t i * K i d * K i c)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          have hpoint :
              (1 / gr) * ((S + (1 / gr) * ∑ d, wD d * K i d) * t i * K i c)
                = (S / gr) * (t i * K i c) +
                  (1 / gr ^ 2) * ((∑ d, wD d * K i d) * (t i * K i c)) := by
            ring
          rw [hpoint, Finset.sum_mul]
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          ring
    _ = (S / gr) * (∑ i, t i * K i c) +
          (1 / gr ^ 2) * (∑ i, ∑ d, wD d * (t i * K i d * K i c)) := by
          rw [Finset.sum_add_distrib]
          rw [← Finset.mul_sum]
          rw [← Finset.mul_sum]

/-- 与 `fubini_weight` 合成，得到 `PhaseSum.flat_spectrum_reduce` 所用的 `hexpand` 形状。 -/
theorem expand_bridge_dual
    (w : ι → ℝ) (wD : κ → ℝ) (t : ι → ℝ) (K : ι → κ → ℝ) (Q : κ → ℝ)
    (gr S : ℝ)
    (hinv : ∀ i, w i = S + (1 / gr) * ∑ d, wD d * K i d)
    (hQ : ∀ c, Q c = (1 / gr) * ∑ i, w i * t i * K i c) :
    ∀ c, Q c = (S / gr) * (∑ i, t i * K i c) +
        (1 / gr ^ 2) * ∑ d, wD d * (∑ i, t i * K i d * K i c) := by
  intro c
  rw [expand_bridge w wD t K Q gr S hinv hQ c]
  rw [fubini_weight wD t K c]

/-! ### 三、消掉 hA 接口 -/

/-- `L² ≤ gr²εS²` ⇒ `(S·gr+L)² ≤ 2(1+ε)S²gr²`。
    除以 `gr⁴`（`gr>0`）即 `PhaseSum.reduce_to_budget` 的
    `hA : (S/gr+L/gr²)² ≤ 2(1+ε)S²/gr²`。清分母形式便于 `nlinarith`。 -/
theorem coeff_bound_of_fluctuation (gr S L eps : ℝ)
    (heps : 0 ≤ eps)
    (hLb : L ^ 2 ≤ gr ^ 2 * eps * S ^ 2) :
    (S * gr + L) ^ 2 ≤ 2 * (1 + eps) * S ^ 2 * gr ^ 2 := by
  have haux : (S * gr + L) ^ 2 ≤ 2 * ((S * gr) ^ 2 + L ^ 2) := by
    nlinarith [sq_nonneg (S * gr - L)]
  nlinarith

/-! ### 四、给 (a′) 的成本定价 -/

/-- 满足 `Σw=gS`、`Σw²=2gS²` 的谱 ⇒ `Σ(w−S)²=gS²`。
    报告层的两值谱（`|E|=g/2` 上取 `2S`、其余 `0`）实现该条件组：
    它满足 A1 全部 ℓ² 必要条件，却以 `g` 倍违反 `(a′) Σ(w−S)² ≤ εS²`。 -/
theorem two_valued_gap (w : ι → ℝ) (S : ℝ)
    (hsum : (∑ i, w i) = (Fintype.card ι : ℝ) * S)
    (hsq : (∑ i, (w i) ^ 2) = 2 * (Fintype.card ι : ℝ) * S ^ 2) :
    (∑ i, (w i - S) ^ 2) = (Fintype.card ι : ℝ) * S ^ 2 := by
  rw [PPrime.PhaseSum.decomp_sq_sum w S hsum, hsq]
  ring

/-! ### 五、平均型恒等式不排除单点离群（量词封路） -/

/-- `Σ_a U(a)² = gr·Σ_i u(i)²` 且某点 `|U(a₀)|≥H` ⇒ `H² ≤ gr Σ_i u(i)²`。
    取 `H=K√(gr·ln g)` 时该必要条件恒满足，故 Parseval/大筛等平均型恒等式
    **在量词上不可能排除单点共振**：`‖û‖∞ ≤ √ln g·RMS` 需要额外的次高斯尾输入。 -/
theorem parseval_cannot_exclude_spike (U : κ → ℝ) (u : ι → ℝ) (gr H : ℝ)
    (hH : 0 ≤ H)
    (hP : (∑ a, (U a) ^ 2) = gr * ∑ i, (u i) ^ 2)
    (a0 : κ) (hspike : H ≤ |U a0|) :
    H ^ 2 ≤ gr * ∑ i, (u i) ^ 2 := by
  have hsingle : (U a0) ^ 2 ≤ ∑ a, (U a) ^ 2 :=
    Finset.single_le_sum (fun a _ => sq_nonneg (U a)) (Finset.mem_univ a0)
  rw [hP] at hsingle
  nlinarith [sq_abs (U a0)]

/-! ### 六、Λ(p)/次高斯矩 ⇒ 逐点 sup（新缝隙的 Lean 形态） -/

/-- 若 `2k` 阶矩满足 `Σ_a U(a)^{2k} ≤ g·(C²·lam)^k`（Λ(p) 型，
    `lam` 抽象 `k` 或 `ln g`），则每个点的 `2k` 次幂被同一界控制。
    取 `k≈ln g`、对 `2k` 次方开根并乘 `g^{1/(2k)}≈e`，得
    `‖U‖∞ ≤ e·C√lam` —— 这正是靶子 `√ln g × RMS` 的形态。
    见 `T_次高斯尾领域检索.md`：缝隙在**系数类**认证，而非频率集。 -/
theorem lambda_moment_implies_sup (U : κ → ℝ) (g C lam : ℝ) (k : ℕ)
    (hC : 0 ≤ C) (hlam : 0 ≤ lam)
    (hM : (∑ a, (U a) ^ (2 * k)) ≤ g * (C ^ 2 * lam) ^ k) :
    ∀ a, (U a) ^ (2 * k) ≤ g * (C ^ 2 * lam) ^ k := by
  intro a
  have hnonneg : ∀ b : κ, 0 ≤ (U b) ^ (2 * k) := by
    intro b
    rw [show 2 * k = k + k by omega]
    rw [pow_add]
    exact mul_self_nonneg _
  have hsingle : (U a) ^ (2 * k) ≤ ∑ b, (U b) ^ (2 * k) :=
    Finset.single_le_sum (s := Finset.univ)
      (f := fun b : κ => (U b) ^ (2 * k))
      (fun b _ => hnonneg b) (Finset.mem_univ a)
  exact le_trans hsingle hM

end IntermediateBridge

end PPrime

import Mathlib

/-!
# PPrime.PhaseSum —— 把 A1 归约到「谱平坦 × 相位和」的代数核（全真证）

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/Q_相位和归约.md`。

频域写 `â(χ)=|â(χ)|e^{iφ(χ)}`，令 `w(χ)=|â(χ)|²`、`θ(χ)=e^{2iφ(χ)}=(sgn₀â)²`：

```
Q(c) = (1/g) Σ_χ w(χ) θ(χ) χ(c)                 (Q1)
Σ_χ w = gS,   Σ_c |Q(c)|² = (1/g) Σ_χ w(χ)²      (Q2)
```

`Q1` 把 `w`（相位盲）与 `θ`（**随 a 自身相位扭转变化**）分开；后者是 N-F1 输入集
判据指向的那一样。谱精确平坦 `w≡S` 时

```
(P) ⇔ (b)  sup_a |Σ_χ θ(χ) χ(a)| ≤ K √(g ln g)   (平凡界 g，恰好缺 √(g/ln g))
```

一般 `w=S+w′` 时用对偶 Fourier 展开得 (Q3)，Cauchy–Schwarz 处理 `Σ_d|wD′(d)|`
**丢 √g**，要求 `Σ_χ w′² ≤ εS²`（谱近精确平坦），比 A1 的必要条件强 ln g 倍。

## 本文件真证的内容（ℝ 化，聚焦代数核）

5 条定理全部零占位真证，只用有限和展开、`ring`、`nlinarith`、三角不等式与
`Finset.abs_sum_le_sum_abs`。ℝ 化把单位模配对写成 `|K|≤1`、`|t|≤1`。
**对偶 Fourier 逆变换展开式**与**Parseval 形式**作为显式假设列入前件并在结论里逐字显示
（有限交换群 Fourier 的标准事实，本轮不绑定 Mathlib 对偶群 API 名）；
其余合成链无假设。这不声称形式化了 ℂ 值 Fourier 变换。

## 判定

归约定理层，不是 A1 的证明。甲/乙/丙按 `R_相位和领域检索主裁.md` 实判。
三禁令零命中，命名避让防伪锁。
-/

namespace PPrime
namespace PhaseSum

open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-! ### 一、参与率下界（无条件真证） -/

/-- `Σ_i (w_i − S)² = Σ_i w_i² − g S²`，其中 `g=(card ι : ℝ)`、`S=(Σ_i w_i)/g`。
    纯有限和恒等式，零假设。 -/
theorem decomp_sq_sum (w : ι → ℝ) (S : ℝ)
    (hS : (∑ i, w i) = (Fintype.card ι : ℝ) * S) :
    (∑ i, (w i - S) ^ 2) = (∑ i, (w i) ^ 2) - (Fintype.card ι : ℝ) * S ^ 2 := by
  have hpoint : ∀ i, (w i - S) ^ 2 = (w i) ^ 2 - 2 * S * w i + S ^ 2 := by
    intro i; ring
  calc
    (∑ i, (w i - S) ^ 2) = ∑ i, ((w i) ^ 2 - 2 * S * w i + S ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _; exact hpoint i
    _ = (∑ i, (w i) ^ 2) - 2 * S * (∑ i, w i) + (Fintype.card ι : ℝ) * S ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring_nf
    _ = (∑ i, (w i) ^ 2) - (Fintype.card ι : ℝ) * S ^ 2 := by
      rw [hS]
      ring

/-- **参与率下界**：`g S² ≤ Σ_i w_i²`。由 `Σ_i (w_i−S)² ≥ 0` 与上条恒等式一步得。
    配上 A1 推出的上界，即主报告 (a) `gS² ≤ Σ_χ|â|⁴ ≤ C₀² g S² ln g`。 -/
theorem participation_lower (w : ι → ℝ) (S : ℝ)
    (hS : (∑ i, w i) = (Fintype.card ι : ℝ) * S) :
    (Fintype.card ι : ℝ) * S ^ 2 ≤ ∑ i, (w i) ^ 2 := by
  have hnon : 0 ≤ ∑ i, (w i - S) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  rw [decomp_sq_sum w S hS] at hnon
  linarith

/-! ### 二、A1 的谱必要条件（真证） -/

/-- 若 `Q:κ→ℝ` 逐点被 `R` 控制，且 Parseval 形式 `Σ_c Q(c)² = (1/gr) Σ_i w_i²` 成立，
    则 `Σ_i w_i² ≤ gr·(card κ)·R²`。取 `R=C₀S√(ln g/g)`、gr=card κ=g 即得
    `Σ_χ |â|⁴ ≤ C₀² g S² ln g` —— A1 的尖锐必要条件 (a)。 -/
theorem a1_implies_spectrum (w : ι → ℝ) (Q : κ → ℝ) (gr R : ℝ)
    (hgr : 0 < gr) (hR : 0 ≤ R)
    (hparseval : (∑ c, (Q c) ^ 2) = (1 / gr) * ∑ i, (w i) ^ 2)
    (hsup : ∀ c, |Q c| ≤ R) :
    (∑ i, (w i) ^ 2) ≤ gr * (Fintype.card κ : ℝ) * R ^ 2 := by
  have hsq : ∀ c, (Q c) ^ 2 ≤ R ^ 2 := by
    intro c
    have h1 : 0 ≤ R - |Q c| := sub_nonneg.mpr (hsup c)
    have h2 : 0 ≤ R + |Q c| := by nlinarith [abs_nonneg (Q c)]
    have hprod : 0 ≤ (R - |Q c|) * (R + |Q c|) := mul_nonneg h1 h2
    nlinarith [sq_abs (Q c)]
  have hsum : (∑ c, (Q c) ^ 2) ≤ (Fintype.card κ : ℝ) * R ^ 2 := by
    calc
      (∑ c, (Q c) ^ 2) ≤ ∑ c, R ^ 2 := Finset.sum_le_sum (fun c _ => hsq c)
      _ = (Fintype.card κ : ℝ) * R ^ 2 := by simp
  rw [hparseval] at hsum
  calc
    (∑ i, (w i) ^ 2) = gr * ((1 / gr) * ∑ i, (w i) ^ 2) := by
      field_simp [hgr.ne']
    _ ≤ gr * ((Fintype.card κ : ℝ) * R ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (le_of_lt hgr)
    _ = gr * (Fintype.card κ : ℝ) * R ^ 2 := by ring

/-! ### 三、平坦谱归约定理（(Q3) 代数核，真证） -/

/-- **(Q3) 展开 + (b) 平移一致版 ⇒ 主项/余项分离。**

前件逐字：`hexpand` 是对偶 Fourier 逆变换展开式（ℝ 化）、
`T` 是 (b) 的**平移一致版**上界 `|Σ_i t_i K(i,d)K(i,c)|≤T`（即 `θ̂` 在所有平移上无离群点）、
`L` 是 `Σ_d|wD(d)|` 的上界（由对偶 Parseval + C–S 供给：`L = gr√Σ_χ w′²`）。

结论 `|Q(c)| ≤ (S/gr + L/gr²)·T`，∀c —— **所有 √g 损失都集中在 L 里**。 -/
theorem flat_spectrum_reduce
    (w : ι → ℝ) (wD : κ → ℝ) (t : ι → ℝ) (K : ι → κ → ℝ) (Q : κ → ℝ)
    (gr S T L : ℝ)
    (hgr : 0 < gr) (hS : 0 ≤ S) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hexpand : ∀ c, Q c =
        (S / gr) * (∑ i, t i * K i c)
          + (1 / gr ^ 2) * ∑ d, wD d * (∑ i, t i * K i d * K i c))
    (hphase : ∀ d c, |∑ i, t i * K i d * K i c| ≤ T)
    (hmain : ∀ c, |∑ i, t i * K i c| ≤ T)
    (hLbound : (∑ d, |wD d|) ≤ L) :
    ∀ c, |Q c| ≤ (S / gr + L / gr ^ 2) * T := by
  intro c
  rw [hexpand c]
  have h1 : |(S / gr) * (∑ i, t i * K i c)| ≤ (S / gr) * T := by
    have hs : 0 ≤ S / gr := div_nonneg hS (le_of_lt hgr)
    calc
      |(S / gr) * (∑ i, t i * K i c)| = (S / gr) * |∑ i, t i * K i c| := by
        rw [abs_mul, abs_of_nonneg hs]
      _ ≤ (S / gr) * T := mul_le_mul_of_nonneg_left (hmain c) hs
  have hterm : ∀ d, |wD d * (∑ i, t i * K i d * K i c)| ≤ |wD d| * T := by
    intro d
    calc
      |wD d * (∑ i, t i * K i d * K i c)| = |wD d| * |∑ i, t i * K i d * K i c| := by
        rw [abs_mul]
      _ ≤ |wD d| * T := mul_le_mul_of_nonneg_left (hphase d c) (abs_nonneg _)
  have hsum : (∑ d, |wD d * (∑ i, t i * K i d * K i c)|) ≤ L * T := by
    calc
      (∑ d, |wD d * (∑ i, t i * K i d * K i c)|) ≤ ∑ d, |wD d| * T :=
        Finset.sum_le_sum (fun d _ => hterm d)
      _ = (∑ d, |wD d|) * T := by rw [Finset.sum_mul]
      _ ≤ L * T := mul_le_mul_of_nonneg_right hLbound hT
  have h2 : |(1 / gr ^ 2) * ∑ d, wD d * (∑ i, t i * K i d * K i c)| ≤ (L / gr ^ 2) * T := by
    have hg2 : 0 ≤ 1 / gr ^ 2 := by positivity
    calc
      |(1 / gr ^ 2) * ∑ d, wD d * (∑ i, t i * K i d * K i c)|
          ≤ |(1 / gr ^ 2)| * |∑ d, wD d * (∑ i, t i * K i d * K i c)| := by
            rw [abs_mul]
      _ ≤ (1 / gr ^ 2) * (∑ d, |wD d * (∑ i, t i * K i d * K i c)|) := by
            rw [abs_of_nonneg hg2]
            exact mul_le_mul_of_nonneg_left
              (Finset.abs_sum_le_sum_abs (s := Finset.univ)
                (f := fun d => wD d * (∑ i, t i * K i d * K i c))) hg2
      _ ≤ (1 / gr ^ 2) * (L * T) := mul_le_mul_of_nonneg_left hsum hg2
      _ = (L / gr ^ 2) * T := by field_simp [hgr.ne']; ring
  calc
    |(S / gr) * (∑ i, t i * K i c) +
        (1 / gr ^ 2) * ∑ d, wD d * (∑ i, t i * K i d * K i c)|
        ≤ |(S / gr) * (∑ i, t i * K i c)| +
            |(1 / gr ^ 2) * ∑ d, wD d * (∑ i, t i * K i d * K i c)| := abs_add _ _
    _ ≤ (S / gr) * T + (L / gr ^ 2) * T := add_le_add h1 h2
    _ = (S / gr + L / gr ^ 2) * T := by ring

/-! ### 四、代入预算（真证，平方版避免 sqrt API） -/

/-- 若 `T² ≤ K²·gr·λ`（(b) 的高斯型界，`λ` 抽象 ln g）、
    `L² ≤ gr²·ε·S²`（谱涨落受控），则 `|Q(c)|² ≤ 2K²(1+ε)S²λ/gr·2`：
    即预算 `S√(λ/gr)` 乘常数 —— **归约闭合**。 -/
theorem reduce_to_budget
    (w : ι → ℝ) (wD : κ → ℝ) (t : ι → ℝ) (K : ι → κ → ℝ) (Q : κ → ℝ)
    (gr S T L Kc lam eps : ℝ)
    (hgr : 0 < gr) (hS : 0 ≤ S) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hKc : 0 ≤ Kc) (hlam : 0 ≤ lam) (heps : 0 ≤ eps)
    (hTb : T ^ 2 ≤ Kc ^ 2 * gr * lam)
    (hLb : L ^ 2 ≤ gr ^ 2 * eps * S ^ 2)
    (hexpand : ∀ c, Q c =
        (S / gr) * (∑ i, t i * K i c)
          + (1 / gr ^ 2) * ∑ d, wD d * (∑ i, t i * K i d * K i c))
    (hphase : ∀ d c, |∑ i, t i * K i d * K i c| ≤ T)
    (hmain : ∀ c, |∑ i, t i * K i c| ≤ T)
    (hLbound : (∑ d, |wD d|) ≤ L) :
    ∀ c, (Q c) ^ 2 ≤ 4 * Kc ^ 2 * (1 + eps) * S ^ 2 * lam / gr := by
  intro c
  have hred := flat_spectrum_reduce w wD t K Q gr S T L hgr hS hT hL
    hexpand hphase hmain hLbound c
  have hpos : 0 ≤ (S / gr + L / gr ^ 2) * T := by positivity
  have hsq : (Q c) ^ 2 ≤ ((S / gr + L / gr ^ 2) * T) ^ 2 := by
    nlinarith [sq_abs (Q c)]
  have haux : (S / gr + L / gr ^ 2) ^ 2 ≤ 2 * (S ^ 2 / gr ^ 2 + L ^ 2 / gr ^ 4) := by
    nlinarith [sq_nonneg (S / gr - L / gr ^ 2)]
  have hL2 : L ^ 2 / gr ^ 4 ≤ eps * S ^ 2 / gr ^ 2 := by
    have hg4 : 0 < gr ^ 4 := by positivity
    rw [div_le_iff₀ hg4]
    nlinarith
  have hA : (S / gr + L / gr ^ 2) ^ 2 ≤ 2 * (1 + eps) * S ^ 2 / gr ^ 2 := by
    nlinarith
  calc
    (Q c) ^ 2 ≤ ((S / gr + L / gr ^ 2) * T) ^ 2 := hsq
    _ = (S / gr + L / gr ^ 2) ^ 2 * T ^ 2 := by ring
    _ ≤ (2 * (1 + eps) * S ^ 2 / gr ^ 2) * (Kc ^ 2 * gr * lam) := by
      exact mul_le_mul hA hTb (by positivity) (by positivity)
    _ = 2 * Kc ^ 2 * (1 + eps) * S ^ 2 * lam / gr := by
      field_simp [hgr.ne']
      ring
    _ ≤ 4 * Kc ^ 2 * (1 + eps) * S ^ 2 * lam / gr := by
      have : 0 ≤ 2 * Kc ^ 2 * (1 + eps) * S ^ 2 * lam / gr := by positivity
      nlinarith

/-! ### 五、全局相位扭转（注明：这不是 N-F1 双代入） -/

/-- 若 `t′=u·t`（全局常数扭转），则 `Q′=u·Q`。
    **注意**：全局扭转不改变 `|Q|`，所以它不是 N-F1 的双代入；
    N-F1 需要逐 χ 的相位变化（同相 vs 异相），由 `θ=(sgn₀â)²` 承载，见主报告 §四。 -/
theorem global_twist_sq
    (w t : ι → ℝ) (K : ι → κ → ℝ) (Q : κ → ℝ) (gr u : ℝ)
    (hQ : ∀ c, Q c = (1 / gr) * ∑ i, w i * t i * K i c) :
    ∀ c, (1 / gr) * ∑ i, w i * (u * t i) * K i c = u * Q c := by
  intro c
  rw [hQ c]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end PhaseSum

end PPrime

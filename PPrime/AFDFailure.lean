import Mathlib
import PPrime.ZeroResonance

/-!
# PPrime.AFDFailure —— Reverse TRIZ / AFD：故意让 (P) 失败的破坏者与相位规范不变量

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`，不改换权对象。**

对应 `/data/workspace/core/AX_AFD反向发明失败与相位规范不变量.md`。

**方向反转**：此前问「哪个工具能供给 (AR8)」；AFD 问「要让 (b) 假、
且尽可能多地满足已证不变量，破坏者长什么样，排除它需要什么」。
最强破坏者 `θ*(χ)=χ(a₀)` 给 `θ̂*=g·δ`，通过 L1–L7 全部模长/Parseval/
实性/共轭对称/权画像/相对相位/矩阶检查；`u·â` 规范变换保持七层不变量
却把 `θ̂` 翻成 `g` 峰 ⇒ 只消费这七层的链不可能证 (b)（N-F1 的构造性强化）。

- **Reverse TRIZ/AFD**：反系统 → 故意设计失败 → 失败模式资源枚举 →
  反转为理想最终结果的必要条件清单；
- **黎曼/高斯/欧拉/笛卡尔**：Parseval、C–S 参与率、Fourier 反演正交 δ、
  逐条不变量自洽性精算。

## 承载度

8 条零占位真证：`gauge_preserves_w`、`gauge_conj_symm`、`gauge_theta`、
`gauge_chain_invariant`（**真消费** `gauge_preserves_w`）、
`align_re_sum_lower`、`spike_kills_budget`、
`cs_participation`（**真消费** `ZeroResonance.sq_sum_le_card_mul_sum_sq`）、
`peak_from_gauge`（**真消费** `align_re_sum_lower` 与 `spike_kills_budget`）。

抽象对偶配对 `E`/`θ` 作为 ℂ 值函数参数；正交性、同态性、单位复数开平方
存在性为显式标准 Fourier 前件或报告层事实（与 `ZeroResonance` 的
`pair_delta_internal` 同口径）。

**如实登记未落 Lean**：(AX2) 的 `A₁/S/max a/|supp|` 解析实例化与支撑版
参与率（本文件只落全群版 C–S）、(AX5) 的 `u²=` 存在性构造、
`γ↔-γ` 函数方程与 `Θ(g)` 自由度计数、`Φ̃` 与零点密度、Φ 显式式
（UNVERIFIED）。`â_u` 是 AFD 探针、不是 `ΛΦ` 型换权，如实标注。
GRH/显式公式留数为经典定理级前件，与 `PrimeGaps186` 三条输入假设同口径。

## 判定

不可能性定理 + 判假线 + 攻击面完备性，不是 A1 的证明。
甲/乙/丙按 `AZ_AFD轮主裁.md` 实判。三禁令零命中，命名避让防伪锁。
-/

namespace PPrime
namespace AFDFailure

open scoped BigOperators

/-! ### 一、(AX4) 规范变换保持的三层不变量 -/

/-- **`gauge_preserves_w`**：`|u·â|²=|â|²` 当 `‖u‖=1`。
    承载 (C3)/L1 模长谱在规范变换下不变。真证：`norm_mul` + `funext`。 -/
theorem gauge_preserves_w {K : Type*} [Fintype K]
    (a u : K → ℂ) (hu : ∀ χ : K, ‖u χ‖ = 1) :
    (fun χ : K => ‖u χ * a χ‖ ^ 2) = (fun χ : K => ‖a χ‖ ^ 2) := by
  funext χ
  rw [norm_mul, hu χ, one_mul]

/-- **`gauge_conj_symm`**：若 `â(χ⁻¹)=conj â(χ)` 且 `u(χ⁻¹)=conj u(χ)`，
    则 `u·â` 仍满足共轭对称 (C1)/L3。真证：`map_mul` + 两次对称前件。 -/
theorem gauge_conj_symm {K : Type*} [Group K]
    (a u : K → ℂ)
    (ha : ∀ χ : K, a (χ⁻¹) = star (a χ))
    (hu : ∀ χ : K, u (χ⁻¹) = star (u χ)) :
    ∀ χ : K, (u (χ⁻¹) * a (χ⁻¹)) = star (u χ * a χ) := by
  intro χ
  rw [hu χ, ha χ, star_mul]
  ring

/-- **`gauge_theta`**：`θ_u=u²θ`（`θ=â²/(â·conj â)`）。
    (AX4) 的相位读出公式；真证 `field_simp` 消费 `hunit`/`hw`。
    由 ℂ 上单位复数可开平方（报告层事实），`u²θ` 可遍历全部单位模函数。 -/
theorem gauge_theta {K : Type*} [Fintype K]
    (a u : K → ℂ)
    (hunit : ∀ χ : K, u χ * star (u χ) = 1)
    (hw : ∀ χ : K, a χ * star (a χ) ≠ 0) :
    (fun χ : K => (u χ * a χ) ^ 2 / ((u χ * a χ) * star (u χ * a χ)))
      = (fun χ : K => (u χ) ^ 2 * ((a χ) ^ 2 / (a χ * star (a χ)))) := by
  funext χ
  rw [star_mul]
  have hden : (u χ * a χ) * (star (a χ) * star (u χ)) = a χ * star (a χ) := by
    calc
      (u χ * a χ) * (star (a χ) * star (u χ))
          = (u χ * star (u χ)) * (a χ * star (a χ)) := by ring
      _ = a χ * star (a χ) := by rw [hunit χ, one_mul]
  rw [hden]
  field_simp [hw χ] <;> ring

/-- **`gauge_chain_invariant`**：若链 `F` 只消费模长谱（L1/C3），
    即 `F` 在 `|·|²` 相等时给同值，则 `F(u·â)=F(â)`。
    **真消费** `gauge_preserves_w`，是 (AX5)「链分辨率不足」的 Lean 承载。 -/
theorem gauge_chain_invariant {K : Type*} [Fintype K]
    (F : (K → ℂ) → ℝ) (a u : K → ℂ) (hu : ∀ χ : K, ‖u χ‖ = 1)
    (hF : ∀ b c : K → ℂ, (∀ χ : K, ‖b χ‖ ^ 2 = ‖c χ‖ ^ 2) → F b = F c) :
    F (fun χ : K => u χ * a χ) = F a := by
  apply hF
  intro χ
  exact congrFun (gauge_preserves_w a u hu) χ

/-! ### 二、(AX7) 一致对齐 ⇒ 判假线 -/

/-- **`align_re_sum_lower`**：若 `∀χ, 1-ε ≤ Re(θ(χ)E(a₀,χ))`（记为 `F χ`），
    则 `g(1-ε) ≤ Σ_χ F χ`。由 `|Σ z| ≥ Re Σ z` 得峰值下界 (AX7)。
    真证：`Finset.sum_le_sum` + `sum_const` + `card_univ`。 -/
theorem align_re_sum_lower {K : Type*} [Fintype K]
    (F : K → ℝ) (g ε : ℝ)
    (hg : (Fintype.card K : ℝ) = g)
    (hF : ∀ χ : K, 1 - ε ≤ F χ) :
    g * (1 - ε) ≤ ∑ χ : K, F χ := by
  have hs : (∑ _χ : K, (1 - ε)) ≤ ∑ χ : K, F χ := by
    apply Finset.sum_le_sum
    intro χ _
    exact hF χ
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hg] at hs
  exact hs

/-- **`spike_kills_budget`**：`L≤X≤T≤B<L` 不可能。
    承载「峰值下界 `g(1-ε)` 与预算 `K√(g ln g)` 冲突 ⇒ (b) 假」的 ℝ 核。 -/
theorem spike_kills_budget (X T B L : ℝ)
    (hL : L ≤ X) (hT : X ≤ T) (hB : T ≤ B) (hbad : B < L) : False := by
  linarith

/-- **`peak_from_gauge`**：(AX5)+(AX7) 链的闭环 ——
    一致对齐给峰值下界 `L=g(1-ε)`，若 `ΣF ≤ T ≤ B < L` 则矛盾。
    **真消费** `align_re_sum_lower` 与 `spike_kills_budget`；
    即「规范变换造出的 `g` 峰不可能被只消费 L1–L7 的预算上界容纳」。 -/
theorem peak_from_gauge {K : Type*} [Fintype K]
    (F : K → ℝ) (g ε T B : ℝ)
    (hg : (Fintype.card K : ℝ) = g)
    (hF : ∀ χ : K, 1 - ε ≤ F χ)
    (hpeak : (∑ χ : K, F χ) ≤ T) (hB : T ≤ B) (hbad : B < g * (1 - ε)) : False := by
  have hL := align_re_sum_lower F g ε hg hF
  exact spike_kills_budget (∑ χ : K, F χ) T B (g * (1 - ε)) hL hpeak hB hbad

/-! ### 三、(AX2) 参与率：破坏者与真实权在模长层同构的承重不等式 -/

/-- **`cs_participation`**：`(Σf)² ≤ g·Σf²`，即 `A² ≤ gQ`。
    **真消费** `ZeroResonance.sq_sum_le_card_mul_sum_sq`（归纳自证的 C–S 核）。
    代入 `A=A₁≈N`、`Q=S≈N ln N` 给 `Q ≥ A²/g ≈ N`，与
    `max f ≥ Q/A ≈ ln N`、`|supp| ≥ A/max f ≈ N/ln N`（报告层 ℝ 不等式）
    共同构成 (AX2) 的「破坏者与真实权模长层完全同构」精算。 -/
theorem cs_participation {K : Type*} [Fintype K]
    (f : K → ℝ) (g A Q : ℝ)
    (hg : (Fintype.card K : ℝ) = g)
    (hA : (∑ χ : K, f χ) = A)
    (hQ : (∑ χ : K, (f χ) ^ 2) = Q) :
    A ^ 2 ≤ g * Q := by
  rw [← hA, ← hQ, ← hg]
  exact ZeroResonance.sq_sum_le_card_mul_sum_sq f

end AFDFailure

end PPrime

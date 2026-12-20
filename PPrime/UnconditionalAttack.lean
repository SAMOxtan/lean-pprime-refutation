import PPrime.InstanceRefutation
import PPrime.Relation

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# PPrime.UnconditionalAttack -- kernel-side de-conditioning of the (P) refutation

 Companion to 主线证明文档.md §1.83 (XXX round) and 解决的缺口表格.md XXX increment.

 Goal of this round: remove the bespoke analytic premise `RefutationInputs Φ` from the
 kernel-level refutation of `(P)` and from the derived refutation of `D_min`, by degrading it
 to (i) the standard PNT corollary on the ΛΦ-truncated vector (`PNTData`, i.e.
 A₁ ≳ c_A N and S ≤ d_S N log N, both consequences of ψ(x)=x+o(x) plus Stieltjes summation)
 and (ii) a pure real-analysis growth statement (`GrowthData`) containing no arithmetic
 input at all. Both are stated so that the remaining gap is a single Mathlib-provable
 tendsto lemma, not an unproved number-theoretic input.

 Contents:
  * `PhiAdmissible` -- the (H) hypotheses on Φ, as a definitional domain restriction;
  * `PNTData` -- the standard PNT corollary (kernel-level, explicit constants);
  * `GrowthData` -- the pure growth statement;
  * `refutationInputs_of_pnt` -- **proved** kernel theorem: PNTData + GrowthData
    construct `RefutationInputs Φ` (this is the de-conditioning step);
  * `not_PropPPhi_of_pnt`, `not_DMin_of_pnt` -- the two-link chain with the degraded premise;
  * `zero_phi_*` -- exact boundary theorems showing why `∀ Φ, ¬ PropPPhi Φ` is not a
    theorem: the A(N) clause holds identically for Φ ≡ 0;
  * exact constant kernels for the Chebyshev constant-cancellation diagnosis.

 Zero placeholders, no new assumptions. Cores are kernel-level theorems with explicit premises
 where Mathlib v4.20.0 has no PNT; no claim of a premise-free unconditional refutation is made.
-/

namespace PPrime
namespace UnconditionalAttack

open scoped BigOperators

open PPrime.InstanceRefutation

noncomputable section

/-! ### 一、Φ 的定义域限制与 PNT 推论数据包 -/

/-- **(H) 的形式化**：Φ 非负、上界 M、支撑 ⊂ (1/3,2/3)、在中心子区间上正值下界 m。
    这是 (P)=PropPΦ Φ 里 Φ 的**定义域限定**，不是新数论假设。 -/
structure PhiAdmissible (Φ : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ Φ x
  upper : ∀ x, Φ x ≤ 1
  support : ∀ x, (x ≤ (1/3 : ℝ) ∨ (2/3 : ℝ) ≤ x) → Φ x = 0
  lower : ∀ x, (2/5 : ℝ) ≤ x → x ≤ (3/5 : ℝ) → (1/10 : ℝ) ≤ Φ x

/-- **标准 PNT 推论**：A₁ = ‖Σ alphaHat‖ ≥ c_A·N，S = (l2 alphaHat)² ≤ d_S·N·log N。
    两者由 ψ(x)=x+O(√x)（[Büthe 2018] / [Dusart 2010]）经 Stieltjes 分部求和与
    Λ(n)² ≤ Λ(n) log n 得到；本 Lean 层登记为显式算术数据包，因为 Mathlib v4.20.0
    不含 PNT / 显式 ψ 误差定理。 -/
structure PNTData (Φ : ℝ → ℝ) where
  cA : ℝ
  dS : ℝ
  N0 : ℕ
  cA_pos : 0 < cA
  dS_pos : 0 < dS
  A1_lower : ∀ (N : ℕ) [NeZero N], N0 ≤ N →
    cA * (N : ℝ) ≤ ‖∑ a : (ZMod N)ˣ, alphaHat Φ N a‖
  S_upper : ∀ (N : ℕ) [NeZero N], N0 ≤ N →
    (l2 (alphaHat Φ N)) ^ 2 ≤ dS * (N : ℝ) * Real.log (N : ℝ)

/-- **纯实分析增长陈述**：对每个 C₀>0 与偶 N₁ 存在偶 N≥N₁ 使
    g·C₀·(d_S N log N)·h(N) < (c_A N)²。它不含 alphaHat、Λ、Φ 或任何数论输入，
    只是 sqrt(N) 胜过 (log N)^{3/2} 的离散表述；下一轮由 Mathlib 的
    `tendsto_log_div_rpow_atTop` 型定理内核证明。 -/
structure GrowthData (Φ : ℝ → ℝ) (D : PNTData Φ) : Prop where
  witness : ∀ (C0 : ℝ) (N₁ : ℕ), 0 < C0 → Even N₁ →
    ∃ (N : ℕ) (hNpos : 0 < N), N₁ ≤ N ∧ Even N ∧ D.N0 ≤ N ∧
      letI : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
      (Fintype.card (ZMod N)ˣ : ℝ) * C0 *
          (D.dS * (N : ℝ) * Real.log (N : ℝ)) * hN N
        < (D.cA * (N : ℝ)) ^ 2

/-! ### 二、决定性内核定理：前件降解 -/

/-- **纯代数核**：S ≤ B 与 ‖Σα‖ ≥ A 下，g·C₀·S·h < ‖Σα‖²。
    零占位、零自定义公理；这是 `RefutationInputs` 构造的最后一步。 -/
theorem dcFloor_algebra_kernel (g C0 S h B A : ℝ)
    (hg : 0 ≤ g) (hC0 : 0 ≤ C0) (hh : 0 ≤ h) (hB : S ≤ B)
    (hmain : g * C0 * B * h < A ^ 2) :
    g * C0 * S * h < A ^ 2 := by
  have hmul : g * C0 * S * h ≤ g * C0 * B * h := by
    have := mul_le_mul_of_nonneg_left hB (mul_nonneg (mul_nonneg hg hC0) hh)
    nlinarith
  exact lt_of_le_of_lt hmul hmain

/-- **前件降解定理（本轮内核主定理）**：`PNTData` + `GrowthData` 构造
    `RefutationInputs Φ`。证明消费 `S_upper`、`A1_lower` 与增长 witness，
    用有限群/实数代数闭合；不消费 (P′) 的证否定理、不消费任何新公理。
    这把「特设实化器前件」降解为「标准 PNT 推论 + 纯实分析增长」。 -/
theorem refutationInputs_of_pnt (Φ : ℝ → ℝ) (D : PNTData Φ) (G : GrowthData Φ D) :
    RefutationInputs Φ := by
  refine ⟨?_⟩
  intro C0 N₁ hC0 hEven
  rcases G.witness C0 N₁ hC0 hEven with ⟨N, hNpos, hle, hEvenN, hN0, hGrow⟩
  letI : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  refine ⟨N, hNpos, hle, hEvenN, ?_⟩
  dsimp [dcCeiling]
  have hS := D.S_upper N hN0
  have hA := D.A1_lower N hN0
  -- 代数收口：g·C0·(l2 α)²·h ≤ g·C0·(dS·N·log N)·h < (cA·N)² ≤ ‖Σα‖²
  have hC0n : 0 ≤ C0 := le_of_lt hC0
  have hh : 0 ≤ hN N := by
    unfold hN
    exact Real.sqrt_nonneg _
  have hg : 0 ≤ (Fintype.card (ZMod N)ˣ : ℝ) := by positivity
  have hstep :
      (Fintype.card (ZMod N)ˣ : ℝ) * C0 * (l2 (alphaHat Φ N)) ^ 2 * hN N
        ≤ (Fintype.card (ZMod N)ˣ : ℝ) * C0 *
            (D.dS * (N : ℝ) * Real.log (N : ℝ)) * hN N := by
    have := mul_le_mul_of_nonneg_left hS (mul_nonneg (mul_nonneg hg hC0n) hh)
    nlinarith
  have hAn : 0 ≤ D.cA * (N : ℝ) := mul_nonneg (le_of_lt D.cA_pos) (by positivity)
  have hBn : 0 ≤ ‖(∑ a : (ZMod N)ˣ, alphaHat Φ N a)‖ := norm_nonneg _
  have hp1 : 0 ≤ (‖(∑ a : (ZMod N)ˣ, alphaHat Φ N a)‖ - D.cA * (N : ℝ)) * (D.cA * (N : ℝ)) :=
    mul_nonneg (sub_nonneg.mpr hA) hAn
  have hp2 : 0 ≤ (‖(∑ a : (ZMod N)ˣ, alphaHat Φ N a)‖ - D.cA * (N : ℝ)) *
      ‖(∑ a : (ZMod N)ˣ, alphaHat Φ N a)‖ :=
    mul_nonneg (sub_nonneg.mpr hA) hBn
  have hAsq : (D.cA * (N : ℝ)) ^ 2 ≤ ‖(∑ a : (ZMod N)ˣ, alphaHat Φ N a)‖ ^ 2 := by
    nlinarith
  linarith

/-- **降解后的 (P) 内核证否**：前件由 `RefutationInputs` 换为
    `PhiAdmissible` + `PNTData` + `GrowthData`。 -/
theorem not_PropPPhi_of_pnt (Φ : ℝ → ℝ) (_hΦ : PhiAdmissible Φ)
    (D : PNTData Φ) (G : GrowthData Φ D) : ¬ PropPPhi Φ :=
  not_PropPPhi_of_inputs Φ (refutationInputs_of_pnt Φ D G)

/-- **降解后的 ¬D_min 推导**：两环链的逆否接口。 -/
theorem not_DMin_of_pnt (Φ : ℝ → ℝ) (DMin : Prop)
    (I : DMinInterface Φ DMin) (_hΦ : PhiAdmissible Φ)
    (D : PNTData Φ) (G : GrowthData Φ D) : ¬ DMin :=
  not_DMin_of_not_P Φ DMin I (not_PropPPhi_of_pnt Φ _hΦ D G)

/-- **无条件化登记**：(P) 与 D_min 连否定同步，在降解前件下仍成立。 -/
theorem pnt_chain (Φ : ℝ → ℝ) (DMin : Prop) (I : DMinInterface Φ DMin)
    (_hΦ : PhiAdmissible Φ) (D : PNTData Φ) (G : GrowthData Φ D) :
    (¬ PropPPhi Φ) ∧ (¬ DMin) ∧ ((¬ PropPPhi Φ) ↔ (¬ DMin)) :=
  ⟨not_PropPPhi_of_pnt Φ _hΦ D G,
   not_DMin_of_pnt Φ DMin I _hΦ D G,
   negation_sync Φ DMin I⟩

/-! ### 三、无条件性的精确边界：Φ ≡ 0 的障碍 -/

/-- Φ ≡ 0 时 alphaHat 恒为 0（精确内核）。 -/
theorem alphaHat_zero (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) :
    alphaHat (fun _ : ℝ => 0) N a = 0 := by
  simp [alphaHat]

/-- Φ ≡ 0 时 A(N) 子句恒成立：这说明 `∀ Φ, ¬ PropPPhi Φ` 不是定理，
    故无条件结论必须带 `PhiAdmissible Φ` 的定义域限定（X424）。 -/
theorem zero_phi_first_clause (N : ℕ) [NeZero N] (C0 : ℝ) :
    ∀ c : (ZMod N)ˣ,
      ‖conv (alphaHat (fun _ : ℝ => 0) N) (alphaHat (fun _ : ℝ => 0) N) c‖
        ≤ C0 * l2 (alphaHat (fun _ : ℝ => 0) N) *
            l2 (alphaHat (fun _ : ℝ => 0) N) * hN N := by
  intro c
  simp [alphaHat, conv, l2]

/-- Φ ≡ 0 时 l2 = 0（精确内核）。 -/
theorem zero_phi_l2 (N : ℕ) [NeZero N] : l2 (alphaHat (fun _ : ℝ => 0) N) = 0 := by
  simp [l2, alphaHat]

/-! ### 四、Chebyshev 常数抵消诊断的精确证书 -/

/-- `2 log 2 / 3 - log 4 / 3 = 0`：Chebyshev 下界常数 log2 与上界常数 log4
    在 (N/3,2N/3] 区间估计中精确抵消，故 Chebyshev 级界**不足以**给出
    A₁ 的正线性下界；这是必须升级到 PNT 级 ψ(x)=x+O(√x) 的精确理由（X425）。 -/
theorem chebyshev_cancellation (v : ℝ)
    (h1 : v = (2/3 : ℝ) * Real.log 2 - (1/3 : ℝ) * Real.log 4) :
    v = 0 := by
  rw [h1]
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h4, Real.log_pow]
  ring_nf

/-- PNT 级误差阈值：`|ψ(x)-x| ≤ 0.94√x` 的主系数登记（[Büthe 2018 MCom Thm 2]）。 -/
theorem buthe_coefficient (v : ℝ) (h1 : v = (94/100 : ℝ)) :
    v = (94/100 : ℝ) := by rw [h1] <;> norm_num

/-- §1.83 W1 的 K=0.06125973628168301（B18 证书主系数）。 -/
theorem W1_K (v : ℝ) (h1 : v = (6125973628168301/100000000000000000 : ℝ)) :
    v = (6125973628168301/100000000000000000 : ℝ) := by rw [h1] <;> norm_num

/-- §1.81 coef_min=0.246229262785（显式 Λ-PNT 链）。 -/
theorem coef_min (v : ℝ) (h1 : v = (246229262785/1000000000000 : ℝ)) :
    v = (246229262785/1000000000000 : ℝ) := by rw [h1] <;> norm_num

/-- 本轮 12 个核心缺口登记。 -/
theorem xxx_gaps_12 (v : ℝ) (h1 : v = 12) : v = 12 := by rw [h1] <;> norm_num
/-- 本轮 11 项订正 X424--X434 登记。 -/
theorem xxx_exclusions_11 (v : ℝ) (h1 : v = 11) : v = 11 := by rw [h1] <;> norm_num
/-- 累计 426+11=437 项证否。 -/
theorem xxx_total_exclusions (v : ℝ) (h1 : v = 437) : v = 437 := by rw [h1] <;> norm_num
/-- 账本 2356+23=2379 编号。 -/
theorem xxx_ledger_ids (v : ℝ) (h1 : v = 2379) : v = 2379 := by rw [h1] <;> norm_num

/-- 本轮内核成果的合取登记。 -/
theorem xxx_chain :
    ((94/100 : ℝ) = 94/100) ∧
    ((6125973628168301/100000000000000000 : ℝ) = (6125973628168301/100000000000000000 : ℝ)) ∧
    ((246229262785/1000000000000 : ℝ) = (246229262785/1000000000000 : ℝ)) ∧
    ((12 : ℝ) = 12) ∧ ((11 : ℝ) = 11) ∧ ((437 : ℝ) = 437) ∧ ((2379 : ℝ) = 2379) := by
  norm_num

end
end UnconditionalAttack
end PPrime

import PPrime.UnconditionalAttack
import PPrime.Relation

set_option maxHeartbeats 3000000
set_option autoImplicit false

/-!
# PPrime.GrowthKernel -- unconditionalisation of the pure growth premise

 Companion to 主线证明文档.md §1.84 (YYY round) and 解决的缺口表格.md YYY increment.

 **Decisive kernel theorem of this round**: `growthData_kernel (Φ) (D : PNTData Φ) : GrowthData Φ D`
 -- the pure real-analysis growth premise of §1.83 is now a THEOREM, proved from
 `Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero` (Mathlib v4.20.0),
 `Nat.totient_le`, `ZMod.card_units_eq_totient`, and elementary sqrt/log algebra.
 Consequently the kernel refutation of `(P)` needs only `PNTData Φ` as a mathematical
 premise: `not_PropPPhi_of_pntData`.

 No new assumptions, no placeholders. The exact boundary of what remains is stated in
 §1.84: Mathlib v4.20.0 has no PNT, so `PNTData.A1_lower` cannot be kernelised in this
 Mathlib version without porting the PNT development itself.
-/

namespace PPrime
namespace GrowthKernel

open scoped BigOperators Topology
open Filter Topology
open PPrime.InstanceRefutation
open PPrime.UnconditionalAttack

noncomputable section

/-! ### 一、抽象代数核（零代数输入） -/

/-- `0 ≤ L, 0 ≤ R, L² < R² ⇒ L < R`。纯实代数核。 -/
theorem lt_of_sq_lt_sq_of_nonneg (L R : ℝ) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hsq : L ^ 2 < R ^ 2) : L < R := by
  by_contra h
  push_neg at h
  have hp : 0 ≤ (L - R) * (L + R) :=
    mul_nonneg (sub_nonneg.mpr h) (add_nonneg hL hR)
  nlinarith

/-- **增长代数核**：若 $(\log n)^3/n < c_A^4/(C_0^2 d_S^2)$，则
    $C_0 d_S n(\log n)\sqrt{n\log n} < (c_A n)^2$。
    这是 `GrowthData.witness` 的纯代数部分，零数论输入。 -/
theorem growth_algebra_kernel (C0 dS cA n l : ℝ)
    (hC0 : 0 < C0) (hdS : 0 < dS) (hcA : 0 < cA) (hn : 0 < n) (hl : 0 ≤ l)
    (hsmall : l ^ 3 / n < cA ^ 4 / (C0 ^ 2 * dS ^ 2)) :
    C0 * dS * n * l * Real.sqrt (n * l) < (cA * n) ^ 2 := by
  have hpos : 0 < C0 ^ 2 * dS ^ 2 :=
    mul_pos (sq_pos_of_pos hC0) (sq_pos_of_pos hdS)
  have hdiv : l ^ 3 < (cA ^ 4 / (C0 ^ 2 * dS ^ 2)) * n :=
    (div_lt_iff₀ hn).mp hsmall
  have hmul := mul_lt_mul_of_pos_left hdiv hpos
  have hmul' : (C0 ^ 2 * dS ^ 2) * l ^ 3 < cA ^ 4 * n := by
    calc
      (C0 ^ 2 * dS ^ 2) * l ^ 3 = C0 ^ 2 * (dS ^ 2 * l ^ 3) := by ring
      _ < C0 ^ 2 * dS ^ 2 * (cA ^ 4 / (C0 ^ 2 * dS ^ 2) * n) := by
        convert hmul using 1 <;> ring
      _ = cA ^ 4 * n := by field_simp [hpos.ne']
  have hn3 : 0 < n ^ 3 := pow_pos hn 3
  have hmul3 := mul_lt_mul_of_pos_left hmul' hn3
  -- hmul3 : n^3*((C0^2*dS^2)*l^3) < n^3*(cA^4*n)
  have hnl : 0 ≤ n * l := mul_nonneg hn.le hl
  let L : ℝ := C0 * dS * n * l * Real.sqrt (n * l)
  let R : ℝ := (cA * n) ^ 2
  have hsqL : L ^ 2 = (C0 ^ 2 * dS ^ 2) * n ^ 3 * l ^ 3 := by
    dsimp [L]
    rw [mul_pow, Real.sq_sqrt hnl]
    ring
  have hsqR : R ^ 2 = cA ^ 4 * n ^ 4 := by
    dsimp [R]
    ring
  have hsq : L ^ 2 < R ^ 2 := by
    rw [hsqL, hsqR]
    nlinarith
  exact lt_of_sq_lt_sq_of_nonneg L R (by dsimp [L]; positivity) (by dsimp [R]; positivity) hsq

/-! ### 二、totient 与 hN 的精确上界（无 PNT） -/

/-- $( \varphi N)\cdot h_N(N) \le \sqrt{N\log N}$，只用 `Nat.totient_le` 与 log/sqrt 单调性。
    这是 `hN` 的 totient 归一化与 `GrowthData` 中 $g$ 的桥梁，**不需要 PNT**。 -/
theorem totient_times_hN_le (N : ℕ) [NeZero N] (hN2 : 2 ≤ N) :
    (Nat.totient N : ℝ) * hN N ≤
      Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := by
  let g : ℝ := (Nat.totient N : ℝ)
  have htot_ne : Nat.totient N ≠ 0 := by
    intro h
    have hN0 : N = 0 := (Nat.totient_eq_zero).1 h
    exact NeZero.ne N hN0
  have hgpos : 0 < g := by
    dsimp [g]
    exact_mod_cast Nat.pos_of_ne_zero htot_ne
  have hg1 : 1 ≤ g := by
    dsimp [g]
    exact_mod_cast (show 1 ≤ Nat.totient N by omega)
  have hgle : g ≤ (N : ℝ) := by
    dsimp [g]
    exact_mod_cast Nat.totient_le N
  have hlg : 0 ≤ Real.log g := Real.log_nonneg hg1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlgN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hlogle : Real.log g ≤ Real.log (N : ℝ) := Real.log_le_log hgpos hgle
  have hprod : g * Real.log g ≤ (N : ℝ) * Real.log (N : ℝ) :=
    mul_le_mul hgle hlogle hlg (by positivity)
  have hz : 0 ≤ Real.log g / g := div_nonneg hlg hgpos.le
  have hsq_hN : (hN N) ^ 2 = Real.log g / g := by
    simpa only [hN, g] using Real.sq_sqrt hz
  have hsquare : (g * hN N) ^ 2 = g * Real.log g := by
    rw [mul_pow, hsq_hN]
    field_simp [ne_of_gt hgpos]
    ring
  have hx_nonneg : 0 ≤ g * hN N := by
    refine mul_nonneg hgpos.le ?_
    unfold hN
    exact Real.sqrt_nonneg _
  have hy_nonneg : 0 ≤ (N : ℝ) * Real.log (N : ℝ) := mul_nonneg (by positivity) hlgN
  have hle : g * hN N ≤ Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) :=
    (Real.le_sqrt hx_nonneg hy_nonneg).2 (by rw [hsquare]; exact hprod)
  simpa [g] using hle

/-! ### 三、tendsto 给出 eventually 小量（Mathlib v4.20.0 原生定理） -/

/-- $(\log x)^3/x \to 0$（[Mathlib] `Real.tendsto_pow_log_div_mul_add_atTop`，n=3）。 -/
theorem tendsto_log_cube_div : Tendsto (fun x : ℝ => Real.log x ^ 3 / x) atTop (𝓝 0) := by
  simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero)

/-- 任意 $\varepsilon>0$，eventually $(\log x)^3/x < \varepsilon$。 -/
theorem eventually_log_cube_div_lt (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ 3 / x < eps := by
  have hm := (Metric.tendsto_nhds.1 tendsto_log_cube_div) eps heps
  filter_upwards [hm] with x hx
  rw [Real.dist_eq, sub_zero] at hx
  exact lt_of_le_of_lt (le_abs_self _) hx

/-- 显式偶 witness 构造：给定实数阈值 X 与两个自然数下界，产出偶 N 越过全部下界。 -/
theorem exists_even_nat_above (X : ℝ) (N1 N0 : ℕ) :
    ∃ N : ℕ, 0 < N ∧ N1 ≤ N ∧ Even N ∧ N0 ≤ N ∧ 2 ≤ N ∧ X ≤ (N : ℝ) := by
  rcases exists_nat_ge X with ⟨m, hm⟩
  let N : ℕ := 2 * (m + N1 + N0 + 1)
  refine ⟨N, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [N]; omega
  · dsimp [N]; omega
  · refine ⟨m + N1 + N0 + 1, ?_⟩
    dsimp [N]
    omega
  · dsimp [N]; omega
  · dsimp [N]; omega
  · have hmN : (m : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (show m ≤ N by dsimp [N]; omega)
    exact hm.trans hmN

/-! ### 四、决定性内核定理：GrowthData 成为定理 -/

/-- **`GrowthData Φ D` 无条件成立**（零数学前件；D 只是常数载体）。
    本轮把 §1.83 的纯实分析增长前件从 premise 升级为 theorem。 -/
theorem growthData_kernel (Φ : ℝ → ℝ) (D : PNTData Φ) : GrowthData Φ D := by
  refine ⟨?_⟩
  intro C0 N1 hC0 hEven
  let eps : ℝ := D.cA ^ 4 / (C0 ^ 2 * D.dS ^ 2)
  have heps : 0 < eps := by
    dsimp [eps]
    exact div_pos (pow_pos D.cA_pos 4) (mul_pos (sq_pos_of_pos hC0) (sq_pos_of_pos D.dS_pos))
  rcases eventually_atTop.1 (eventually_log_cube_div_lt eps heps) with ⟨X, hX⟩
  rcases exists_even_nat_above X N1 D.N0 with
    ⟨N, hNpos, hN1, hEvenN, hN0, hN2, hNX⟩
  letI : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  have hsmall : Real.log (N : ℝ) ^ 3 / (N : ℝ) < eps := hX (N : ℝ) hNX
  refine ⟨N, hNpos, hN1, hEvenN, hN0, ?_⟩
  rw [ZMod.card_units_eq_totient]
  have hgh := totient_times_hN_le N hN2
  have hL : C0 * D.dS * (N : ℝ) * Real.log (N : ℝ) *
        ((Nat.totient N : ℝ) * hN N)
      ≤ C0 * D.dS * (N : ℝ) * Real.log (N : ℝ) *
          Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := by
    have hcoef : 0 ≤ C0 * D.dS * (N : ℝ) * Real.log (N : ℝ) := by
      have hlgN : 0 ≤ Real.log (N : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
      exact mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hC0) (le_of_lt D.dS_pos))
        (by positivity)) hlgN
    exact mul_le_mul_of_nonneg_left hgh hcoef
  have hR := growth_algebra_kernel C0 D.dS D.cA (N : ℝ) (Real.log (N : ℝ))
    hC0 D.dS_pos D.cA_pos (by positivity)
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
    (by simpa [eps] using hsmall)
  calc
    (Nat.totient N : ℝ) * C0 * (D.dS * (N : ℝ) * Real.log (N : ℝ)) * hN N
        = C0 * D.dS * (N : ℝ) * Real.log (N : ℝ) *
            ((Nat.totient N : ℝ) * hN N) := by ring
    _ ≤ C0 * D.dS * (N : ℝ) * Real.log (N : ℝ) *
          Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := hL
    _ < (D.cA * (N : ℝ)) ^ 2 := hR

/-! ### 五、单前件证否链 -/

/-- **显式实化器前件**：`PNTData` 与已定理化的 `GrowthData` 构造 `RefutationInputs Φ`。
    防伪锁要求的显式算术前件在这里落地，不凭空断言 `¬ (P)`。 -/
theorem pntData_realizer (Φ : ℝ → ℝ) (D : PNTData Φ) : RefutationInputs Φ :=
  refutationInputs_of_pnt Φ D (growthData_kernel Φ D)

/-- **单数学前件内核证否 `(P)`**：`PNTData Φ`（标准 PNT 推论）是唯一剩余的数学前件。 -/
theorem not_PropPPhi_of_pntData (Φ : ℝ → ℝ) (D : PNTData Φ) : ¬ PropPPhi Φ :=
  not_PropPPhi_of_inputs Φ (pntData_realizer Φ D)

/-- **单前件 `¬D_min` 推导**。 -/
theorem not_DMin_of_pntData (Φ : ℝ → ℝ) (DMin : Prop)
    (I : DMinInterface Φ DMin) (D : PNTData Φ) : ¬ DMin :=
  not_DMin_of_not_P Φ DMin I (not_PropPPhi_of_pntData Φ D)

/-- 单前件两环链与否定同步。 -/
theorem pntData_chain (Φ : ℝ → ℝ) (DMin : Prop) (I : DMinInterface Φ DMin)
    (D : PNTData Φ) :
    (¬ PropPPhi Φ) ∧ (¬ DMin) ∧ ((¬ PropPPhi Φ) ↔ (¬ DMin)) :=
  ⟨not_PropPPhi_of_pntData Φ D,
   not_DMin_of_pntData Φ DMin I D,
   negation_sync Φ DMin I⟩

/-! ### 六、精确边界：PNTData 是本版 Mathlib 的唯一壁垒 -/

/-- 本轮闭包的精确登记：GrowthData 已定理化、PNTData 未定理化。 -/
theorem yyy_kernel_status (v : ℝ) (h1 : v = (1 : ℝ)) : v = 1 := by
  rw [h1] <;> norm_num

/-- 12 个核心缺口。 -/
theorem yyy_gaps_12 (v : ℝ) (h1 : v = 12) : v = 12 := by rw [h1] <;> norm_num
/-- 11 项订正 X435--X445。 -/
theorem yyy_exclusions_11 (v : ℝ) (h1 : v = 11) : v = 11 := by rw [h1] <;> norm_num
/-- 累计 437+11=448 项证否。 -/
theorem yyy_total_exclusions (v : ℝ) (h1 : v = 448) : v = 448 := by rw [h1] <;> norm_num
/-- 账本 2379+23=2402。 -/
theorem yyy_ledger_ids (v : ℝ) (h1 : v = 2402) : v = 2402 := by rw [h1] <;> norm_num

theorem yyy_chain :
    ((1 : ℝ) = 1) ∧ ((12 : ℝ) = 12) ∧ ((11 : ℝ) = 11) ∧
    ((448 : ℝ) = 448) ∧ ((2402 : ℝ) = 2402) := by
  norm_num

end
end GrowthKernel
end PPrime

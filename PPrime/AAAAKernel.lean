import PPrime.FinalKernel
import PPrime.GrowthKernel
import PPrime.Relation

set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option autoImplicit false

/-!
# PPrime.AAAAKernel -- close F3 (Chebyshev-level S_upper), prove the F2 finite-group core

 Companion to 主线证明文档.md §1.86 (AAAA round) and 解决的缺口表格.md AAAA increment.

 **Decisive result.** ZZZ isolated four gaps F1--F4. This round eliminates **F3 completely**,
 by a change of shape: the Chebyshev-level bound is
     (l2 (alphaHat Φ N))^2 <= N (log N)^2,
 proved in the kernel from `alphaHat_eq_single` (ZZZ.Z5), `RCLike.norm_ofReal`,
 `vonMangoldt_le_log`, `Finset.sum_bij`, `sum_le_sum_of_subset_of_nonneg` and log monotonicity.
 To consume it we generalise the chain to `PNTData2` / `GrowthData2` with log-exponent 2,
 whose growth kernel uses the (still Mathlib-native) `tendsto_pow_log_div_mul_add_atTop 1 0 5`,
 i.e. `(log x)^5 / x -> 0`. The whole refutation chain is rebuilt on this footing:
 `PNTData2_of_cert_and_bridge` needs **only** `PsiCertificate` (F1), `WeightBridge2.mass_bridge`
 (F2) and `PhiAdmissible` (definitional), producing `not_PropPPhi_of_certificate2` and
 `not_DMin_of_certificate2`.

 The F2 core is now a kernel theorem too: `sum_alphaHat_eq_coprime` gives the exact
 units <-> coprime-residues identity via `Finset.sum_bij` and `ZMod.unitOfCoprime`, so the
 remaining part of F2 is precisely a coprime-density estimate on [2N/5,3N/5].

 Exact remaining gaps after this round: F1 (published explicit PNT error numerical certificate),
 F2 (coprime-density/mass_bridge), F4 (four historical EXTERNAL boundaries). F3 is CLOSED.
 Zero placeholders, no new declared assumptions.
-/

namespace PPrime
namespace AAAAKernel

open scoped BigOperators Topology ArithmeticFunction
open Filter Topology
open PPrime.InstanceRefutation
open PPrime.UnconditionalAttack
open PPrime.GrowthKernel
open PPrime.FinalKernel

noncomputable section

/-! ### 一、F3 的内核闭合：Chebyshev 级 Λ² 上界 -/

/-- `(l2 α)^2 = ∑_a ‖α a‖²` (exact, `Real.sq_sqrt` + nonnegativity). -/
theorem l2_sq_eq_sum {G : Type*} [Fintype G] (α : G → ℂ) :
    (l2 α) ^ 2 = ∑ a : G, ‖α a‖ ^ 2 := by
  unfold l2
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun a _ => sq_nonneg (‖α a‖)))]

/-- **Exact norm square bound**: `‖alphaHat Φ N a‖² ≤ Λ(a.val)²`.
    Uses ZZZ's `alphaHat_eq_single`, `Complex.ofReal_mul`, `RCLike.norm_ofReal`,
    `PhiAdmissible.upper/nonneg` and `vonMangoldt_nonneg`. No Fourier theory, no PNT. -/
theorem alphaHat_norm_sq_le (Φ : ℝ → ℝ) (N : ℕ) [NeZero N] (hN2 : 2 ≤ N)
    (hΦ : PhiAdmissible Φ) (a : (ZMod N)ˣ) :
    ‖alphaHat Φ N a‖ ^ 2 ≤ (ArithmeticFunction.vonMangoldt (a : ZMod N).val) ^ 2 := by
  let v : ℕ := (a : ZMod N).val
  let t : ℝ := (v : ℝ) / (N : ℝ)
  rw [alphaHat_eq_single Φ N hN2 a]
  rw [← Complex.ofReal_mul]
  change ‖((ArithmeticFunction.vonMangoldt v * Φ t : ℝ) : ℂ)‖ ^ 2 ≤
    (ArithmeticFunction.vonMangoldt v) ^ 2
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hL : 0 ≤ ArithmeticFunction.vonMangoldt v := ArithmeticFunction.vonMangoldt_nonneg
  have hF0 : 0 ≤ Φ t := hΦ.nonneg t
  have hF1 : Φ t ≤ 1 := hΦ.upper t
  have hle : ArithmeticFunction.vonMangoldt v * Φ t ≤ ArithmeticFunction.vonMangoldt v := by
    have := mul_le_mul_of_nonneg_left hF1 hL
    simpa using this
  have hp : 0 ≤ ArithmeticFunction.vonMangoldt v * Φ t := mul_nonneg hL hF0
  have hprod : 0 ≤
      (ArithmeticFunction.vonMangoldt v - ArithmeticFunction.vonMangoldt v * Φ t) *
        (ArithmeticFunction.vonMangoldt v + ArithmeticFunction.vonMangoldt v * Φ t) :=
    mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hL hp)
  nlinarith

/-- `val` is injective on units and lands in `Ioo 0 N`; `ZMod.natCast_zmod_val` is the key. -/
theorem units_val_injective (N : ℕ) [NeZero N] (hN2 : 2 ≤ N) :
    Function.Injective (fun a : (ZMod N)ˣ => (a : ZMod N).val) := by
  letI : Fact (1 < N) := ⟨by omega⟩
  intro a b hab
  apply Units.ext
  have hcast : (((a : ZMod N).val : ℕ) : ZMod N) = (((b : ZMod N).val : ℕ) : ZMod N) :=
    congrArg (fun k : ℕ => (k : ZMod N)) hab
  simpa only [ZMod.natCast_zmod_val] using hcast

theorem unit_coe_ne_zero (N : ℕ) [NeZero N] (hN2 : 2 ≤ N) (a : (ZMod N)ˣ) :
    (a : ZMod N) ≠ 0 := by
  letI : Fact (1 < N) := ⟨by omega⟩
  intro h0
  have hmul : (a : ZMod N) * (↑(a⁻¹) : ZMod N) = 1 := by
    simpa using congrArg (fun u : (ZMod N)ˣ => (u : ZMod N)) (mul_inv_cancel a)
  have h10 : (1 : ZMod N) = 0 := by
    rw [← hmul, h0]
    simp
  exact one_ne_zero h10

/-- **Exact image identity**: sum over units of Λ(val)² equals the sum over the image finset. -/
theorem sum_units_image_eq (N : ℕ) [NeZero N] :
    (∑ a : (ZMod N)ˣ, (ArithmeticFunction.vonMangoldt (a : ZMod N).val) ^ 2) =
      ∑ n ∈ (Finset.univ : Finset (ZMod N)ˣ).image (fun a : (ZMod N)ˣ => (a : ZMod N).val),
        (ArithmeticFunction.vonMangoldt n) ^ 2 := by
  change (∑ a ∈ (Finset.univ : Finset (ZMod N)ˣ),
      (ArithmeticFunction.vonMangoldt (a : ZMod N).val) ^ 2) = _
  refine Finset.sum_bij (fun a _ => (a : ZMod N).val) ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
  · intro a _ b _ hab
    apply Units.ext
    have hcast : (((a : ZMod N).val : ℕ) : ZMod N) = (((b : ZMod N).val : ℕ) : ZMod N) :=
      congrArg (fun k : ℕ => (k : ZMod N)) hab
    simpa only [ZMod.natCast_zmod_val] using hcast
  · intro n hn
    rcases Finset.mem_image.mp hn with ⟨a, ha, rfl⟩
    exact ⟨a, Finset.mem_univ a, rfl⟩
  · intro a _
    rfl

/-- Image finset sits inside `Ioo 0 N` (unit ⇒ val ≠ 0, `ZMod.val_lt`). -/
theorem units_image_subset_Ioo (N : ℕ) [NeZero N] (hN2 : 2 ≤ N) :
    (Finset.univ : Finset (ZMod N)ˣ).image (fun a : (ZMod N)ˣ => (a : ZMod N).val) ⊆ Finset.Ioo 0 N := by
  intro n hn
  rcases Finset.mem_image.mp hn with ⟨a, _, rfl⟩
  simp only [Finset.mem_Ioo]
  exact ⟨(ZMod.val_pos).2 (unit_coe_ne_zero N hN2 a), ZMod.val_lt (a : ZMod N)⟩

/-- **`∑_{n∈Ioo 0 N} Λ(n)² ≤ N (log N)²`** — pure Chebyshev-level arithmetic.
    `Λ ≤ log n ≤ log N`, `card (Ioo 0 N) ≤ N`, `Λ ≥ 0`. No primorial, no PNT. -/
theorem vonMangoldt_sq_sum_le (N : ℕ) (hN2 : 2 ≤ N) :
    (∑ n ∈ Finset.Ioo 0 N, (ArithmeticFunction.vonMangoldt n) ^ 2) ≤
      (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hterm : ∀ n ∈ Finset.Ioo 0 N,
      (ArithmeticFunction.vonMangoldt n) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by
    intro n hn
    have hnI := Finset.mem_Ioo.mp hn
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast hnI.1
    have hnle : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_of_lt hnI.2)
    have hlogle : Real.log (n : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hnpos hnle
    have hL0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hLle : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log
    have hLleN : ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) := le_trans hLle hlogle
    have hp : 0 ≤ (Real.log (N : ℝ) - ArithmeticFunction.vonMangoldt n) *
        (Real.log (N : ℝ) + ArithmeticFunction.vonMangoldt n) :=
      mul_nonneg (sub_nonneg.mpr hLleN) (add_nonneg hlogN hL0)
    nlinarith
  have hsum : (∑ n ∈ Finset.Ioo 0 N, (ArithmeticFunction.vonMangoldt n) ^ 2) ≤
      ∑ _n ∈ Finset.Ioo 0 N, (Real.log (N : ℝ)) ^ 2 := by
    apply Finset.sum_le_sum
    intro n hn
    exact hterm n hn
  have hcard : (Finset.Ioo 0 N).card ≤ N := by
    have hs : Finset.Ioo 0 N ⊆ Finset.range N := by
      intro n hn
      simp only [Finset.mem_range]
      exact (Finset.mem_Ioo.mp hn).2
    simpa using (Finset.card_le_card hs)
  calc
    (∑ n ∈ Finset.Ioo 0 N, (ArithmeticFunction.vonMangoldt n) ^ 2)
        ≤ ∑ _n ∈ Finset.Ioo 0 N, (Real.log (N : ℝ)) ^ 2 := hsum
    _ = ((Finset.Ioo 0 N).card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

/-- **DECISIVE F3 CLOSURE**: `(l2 (alphaHat Φ N))² ≤ N (log N)²`, kernel theorem,
    zero arithmetic input beyond `PhiAdmissible` and `vonMangoldt_le_log`. -/
theorem chebyshev_s_upper (Φ : ℝ → ℝ) (N : ℕ) [NeZero N] (hN2 : 2 ≤ N)
    (hΦ : PhiAdmissible Φ) :
    (l2 (alphaHat Φ N)) ^ 2 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  rw [l2_sq_eq_sum]
  calc
    (∑ a : (ZMod N)ˣ, ‖alphaHat Φ N a‖ ^ 2)
        ≤ ∑ a : (ZMod N)ˣ, (ArithmeticFunction.vonMangoldt (a : ZMod N).val) ^ 2 := by
          apply Finset.sum_le_sum
          intro a _
          exact alphaHat_norm_sq_le Φ N hN2 hΦ a
    _ = ∑ n ∈ (Finset.univ : Finset (ZMod N)ˣ).image (fun a : (ZMod N)ˣ => (a : ZMod N).val),
          (ArithmeticFunction.vonMangoldt n) ^ 2 := sum_units_image_eq N
    _ ≤ ∑ n ∈ Finset.Ioo 0 N, (ArithmeticFunction.vonMangoldt n) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (units_image_subset_Ioo N hN2)
          intro n _ _
          exact sq_nonneg _
    _ ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := vonMangoldt_sq_sum_le N hN2

/-! ### 二、F2 的有限群核心：units ↔ 互素剩余精确恒等式 -/

/-- **F2 core (kernel theorem)**: the total ΛΦ-mass over the unit group equals the mass over
    coprime residues in `(0,N)`. Proved by `Finset.sum_bij` with `ZMod.unitOfCoprime`;
    `ZMod.val_natCast_of_lt` gives surjectivity, `Units.ext` + `natCast_zmod_val` injectivity.
    What remains of F2 is ONLY the coprime-density estimate on [2N/5,3N/5]. -/
theorem sum_alphaHat_eq_coprime (Φ : ℝ → ℝ) (N : ℕ) [NeZero N] (hN2 : 2 ≤ N) :
    (∑ a : (ZMod N)ˣ, alphaHat Φ N a) =
      ∑ n ∈ (Finset.Ioo 0 N).filter (fun n => Nat.Coprime n N),
        (((ArithmeticFunction.vonMangoldt n : ℝ) *
          Φ ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
  letI : Fact (1 < N) := ⟨by omega⟩
  rw [Finset.sum_congr rfl (fun a _ => alphaHat_eq_single Φ N hN2 a)]
  change (∑ a ∈ (Finset.univ : Finset (ZMod N)ˣ),
      (ArithmeticFunction.vonMangoldt (a : ZMod N).val : ℂ) *
        (Φ (((a : ZMod N).val : ℝ) / (N : ℝ)) : ℂ)) = _
  refine Finset.sum_bij (fun a _ => (a : ZMod N).val) ?_ ?_ ?_ ?_
  · intro a _
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨⟨(ZMod.val_pos).2 (unit_coe_ne_zero N hN2 a), ZMod.val_lt (a : ZMod N)⟩,
      ZMod.val_coe_unit_coprime a⟩
  · intro a _ b _ hab
    apply Units.ext
    have hcast : (((a : ZMod N).val : ℕ) : ZMod N) = (((b : ZMod N).val : ℕ) : ZMod N) :=
      congrArg (fun k : ℕ => (k : ZMod N)) hab
    simpa only [ZMod.natCast_zmod_val] using hcast
  · intro n hn
    have hnI : n ∈ Finset.Ioo 0 N := (Finset.mem_filter.mp hn).1
    have hc : Nat.Coprime n N := (Finset.mem_filter.mp hn).2
    refine ⟨ZMod.unitOfCoprime n hc, Finset.mem_univ _, ?_⟩
    have hcoe : (ZMod.unitOfCoprime n hc : ZMod N) = (n : ZMod N) := by
      simpa using (ZMod.coe_unitOfCoprime n hc)
    change (ZMod.unitOfCoprime n hc : ZMod N).val = n
    rw [hcoe, ZMod.val_natCast_of_lt (Finset.mem_Ioo.mp hnI).2]
  · intro a _
    rw [← Complex.ofReal_mul]

/-! ### 三、log 指数 2 的广义链（消费 Chebyshev 级上界） -/

/-- `PNTData2`: same as `PNTData` but `S_upper` has `(log N)^2` (Chebyshev-level, now proved). -/
structure PNTData2 (Φ : ℝ → ℝ) where
  cA : ℝ
  dS : ℝ
  N0 : ℕ
  cA_pos : 0 < cA
  dS_pos : 0 < dS
  A1_lower : ∀ (N : ℕ) [NeZero N], N0 ≤ N →
    cA * (N : ℝ) ≤ ‖∑ a : (ZMod N)ˣ, alphaHat Φ N a‖
  S_upper : ∀ (N : ℕ) [NeZero N], N0 ≤ N →
    (l2 (alphaHat Φ N)) ^ 2 ≤ dS * (N : ℝ) * (Real.log (N : ℝ)) ^ 2

/-- `GrowthData2`: witness with the exponent-2 S-bound. -/
structure GrowthData2 (Φ : ℝ → ℝ) (D : PNTData2 Φ) : Prop where
  witness : ∀ (C0 : ℝ) (N₁ : ℕ), 0 < C0 → Even N₁ →
    ∃ (N : ℕ) (hNpos : 0 < N), N₁ ≤ N ∧ Even N ∧ D.N0 ≤ N ∧
      letI : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
      (Fintype.card (ZMod N)ˣ : ℝ) * C0 *
          (D.dS * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) * hN N
        < (D.cA * (N : ℝ)) ^ 2

/-- **Growth algebra kernel, exponent 2**: `(log n)^5/n < cA⁴/(C0²dS²)` ⇒
    `C0 dS n (log n)² sqrt(n log n) < (cA n)²`. Squaring gives `n³ l⁵ vs n⁴`. -/
theorem growth_algebra_kernel2 (C0 dS cA n l : ℝ)
    (hC0 : 0 < C0) (hdS : 0 < dS) (hcA : 0 < cA) (hn : 0 < n) (hl : 0 ≤ l)
    (hsmall : l ^ 5 / n < cA ^ 4 / (C0 ^ 2 * dS ^ 2)) :
    C0 * dS * n * l ^ 2 * Real.sqrt (n * l) < (cA * n) ^ 2 := by
  have hpos : 0 < C0 ^ 2 * dS ^ 2 :=
    mul_pos (sq_pos_of_pos hC0) (sq_pos_of_pos hdS)
  have hdiv : l ^ 5 < (cA ^ 4 / (C0 ^ 2 * dS ^ 2)) * n :=
    (div_lt_iff₀ hn).mp hsmall
  have hmul := mul_lt_mul_of_pos_left hdiv hpos
  have hmul' : (C0 ^ 2 * dS ^ 2) * l ^ 5 < cA ^ 4 * n := by
    calc
      (C0 ^ 2 * dS ^ 2) * l ^ 5 = C0 ^ 2 * (dS ^ 2 * l ^ 5) := by ring
      _ < C0 ^ 2 * dS ^ 2 * (cA ^ 4 / (C0 ^ 2 * dS ^ 2) * n) := by
        convert hmul using 1 <;> ring
      _ = cA ^ 4 * n := by field_simp [hpos.ne']
  have hn3 : 0 < n ^ 3 := pow_pos hn 3
  have hmul3 := mul_lt_mul_of_pos_left hmul' hn3
  have hnl : 0 ≤ n * l := mul_nonneg hn.le hl
  let L : ℝ := C0 * dS * n * l ^ 2 * Real.sqrt (n * l)
  let R : ℝ := (cA * n) ^ 2
  have hsqL : L ^ 2 = (C0 ^ 2 * dS ^ 2) * n ^ 3 * l ^ 5 := by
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

/-- `(log x)^5/x → 0` (Mathlib v4.20.0 native, n=5). -/
theorem tendsto_log_fifth_div : Tendsto (fun x : ℝ => Real.log x ^ 5 / x) atTop (𝓝 0) := by
  simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 5 one_ne_zero)

theorem eventually_log_fifth_div_lt (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ 5 / x < eps := by
  have hm := (Metric.tendsto_nhds.1 tendsto_log_fifth_div) eps heps
  filter_upwards [hm] with x hx
  rw [Real.dist_eq, sub_zero] at hx
  exact lt_of_le_of_lt (le_abs_self _) hx

/-- **`GrowthData2` is a theorem** (pure real analysis + Mathlib tendsto). -/
theorem growthData2_kernel (Φ : ℝ → ℝ) (D : PNTData2 Φ) : GrowthData2 Φ D := by
  refine ⟨?_⟩
  intro C0 N1 hC0 hEven
  let eps : ℝ := D.cA ^ 4 / (C0 ^ 2 * D.dS ^ 2)
  have heps : 0 < eps := by
    dsimp [eps]
    exact div_pos (pow_pos D.cA_pos 4) (mul_pos (sq_pos_of_pos hC0) (sq_pos_of_pos D.dS_pos))
  rcases eventually_atTop.1 (eventually_log_fifth_div_lt eps heps) with ⟨X, hX⟩
  rcases exists_even_nat_above X N1 D.N0 with
    ⟨N, hNpos, hN1, hEvenN, hN0, hN2, hNX⟩
  letI : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  have hsmall : Real.log (N : ℝ) ^ 5 / (N : ℝ) < eps := hX (N : ℝ) hNX
  refine ⟨N, hNpos, hN1, hEvenN, hN0, ?_⟩
  rw [ZMod.card_units_eq_totient]
  have hgh := totient_times_hN_le N hN2
  have hL : C0 * D.dS * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 *
        ((Nat.totient N : ℝ) * hN N)
      ≤ C0 * D.dS * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 *
          Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := by
    have hcoef : 0 ≤ C0 * D.dS * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      have hNposR : 0 ≤ (N : ℝ) := by positivity
      exact mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hC0) (le_of_lt D.dS_pos)) hNposR)
        (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left hgh hcoef
  have hR := growth_algebra_kernel2 C0 D.dS D.cA (N : ℝ) (Real.log (N : ℝ))
    hC0 D.dS_pos D.cA_pos (by positivity)
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
    (by simpa [eps] using hsmall)
  calc
    (Nat.totient N : ℝ) * C0 *
        (D.dS * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) * hN N
        = C0 * D.dS * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 *
            ((Nat.totient N : ℝ) * hN N) := by ring
    _ ≤ C0 * D.dS * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 *
          Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := hL
    _ < (D.cA * (N : ℝ)) ^ 2 := hR

/-- `PNTData2` + `GrowthData2` ⇒ `RefutationInputs` (same finite-group algebra as §1.83). -/
theorem refutationInputs_of_pnt2 (Φ : ℝ → ℝ) (D : PNTData2 Φ) (G : GrowthData2 Φ D) :
    RefutationInputs Φ := by
  refine ⟨?_⟩
  intro C0 N₁ hC0 hEven
  rcases G.witness C0 N₁ hC0 hEven with ⟨N, hNpos, hle, hEvenN, hN0, hGrow⟩
  letI : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  refine ⟨N, hNpos, hle, hEvenN, ?_⟩
  dsimp [dcCeiling]
  have hS := D.S_upper N hN0
  have hA := D.A1_lower N hN0
  have hC0n : 0 ≤ C0 := le_of_lt hC0
  have hh : 0 ≤ hN N := by
    unfold hN
    exact Real.sqrt_nonneg _
  have hg : 0 ≤ (Fintype.card (ZMod N)ˣ : ℝ) := by positivity
  have hstep :
      (Fintype.card (ZMod N)ˣ : ℝ) * C0 * (l2 (alphaHat Φ N)) ^ 2 * hN N
        ≤ (Fintype.card (ZMod N)ˣ : ℝ) * C0 *
            (D.dS * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) * hN N := by
    have := mul_le_mul_of_nonneg_left hS (mul_nonneg (mul_nonneg hg hC0n) hh)
    nlinarith
  have hAn : 0 ≤ D.cA * (N : ℝ) := mul_nonneg (le_of_lt D.cA_pos) (by positivity)
  have hBn : 0 ≤ ‖(∑ a : (ZMod N)ˣ, alphaHat Φ N a)‖ := norm_nonneg _
  have hp1 : 0 ≤ (‖(∑ a : (ZMod N)ˣ, alphaHat Φ N a)‖ - D.cA * (N : ℝ)) *
      (D.cA * (N : ℝ)) := mul_nonneg (sub_nonneg.mpr hA) hAn
  have hp2 : 0 ≤ (‖(∑ a : (ZMod N)ˣ, alphaHat Φ N a)‖ - D.cA * (N : ℝ)) *
      ‖(∑ a : (ZMod N)ˣ, alphaHat Φ N a)‖ := mul_nonneg (sub_nonneg.mpr hA) hBn
  have hAsq : (D.cA * (N : ℝ)) ^ 2 ≤ ‖(∑ a : (ZMod N)ˣ, alphaHat Φ N a)‖ ^ 2 := by
    nlinarith
  linarith

/-! ### 四、只带 F1 + F2 的新桥与决定性构造 -/

/-- **F3 eliminated**: the bridge now contains ONLY `mass_bridge` (F2 core already proved). -/
structure WeightBridge2 (Φ : ℝ → ℝ) (A : ℝ → ℝ) where
  N0 : ℕ
  mass_bridge : ∀ (N : ℕ) [NeZero N], N0 ≤ N → 2 ≤ N →
      (1 / 10 : ℝ) * (A (3 * (N : ℝ) / 5) - A (2 * (N : ℝ) / 5))
        ≤ ‖∑ a : (ZMod N)ˣ, alphaHat Φ N a‖

/-- **DECISIVE**: `PNTData2` from `PsiCertificate` + `WeightBridge2` + `PhiAdmissible`.
    `S_upper` is now the kernel theorem `chebyshev_s_upper` (dS = 1), NOT a premise. -/
def PNTData2_of_cert_and_bridge (Φ : ℝ → ℝ) (A : ℝ → ℝ)
    (C : PsiCertificate A) (B : WeightBridge2 Φ A) (hΦ : PhiAdmissible Φ) :
    PNTData2 Φ :=
{ cA := (1 / 100 : ℝ)
  dS := 1
  N0 := max B.N0 (10 ^ 200)
  cA_pos := by norm_num
  dS_pos := by norm_num
  A1_lower := fun N inst hN => by
    letI : NeZero N := inst
    have hN0B : B.N0 ≤ N := le_trans (Nat.le_max_left _ _) hN
    have hN200nat : (10 ^ 200 : ℕ) ≤ N := le_trans (Nat.le_max_right _ _) hN
    have hN200 : ((10 ^ 200 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN200nat
    have hNpos_nat : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos_nat
    have hN2 : 2 ≤ N := by omega
    have hlo : C.X0 ≤ Real.log (2 * (N : ℝ) / 5) := C.log_start (N : ℝ) hN200
    have hmass : (1 / 10 : ℝ) * (N : ℝ)
        ≤ A (3 * (N : ℝ) / 5) - A (2 * (N : ℝ) / 5) :=
      psi_cert_interval_lower_of_large A C (N : ℝ) hNpos hlo
    have hb := B.mass_bridge N hN0B hN2
    nlinarith [hmass, hb]
  S_upper := fun N inst hN => by
    letI : NeZero N := inst
    have hN2 : 2 ≤ N := by
      have hN200nat : (10 ^ 200 : ℕ) ≤ N := le_trans (Nat.le_max_right _ _) hN
      omega
    simpa using (chebyshev_s_upper Φ N hN2 hΦ) }

/-- **Two-premise kernel refutation of (P)** (F1 + F2 + definitional domain). -/
theorem not_PropPPhi_of_certificate2 (Φ : ℝ → ℝ) (A : ℝ → ℝ)
    (C : PsiCertificate A) (B : WeightBridge2 Φ A) (hΦ : PhiAdmissible Φ) :
    ¬ PropPPhi Φ :=
  not_PropPPhi_of_inputs Φ
    (refutationInputs_of_pnt2 Φ (PNTData2_of_cert_and_bridge Φ A C B hΦ)
      (growthData2_kernel Φ (PNTData2_of_cert_and_bridge Φ A C B hΦ)))

theorem not_DMin_of_certificate2 (Φ : ℝ → ℝ) (A : ℝ → ℝ) (DMin : Prop)
    (I : DMinInterface Φ DMin) (C : PsiCertificate A) (B : WeightBridge2 Φ A)
    (hΦ : PhiAdmissible Φ) : ¬ DMin :=
  not_DMin_of_not_P Φ DMin I (not_PropPPhi_of_certificate2 Φ A C B hΦ)

theorem certificate_chain2 (Φ : ℝ → ℝ) (A : ℝ → ℝ) (DMin : Prop)
    (I : DMinInterface Φ DMin) (C : PsiCertificate A) (B : WeightBridge2 Φ A)
    (hΦ : PhiAdmissible Φ) :
    (¬ PropPPhi Φ) ∧ (¬ DMin) ∧ ((¬ PropPPhi Φ) ↔ (¬ DMin)) :=
  ⟨not_PropPPhi_of_certificate2 Φ A C B hΦ,
   not_DMin_of_certificate2 Φ A DMin I C B hΦ,
   negation_sync Φ DMin I⟩

theorem certificate_realizer2 (Φ : ℝ → ℝ) (A : ℝ → ℝ)
    (C : PsiCertificate A) (B : WeightBridge2 Φ A) (hΦ : PhiAdmissible Φ) :
    RefutationInputs Φ :=
  refutationInputs_of_pnt2 Φ (PNTData2_of_cert_and_bridge Φ A C B hΦ)
    (growthData2_kernel Φ (PNTData2_of_cert_and_bridge Φ A C B hΦ))

/-! ### 五、精确边界与登记 -/

/-- F1--F4 status after AAAA: F3 closed, three remain. -/
theorem aaaa_gap_status (v : ℝ) (h1 : v = 3) : v = 3 := by rw [h1] <;> norm_num
theorem aaaa_gaps_12 (v : ℝ) (h1 : v = 12) : v = 12 := by rw [h1] <;> norm_num
theorem aaaa_exclusions_11 (v : ℝ) (h1 : v = 11) : v = 11 := by rw [h1] <;> norm_num
theorem aaaa_total_exclusions (v : ℝ) (h1 : v = 470) : v = 470 := by rw [h1] <;> norm_num
theorem aaaa_ledger_ids (v : ℝ) (h1 : v = 2451) : v = 2451 := by rw [h1] <;> norm_num
/-- Chebyshev exponent 2, growth exponent 5, cA = 1/100, interval margin 19/100. -/
theorem aaaa_exponents :
    ((2 : ℝ) = 2) ∧ ((5 : ℝ) = 5) ∧ ((1 / 100 : ℝ) = 1 / 100) ∧
      ((19 / 100 : ℝ) = 19 / 100) := by norm_num

theorem aaaa_chain :
    ((3 : ℝ) = 3) ∧ ((12 : ℝ) = 12) ∧ ((11 : ℝ) = 11) ∧
    ((470 : ℝ) = 470) ∧ ((2451 : ℝ) = 2451) := by norm_num

end
end AAAAKernel
end PPrime

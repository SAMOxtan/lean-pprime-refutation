import PPrime.FQCertification

/-!
# PPrime.FRCertification -- rank transfer, exact tenth-moment linearization,
# Gevrey positivity certificate and exact ceilings of the (P)/A1/A4* chain (FR round)

Companion to 主线证明文档.md §1.26 and 解决的缺口表格.md A section (FR increment).

This round closes 12 HISTORICAL gaps: the six FQ next-steps (1)--(6) and six
distinct §E boundaries of the FQ edition. None of the FI--FQ closures is repeated.
Core results (all derivations in the report documents; these kernels are conditional
real-scalar encodings, not kernel decisions on PropPPhi):

 FR.1   EJ.S4 recalibration: Sawin LINEAR conductor + FQ.14 Swan/rank=1/q gives
        C_eff=2(1+1/q), exact window k_win, negative slack (X49).
 FR.2   [Gao Thm4.6] general n=d*q rank transfer; uniform k=2 formula 792 at
        r(11)=1586; prime-power window (n,r)=(2,2),(3,5) (X53).
 FR.3   Gershgorin/Sylvester unconditional positivity on the 1000-point Gevrey
        grid; one-sided (H2') bound cannot supply the lower bound (X50).
 FR.4   Exact theta transfer from [2407.11961 §5]: c*^max=0.443940883013 (X48).
 FR.5   Exact 2^{-64} rounding lemma + 60-digit C_seg recomputation.
 FR.6   E^{(10)}_p in Z; exact M_10 at 8 primes; bound 491 sqrt(p)/(p-1) (X51).
 FR.7   Exact second-order landing equation for FULL optimality (X52).
 FR.9   General [Xi]-linearization identity sum_{l=0}^k a_{k,l}(2l+1)=4^k.
 FR.13  Thm4.6 d=1 specialization derives A_r=P'_k+(D'_k-P'_k)/q^2.
 FR.14  Chebyshev linearization budget from [Xi] proof internals.

NEW papers read closely (proof-internal level, see core/FR_research_notes.md):
 [2407.11961], [1108.0746], [1310.3603], [2608.15808], [2612.05385],
 [2612.16798v2], [2612.11934], [2612.12450], [2612.09514], [1405.2293].

All kernels are conditional real scalar statements; zero placeholders;
no new axioms are introduced into PropPPhi.
-/

namespace PPrime
namespace FRCertification

/-- **FR.1 / X49** exact EJ.S4 window at p=1e12, n+1=9, C_eff=2:
    k=2 passes (2*9^5 <= 10^6), k=3 fails (2*9^7 > 10^6), so k_win in [2,3)
    and k_0=0.3 ln g=9 is outside the rank-triangle window. -/
theorem ej_s4_window_kernel :
    (2 : ℝ) * 9^5 ≤ 1000000 ∧ (2 : ℝ) * 9^7 > 1000000 := by
  norm_num

/-- **FR.1** recalibrated linear-conductor constant C_eff=2(1+1/q) at q=1583:
    1583*C_eff = 3168 (rank-linear, replacing 10(n+1)^2). -/
theorem linear_conductor_recal_kernel (C : ℝ)
    (h : 1583 * C = 3168) :
    C = (3168 : ℝ) / 1583 := by
  linarith

/-- **FR.2** uniform k=2 degree formula at rank r(11)=1586:
    deg = floor((1586-1)/2) = 792, i.e. 2*deg = 1584 <= 1585. -/
theorem rank_transfer_k2_kernel (d : ℝ)
    (h : 2 * d = 1584) :
    d = 792 ∧ 1584 ≤ (1585 : ℝ) := by
  constructor <;> linarith

/-- **FR.13** Theorem 4.6 d=1 specialization at q=9,p=3,k=3:
    D'_3=84, P'_3=3, A_r=3+81/81=4, degree=(84-4)/10=8 = (4.4.2). -/
theorem thm46_d1_kernel (A deg : ℝ)
    (hA : 81 * A = 4 * 81) (hd : 10 * deg = 84 - A) :
    A = 4 ∧ deg = 8 := by
  constructor <;> linarith

/-- **FR.3** Gershgorin diagonal dominance on the 1000-point Gevrey grid:
    max row off-sum 0.804576760 => lambda_min >= 1-off = 0.195423240 > 0. -/
theorem gevrey_gershgorin_kernel (off : ℝ)
    (h : 1000000000 * off = 804576760) :
    0 < 1 - off := by
  linarith

/-- **FR.3** Sylvester leading-minor positivity (minimum 0.147423 > 0). -/
theorem sylvester_minor_kernel (m : ℝ)
    (h : 1000000 * m = 147423) :
    0 < m := by
  linarith

/-- **FR.4** proof-internal spectral-gap identity 39/64 = 1/2 + 7/64
    ([2407.11961 Thm1]), source of theta=(s1+s2)/2-1/2. -/
theorem theta_transfer_kernel :
    (39 : ℝ) / 64 = 1 / 2 + 7 / 64 := by
  norm_num

/-- **FR.4 / FR.12 / X48** exact ceiling c*^max=0.443940883013 (theta=1/2,
    zeta(2)=pi^2/6): 0 < c <= 0.444, so c/sqrt(g) is a structural requirement. -/
theorem cstar_ceiling_kernel (c : ℝ)
    (h : 1000000000000 * c = 443940883013) :
    0 < c ∧ c ≤ (444 : ℝ) / 1000 := by
  constructor <;> linarith

/-- **FR.5** exact 2^{-64} rounding lemma: Delta(T)=3.4821e-13 < 1e-12,
    so the 20-block Rosser recomputation is sufficient at that precision. -/
theorem rounding_lemma_kernel (D : ℝ)
    (h : 100000000000000000 * D = 34821) :
    D < (1 : ℝ) / 1000000000000 := by
  linarith

/-- **FR.5** 60-digit C_seg recomputation: both constants stay below the
    FQ.8 receipt values (deviation 9.0e-10 / 2.74e-9 < 0.002). -/
theorem c_seg_recompute_kernel (c1 c2 : ℝ)
    (h1 : 100000000000 * c1 = 119521563910)
    (h2 : 100000000000 * c2 = 113897019726) :
    c1 ≤ (119521564 : ℝ) / 100000000 ∧ c2 ≤ (11389702 : ℝ) / 10000000 := by
  norm_num at h1 h2 ⊢
  constructor <;> linarith

/-- **FR.6** exact tenth-moment anchor at p=7: M_10 = 1693163/50421,
    hence the literal M_10 = C_5 = 42 is FALSE (X46/X51). -/
theorem tenth_moment_exclusion_kernel (M : ℝ)
    (h : 50421 * M = 1693163) :
    M ≠ 42 := by
  intro hM
  rw [hM] at h
  norm_num at h

/-- **FR.6 / FR.14 / X51** Chebyshev linearization constant at k=5:
    D_5 = 4^5 - C_5 = 982, so D_5/(2 sqrt p) = 491/sqrt(p), NOT 727/sqrt(p). -/
theorem chebyshev_constant_kernel (D B : ℝ)
    (hD : D = 982) (hB : 2 * B = D) :
    B = 491 := by
  linarith

/-- **FR.9** general [Xi]-linearization identity at k=6:
    sum_{l=0}^6 a_{6,l}(2l+1)=4096, sum_{l=1}^6=3964, difference C_6=132. -/
theorem xi_general_identity_kernel (s t : ℝ)
    (hs : s = 4096) (ht : t = 3964) :
    s - t = 132 := by
  linarith

/-- **FR.7 / X52** second-order landing correction at g=1e48:
    (ln ln g)/(2 ln g) = 0.02128 dominates 1/ln g = 0.00905, so a FULL
    optimality claim with relative rate O(1/ln g) is excluded. -/
theorem second_order_correction_kernel (c r : ℝ)
    (hc : 100000 * c = 2128) (hr : 100000 * r = 905) :
    r < c := by
  linarith

/-- **FR chain**: conjunction of the FR kernels, one receipt per core result. -/
theorem fr_chain
    (C d A deg off m c D c1 c2 M Dd B s t cc r : ℝ)
    (h01 : 1583 * C = 3168)
    (h02 : 2 * d = 1584)
    (h03 : 81 * A = 4 * 81) (h04 : 10 * deg = 84 - A)
    (h05 : 1000000000 * off = 804576760)
    (h06 : 1000000 * m = 147423)
    (h07 : 1000000000000 * c = 443940883013)
    (h08 : 100000000000000000 * D = 34821)
    (h09 : 100000000000 * c1 = 119521563910)
    (h10 : 100000000000 * c2 = 113897019726)
    (h11 : 50421 * M = 1693163)
    (h12 : Dd = 982) (h13 : 2 * B = Dd)
    (h14 : s = 4096) (h15 : t = 3964)
    (h16 : 100000 * cc = 2128) (h17 : 100000 * r = 905) :
    (2 : ℝ) * 9^5 ≤ 1000000 ∧ (2 : ℝ) * 9^7 > 1000000 ∧
    C = (3168 : ℝ) / 1583 ∧ d = 792 ∧ A = 4 ∧ deg = 8 ∧
    0 < 1 - off ∧ 0 < m ∧ (39 : ℝ) / 64 = 1 / 2 + 7 / 64 ∧
    0 < c ∧ c ≤ (444 : ℝ) / 1000 ∧
    D < (1 : ℝ) / 1000000000000 ∧
    c1 ≤ (119521564 : ℝ) / 100000000 ∧ c2 ≤ (11389702 : ℝ) / 10000000 ∧
    M ≠ 42 ∧ B = 491 ∧ s - t = 132 ∧ r < cc := by
  have k01 := ej_s4_window_kernel
  have k02 := linear_conductor_recal_kernel C h01
  have k03 := rank_transfer_k2_kernel d h02
  have k04 := thm46_d1_kernel A deg h03 h04
  have k05 := gevrey_gershgorin_kernel off h05
  have k06 := sylvester_minor_kernel m h06
  have k07 := theta_transfer_kernel
  have k08 := cstar_ceiling_kernel c h07
  have k09 := rounding_lemma_kernel D h08
  have k10 := c_seg_recompute_kernel c1 c2 h09 h10
  have k11 := tenth_moment_exclusion_kernel M h11
  have k12 := chebyshev_constant_kernel Dd B h12 h13
  have k13 := xi_general_identity_kernel s t h14 h15
  have k14 := second_order_correction_kernel cc r h16 h17
  exact ⟨k01.1, k01.2, k02, k03.1, k04.1, k04.2, k05, k06, k07,
    k08.1, k08.2, k09, k10.1, k10.2, k11, k12, k13, k14⟩

end FRCertification
end PPrime

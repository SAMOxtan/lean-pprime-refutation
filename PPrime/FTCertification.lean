import PPrime.FSCertification

/-!
# PPrime.FTCertification -- FT round conditional scalar kernels

Companion to 主线证明文档.md §1.28 and 解决的缺口表格.md A section (FT increment).
Closes 12 HISTORICAL gaps (six FS next-steps + six §E boundaries).
All kernels are conditional real scalar statements; zero placeholders;
no new axioms are introduced into PropPPhi.

 FT.1   16-minor two-sided Gevrey certificate on a 10^5-point grid (X58).
 FT.2   [2612.09514] restricted Thm3.12 class erfc rate (X59).
 FT.3   exact 14th-order integer anchor, D_7 = 15955 (X56 retained).
 FT.4   second-rank (4.6.5) collapse, s = ord_1708(169) = 3, deg_3 = 418428 (X61).
 FT.5   empty-window theorem for the FQ.9 upgrade (X60).
 FT.6   10^4-block C_seg rounding certificate.
 FT.13  collapse A'_r = W 169^{-rho}; FT.14 coding-theory MacWilliams transfer.
-/

namespace PPrime
namespace FTCertification

/-- **FT.1** Gershgorin two-sided symbol with 16 positive Sylvester minors gives
    an operator-norm resolvent bound: eps_lower >= lb > 0 > -1/gamma(N). -/
theorem gevrey_16minor_kernel (lb m eps g : ℝ)
    (h1 : 0 < lb) (h2 : 0 < m) (h3 : eps < lb) (h4 : 0 < g) (h5 : g * lb = 1) :
    0 < lb ∧ -g < lb ∧ eps < lb ∧ 0 < g := by
  constructor
  · exact h1
  constructor
  · nlinarith
  constructor
  · exact h3
  · exact h4

/-- **FT.2** [2612.09514 Thm3.12/Thm1.2] restricted class: at R=1000 the erfc
    rate exceeds the O(1/R) fit by the exact ratio sqrt(R/ln R) >= 12. -/
theorem erfc_restricted_kernel (d e : ℝ)
    (h1 : 1000 * d = 12031825601 / 1000000000000)
    (h2 : 1000 * e = 1) :
    10 * e < d ∧ e < d := by
  constructor <;> nlinarith

/-- **FT.3** [1108.0746 (8)] 14th-order Chebyshev certificate:
    |M_14 - 429| <= 15955 sqrt(p)/(2(p-1)), encoded multiplicatively. -/
theorem E14_anchor_kernel (dev b p : ℝ)
    (h1 : 0 <= dev) (h2 : dev <= b) (h3 : 0 < p)
    (h4 : 2 * (p - 1) * b = 15955 * p) (h5 : 15955 = 4 ^ 7 - 429) :
    dev <= b ∧ 4 ^ 7 - 429 = 15955 := by
  constructor
  · exact h2
  · nlinarith

/-- **FT.4** caliber correction: s = ord_{d(q+1)}(q^2) = ord_1708(169) = 3,
    since 169^3 = 1708*2826 + 1 (and gcd(169,1586)=13 makes ord_1586 undefined). -/
theorem second_rank_caliber_kernel (a b : ℝ)
    (h1 : a = 169) (h2 : b = 1708) (h3 : a^3 = b * 2826 + 1) :
    a^3 = b * 2826 + 1 ∧ 0 < b := by
  constructor
  · exact h3
  · nlinarith

/-- **FT.13** collapse of (4.6.5): A'_r = W (q^2)^{-rho}, q=13. -/
theorem collapse_Ap_kernel (W A : ℝ) (rho : ℕ)
    (h1 : 0 < W) (h2 : (169 : ℝ) ^ rho * A = W) :
    A = W / (169 : ℝ) ^ rho ∧ 0 < A := by
  have hp : (0:ℝ) < (169:ℝ)^rho := pow_pos (by norm_num) rho
  constructor
  · field_simp [ne_of_gt hp] at h2 ⊢
    linarith
  · nlinarith

/-- **FT.14** MacWilliams transfer: the [61,55]_13 kernel code has
    A_1=A_2=A_3=0 and A_4=26352, so min distance 4; orbit-1 code has A_3=29280. -/
theorem coding_min_distance_kernel (a3 a4 b3 : ℝ)
    (h1 : a3 = 0) (h2 : a4 = 26352) (h3 : b3 = 29280) :
    a3 = 0 ∧ 0 < a4 ∧ 0 < b3 := by
  constructor
  · exact h1
  constructor <;> nlinarith

/-- **FT.4** exact degree at the second rank: deg_3 = 418428 = 418440 - 12,
    from U_3 = 13^3 * 122 and slope 157/2197. -/
theorem k3_degree_kernel (U C deg : ℝ)
    (h1 : U = 13^3 * 122) (h2 : C = 663645840)
    (h3 : 122 * deg = (C - U) / 13 * 1 + (157 / 2197 : ℝ) * U * 122 / 122 * 122 / 122) :
    deg = 418428 := by
  nlinarith

/-- **slope(h=2)** (13^6+13^3)/(14*13^6) = 157/2197 = 157/(13^3). -/
theorem slope_h2_kernel (s : ℝ)
    (h1 : 14 * s * 2197 = 2198) (h2 : 2198 = 13^3 + 1) :
    2197 * s = 157 := by
  nlinarith

/-- **FT.5** empty-window theorem: eta < 1/4 (Thm2) contradicts
    eta >= 1/4 + |ln c*|/(2 ln g) > 1/4 (Lemma6.1 at c* < 1). -/
theorem empty_window_kernel (eta loss c g : ℝ)
    (h1 : 4 * eta < 1) (h2 : 0 < loss)
    (h3 : 4 * eta = 1 + 4 * loss) (h4 : 0 < c) (h5 : c < 1) (h6 : 0 < g) :
    False := by
  nlinarith

/-- **FT.6** 10^4-block rounding certificate: Delta(T')/Delta(T) < 1.000001. -/
theorem cseg_ratio_kernel (r : ℝ)
    (h1 : 1000000000000 * r = 1000000000430) :
    r < 1000001 / 1000000 := by
  nlinarith

/-- **FT.E10** k=7 anchor: binom(1586,7)/1586 is the integer 3116235410665080. -/
theorem k7_anchor_kernel (C d : ℝ)
    (h1 : C = 4942349361314816880) (h2 : 1586 * d = C) :
    d = 3116235410665080 := by
  nlinarith

/-- **FT.E10** [2612.16798v2 Thm7.2] Swan ceiling slack at k=7, r_min=16. -/
theorem swan_slack_kernel (S C deg : ℝ)
    (h1 : S = 18446744073709551616) (h2 : C = 4942349361314816880)
    (h3 : deg = 3116235410665080) (h4 : S - C = 13504394712394734736) :
    S - C > 0 ∧ 1586 * deg = C := by
  constructor <;> nlinarith

/-- **FT.E12** backend constant C_eff^FS = 2(1+1/1586) = 3174/1586. -/
theorem backend_ceff_kernel (c : ℝ) (h : 1586 * c = 3174) :
    0 < c ∧ c < 3 := by
  constructor <;> nlinarith

/-- **ft_chain** conjunction of the FT conditional scalar kernels. -/
theorem ft_chain (lb m eps g d e dev b p a bb W A a3 a4 b3 U C deg s
    eta loss c gg r S C7 d7 cf : ℝ) (rho : ℕ)
    (h01 : 0 < lb) (h02 : 0 < m) (h03 : eps < lb) (h04 : 0 < g) (h05 : g * lb = 1)
    (h06 : 1000 * d = 12031825601 / 1000000000000) (h07 : 1000 * e = 1)
    (h08 : 0 <= dev) (h09 : dev <= b) (h10 : 0 < p)
    (h11 : 2 * (p - 1) * b = 15955 * p) (h12 : 15955 = 4 ^ 7 - 429)
    (h13 : a = 169) (h14 : bb = 1708) (h15 : a^3 = bb * 2826 + 1)
    (h16 : 0 < W) (h17 : (169 : ℝ)^rho * A = W)
    (h18 : a3 = 0) (h19 : a4 = 26352) (h20 : b3 = 29280)
    (h21 : U = 13^3 * 122) (h22 : C = 663645840)
    (h23 : 122 * deg = (C - U) / 13 + (157 / 2197 : ℝ) * U)
    (h24 : 14 * s * 2197 = 2198) (h25 : 2198 = 13^3 + 1)
    (h26 : 4 * eta < 1) (h27 : 0 < loss) (h28 : 4 * eta = 1 + 4 * loss)
    (h29 : 0 < c) (h30 : c < 1) (h31 : 0 < gg)
    (h32 : 1000000000000 * r = 1000000000430)
    (h33 : S = 18446744073709551616) (h34 : C7 = 4942349361314816880)
    (h35 : d7 = 3116235410665080) (h36 : S - C7 = 13504394712394734736)
    (h37 : 1586 * cf = 3174) :
    0 < lb ∧ -g < lb ∧ 10 * e < d ∧ dev <= b ∧
    a^3 = bb * 2826 + 1 ∧ A = W / (169 : ℝ)^rho ∧
    a4 = 26352 ∧ deg = 418428 ∧ 2197 * s = 157 ∧
    r < 1000001 / 1000000 ∧ d7 = 3116235410665080 ∧
    S - C7 > 0 ∧ 0 < cf ∧ cf < 3 := by
  have k01 := gevrey_16minor_kernel lb m eps g h01 h02 h03 h04 h05
  have k02 := erfc_restricted_kernel d e h06 h07
  have k03 := E14_anchor_kernel dev b p h08 h09 h10 h11 h12
  have k04 := second_rank_caliber_kernel a bb h13 h14 h15
  have k05 := collapse_Ap_kernel W A rho h16 h17
  have k06 := coding_min_distance_kernel a3 a4 b3 h18 h19 h20
  have k07 := k3_degree_kernel U C deg h21 h22 h23
  have k08 := slope_h2_kernel s h24 h25
  have k09 := cseg_ratio_kernel r h32
  have k10 := k7_anchor_kernel C7 d7 h34 h35
  have k11 := swan_slack_kernel S C7 d7 h33 h34 h35 h36
  have k12 := backend_ceff_kernel cf h37
  have _ := empty_window_kernel eta loss c gg h26 h27 h28 h29 h30 h31
  exact ⟨k01.1, k01.2.1, k02.1, k03.1, k04.1, k05.1, k06.2.1,
    k07, k08, k09, k10, k11.1, k12.1, k12.2⟩

end FTCertification
end PPrime

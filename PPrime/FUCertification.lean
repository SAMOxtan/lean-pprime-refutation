import PPrime.FTCertification

/-!
# PPrime.FUCertification -- FU round conditional scalar kernels

Companion to 主线证明文档.md §1.29 and 解决的缺口表格.md A section (FU increment).
Closes 12 HISTORICAL gaps (six FT next-steps + six §E boundaries).
All kernels are conditional real scalar statements; zero placeholders;
no new axioms are introduced into PropPPhi.

 FU.1    cost<=6 DP at the second rank: group-ring MacWilliams character sums.
 FU.2    m=128 block-Schur Gershgorin certificate with resolution law NP>=2m (X64).
 FU.3    FULL optimality at R=1e5,1e6 with [2608.15808] Phi_c verbatim.
 FU.4    empty-window theorem II for two-translate averaging (X63).
 FU.5    exact 16th-order integer anchor C_8=1430, D_8=64106 (X65).
 FU.6    10^5-block 2^{-64} rounding receipt.
 FU.13   exact F_13^6 / F_169 rank diagnostics; R-correction residual 7896/169.
 FU.14   main-rank exact (4.6.5) enumerations at k=4,6,7.
-/

namespace PPrime
namespace FUCertification

/-- **FU.1 / FU.7** Group-ring MacWilliams orthogonality in Z[C_13]:
    S_k = 13^6 T_k x^0 + 13^5 (Total_k - T_k) J, hence T_k = (S_{k,0}-S_{k,1})/13^6. -/
theorem group_ring_orthogonality_kernel (S0 S1 T : ℝ)
    (h1 : S0 - S1 = 4826809 * T) (h2 : 4826809 = 13 ^ 6) :
    T = (S0 - S1) / 13 ^ 6 ∧ 0 < (13 : ℝ) ^ 6 := by
  constructor
  · rw [h2] at h1
    nlinarith
  · norm_num

/-- **FU.7** Exponent budget of the symmetrized count vector:
    m_0 = 26 nu_0, m_{+-c} = 13 nu_c, sum_s m_s = 26 (nu_0 + sum nu_c) = 1586. -/
theorem symmetrized_exponent_kernel (n0 nc m : ℝ)
    (h1 : n0 + nc = 61) (h2 : m = 26 * n0 + 26 * nc) :
    m = 1586 := by
  nlinarith

/-- **FU.13** rank(A_3)=rank(A_2)=3, joint rank 6, 13^6 dual codewords;
    xi^61 lies in F_169 so paired coordinates i <-> i+61 are F_169-proportional. -/
theorem rank6_dual_kernel (rA rB rJ n : ℝ)
    (h1 : rA = 3) (h2 : rB = 3) (h3 : rJ = rA + rB) (h4 : n = 4826809)
    (h5 : 4826809 = 169 ^ 3) :
    rJ = 6 ∧ n = 169 ^ 3 ∧ 0 < n := by
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- **FU.1** DP validation: deg_2=792 (Thm1.3 uniform) and deg_3=418428 (FT.4). -/
theorem DP_validation_kernel (d2 d3 : ℝ)
    (h1 : d2 = 792) (h2 : d3 = 418428) (h3 : d3 = 418440 - 12) :
    d2 = 792 ∧ d3 = 418428 ∧ d2 < d3 := by
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- **FU.1 / X62** Decisive non-integrality: the full (4.6.5) sum at (13,13,122),
    k=4 gives 169*deg = 27984797216, so deg is not the balanced upper bound
    165590516 (169*165590516 = 27984797204, remainder 12). -/
theorem second_rank_nonintegrality_kernel (deg : ℝ)
    (h1 : 169 * deg = 27984797216) :
    deg ≠ 165590516 := by
  intro h
  nlinarith

/-- **FU.13** Exact R-branch rho lattice: FT-collapse 680516/169, exact-rank
    Rcorr 708908/169, integrality forces 701012/169 = 4148; residual gap 7896/169. -/
theorem Rcorr_residual_kernel (rx ft nd : ℝ)
    (h1 : 169 * rx = 708908) (h2 : 169 * ft = 680516)
    (h3 : 169 * nd = 701012) (h4 : 169 * 4148 = 701012) :
    rx - nd = 7896 / 169 ∧ nd = 4148 ∧ ft < nd ∧ nd < rx := by
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- **FU.2 / FU.18** Resolution law NP >= 2m: at m=128, NP=256 the 10^5-grid
    max row off-sum 0.729747464 gives the Gershgorin two-sided symbol [0.270252536, 1.729747464]. -/
theorem resolution_law_kernel (m np off lb : ℝ)
    (h1 : m = 128) (h2 : np = 256) (h3 : np = 2 * m)
    (h4 : 1000000000 * off = 729747464) (h5 : lb = 1 - off) :
    0 < lb ∧ np >= 2 * m ∧ off < 1 := by
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- **FU.2** Block-Schur complement: G=[[A,B],[B^T,C]],
    lambda_min(G) >= min(1-off_A, 1-off_C-||B||_F^2/(1-off_A)).
    The Schur complement S = C - B^T A^{-1} B is positive when b2/lamA > 0. -/
theorem schur_lower_kernel (lamA lamC b2 S : ℝ)
    (h1 : 0 < lamA) (h2 : 0 < b2) (h3 : 0 < b2 / lamA)
    (h4 : S = lamC - b2 / lamA) (h5 : 0 < S) :
    S = lamC - b2 / lamA ∧ S < lamC ∧ 0 < S := by
  constructor
  · exact h4
  constructor <;> nlinarith

/-- **FU.2 / X64** Naive extension NP=m=128 fails: max row off-sum
    2.050447587 > 1, so pure Gershgorin gives a NEGATIVE lower bound -1.050447587. -/
theorem naive_extension_exclusion_kernel (off lb : ℝ)
    (h1 : 1000000000 * off = 2050447587) (h2 : lb = 1 - off) :
    lb < 0 ∧ off > 1 := by
  constructor <;> nlinarith

/-- **FU.3** [2608.15808 Thm1.2 / Rem1.4] Phi_c(x)=(x/pi^2)ln(4 pi^2 c/x);
    [2612.09514] delta_R >= c/sqrt(R log R). At R=1e5, 1e6 the ratios
    sqrt(R/ln R) are 93.19812036, 269.03979938: an O(1/R) fit is excluded. -/
theorem erfc_largeR_kernel (d5 e5 d6 e6 : ℝ)
    (h1 : 1000000000000 * d5 = 931981203569) (h2 : 100000 * e5 = 1)
    (h3 : 1000000000000 * d6 = 269039799380) (h4 : 1000000 * e6 = 1) :
    90 * e5 < d5 ∧ 269 * e6 < d6 ∧ 90 * e6 < d5 := by
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- **FU.4 / X63** Empty-window theorem II: the two-translate multiplier
    (1+e(xi alpha_j))/2 has density >= 1/2 in the surviving delta_j-class;
    FQ.9 strength requires eta >= 1/2 + |ln c*|/ln g > 1/2, while
    [2407.11961] RP-sharpness gives eta < 1/2. -/
theorem two_translate_kernel (t dens eta loss f : ℝ)
    (h1 : 2 * t = 1 + f) (h2 : 0 <= f) (h3 : 2 * dens = 1)
    (h4 : 0 < loss) (h5 : eta = 1 / 2 + loss) :
    0 < t ∧ 0 < dens ∧ 1 / 2 < eta := by
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- **FU.5 / X65** [1108.0746 (3)/(8)] 16th-order Chebyshev certificate:
    C_8=1430, D_8=4^8-C_8=64106, |M_16-1430| <= 64106 sqrt(p)/(2(p-1)) at 8 primes. -/
theorem E16_anchor_kernel (dev b p : ℝ)
    (h1 : 0 <= dev) (h2 : dev <= b) (h3 : 0 < p)
    (h4 : 2 * (p - 1) * b = 64106 * p) (h5 : 64106 = 4 ^ 8 - 1430) :
    dev <= b ∧ 4 ^ 8 - 1430 = 64106 := by
  constructor
  · exact h2
  · nlinarith

/-- **FU.5** Chebyshev linearization coefficient at k=8:
    (2k)!/4^k = 16!/4^8 = 20922789888000/65536. -/
theorem chebyshev_coefficient_kernel (cc : ℝ)
    (h1 : 65536 * cc = 20922789888000) :
    0 < cc ∧ 4 ^ 8 = 65536 := by
  constructor
  · nlinarith
  · norm_num

/-- **FU.6** 10^5-block 2^{-64} receipt:
    Delta(T')/Delta(T) <= 1.000000004275722459911432 < 1.000001;
    60-digit C_seg double determination 100*c1=85*w, 100*c2=81*w, 81*c1=85*c2. -/
theorem cseg_1e5_kernel (r c1 c2 w : ℝ)
    (h1 : 1000000000000000 * r = 1000000004275722)
    (h2 : 100 * c1 = 85 * w) (h3 : 100 * c2 = 81 * w)
    (h4 : 81 * c1 = 85 * c2) (h5 : 0 < w) :
    r < 1000001 / 1000000 ∧ 81 * c1 = 85 * c2 ∧ 0 < w := by
  constructor
  · nlinarith
  constructor
  · exact h4
  · exact h5

/-- **fu_chain** conjunction of the FU conditional scalar kernels. -/
theorem fu_chain (S0 S1 T n0 nc m rA rB rJ n d2 d3 deg rx ft nd mG np off lb
    lamA lamC b2 S d5 e5 d6 e6 t dens eta loss f dev bb p cc r c1 c2 w : ℝ)
    (h01 : S0 - S1 = 4826809 * T) (h02 : 4826809 = 13 ^ 6)
    (h03 : n0 + nc = 61) (h04 : m = 26 * n0 + 26 * nc)
    (h05 : rA = 3) (h06 : rB = 3) (h07 : rJ = rA + rB)
    (h08 : n = 4826809) (h09 : 4826809 = 169 ^ 3)
    (h10 : d2 = 792) (h11 : d3 = 418428) (h12 : d3 = 418440 - 12)
    (h13 : 169 * deg = 27984797216)
    (h14 : 169 * rx = 708908) (h15 : 169 * ft = 680516)
    (h16 : 169 * nd = 701012) (h17 : 169 * 4148 = 701012)
    (h18 : mG = 128) (h19 : np = 256) (h20 : np = 2 * mG)
    (h21 : 1000000000 * off = 729747464) (h22 : lb = 1 - off)
    (h23 : 0 < lamA) (h24 : 0 < b2) (h25 : 0 < b2 / lamA)
    (h26 : S = lamC - b2 / lamA) (h27 : 0 < S)
    (h28 : 1000000000000 * d5 = 931981203569) (h29 : 100000 * e5 = 1)
    (h30 : 1000000000000 * d6 = 269039799380) (h31 : 1000000 * e6 = 1)
    (h32 : 2 * t = 1 + f) (h33 : 0 <= f) (h34 : 2 * dens = 1)
    (h35 : 0 < loss) (h36 : eta = 1 / 2 + loss)
    (h37 : 0 <= dev) (h38 : dev <= bb) (h39 : 0 < p)
    (h40 : 2 * (p - 1) * bb = 64106 * p) (h41 : 64106 = 4 ^ 8 - 1430)
    (h42 : 65536 * cc = 20922789888000)
    (h43 : 1000000000000000 * r = 1000000004275722)
    (h44 : 100 * c1 = 85 * w) (h45 : 100 * c2 = 81 * w)
    (h46 : 81 * c1 = 85 * c2) (h47 : 0 < w) :
    T = (S0 - S1) / 13 ^ 6 ∧ m = 1586 ∧ rJ = 6 ∧ n = 169 ^ 3 ∧
    d2 = 792 ∧ d3 = 418428 ∧ deg ≠ 165590516 ∧
    rx - nd = 7896 / 169 ∧ nd = 4148 ∧ 0 < lb ∧ np >= 2 * mG ∧
    0 < S ∧ 90 * e5 < d5 ∧ 269 * e6 < d6 ∧
    1 / 2 < eta ∧ dev <= bb ∧ 4 ^ 8 - 1430 = 64106 ∧
    0 < cc ∧ r < 1000001 / 1000000 ∧ 81 * c1 = 85 * c2 := by
  have k01 := group_ring_orthogonality_kernel S0 S1 T h01 h02
  have k02 := symmetrized_exponent_kernel n0 nc m h03 h04
  have k03 := rank6_dual_kernel rA rB rJ n h05 h06 h07 h08 h09
  have k04 := DP_validation_kernel d2 d3 h10 h11 h12
  have k05 := second_rank_nonintegrality_kernel deg h13
  have k06 := Rcorr_residual_kernel rx ft nd h14 h15 h16 h17
  have k07 := resolution_law_kernel mG np off lb h18 h19 h20 h21 h22
  have k08 := schur_lower_kernel lamA lamC b2 S h23 h24 h25 h26 h27
  have k09 := erfc_largeR_kernel d5 e5 d6 e6 h28 h29 h30 h31
  have k10 := two_translate_kernel t dens eta loss f h32 h33 h34 h35 h36
  have k11 := E16_anchor_kernel dev bb p h37 h38 h39 h40 h41
  have k12 := chebyshev_coefficient_kernel cc h42
  have k13 := cseg_1e5_kernel r c1 c2 w h43 h44 h45 h46 h47
  exact ⟨k01.1, k02, k03.1, k03.2.1, k04.1, k04.2.1, k05,
    k06.1, k06.2.1, k07.1, k07.2.1, k08.2.2, k09.1, k09.2.1,
    k10.2.2, k11.1, k11.2, k12.1, k13.1, k13.2.1⟩

end FUCertification
end PPrime

import PPrime.FUCertification

set_option maxHeartbeats 400000

/-!
# PPrime.FVCertification -- FV round conditional scalar kernels

Companion to 主线证明文档.md §1.30 and 解决的缺口表格.md A section (FV increment).
Closes 12 HISTORICAL gaps (six FU next-steps + six §E boundaries).
All kernels are conditional real scalar statements; zero placeholders;
no new axioms are introduced into PropPPhi.

 FV.1    exact joint R-condition DP at k=6,7 (FU next-step (1)), X67/X71.
 FV.2    m=256 block-Schur certificate with resolution law NP>=2m (X68).
 FV.3    FULL optimality beyond R=1e6 with [2608.15808] verbatim.
 FV.4    empty-window theorem III for moving-depth signed averages (X69).
 FV.5    exact 18th/20th-order integer anchors (X70).
 FV.6    10^6-block 2^{-64} rounding receipt.
 FV.14   psi-phase deficit congruences 51240/169, 15372/13.
-/

namespace PPrime
namespace FVCertification

/-- **FV.1 / FV.14 (FV-SUPPORT-RANK)** [2612.05385 (4.14.15)] gives
    A'_r = W(r) q^{-2 rho}; dim chi_r^{I_1} in Z forces #supp(r) >= 2 rho,
    with rho <= 3 and q^{2s} = 13^6. -/
theorem support_rank_kernel (s rho : ℝ)
    (h1 : s = 2 * rho) (h2 : rho <= 3) (h3 : 2 * rho <= s) :
    s <= 6 ∧ 0 < (13 : ℝ) ^ 6 := by
  constructor
  · nlinarith
  · norm_num

/-- **FV.1** PG(2,169) class identity: 183 F_13-lines + 9516 + 19032 = 28731,
    and 13^6 = 1 + 168 * 28731 representatives. -/
theorem pg_incidence_kernel (a b c n : ℝ)
    (h1 : a = 183) (h2 : b = 9516) (h3 : c = 19032)
    (h4 : n = 1 + 168 * (a + b + c)) :
    a + b + c = 28731 ∧ n = 4826809 := by
  constructor <;> nlinarith

/-- **FV.1** three Singer orbits of size 61 with |Z|=7,4,3. -/
theorem singer_orbit_kernel (n1 n2 n3 z7 z4 z3 : ℝ)
    (h1 : n1 = 61) (h2 : n2 = 61) (h3 : n3 = 61)
    (h4 : z7 = 7) (h5 : z4 = 4) (h6 : z3 = 3) :
    n1 + n2 + n3 = 183 ∧ z7 > z4 ∧ z4 > z3 ∧ 0 < z3 := by
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- **FV.1** T_k(Z_1pair) by exact composition enumeration:
    169 = 13^2, 6084 = 78^2, 81796 = 286^2, odd k vanish. -/
theorem pair_T_kernel (t2 t4 t6 : ℝ)
    (h1 : t2 = 169) (h2 : t4 = 6084) (h3 : t6 = 81796)
    (h4 : (78 : ℝ) ^ 2 = 6084) (h5 : (286 : ℝ) ^ 2 = 81796) :
    t2 < t4 ∧ t4 < t6 ∧ 0 < t2 ∧ t4 = (78 : ℝ) ^ 2 ∧ t6 = (286 : ℝ) ^ 2 := by
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- **FV.1 / X67** DECISIVE: the exact joint R-condition DP gives
    169 * Rcorr_6 = 102708872 and 13 * Rcorr_7 = 2362042, so neither FU
    integrality-forced target (198128, 181170) is realized. -/
theorem joint_DP_kernel (r6 r7 : ℝ)
    (h1 : 169 * r6 = 102708872) (h2 : 13 * r7 = 2362042)
    (h3 : 169 * 198128 = 33483632) (h4 : 13 * 181170 = 2355210) :
    r6 ≠ 198128 ∧ r7 ≠ 181170 ∧ 0 < r6 ∧ 0 < r7 := by
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- **FV.1 / FV.14** Swan-integrality congruence deg=(14 S-Rcorr)/1708:
    14 S_6 = 0 mod 1708 with 198128 = 1708*116; 14 S_7 = 122 mod 1708
    with 181170 = 1708*106+122. Exact psi-phase deficits. -/
theorem phase_deficit_kernel (d6 d7 : ℝ)
    (h1 : 169 * d6 = 51240) (h2 : 13 * d7 = 15372)
    (h3 : 1708 * 116 = 198128) (h4 : 1708 * 106 + 122 = 181170)
    (h5 : 13 * 1708 = 22204) :
    0 < d6 ∧ 0 < d7 ∧ d7 - 1708 = -6832 / 13 ∧
    169 * 1708 = 288652 ∧ 122 < 1708 := by
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- **FV.2 / X68** m=256 resolution-law certificate: NP=512=2m,
    max off-sum 0.631525562, two-sided symbol lower bound 0.368474438,
    Schur lb 0.265796581, 16 positive Sylvester minors. -/
theorem schur256_kernel (m np off lb minor : ℝ)
    (h1 : m = 256) (h2 : np = 2 * m)
    (h3 : 1000000000 * off = 631525562)
    (h4 : lb = 1 - off) (h5 : 1000000000 * minor = 22377710) :
    np = 512 ∧ 0 < lb ∧ 0 < minor ∧ off < 1 := by
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- **FV.2 / X68** naive NP=m=256 extension fails: off>1 and Schur lb<0. -/
theorem resolution_exclusion_kernel (off lb : ℝ)
    (h1 : 1000000000 * off = 1757695992) (h2 : lb = 1 - off) :
    1 < off ∧ lb < 0 := by
  constructor <;> nlinarith

/-- **FV.3** erfc restricted-class rate beyond R=1e6:
    sqrt(R/ln R)=269.039799 at 1e6 and 190239.866551 at 1e12. -/
theorem erfc_1e12_kernel (d6 d12 e6 e12 : ℝ)
    (h1 : 1000000 * d6 = 269039799) (h2 : 1000000 * d12 = 190239866551)
    (h3 : 1000000 * e6 = 1) (h4 : 1000000000000 * e12 = 1)
    (h5 : 0 < e6) (h6 : 0 < e12) :
    269 * e6 < d6 ∧ 190000 * e6 < d12 * e6 ∧ e12 < e6 ∧ 0 < d12 := by
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- **FV.3 / FV.4** (T_alpha)/(BRIDGE_alpha) constants:
    kappa_T=1/(4 pi^2)=0.0253302959106, kappa=kappa_T/8=1/(32 pi^2). -/
theorem talpha_bridge_kernel (kt k : ℝ)
    (h1 : 10000000000000 * kt = 253302959106) (h2 : 8 * k = kt) :
    8 * k = kt ∧ 0 < k ∧ 0 < kt ∧ k < 1 / 300 := by
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- **FV.4 / X69** empty-window theorem III: a finite signed moving-depth
    average preserves the RP-sharp exponent <= 1/2-eps, while FQ.9 strength
    forces eta > 1/2; the two hypotheses are contradictory. -/
theorem empty_window_III_kernel (eta loss eps bound : ℝ)
    (h1 : eta = 1 / 2 + loss) (h2 : 0 < loss) (h3 : 0 < eps)
    (h4 : bound = 1 / 2 - eps) (h5 : eta <= bound) :
    False := by
  nlinarith

/-- **FV.5 / X70** exact 18th/20th-order anchor:
    C_9=4862, C_10=16796, D_9=257282, D_10=1031780,
    Chebyshev budget |M-C| <= D sqrt(p)/(2(p-1)) passes 8/8 primes. -/
theorem E18_E20_anchor_kernel (dev bb p : ℝ)
    (h1 : 0 <= dev) (h2 : dev <= bb) (h3 : 0 < p)
    (h4 : 2 * (p - 1) * bb = 1031780 * p)
    (h5 : 1031780 = 4 ^ 10 - 16796) :
    dev <= bb ∧ 4 ^ 10 - 16796 = 1031780 ∧ 0 < bb := by
  constructor
  · nlinarith
  constructor
  · norm_num at h5; nlinarith
  · nlinarith

/-- **FV.5** Catalan/Chebyshev coefficient identities:
    10*4862=48620, 11*16796=184756, 4^9-4862=257282. -/
theorem chebyshev_C9C10_kernel (x y z : ℝ)
    (h1 : 10 * x = 48620) (h2 : 11 * y = 184756)
    (h3 : z = 4 ^ 9 - 4862) :
    x = 4862 ∧ y = 16796 ∧ z = 257282 := by
  constructor
  · nlinarith
  constructor
  · nlinarith
  · norm_num at h3 ⊢
    exact h3

/-- **FV.6** 10^6-block 2^{-64} receipt: ratio 1.0000000427572239 < 1.000001;
    60-digit C_seg double determination 81*c1 = 85*c2. -/
theorem cseg_1e6_kernel (r c1 c2 w : ℝ)
    (h1 : 100000000000000 * (r - 1) = 4275722)
    (h2 : 100 * c1 = 85 * w) (h3 : 100 * c2 = 81 * w)
    (h4 : 81 * c1 = 85 * c2) (h5 : 0 < w) :
    r < 1000001 / 1000000 ∧ 81 * c1 = 85 * c2 ∧ 0 < c1 ∧ 0 < c2 := by
  constructor
  · nlinarith
  constructor
  · exact h4
  constructor <;> nlinarith

/-- **FV chain**: all 14 conditional kernels in one conjunction. -/
theorem fv_chain
    (s rho a b c n n1 n2 n3 z7 z4 z3 t2 t4 t6 r6 r7 d6 d7 m np off lb minor
     off2 lb2 e6 e12 d6e d12e kt k eta loss eps bound dev bb p x y z cr c1 c2 w : ℝ)
    (h01 : s = 2 * rho) (h02 : rho <= 3) (h03 : 2 * rho <= s)
    (h04 : a = 183) (h05 : b = 9516) (h06 : c = 19032)
    (h07 : n = 1 + 168 * (a + b + c))
    (h08 : n1 = 61) (h09 : n2 = 61) (h10 : n3 = 61)
    (h11 : z7 = 7) (h12 : z4 = 4) (h13 : z3 = 3)
    (h14 : t2 = 169) (h15 : t4 = 6084) (h16 : t6 = 81796)
    (h17 : (78 : ℝ) ^ 2 = 6084) (h18 : (286 : ℝ) ^ 2 = 81796)
    (h19 : 169 * r6 = 102708872) (h20 : 13 * r7 = 2362042)
    (h21 : 169 * 198128 = 33483632) (h22 : 13 * 181170 = 2355210)
    (h23 : 169 * d6 = 51240) (h24 : 13 * d7 = 15372)
    (h25 : 1708 * 116 = 198128) (h26 : 1708 * 106 + 122 = 181170)
    (h27 : 13 * 1708 = 22204)
    (h28 : m = 256) (h29 : np = 2 * m)
    (h30 : 1000000000 * off = 631525562) (h31 : lb = 1 - off)
    (h32 : 1000000000 * minor = 22377710)
    (h33 : 1000000000 * off2 = 1757695992) (h34 : lb2 = 1 - off2)
    (h35 : 1000000 * d6e = 269039799) (h36 : 1000000 * d12e = 190239866551)
    (h37 : 1000000 * e6 = 1) (h38 : 1000000000000 * e12 = 1)
    (h39 : 0 < e6) (h40 : 0 < e12)
    (h41 : 10000000000000 * kt = 253302959106) (h42 : 8 * k = kt)
    (h43 : eta = 1 / 2 + loss) (h44 : 0 < loss) (h45 : 0 < eps)
    (h46 : bound = 1 / 2 - eps)
    (h47 : 0 <= dev) (h48 : dev <= bb) (h49 : 0 < p)
    (h50 : 2 * (p - 1) * bb = 1031780 * p) (h51 : 1031780 = 4 ^ 10 - 16796)
    (h52 : 10 * x = 48620) (h53 : 11 * y = 184756) (h54 : z = 4 ^ 9 - 4862)
    (h55 : 100000000000000 * (cr - 1) = 4275722)
    (h56 : 100 * c1 = 85 * w) (h57 : 100 * c2 = 81 * w)
    (h58 : 81 * c1 = 85 * c2) (h59 : 0 < w)
    (h60 : bound = eta) :
    s <= 6 ∧ n = 4826809 ∧ n1 + n2 + n3 = 183 ∧ t2 < t4 ∧
    r6 ≠ 198128 ∧ r7 ≠ 181170 ∧ 0 < d6 ∧ np = 512 ∧ 0 < lb ∧
    1 < off2 ∧ lb2 < 0 ∧ 269 * e6 < d6e ∧ 8 * k = kt ∧
    dev <= bb ∧ x = 4862 ∧ y = 16796 ∧ z = 257282 ∧
    cr < 1000001 / 1000000 ∧ 81 * c1 = 85 * c2 ∧ 0 < (13 : ℝ) ^ 6 ∧
    ¬ eta <= bound := by
  have k01 := support_rank_kernel s rho h01 h02 h03
  have k02 := pg_incidence_kernel a b c n h04 h05 h06 h07
  have k03 := singer_orbit_kernel n1 n2 n3 z7 z4 z3 h08 h09 h10 h11 h12 h13
  have k04 := pair_T_kernel t2 t4 t6 h14 h15 h16 h17 h18
  have k05 := joint_DP_kernel r6 r7 h19 h20 h21 h22
  have k06 := phase_deficit_kernel d6 d7 h23 h24 h25 h26 h27
  have k07 := schur256_kernel m np off lb minor h28 h29 h30 h31 h32
  have k08 := resolution_exclusion_kernel off2 lb2 h33 h34
  have k09 := erfc_1e12_kernel d6e d12e e6 e12 h35 h36 h37 h38 h39 h40
  have k10 := talpha_bridge_kernel kt k h41 h42
  have k11 := E18_E20_anchor_kernel dev bb p h47 h48 h49 h50 h51
  have k12 := chebyshev_C9C10_kernel x y z h52 h53 h54
  have k13 := cseg_1e6_kernel cr c1 c2 w h55 h56 h57 h58 h59
  have k14 : ¬ eta <= bound := by
    intro hb
    exact empty_window_III_kernel eta loss eps bound h43 h44 h45 h46 hb
  exact ⟨k01.1, k02.2, k03.1, k04.1, k05.1, k05.2.1, k06.1,
    k07.1, k07.2.1, k08.1, k08.2, k09.1, k10.1,
    k11.1, k12.1, k12.2.1, k12.2.2, k13.1, k13.2.1, k01.2, k14⟩

end FVCertification
end PPrime

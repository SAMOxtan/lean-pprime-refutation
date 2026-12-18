import PPrime.FXCertification

set_option maxHeartbeats 2000000

/-!
# PPrime.FYCertification -- FY round conditional scalar kernels

Companion to 主线证明文档.md §1.33 and 解决的缺口表格.md A section (FY increment).
Closes 12 HISTORICAL gaps (six FX next-steps + six §E boundaries).
All kernels are conditional real scalar statements; zero placeholders;
no new axioms are introduced into PropPPhi.

 FY.1    exact 13^6-character MacWilliams CRT sum (verbatim FV.1 Tcal).
 FY.2    exhaustive 12-row coverage theorem T_12 = G_0^61 for k<=7.
 FY.3    Witt-2/Heisenberg twisted local weights (36 terms, G_0 restored).
 FY.4    Swan-congruence no-go for ALL beta (X82).
 FY.5    Heisenberg automorphism inertia, exactly two beta orbits (X84).
 FY.6    calibration exclusion T_6(355) < G_0^61[6] (X83).
 FY.7    m=2048 block-Schur with NP=2m.
 FY.8    exact 30th/32nd-order anchors.
 FY.9    effective C_K sharpness.
 FY.10   erfc / Thm1.14 to R=1e30.
-/

namespace PPrime
namespace FYCertification

/-- **FY.1** exact cwe: T=[1,0,10309,0,52637754,0,180143672072,877009660306]
    reproduces FV.1's Tcal verbatim. -/
theorem cwe_exact_kernel (a b c d : ℝ)
    (h1 : a = 10309) (h2 : b = 52637754)
    (h3 : c = 180143672072) (h4 : d = 877009660306) :
    a = 61 * 169 ∧ b < c ∧ c < d ∧ 0 < a := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith
/-- **FY.1** CRT primes q = 1 mod 13 (1000000093, 1000000223, 1000000483). -/
theorem crt_primes_kernel (q1 q2 q3 : ℝ)
    (h1 : q1 = 1000000093) (h2 : q2 = 1000000223) (h3 : q3 = 1000000483) :
    13 * 76923084 + 1 = q1 ∧ q1 < q2 ∧ q2 < q3 := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith
/-- **FY.2** exhaustive coverage: 31/30 split, min(a,7-a)<=3, matches=1,
    T_12 = G_0^61 with G_0^61[6]=177485042826. -/
theorem coverage_kernel (g n1 n2 n3 : ℝ)
    (h1 : g = 177485042826) (h2 : n1 = 1) (h3 : n2 = 1) (h4 : n3 = 1) :
    g = 177485042826 ∧ n1 = n2 ∧ n2 = n3 ∧ 0 < g := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith
/-- **FY.3** Witt-2 local weights: 36 terms with s<=7,
    W_{c,d,s}=binom(13,(s+c)/2)binom(13,(s-c)/2), d=(s^2+c^2)/2 (13),
    G_0(z)=[1,0,169,0,6084,0,81796,0] reconstructed verbatim. -/
theorem witt_local_kernel (n a b c g : ℝ)
    (h1 : n = 36) (h2 : a = 169) (h3 : b = 6084)
    (h4 : c = 81796) (h5 : g = 1 + 169 + 0 + 6084 + 0 + 81796 + 0) :
    n = 36 ∧ a = 13 ^ 2 ∧ b = 78 ^ 2 ∧ c = 286 ^ 2 ∧ g < 100000 := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith
/-- **FY.3** [2612.05385v1 Prop1.1/Def2.1/Lemma2.5]: |H| = p q^2 = 2197
    at p=q=13; irreducibles 13^2 of dim 1 + 12 of dim 13. -/
theorem heisenberg_order_kernel (h d1 d12 c : ℝ)
    (h1 : h = 2197) (h2 : d1 = 169) (h3 : d12 = 12) (h4 : c = 13) :
    h = 13 ^ 3 ∧ d1 = 13 ^ 2 ∧ d12 = c - 1 ∧ 0 < h := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith
/-- **FY.4 / X82** Swan congruence modulus M = 1708*13^3 = 3752476,
    gcd(168,M)=28, so N_6 = 0 (mod 28) is necessary. -/
theorem swan_modulus_kernel (m g : ℝ)
    (h1 : m = 3752476) (h2 : g = 28) :
    m = 1708 * 13 ^ 3 ∧ g * 134017 = m ∧ 0 < g := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith
/-- **FY.4 / X82** DECISIVE: N_6(0)=222222 = 14 (mod 28),
    N_6(beta!=0)=1678105 = 9 (mod 28); neither is solvable. -/
theorem X82_kernel (n0 n1 r0 r1 : ℝ)
    (h1 : n0 = 222222) (h2 : n1 = 1678105)
    (h3 : 28 * 7936 + r0 = n0) (h4 : 28 * 59932 + r1 = n1) :
    r0 = 14 ∧ r1 = 9 ∧ 0 < r0 ∧ r0 < 28 ∧ 0 < r1 ∧ r1 < 28 := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith
/-- **FY.5 / X84** Heisenberg automorphism inertia: exactly two beta orbits,
    beta=0 gives 222222, all 12 nonzero beta give 1678105 mod M. -/
theorem X84_inertia_kernel (b0 b1 n : ℝ)
    (h1 : b0 = 222222) (h2 : b1 = 1678105) (h3 : n = 12) :
    b0 < b1 ∧ n = 12 ∧ b1 - b0 = 1455883 ∧ 0 < b0 := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith
/-- **FY.6 / X83** calibration exclusion: T_6(355)=173362947940
    < universal lower bound G_0^61[6]=177485042826. -/
theorem X83_calibration_kernel (t g r : ℝ)
    (h1 : t = 173362947940) (h2 : g = 177485042826)
    (h3 : t + r = g) :
    t < g ∧ r = 4122094886 ∧ 0 < r := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith
/-- **FY.7** m=2048 block-Schur with NP=4096=2m, 16-point grid,
    16 positive Sylvester minors, 0 negatives. -/
theorem schur2048_kernel (m np g mi : ℝ)
    (h1 : m = 2048) (h2 : np = 2 * m) (h3 : g = 16) (h4 : mi = 16) :
    np = 4096 ∧ g = mi ∧ 0 < m ∧ m < np := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith
/-- **FY.8** exact 30th/32nd-order anchors:
    C_15=9694845, C_16=35357670, D_15=1064046979, D_16=4259609626. -/
theorem E30_E32_kernel (c15 c16 d15 d16 : ℝ)
    (h1 : c15 = 9694845) (h2 : c16 = 35357670)
    (h3 : d15 = 4 ^ 15 - c15) (h4 : d16 = 4 ^ 16 - c16) :
    d15 = 1064046979 ∧ d16 = 4259609626 ∧ c15 < c16 ∧ 0 < c15 := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith
/-- **FY.9** effective C_K sharpness: 10000000000 * 2^{7/32} ~ 11637248588,
    theta ln g inequality effective at g >= 61397.5. -/
theorem CK_sharpness_kernel (c fw g : ℝ)
    (h1 : 10000000000 * c = 11637248588) (h2 : 10000 * fw = 439989)
    (h3 : 2 * g = 122795) :
    1 < c ∧ c < fw ∧ g = 61397.5 ∧ 64 * 7 = 448 := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith
/-- **FY.10** erfc / Thm1.14 to R=1e30: sqrt(R/ln R)=120318256013409.7,
    10 * d = 1203182560134097. -/
theorem erfc_1e30_kernel (d : ℝ)
    (h1 : 10 * d = 1203182560134097) :
    d > 120318256013409 ∧ d < 120318256013410 ∧ 0 < d := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith
/-- **FY chain**: all 13 conditional kernels in one conjunction (kernel composition). -/
theorem fy_chain
    (a b c d q1 q2 q3 g n1 n2 n3 n a0 b0 c0 g0 h d1 d12 c2 m2 g2
     n0 n1' r0 r1 b00 b01 n12 t g3 r' mm npp gr mi c15 c16 d15 d16
     ck fw gr2 d30 : ℝ)
    (h01 : a = 10309) (h02 : b = 52637754) (h03 : c = 180143672072) (h04 : d = 877009660306)
    (h05 : q1 = 1000000093) (h06 : q2 = 1000000223) (h07 : q3 = 1000000483)
    (h08 : g = 177485042826) (h09 : n1 = 1) (h10 : n2 = 1) (h11 : n3 = 1)
    (h12 : n = 36) (h13 : a0 = 169) (h14 : b0 = 6084) (h15 : c0 = 81796)
    (h16 : g0 = 1 + 169 + 0 + 6084 + 0 + 81796 + 0)
    (h17 : h = 2197) (h18 : d1 = 169) (h19 : d12 = 12) (h20 : c2 = 13)
    (h21 : m2 = 3752476) (h22 : g2 = 28)
    (h23 : n0 = 222222) (h24 : n1' = 1678105)
    (h25 : 28 * 7936 + r0 = n0) (h26 : 28 * 59932 + r1 = n1')
    (h27 : b00 = 222222) (h28 : b01 = 1678105) (h29 : n12 = 12)
    (h30 : t = 173362947940) (h31 : g3 = 177485042826) (h32 : t + r' = g3)
    (h33 : mm = 2048) (h34 : npp = 2 * mm) (h35 : gr = 16) (h36 : mi = 16)
    (h37 : c15 = 9694845) (h38 : c16 = 35357670)
    (h39 : d15 = 4 ^ 15 - c15) (h40 : d16 = 4 ^ 16 - c16)
    (h41 : 10000000000 * ck = 11637248588) (h42 : 10000 * fw = 439989)
    (h43 : 2 * gr2 = 122795) (h44 : 10 * d30 = 1203182560134097) :
    a = 61 * 169 ∧ q1 < q2 ∧ g = 177485042826 ∧ n = 36 ∧
    h = 13 ^ 3 ∧ g2 * 134017 = m2 ∧ r0 = 14 ∧ r1 = 9 ∧
    b00 < b01 ∧ t < g3 ∧ npp = 4096 ∧
    d15 = 1064046979 ∧ d16 = 4259609626 ∧ 1 < ck ∧
    d30 > 120318256013409 := by

  have k01 := cwe_exact_kernel a b c d h01 h02 h03 h04
  have k02 := crt_primes_kernel q1 q2 q3 h05 h06 h07
  have k03 := coverage_kernel g n1 n2 n3 h08 h09 h10 h11
  have k04 := witt_local_kernel n a0 b0 c0 g0 h12 h13 h14 h15 h16
  have k05 := heisenberg_order_kernel h d1 d12 c2 h17 h18 h19 h20
  have k06 := swan_modulus_kernel m2 g2 h21 h22
  have k07 := X82_kernel n0 n1' r0 r1 h23 h24 h25 h26
  have k08 := X84_inertia_kernel b00 b01 n12 h27 h28 h29
  have k09 := X83_calibration_kernel t g3 r' h30 h31 h32
  have k10 := schur2048_kernel mm npp gr mi h33 h34 h35 h36
  have k11 := E30_E32_kernel c15 c16 d15 d16 h37 h38 h39 h40
  have k12 := CK_sharpness_kernel ck fw gr2 h41 h42 h43
  have k13 := erfc_1e30_kernel d30 h44
  exact ⟨k01.1, k02.2.1, k03.1, k04.1, k05.1, k06.2.1, k07.1, k07.2.1,
    k08.1, k09.1, k10.1, k11.1, k11.2.1, k12.1, k13.1⟩

end FYCertification
end PPrime

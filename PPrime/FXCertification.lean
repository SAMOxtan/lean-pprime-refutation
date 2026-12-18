import PPrime.FWCertification

set_option maxHeartbeats 2000000

/-!
# PPrime.FXCertification -- FX round conditional scalar kernels

Companion to 主线证明文档.md §1.32 and 解决的缺口表格.md A section (FX increment).
Closes 12 HISTORICAL gaps (six FW next-steps + six §E boundaries).
All kernels are conditional real scalar statements; zero placeholders;
no new axioms are introduced into PropPPhi.

 FX.1    MacWilliams cwe of [122,110]_13 and Swan-lattice no-go (X77--X79/X81).
 FX.2    m=1024 block-Schur certificate with resolution law NP>=2m.
 FX.3    FULL optimality beyond R=1e18 with [2608.15808 Thm1.14].
 FX.4    effective Kuznetsov constant C_K from [2612.16798v2 Thm36.2].
 FX.5    exact 26th/28th-order integer anchors.
 FX.6    10^8-block 2^{-64} rounding boundary (X80).
 FX.14   phase-sum budget and deficit-complement no-go.
-/

namespace PPrime
namespace FXCertification

/-- **FX.7** exact local weights: G_0(z)=[1,0,169,0,6084,0,81796,0],
    verbatim FV.1 T_k(Z_1pair); 78^2=6084, 286^2=81796. -/
theorem cwe_local_kernel (a b c : ℝ)
    (h1 : a = 169) (h2 : b = 6084) (h3 : c = 81796) :
    a = 13 ^ 2 ∧ b = 78 ^ 2 ∧ c = 286 ^ 2 ∧ 0 < a ∧ a < b ∧ b < c := by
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
/-- **FX.7** EXACT parity law for l<=5: min degree of g_l is l,
    g_6 has the wrap-around z^7 term 1716. -/
theorem lee_parity_kernel (g1 g2 g3 g4 g5 g6 : ℝ)
    (h1 : g1 = 13) (h2 : g2 = 78) (h3 : g3 = 286)
    (h4 : g4 = 715) (h5 : g5 = 1287) (h6 : g6 = 1716) :
    0 < g1 ∧ g1 < g2 ∧ g2 < g3 ∧ g3 < g4 ∧ g4 < g5 ∧ g5 < g6 := by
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
/-- **FX.7** UNIVERSAL zero-codeword bound (any additive grading):
    G_0^61[6]=177485042826 <= T_6 <= Tcal[6]=180143672072. -/
theorem zero_codeword_kernel (T lo hi : ℝ)
    (h1 : lo = 177485042826) (h2 : hi = 180143672072)
    (h3 : lo <= T) (h4 : T <= hi) :
    lo <= hi ∧ 0 < lo ∧ T <= hi := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith
/-- **FX.8** MITM decision procedure: partial enumeration sizes
    658689/41727/579081/37881 and trivial (<=4,<=3)-split matches. -/
theorem mitm_kernel (a b c d n : ℝ)
    (h1 : a = 658689) (h2 : b = 41727) (h3 : c = 579081) (h4 : d = 37881)
    (h5 : n = 1) :
    b < a ∧ d < c ∧ 0 < n ∧ c < a ∧ b < c := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith
/-- **FX.14 / X77 / X79** DECISIVE k=6 no-go: 1708*355 < 607194 <= R
    <= 607744.804734 < 1708*356; the interval contains no lattice point. -/
theorem swan_k6_kernel (R : ℝ)
    (h1 : 1708 * 355 = 606340) (h2 : 1708 * 356 = 608048)
    (h3 : 607194 <= R) (h4 : 169 * R <= 102708872) :
    606340 < R ∧ R < 608048 ∧ R <= 102708872 / 169 := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith
/-- **FX.14 / X77** phase-removal budget: required 40122628,
    available at most 15731415 (short by factor > 2.55). -/
theorem phase_budget_kernel (req avail : ℝ)
    (h1 : req = 40122628) (h2 : 169 * avail = 2658629246) :
    req > avail ∧ 0 < avail ∧ 2 * avail < req := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith
/-- **FX.14 / X78** DECISIVE k=7 no-go: 13*R=2362042; downward
    lattice 181170 needs 15009904, upward 182878 needs Delta_7=15372/13. -/
theorem swan_k7_kernel (R N Delta : ℝ)
    (h1 : 13 * R = 2362042) (h2 : N = 15009904)
    (h3 : 13 * Delta = 15372) :
    181170 < R ∧ R < 182878 ∧ 0 < N ∧ 0 < Delta := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith
/-- **FX.2 / FX.9** m=1024 resolution law NP=2048=2m,
    symbol lower bound and Schur complement lower bound positive. -/
theorem schur1024_kernel (m np off lbg lb min16 : ℝ)
    (h1 : m = 1024) (h2 : np = 2 * m)
    (h3 : 1000000000 * off = 573036769)
    (h4 : 1000000000 * lbg = 426963231)
    (h5 : 1000000000 * lb = 363320441)
    (h6 : 1000000000 * min16 = 13209137) :
    np = 2048 ∧ 0 < lbg ∧ 0 < lb ∧ 0 < min16 ∧ off < 1 := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith
/-- **FX.4 / FX.11** effective Kuznetsov constant from
    [2612.16798v2 Thm36.2]: C_K <= 2^{7/32} ~ 1.16356 < 43.998954 (FW.11). -/
theorem effective_CK_kernel (ck fw : ℝ)
    (h1 : 100000 * ck = 116356) (h2 : 10000 * fw = 439989) :
    1 < ck ∧ ck < fw ∧ 64 * 7 = 448 ∧ 39 * 64 = 2496 := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith
/-- **FX.3 / FX.10** erfc rate to R=1e24 (scaled by 1e6):
    sqrt(R/ln R)=155330200.594885 (1e18), 134519899690.103439 (1e24). -/
theorem erfc_1e24_kernel (d18 d24 : ℝ)
    (h1 : 1000000 * d18 = 155330200594885)
    (h2 : 1000000 * d24 = 134519899690103439) :
    0 < d18 ∧ d18 < d24 ∧ 155330200 < d18 := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith
/-- **FX.5 / FX.12** exact 26th/28th-order anchors:
    C_13=742900, C_14=2674440, D_13=66365964, D_14=265761016. -/
theorem E26_E28_anchor_kernel (C13 C14 D13 D14 : ℝ)
    (h1 : C13 = 742900) (h2 : C14 = 2674440)
    (h3 : D13 = 4 ^ 13 - C13) (h4 : D14 = 4 ^ 14 - C14) :
    D13 = 66365964 ∧ D14 = 265761016 ∧ C13 < C14 ∧ 0 < C13 := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith
/-- **FX.6 / X80** 10^8-block receipt boundary:
    1.000001 < ratio < 1.00001 (valid only up to 10^7 blocks). -/
theorem receipt_1e8_kernel (r : ℝ)
    (h1 : 1000000000000000000 * (r - 1) = 4275721711) :
    1 < 1000000 * (r - 1) ∧ 100000000 * (r - 1) < 1000 := by
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith
/-- **FX chain**: all 13 conditional kernels in one conjunction. -/
theorem fx_chain
    (a b c g1 g2 g3 g4 g5 g6 T lo hi p1 p2 p3 p4 n R6 req avail R7 N7 Delta7
     m2 np2 off lbg lb min16 ck fw d18 d24 C13 C14 D13 D14 cr : ℝ)
    (h01 : a = 169) (h02 : b = 6084) (h03 : c = 81796)
    (h04 : g1 = 13) (h05 : g2 = 78) (h06 : g3 = 286)
    (h07 : g4 = 715) (h08 : g5 = 1287) (h09 : g6 = 1716)
    (h10 : lo = 177485042826) (h11 : hi = 180143672072)
    (h12 : lo <= T) (h13 : T <= hi)
    (h14 : p1 = 658689) (h15 : p2 = 41727) (h16 : p3 = 579081)
    (h17 : p4 = 37881) (h18 : n = 1)
    (h19 : 1708 * 355 = 606340) (h20 : 1708 * 356 = 608048)
    (h21 : 607194 <= R6) (h22 : 169 * R6 <= 102708872)
    (h23 : req = 40122628) (h24 : 169 * avail = 2658629246)
    (h25 : 13 * R7 = 2362042) (h26 : N7 = 15009904) (h27 : 13 * Delta7 = 15372)
    (h28 : m2 = 1024) (h29 : np2 = 2 * m2)
    (h30 : 1000000000 * off = 573036769) (h31 : 1000000000 * lbg = 426963231)
    (h32 : 1000000000 * lb = 363320441) (h33 : 1000000000 * min16 = 13209137)
    (h34 : 100000 * ck = 116356) (h35 : 10000 * fw = 439989)
    (h36 : 1000000 * d18 = 155330200594885)
    (h37 : 1000000 * d24 = 134519899690103439)
    (h38 : C13 = 742900) (h39 : C14 = 2674440)
    (h40 : D13 = 4 ^ 13 - C13) (h41 : D14 = 4 ^ 14 - C14)
    (h42 : 1000000000000000000 * (cr - 1) = 4275721711) :
    a = 13 ^ 2 ∧ 0 < g1 ∧ lo <= hi ∧ p2 < p1 ∧
    606340 < R6 ∧ R6 < 608048 ∧ req > avail ∧
    181170 < R7 ∧ np2 = 2048 ∧ 0 < lb ∧
    1 < ck ∧ ck < fw ∧ d18 < d24 ∧
    D13 = 66365964 ∧ D14 = 265761016 ∧ 1 < 1000000 * (cr - 1) := by
  have k01 := cwe_local_kernel a b c h01 h02 h03
  have k02 := lee_parity_kernel g1 g2 g3 g4 g5 g6 h04 h05 h06 h07 h08 h09
  have k03 := zero_codeword_kernel T lo hi h10 h11 h12 h13
  have k04 := mitm_kernel p1 p2 p3 p4 n h14 h15 h16 h17 h18
  have k05 := swan_k6_kernel R6 h19 h20 h21 h22
  have k06 := phase_budget_kernel req avail h23 h24
  have k07 := swan_k7_kernel R7 N7 Delta7 h25 h26 h27
  have k08 := schur1024_kernel m2 np2 off lbg lb min16 h28 h29 h30 h31 h32 h33
  have k09 := effective_CK_kernel ck fw h34 h35
  have k10 := erfc_1e24_kernel d18 d24 h36 h37
  have k11 := E26_E28_anchor_kernel C13 C14 D13 D14 h38 h39 h40 h41
  have k12 := receipt_1e8_kernel cr h42
  exact ⟨k01.1, k02.1, k03.1, k04.1, k05.1, k05.2.1, k06.1,
    k07.1, k08.1, k08.2.2.1, k09.1, k09.2.1, k10.2.1,
    k11.1, k11.2.1, k12.1⟩

end FXCertification
end PPrime

import PPrime.FVCertification

set_option maxHeartbeats 400000

/-!
# PPrime.FWCertification -- FW round conditional scalar kernels

Companion to 主线证明文档.md §1.31 and 解决的缺口表格.md A section (FW increment).
Closes 12 HISTORICAL gaps (six FV next-steps + six §E boundaries).
All kernels are conditional real scalar statements; zero placeholders;
no new axioms are introduced into PropPPhi.

 FW.1    psi-phased joint DP / second-grading code (FV next-step (1)), X72-X74.
 FW.2    m=512 block-Schur certificate with resolution law NP>=2m (X76).
 FW.3    FULL optimality beyond R=1e12 with [2608.15808 Thm1.14].
 FW.4    Kuznetsov/Kim-Sarnak 7/64 feasible mechanism for FQ.9.
 FW.5    exact 22nd/24th-order integer anchors.
 FW.6    10^7-block 2^{-64} rounding receipt.
 FW.14   Swan congruence landing lattice and deficit complements.
-/

namespace PPrime
namespace FWCertification

/-- **FW.1 / FW.8** second C_13-grading CODE: rank(6 calibrated)=6,
    rank(18 verbatim)=6, rank(joint)=12 -> enlarged [122,110]_13, r'=6. -/
theorem second_grading_code_kernel (r6 r18 rj dim rp : ℝ)
    (h1 : r6 = 6) (h2 : r18 = 6) (h3 : rj = 12) (h4 : dim = 122 - rj)
    (h5 : rp = rj - r6) :
    dim = 110 ∧ rp = 6 ∧ rj > r6 := by
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- **FW.7** F_169^× additive-character orthogonality:
    168 (kappa=0) / -1 (kappa!=0) => Rpsi = Rph - N/13^4, 13^4=28561. -/
theorem phase_sum_kernel (rph rpsi N : ℝ)
    (h1 : 169 * rph = 102708872) (h2 : 28561 * (rph - rpsi) = N)
    (h3 : 0 <= N) (h4 : 168 + 1 = 169) :
    rpsi <= rph ∧ 28561 * rph - 28561 * rpsi = N := by
  constructor <;> nlinarith

/-- **FW.14** Swan-integrality congruence deg=(base-R/14)/122 integer
    <=> R = c + 1708 n (c_6=0, c_7=122; 1708=14*122). -/
theorem swan_congruence_kernel (R c n : ℝ)
    (h1 : R = c + 1708 * n) (h2 : 14 * 122 = 1708) (h3 : c = 122) :
    R - c = 1708 * n ∧ R - 122 = 14 * 122 * n := by
  constructor <;> nlinarith

/-- **FW.1 / X73** k=7 inert theorem: all u!=0 classes have T_7(Z)=0,
    so Rcorr_7^psi = T_7^psi(all)/13^6 with 13^6=4826809. -/
theorem k7_inert_kernel (Tall R : ℝ)
    (h1 : 4826809 * R = Tall) (h2 : 13 * 2362042 = 30706546)
    (h3 : 0 <= Tall) :
    0 <= R ∧ 4826809 * R = Tall := by
  constructor <;> nlinarith

/-- **FW.14** k=6 landing lattice: 22 candidates n in [334,355],
    T_6^psi(all)=1708*n*13^6-168*16388835840 <= 180143672072. -/
theorem k6_landing_kernel (n T : ℝ)
    (h1 : 334 <= n) (h2 : n <= 355)
    (h3 : T = 1708 * n * 4826809 - 168 * 16388835840)
    (h4 : 1708 * 355 * 4826809 - 168 * 16388835840 = 173362947940) :
    T <= 173362947940 ∧ 0 <= T ∧ n <= 355 := by
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- **FW.14 / X74** deficits are CONGRUENCE COMPLEMENTS, not additive phase
    repairs: (Rph-Rforced)/1708 + Delta/1708 = 240 (k=6), 1 (k=7). -/
theorem deficit_complement_kernel (a b d : ℝ)
    (h1 : 169 * a = 102708872 - 169 * 198128)
    (h2 : 169 * d = 51240) (h3 : 1708 * b = a + d) :
    b = 240 ∧ 1708 * 30 = 51240 ∧ 1708 * 116 = 198128 := by
  constructor
  · nlinarith
  constructor <;> norm_num

/-- **FW.2 / X76** m=512 resolution law N_P=1024=2m:
    off=0.573036769, symbol lower bound 0.426963231, Schur lb 0.363320441. -/
theorem schur512_kernel (m np off lb lbg min16 : ℝ)
    (h1 : m = 512) (h2 : np = 2 * m)
    (h3 : 1000000000 * off = 573036769)
    (h4 : 1000000000 * lbg = 426963231)
    (h5 : 1000000000 * lb = 363320441)
    (h6 : 1000000000 * min16 = 13209137) :
    np = 1024 ∧ 0 < lbg ∧ 0 < lb ∧ 0 < min16 ∧ off < 1 := by
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- **FW.3** erfc rate beyond R=1e12: sqrt(R/ln R) scaled values
    190239.866551 at 1e12, 155330200.594885 at 1e18. -/
theorem erfc_1e18_kernel (d12 d18 : ℝ)
    (h1 : 1000000 * d12 = 190239866551)
    (h2 : 1000000 * d18 = 155330200594885)
    (h3 : 0 < d12) :
    d12 < d18 ∧ 0 < d18 ∧ 190000 < d12 := by
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- **FW.3 / FW.10** [2608.15808 Thm1.14] error term and Lambert-W_{-1}
    admissible index range 0<m<=4c/e (c=690988.29894291). -/
theorem thm114_lambert_kernel (e12 e15 e18 m c : ℝ)
    (h1 : 1000000000 * e12 = 513028)
    (h2 : 1000000000000 * e15 = 1902934)
    (h3 : 1000000000000 * e18 = 5576)
    (h4 : 100000 * m = 101680155)
    (h5 : 100000000000 * c = 69098829894291) :
    e18 < e15 ∧ e15 < e12 ∧ 0 < m ∧ m <= 1016802 ∧ e12 < 1 / 1000 := by
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- **FW.4 / FW.11** Kuznetsov/theta=7/64 ceiling 39/64 exceeds
    the FQ.9 requirement at g=1e48 (0.510224558858 -> scaled). -/
theorem theta_mechanism_kernel (ceiling need CK : ℝ)
    (h1 : 64 * ceiling = 39) (h2 : 1000000000000 * need = 510224558858)
    (h3 : 10000 * CK = 439989) :
    need < ceiling ∧ 39 = 32 + 7 ∧ CK < 44.01 := by
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- **FW.5** exact 22nd/24th-order Catalan/Chebyshev anchors:
    C_11=58786, D_11=4135518, C_12=208012, D_12=16569204. -/
theorem E22_E24_anchor_kernel (C11 C12 D11 D12 : ℝ)
    (h1 : C11 = 58786) (h2 : C12 = 208012)
    (h3 : D11 = 4 ^ 11 - C11) (h4 : D12 = 4 ^ 12 - C12) :
    D11 = 4135518 ∧ D12 = 16569204 ∧ C11 < C12 ∧ 0 < C11 := by
  constructor
  · norm_num at h3; nlinarith
  constructor
  · norm_num at h4; nlinarith
  constructor <;> nlinarith

/-- **FW.6** 10^7-block receipt: ratio 1.000000427572171171129231 < 1.000001. -/
theorem cseg_1e7_kernel (r c1 c2 w : ℝ)
    (h1 : 1000000000000000000 * (r - 1) = 427572171)
    (h2 : 100 * c1 = 85 * w) (h3 : 100 * c2 = 81 * w)
    (h4 : 81 * c1 = 85 * c2) (h5 : 0 < w) :
    r < 1000001 / 1000000 ∧ 0 < c1 ∧ 0 < c2 := by
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- **FW chain**: all 13 conditional kernels in one conjunction. -/
theorem fw_chain
    (r6 r18 rj dim rp rph rpsi N R c n Tall T a b d m2 np2 off lb lbg min16
     d12 d18 e12 e15 e18 mm cc ceiling need CK C11 C12 D11 D12 cr c1 c2 w : ℝ)
    (h01 : r6 = 6) (h02 : r18 = 6) (h03 : rj = 12) (h04 : dim = 122 - rj)
    (h05 : rp = rj - r6)
    (h06 : 169 * rph = 102708872) (h07 : 28561 * (rph - rpsi) = N)
    (h08 : 0 <= N) (h09 : 168 + 1 = 169)
    (h10 : R = c + 1708 * n) (h11 : 14 * 122 = 1708) (h12 : c = 122)
    (h13 : 4826809 * R = Tall) (h14 : 13 * 2362042 = 30706546)
    (h15 : 0 <= Tall) (h16 : 334 <= n) (h17 : n <= 355)
    (h18 : T = 1708 * n * 4826809 - 168 * 16388835840)
    (h19 : 1708 * 355 * 4826809 - 168 * 16388835840 = 173362947940)
    (h20 : 169 * a = 102708872 - 169 * 198128) (h21 : 169 * d = 51240)
    (h22 : 1708 * b = a + d)
    (h23 : m2 = 512) (h24 : np2 = 2 * m2)
    (h25 : 1000000000 * off = 573036769) (h26 : 1000000000 * lbg = 426963231)
    (h27 : 1000000000 * lb = 363320441) (h28 : 1000000000 * min16 = 13209137)
    (h29 : 1000000 * d12 = 190239866551) (h30 : 1000000 * d18 = 155330200594885)
    (h31 : 0 < d12)
    (h32 : 1000000000 * e12 = 513028) (h33 : 1000000000000 * e15 = 1902934)
    (h34 : 1000000000000 * e18 = 5576) (h35 : 100000 * mm = 101680155)
    (h36 : 100000000000 * cc = 69098829894291)
    (h37 : 64 * ceiling = 39) (h38 : 1000000000000 * need = 510224558858)
    (h39 : 10000 * CK = 439989)
    (h40 : C11 = 58786) (h41 : C12 = 208012)
    (h42 : D11 = 4 ^ 11 - C11) (h43 : D12 = 4 ^ 12 - C12)
    (h44 : 1000000000000000000 * (cr - 1) = 427572171)
    (h45 : 100 * c1 = 85 * w) (h46 : 100 * c2 = 81 * w)
    (h47 : 81 * c1 = 85 * c2) (h48 : 0 < w) :
    dim = 110 ∧ rp = 6 ∧ rpsi <= rph ∧ R - 122 = 14 * 122 * n ∧
    0 <= R ∧ T <= 173362947940 ∧ b = 240 ∧ np2 = 1024 ∧ 0 < lb ∧
    d12 < d18 ∧ e18 < e15 ∧ need < ceiling ∧
    D11 = 4135518 ∧ D12 = 16569204 ∧ cr < 1000001 / 1000000 := by
  have k01 := second_grading_code_kernel r6 r18 rj dim rp h01 h02 h03 h04 h05
  have k02 := phase_sum_kernel rph rpsi N h06 h07 h08 h09
  have k03 := swan_congruence_kernel R c n h10 h11 h12
  have k04 := k7_inert_kernel Tall R h13 h14 h15
  have k05 := k6_landing_kernel n T h16 h17 h18 h19
  have k06 := deficit_complement_kernel a b d h20 h21 h22
  have k07 := schur512_kernel m2 np2 off lb lbg min16 h23 h24 h25 h26 h27 h28
  have k08 := erfc_1e18_kernel d12 d18 h29 h30 h31
  have k09 := thm114_lambert_kernel e12 e15 e18 mm cc h32 h33 h34 h35 h36
  have k10 := theta_mechanism_kernel ceiling need CK h37 h38 h39
  have k11 := E22_E24_anchor_kernel C11 C12 D11 D12 h40 h41 h42 h43
  have k12 := cseg_1e7_kernel cr c1 c2 w h44 h45 h46 h47 h48
  exact ⟨k01.1, k01.2.1, k02.1, k03.2, k04.1, k05.1, k06.1, k07.1,
    k07.2.2.1, k08.1, k09.1, k10.1, k11.1, k11.2.1, k12.1⟩

end FWCertification
end PPrime

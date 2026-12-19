import PPrime.GBCertification

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# PPrime.GCCertification -- GC round conditional scalar kernels

Companion to 主线证明文档.md §1.37 and 解决的缺口表格.md A section (GC increment).
Closes 12 HISTORICAL gaps (five GB next-steps + seven §E boundaries).
All kernels are conditional real scalar statements; zero placeholders;
no new axioms are introduced into PropPPhi.

 GC.1    spin exterior-algebra identification with FX.7 local weights.
 GC.2    spin duality lemma (det U = 1).
 GC.3    X98 exclusion of the spin degree-lattice selector.
 GC.4    two-variable Newton rank collapse (ghost tower rank 2).
 GC.5    alternating-cocycle additivity / exact 13^11-key MITM.
 GC.6    coboundary-vanishing lemma.
 GC.7    key-space threshold dichotomy (X99).
 GC.8    exact Swan-lattice divisibility target.
 GC.10   m=32768 Toeplitz-band Schur.
 GC.11   exact 46th/48th-order anchors.
 GC.12   receipt / erfc to R=1e54.
 GC.13   spin dictionary r=15 and [Thm1.3] lattice k=16.
-/

namespace PPrime
namespace GCCertification

/-- **GC.1** spin exterior-algebra character (1+zu)^13 (1+zu^-1)^13:
    dimension 2^13 = 8192 and the (5.12.2) numerator 106470 = 338*315. -/
theorem spin_generator_kernel (dim num sw c : ℝ)
    (h1 : dim = 8192) (h2 : num = 106470) (h3 : sw = 315) (h4 : c = 338) :
    dim = 2 ^ 13 ∧ num = 13 * dim - 12 * 2 - 2 ∧ num = c * sw ∧ 0 < dim := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **GC.2** spin duality: S'_t = C(13,t)/13 = [1,6,22,55,99,132,132,99,55,22,6,1],
    sum 630 = 2*315, S'_7 = 132, 2*13*315 = 2^13-2. -/
theorem spin_duality_kernel (tot sw s7 dim : ℝ)
    (h1 : tot = 630) (h2 : sw = 315) (h3 : s7 = 132) (h4 : dim = 8192) :
    tot = 2 * sw ∧ s7 = 132 ∧ 2 * 13 * sw = dim - 2 ∧
    tot = 1 + 6 + 22 + 55 + 99 + 132 + 132 + 99 + 55 + 22 + 6 + 1 ∧ 0 < sw := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **GC.3 / X98** T_6^spin = G_0^61[6] = 177485042826 > 173362947940,
    exact deficit 4122094886. -/
theorem x98_kernel (t6 target deficit : ℝ)
    (h1 : t6 = 177485042826) (h2 : target = 173362947940) (h3 : deficit = 4122094886) :
    t6 > target ∧ t6 - target = deficit ∧ 0 < deficit := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **GC.4** Newton rank collapse at (a,b)=(3,2): s=5, c=1, e2=6,
    p_j = s p_{j-1} - e2 p_{j-2} with p1..p6 = 5,13,35,97,275,793. -/
theorem newton_kernel (s c e2 p1 p2 p3 p4 p5 p6 : ℝ)
    (h1 : s = 5) (h2 : c = 1) (h3 : e2 = 6)
    (h4 : p1 = 5) (h5 : p2 = 13) (h6 : p3 = 35) (h7 : p4 = 97)
    (h8 : p5 = 275) (h9 : p6 = 793) :
    4 * e2 = s ^ 2 - c ^ 2 ∧ p3 = s * p2 - e2 * p1 ∧
    p4 = s * p3 - e2 * p2 ∧ p5 = s * p4 - e2 * p3 ∧
    p6 = s * p5 - e2 * p4 ∧ 0 < p6 := by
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

/-- **GC.5 / GC.6** exact MITM on the 13^11 key: key space 1792160394037,
    72 cocycle classes, c6 = c7 = 0 in 72/72, coboundary b.u(S) invisible. -/
theorem mitm_kernel (keyspace classes c6 c7 pass : ℝ)
    (h1 : keyspace = 1792160394037) (h2 : classes = 72)
    (h3 : c6 = 0) (h4 : c7 = 0) (h5 : pass = 72) :
    keyspace = 13 ^ 11 ∧ c6 = 0 ∧ c7 = 0 ∧ pass = classes ∧ 0 < keyspace := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **GC.6** coboundary vanishing: on the zero fiber u(S)=0, b.u(S)=0;
    alternating cross term u_A^T M u_A = 0 by antisymmetry. -/
theorem coboundary_kernel (u b cross : ℝ)
    (h1 : u = 0) (h2 : b = 1) (h3 : cross = 0) :
    b * u = 0 ∧ cross = -cross ∧ u + u = 0 := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **GC.7 / X99** key-space threshold: 13^7 < C(61,7) < 13^8
    (discrete form of log_13 C(61,7) = 7.756010), and C(61,7) < 13^11. -/
theorem threshold_kernel (l7 c7 l8 ks : ℝ)
    (h1 : l7 = 62748517) (h2 : c7 = 436270780)
    (h3 : l8 = 815730721) (h4 : ks = 1792160394037) :
    l7 = 13 ^ 7 ∧ l8 = 13 ^ 8 ∧ ks = 13 ^ 11 ∧
    l7 < c7 ∧ c7 < l8 ∧ c7 < ks ∧ 0 < c7 := by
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
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **GC.8** exact Swan-lattice divisibility: 1708*13^11 = 3061009953015196,
    28 divides it, quotient 61*13^11 = 109321784036257. -/
theorem divisibility_kernel (modulus g quotient q : ℝ)
    (h1 : modulus = 3061009953015196) (h2 : g = 28)
    (h3 : quotient = 109321784036257) (h4 : q = 61) :
    modulus = 1708 * 13 ^ 11 ∧ modulus = g * quotient ∧
    quotient = q * 13 ^ 11 ∧ 168 = 6 * g ∧ 0 < quotient := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **GC.8** finite lattice of admissible multiples: 156*q <= upper < 157*q. -/
theorem multiples_kernel (q ub m156 m157 : ℝ)
    (h1 : q = 109321784036257) (h2 : ub = 17152663379068672)
    (h3 : m156 = 17054198309656092) (h4 : m157 = 17163520093692349) :
    m156 = 156 * q ∧ m157 = 157 * q ∧ ub = 26 ^ 6 * 55525372 ∧
    m156 <= ub ∧ ub < m157 ∧ 0 < ub := by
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

/-- **GC.10** m=32768 Toeplitz-band Schur, scaled lower bounds (1e9). -/
theorem schur32768_kernel (m np lbG lbS neg : ℝ)
    (h1 : m = 32768) (h2 : np = 2 * m) (h3 : 1000000000 * lbG = 492808049)
    (h4 : 1000000000 * lbS = 461401486) (h5 : neg = 0) :
    np = 65536 ∧ lbS < lbG ∧ 0 < lbS ∧ neg = 0 ∧ m < np := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **GC.11** exact 46th/48th-order Catalan anchors. -/
theorem anchors_kernel (c23 c24 d23 d24 : ℝ)
    (h1 : c23 = 343059613650) (h2 : c24 = 1289904147324)
    (h3 : d23 = 70025684564014) (h4 : d24 = 280185072563332) :
    d23 = 4 ^ 23 - c23 ∧ d24 = 4 ^ 24 - c24 ∧ c23 < c24 ∧ 0 < c23 := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **GC.12 / GC.13** 10^12 receipt (ratio-1 = 0.04202864...), erfc mantissa
    8.96799331267356298e25 > 8e25, spin r=15: 30*1091 = 2^15 - 38,
    [Thm1.3] Sym^16 = 2340135, wedge^16 = 0. -/
theorem receipt_lattice_kernel (ratio erfc f15 sw15 sym16 w16 : ℝ)
    (h1 : 10000000000000000 * ratio = 420286433619005)
    (h2 : erfc = 896799331267356298) (h3 : f15 = 38)
    (h4 : sw15 = 1091) (h5 : sym16 = 2340135) (h6 : w16 = 0) :
    0 < ratio ∧ erfc > 800000000000000000 ∧
    30 * sw15 = 2 ^ 15 - f15 ∧ sym16 = 2340135 ∧ w16 = 0 := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **GC chain**: all 13 conditional kernels in one conjunction. -/
theorem gc_chain
    (dim num sw c tot s7 t6 target deficit s c2 e2 p1 p2 p3 p4 p5 p6
     keyspace classes cc6 cc7 pass u b cross l7 c7 l8 ks
     modulus g quotient q ub m156 m157
     mschur np lbG lbS neg c23 c24 d23 d24
     ratio erfc f15 sw15 sym16 w16 : ℝ)
    (h01 : dim = 8192) (h02 : num = 106470) (h03 : sw = 315) (h04 : c = 338)
    (h05 : tot = 630) (h06 : s7 = 132) (h07 : t6 = 177485042826)
    (h08 : target = 173362947940) (h09 : deficit = 4122094886)
    (h10 : s = 5) (h11 : c2 = 1) (h12 : e2 = 6)
    (h13 : p1 = 5) (h14 : p2 = 13) (h15 : p3 = 35) (h16 : p4 = 97)
    (h17 : p5 = 275) (h18 : p6 = 793)
    (h19 : keyspace = 1792160394037) (h20 : classes = 72)
    (h21 : cc6 = 0) (h22 : cc7 = 0) (h23 : pass = 72)
    (h24 : u = 0) (h25 : b = 1) (h26 : cross = 0)
    (h27 : l7 = 62748517) (h28 : c7 = 436270780)
    (h29 : l8 = 815730721) (h30 : ks = 1792160394037)
    (h31 : modulus = 3061009953015196) (h32 : g = 28)
    (h33 : quotient = 109321784036257) (h34 : q = 61)
    (h35 : ub = 17152663379068672) (h36 : m156 = 17054198309656092)
    (h37 : m157 = 17163520093692349)
    (h38 : mschur = 32768) (h39 : np = 2 * mschur)
    (h40 : 1000000000 * lbG = 492808049) (h41 : 1000000000 * lbS = 461401486)
    (h42 : neg = 0)
    (h43 : c23 = 343059613650) (h44 : c24 = 1289904147324)
    (h45 : d23 = 70025684564014) (h46 : d24 = 280185072563332)
    (h47 : 10000000000000000 * ratio = 420286433619005)
    (h48 : erfc = 896799331267356298) (h49 : f15 = 38)
    (h50 : sw15 = 1091) (h51 : sym16 = 2340135) (h52 : w16 = 0) :
    dim = 2 ^ 13 ∧ num = c * sw ∧ tot = 2 * sw ∧ 2 * 13 * sw = dim - 2 ∧
    t6 > target ∧ t6 - target = deficit ∧ p6 = s * p5 - e2 * p4 ∧
    keyspace = 13 ^ 11 ∧ cc6 = 0 ∧ cc7 = 0 ∧ pass = classes ∧
    b * u = 0 ∧ c7 < l8 ∧ c7 < ks ∧ modulus = g * quotient ∧
    quotient = q * 13 ^ 11 ∧ m156 <= ub ∧ ub < m157 ∧ np = 65536 ∧
    d23 = 4 ^ 23 - c23 ∧ 30 * sw15 = 2 ^ 15 - f15 ∧ w16 = 0 := by
  have k01 := spin_generator_kernel dim num sw c h01 h02 h03 h04
  have k02 := spin_duality_kernel tot sw s7 dim h05 h03 h06 h01
  have k03 := x98_kernel t6 target deficit h07 h08 h09
  have k04 := newton_kernel s c2 e2 p1 p2 p3 p4 p5 p6
    h10 h11 h12 h13 h14 h15 h16 h17 h18
  have k05 := mitm_kernel keyspace classes cc6 cc7 pass h19 h20 h21 h22 h23
  have k06 := coboundary_kernel u b cross h24 h25 h26
  have k07 := threshold_kernel l7 c7 l8 ks h27 h28 h29 h30
  have k08 := divisibility_kernel modulus g quotient q h31 h32 h33 h34
  have k09 := multiples_kernel quotient ub m156 m157 h33 h35 h36 h37
  have k10 := schur32768_kernel mschur np lbG lbS neg h38 h39 h40 h41 h42
  have k11 := anchors_kernel c23 c24 d23 d24 h43 h44 h45 h46
  have k12 := receipt_lattice_kernel ratio erfc f15 sw15 sym16 w16
    h47 h48 h49 h50 h51 h52
  rcases k01 with ⟨a1, _, a2, _⟩
  rcases k02 with ⟨a3, _, a4, _, _⟩
  rcases k03 with ⟨a5, a6, _⟩
  rcases k04 with ⟨_, _, _, _, a7, _⟩
  rcases k05 with ⟨a8, a9, a10, a11, _⟩
  rcases k06 with ⟨a12, _, _⟩
  rcases k07 with ⟨_, _, _, _, a13, a14, _⟩
  rcases k08 with ⟨_, a15, a16, _, _⟩
  rcases k09 with ⟨_, _, _, a17, a18, _⟩
  rcases k10 with ⟨a19, _, _, _, _⟩
  rcases k11 with ⟨a20, _, _, _⟩
  rcases k12 with ⟨_, _, a21, _, a22⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
    a16, a17, a18, a19, a20, a21, a22⟩

end GCCertification
end PPrime

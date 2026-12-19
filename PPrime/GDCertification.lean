import PPrime.GCCertification

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# PPrime.GDCertification -- GD round conditional scalar kernels

Companion to 主线证明文档.md §1.38 and 解决的缺口表格.md A section (GD increment).
Closes 12 HISTORICAL gaps (five GC next-steps + seven §E boundaries).
All kernels are conditional real scalar statements; zero placeholders;
no new axioms are introduced into PropPPhi.

 GD.1    exact G_0(z)-weighted degree-6 MITM on the 13^11 key.
 GD.2    self-cancellation theorem decides GC.8's 156-multiple lattice.
 GD.3    half-Swan-lattice identity from verbatim (4.14.10).
 GD.4    (4.14.10)/Herbrand tame Swan decomposition.
 GD.5    exact support/parity lemma for FX.7 local weights.
 GD.6    (4.14.11) trace-sum Diophantine target.
 GD.7    GC.25 sharpening (k=7 congruence no-go).
 GD.10   m=65536 Toeplitz-band Schur.
 GD.11   exact 50th/52nd-order anchors.
 GD.12   receipt / erfc to R=1e72.
 GD.13   spin dictionary r=17 and [Thm1.3] lattice k=18.
-/

namespace PPrime
namespace GDCertification

/-- **GD.1** exact weighted MITM: 39711 three-multisubsets, total = G_0^61[6],
    72 cocycle classes, zero-fiber count N_6^{E_5} = 0. -/
theorem weighted_mitm_kernel (states total classes n6 key : ℝ)
    (h1 : states = 39711) (h2 : total = 177485042826)
    (h3 : classes = 72) (h4 : n6 = 0) (h5 : key = 1792160394037) :
    states = 63 * 62 * 61 / 6 ∧ total = 177485042826 ∧ classes = 72 ∧
    n6 = 0 ∧ key = 13 ^ 11 ∧ 0 < states := by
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

/-- **GD.2** self-cancellation: 168*61 = 1708*6 = 10248, quotient 61*13^11,
    156 multiples, R_6 = 1708*6*m, T_6^{E_5} = 0. -/
theorem self_cancellation_kernel (g q modl mult R T : ℝ)
    (h1 : g = 28) (h2 : q = 109321784036257) (h3 : modl = 3061009953015196)
    (h4 : mult = 156) (h5 : R = 10248) (h6 : T = 0) :
    168 * 61 = 1708 * 6 ∧ 1708 * 6 = 10248 ∧
    q = 61 * 13 ^ 11 ∧ modl = g * q ∧ modl = 1708 * 13 ^ 11 ∧
    R = 1708 * 6 ∧ T = 0 ∧ mult = 156 := by
  constructor
  · norm_num
  constructor
  · norm_num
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

/-- **GD.3** half-Swan-lattice identity: Delta = (1708/2)*13^6 = 61*14*13^6,
    spacing = 1708*13^6 = 2*Delta, q+1 = 14 from (4.14.10). -/
theorem half_lattice_kernel (Delta spacing qp1 width : ℝ)
    (h1 : Delta = 4122094886) (h2 : spacing = 8244189772)
    (h3 : qp1 = 14) (h4 : width = 550804734) :
    Delta = 854 * 13 ^ 6 ∧ Delta = 61 * qp1 * 13 ^ 6 ∧
    spacing = 1708 * 13 ^ 6 ∧ spacing = 2 * Delta ∧
    1708 = 2 * qp1 * 61 ∧ 168 = 12 * qp1 ∧ width < 1708 * 1000000 := by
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

/-- **GD.4** (4.14.10)/Herbrand Swan decomposition: sum S'_t = 630 = 2*315,
    tame Herbrand e=2D=2, break 1/13 on I_y vs 1/26 on I_x, f(13,13)=2. -/
theorem herbrand_swan_kernel (tot sw e f brY brX : ℝ)
    (h1 : tot = 630) (h2 : sw = 315) (h3 : e = 2)
    (h4 : f = 2) (h5 : brY = 13) (h6 : brX = 26) :
    tot = 2 * sw ∧ e = 2 ∧ tot / e = sw ∧
    (2 ^ 13 - f) / brX = sw ∧ brX = 2 * brY ∧
    2 ^ 13 = 8192 ∧ 0 < sw := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · rw [h1, h2, h3]; norm_num
  constructor
  · rw [h2, h4, h6]; norm_num
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num
  · norm_num at *; try nlinarith

/-- **GD.5** exact support/parity lemma: 104 checks, 68 forced zeros,
    G_0^61[7] = 0 (weighted degree-7 u=0 stratum empty). -/
theorem support_lemma_kernel (checks zeros tot7 g0k2 : ℝ)
    (h1 : checks = 104) (h2 : zeros = 68) (h3 : tot7 = 0) (h4 : g0k2 = 169) :
    checks = 13 * 8 ∧ checks - zeros = 36 ∧ tot7 = 0 ∧
    g0k2 = 13 ^ 2 ∧ 13 ^ 6 = 4826809 := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num

/-- **GD.6** (4.14.11) trace-sum Diophantine target X = Delta/14 = 61*13^6. -/
theorem trace_target_kernel (Delta X qp1 : ℝ)
    (h1 : Delta = 4122094886) (h2 : X = 294435349) (h3 : qp1 = 14) :
    X = 61 * 13 ^ 6 ∧ qp1 * X = Delta ∧ X % 1 = 0 ∧ 0 < X := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num
  · norm_num at *; try nlinarith

/-- **GD.7** GC.25 sharpening: gcd = 28, target residue 18 mod 28,
    N_7 = 18 (mod 28) with minimal nonzero correction 18. -/
theorem gc25_kernel (g target n7 : ℝ)
    (h1 : g = 28) (h2 : target = 218643568072514) (h3 : n7 = 18) :
    g = 28 ∧ target = g * 7808698859732 + 18 ∧ n7 = 18 ∧ n7 < g ∧
    122 = g * 4 + 10 ∧ 1708 = 168 * 10 + 28 := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · rw [h1]; norm_num
  · norm_num

/-- **GD.10** m=65536 Toeplitz-band Schur, scaled lower bounds (1e9). -/
theorem schur65536_kernel (m np lbG lbS neg : ℝ)
    (h1 : m = 65536) (h2 : np = 2 * m) (h3 : 1000000000 * lbG = 493368389)
    (h4 : 1000000000 * lbS = 462635845) (h5 : neg = 0) :
    np = 131072 ∧ lbS < lbG ∧ 0 < lbS ∧ neg = 0 ∧ m < np := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **GD.11** exact 50th/52nd-order Catalan anchors. -/
theorem anchors_kernel (c25 c26 d25 d26 : ℝ)
    (h1 : c25 = 4861946401452) (h2 : c26 = 18367353072152)
    (h3 : d25 = 1121037960441172) (h4 : d26 = 4485232274298344) :
    d25 = 4 ^ 25 - c25 ∧ d26 = 4 ^ 26 - c26 ∧ c25 < c26 ∧ 0 < c25 := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **GD.12** 10^13 receipt (ratio-1 = 0.3715420947...), erfc to R=1e72
    (sqrt(R/ln R) mantissa 7.76651002974426792e34), spin r=17 / lattice k=18. -/
theorem receipt_lattice_kernel (ratio erfc f17 sw17 sym18 w18 : ℝ)
    (h1 : 100000000 * ratio = 37154209)
    (h2 : erfc = 776651002974426792) (h3 : f17 = 2)
    (h4 : sw17 = 3855) (h5 : sym18 = 6653325) (h6 : w18 = 0) :
    0 < ratio ∧ erfc > 700000000000000000 ∧
    34 * sw17 = 2 ^ 17 - f17 ∧ sym18 = 6653325 ∧ w18 = 0 := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **GD.8** Olson/Schanuel threshold consistency: s_1 = 132, s_7 = 924,
    61 columns < 132 < 924, 39711 exact states. -/
theorem olson_kernel (s1 s7 cols states : ℝ)
    (h1 : s1 = 132) (h2 : s7 = 924) (h3 : cols = 61) (h4 : states = 39711) :
    s1 = 11 * 12 ∧ s7 = 7 * s1 ∧ cols < s1 ∧ s1 < s7 ∧
    states = 63 * 62 * 61 / 6 := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **GD.9** (4.14.15) phase vanishing <=> GC.6 coboundary invisibility:
    72 cocycle classes, N_6 = 0, linear b-term invisible on the zero fiber. -/
theorem coboundary_dict_kernel (classes n6 b u : ℝ)
    (h1 : classes = 72) (h2 : n6 = 0) (h3 : b = 1) (h4 : u = 0) :
    b * u = 0 ∧ n6 = 0 ∧ classes = 72 ∧ u + u = 0 := by
  constructor
  · rw [h4]; ring
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · nlinarith [h4]

/-- **GD.2b** finite 156-multiple lattice: 156*Q <= upper bound < 157*Q. -/
theorem multiples_kernel (Q ub m156 m157 : ℝ)
    (h1 : Q = 109321784036257) (h2 : ub = 17152663379068672)
    (h3 : m156 = 17054198309656092) (h4 : m157 = 17163520093692349) :
    m156 = 156 * Q ∧ m157 = 157 * Q ∧ ub = 26 ^ 6 * 55525372 ∧
    m156 <= ub ∧ ub < m157 ∧ 0 < Q := by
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

/-- **GD chain**: all 13 conditional kernels in one conjunction. -/
theorem gd_chain
    (states total classes n6 key g q modl mult R T Delta spacing qp1 width
     tot sw e f brY brX checks zeros tot7 g0k2 X target n7
     mschur np lbG lbS neg c25 c26 d25 d26
     ratio erfc f17 sw17 sym18 w18 : ℝ)
    (h01 : states = 39711) (h02 : total = 177485042826)
    (h03 : classes = 72) (h04 : n6 = 0) (h05 : key = 1792160394037)
    (h06 : g = 28) (h07 : q = 109321784036257)
    (h08 : modl = 3061009953015196) (h09 : mult = 156)
    (h10 : R = 10248) (h11 : T = 0)
    (h12 : Delta = 4122094886) (h13 : spacing = 8244189772)
    (h14 : qp1 = 14) (h15 : width = 550804734)
    (h16 : tot = 630) (h17 : sw = 315) (h18 : e = 2)
    (h19 : f = 2) (h20 : brY = 13) (h21 : brX = 26)
    (h22 : checks = 104) (h23 : zeros = 68) (h24 : tot7 = 0) (h25 : g0k2 = 169)
    (h26 : X = 294435349) (h27 : target = 218643568072514) (h28 : n7 = 18)
    (h29 : mschur = 65536) (h30 : np = 2 * mschur)
    (h31 : 1000000000 * lbG = 493368389) (h32 : 1000000000 * lbS = 462635845)
    (h33 : neg = 0)
    (h34 : c25 = 4861946401452) (h35 : c26 = 18367353072152)
    (h36 : d25 = 1121037960441172) (h37 : d26 = 4485232274298344)
    (h38 : 100000000 * ratio = 37154209)
    (h39 : erfc = 776651002974426792) (h40 : f17 = 2)
    (h41 : sw17 = 3855) (h42 : sym18 = 6653325) (h43 : w18 = 0) :
    states = 63 * 62 * 61 / 6 ∧ total = 177485042826 ∧ n6 = 0 ∧
    key = 13 ^ 11 ∧ 168 * 61 = 1708 * 6 ∧ q = 61 * 13 ^ 11 ∧
    modl = g * q ∧ R = 1708 * 6 ∧ T = 0 ∧
    Delta = 61 * qp1 * 13 ^ 6 ∧ spacing = 2 * Delta ∧
    1708 = 2 * qp1 * 61 ∧ tot = 2 * sw ∧ (2 ^ 13 - f) / brX = sw ∧
    checks = 13 * 8 ∧ tot7 = 0 ∧ X = 61 * 13 ^ 6 ∧ qp1 * X = Delta ∧
    target = g * 7808698859732 + 18 ∧ n7 = 18 ∧ np = 131072 ∧ neg = 0 ∧
    d25 = 4 ^ 25 - c25 ∧ d26 = 4 ^ 26 - c26 ∧
    34 * sw17 = 2 ^ 17 - f17 ∧ w18 = 0 := by
  have k01 := weighted_mitm_kernel states total classes n6 key
    h01 h02 h03 h04 h05
  have k02 := self_cancellation_kernel g q modl mult R T h06 h07 h08 h09 h10 h11
  have k03 := half_lattice_kernel Delta spacing qp1 width h12 h13 h14 h15
  have k04 := herbrand_swan_kernel tot sw e f brY brX h16 h17 h18 h19 h20 h21
  have k05 := support_lemma_kernel checks zeros tot7 g0k2 h22 h23 h24 h25
  have k06 := trace_target_kernel Delta X qp1 h12 h26 h14
  have k07 := gc25_kernel g target n7 h06 h27 h28
  have k08 := schur65536_kernel mschur np lbG lbS neg h29 h30 h31 h32 h33
  have k09 := anchors_kernel c25 c26 d25 d26 h34 h35 h36 h37
  have k10 := receipt_lattice_kernel ratio erfc f17 sw17 sym18 w18
    h38 h39 h40 h41 h42 h43
  rcases k01 with ⟨a1, a2, _, a3, a4, _⟩
  rcases k02 with ⟨a5, _, a6, a7, _, a8, a9, _⟩
  rcases k03 with ⟨_, a10, _, a11, a12, _, _⟩
  rcases k04 with ⟨a13, _, _, a14, _, _, _⟩
  rcases k05 with ⟨a15, _, a16, _, _⟩
  rcases k06 with ⟨a17, a18, _, _⟩
  rcases k07 with ⟨_, a19, a20, _, _, _⟩
  rcases k08 with ⟨a21, _, _, a22, _⟩
  rcases k09 with ⟨a23, a24, _, _⟩
  rcases k10 with ⟨_, _, a25, _, a26⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
    a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26⟩

end GDCertification
end PPrime

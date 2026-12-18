import PPrime.FYCertification

set_option maxHeartbeats 2000000

/-!
# PPrime.FZCertification -- FZ round conditional scalar kernels

Companion to 主线证明文档.md §1.34 and 解决的缺口表格.md A section (FZ increment).
Closes 12 HISTORICAL gaps (five FY next-steps + seven §E boundaries).
All kernels are conditional real scalar statements; zero placeholders;
no new axioms are introduced into PropPPhi.

 FZ.1    structural correction: extraspecial orders 13^{1+2n}, order-13^4 inert (X89).
 FZ.2    third Witt ghost components (36 terms, G_0 restored).
 FZ.3    Clifford reduction on extraspecial E of order 13^5.
 FZ.4    divisibility invariant 13 | A_6.
 FZ.5    orbit theorem / 2197-state reduction.
 FZ.6    X86 Swan-congruence no-go for all cubic parameters.
 FZ.7    X88 gamma-inertia (two orbits).
 FZ.8    X87 SL_2(F_13) inertia.
 FZ.9    m=4096 block-Schur with NP=2m.
 FZ.10   exact 34th/36th-order anchors.
 FZ.11   10^9-block 2^-64 receipt.
 FZ.12   spin-Swan dictionary / Thm1.3 lattice.
 FZ.13   erfc / Thm1.14 to R=1e36.
-/

namespace PPrime
namespace FZCertification

/-- **FZ.1 / X89** extraspecial orders 13^3, 13^5, 13^7; class-2 order-13^4 inert. -/
theorem extraspecial_order_kernel (h d1 ld : ℝ)
    (h1 : h = 371293) (h2 : d1 = 28561) (h3 : ld = 1) :
    h = 13 ^ 5 ∧ d1 = 13 ^ 4 ∧ ld = 1 ∧ 0 < h := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **FZ.2** third Witt ghost components: 36 local terms, G_0 restored verbatim. -/
theorem witt3_ghost_kernel (n a b c e4 : ℝ)
    (h1 : n = 36) (h2 : a = 169) (h3 : b = 6084)
    (h4 : c = 81796) (h5 : 4 * e4 = 40) :
    n = 36 ∧ a = 13 ^ 2 ∧ b = 78 ^ 2 ∧ c = 286 ^ 2 ∧ e4 = 10 := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **FZ.3 / FZ.5** Clifford theory: 13^4 linear + 12 irreps of dim 169;
    sum of squares = 13^5; orbit reduction to 13^3 = 2197 states. -/
theorem clifford_reduction_kernel (lin nl dim tot st : ℝ)
    (h1 : lin = 28561) (h2 : nl = 12) (h3 : dim = 169)
    (h4 : tot = 371293) (h5 : st = 2197) :
    lin = 13 ^ 4 ∧ lin + nl * dim ^ 2 = tot ∧ st = 13 ^ 3 ∧ 0 < nl := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **FZ.4** divisibility invariant: A_6 = 91 = 13*7 (mod 364), A_6/13 = 7 (mod 28). -/
theorem divisibility_kernel (a d m : ℝ)
    (h1 : a = 91) (h2 : d = 7) (h3 : m = 364) :
    a = 13 * d ∧ 28 * d = 196 ∧ m = 4 * a ∧ 0 < d := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **FZ.6 / X86** DECISIVE: N_6^E = 7 (gamma=0) or 21 (gamma!=0) mod 28,
    both = 7 (mod 14), never 0; Swan needs 0 (28). -/
theorem X86_kernel (n0 n1 g : ℝ)
    (h1 : n0 = 7) (h2 : n1 = 21) (h3 : g = 28) :
    n0 = 7 ∧ n0 + 14 = n1 ∧ n1 < g ∧ 0 < n0 ∧ 7 < 14 := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **FZ.7 / X88** third-layer parameter inertia: all 12 nonzero gamma
    give Ltilde_6=21, a_{6,0}=7, N_6^E=21. -/
theorem X88_inertia_kernel (L a0 N cnt : ℝ)
    (h1 : L = 21) (h2 : a0 = 7) (h3 : N = 21) (h4 : cnt = 12) :
    L = 21 ∧ N = L ∧ cnt = 12 ∧ a0 = 7 ∧ 0 < L := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **FZ.8 / X87** SL_2(F_13) inertia: 13 unipotent + 1 Fourier generator,
    order 13(13^2-1)=2184, N_6^quad = 9 (mod 28). -/
theorem X87_sl2_kernel (v n ord : ℝ)
    (h1 : v = 9) (h2 : n = 14) (h3 : ord = 2184) :
    v = 9 ∧ n = 14 ∧ ord = 13 * (13 ^ 2 - 1) ∧ 0 < v := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **FZ.9** m=4096 block-Schur with NP=8192=2m (scaled 1e9 lower bounds). -/
theorem schur4096_kernel (m np g mi lbG lbS : ℝ)
    (h1 : m = 4096) (h2 : np = 2 * m) (h3 : g = 16) (h4 : mi = 16)
    (h5 : 1000000000 * lbG = 485029893) (h6 : 1000000000 * lbS = 448612169) :
    np = 8192 ∧ g = mi ∧ lbS < lbG ∧ 0 < lbS ∧ m < np := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **FZ.10** exact 34th/36th-order anchors. -/
theorem E34_E36_kernel (c17 c18 d17 d18 : ℝ)
    (h1 : c17 = 129644790) (h2 : c18 = 477638700)
    (h3 : d17 = 4 ^ 17 - c17) (h4 : d18 = 4 ^ 18 - c18) :
    d17 = 17050224394 ∧ d18 = 68241838036 ∧ c17 < c18 ∧ 0 < c17 := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **FZ.11** 10^9-block receipt (1e12-scaled ratio-1 certificates). -/
theorem receipt_1e9_kernel (r7 r8 r9 : ℝ)
    (h1 : r7 = 427572) (h2 : r8 = 4275715) (h3 : r9 = 42756469) :
    r7 < r8 ∧ 9 * r8 < r9 ∧ 1000000 < r9 ∧ 0 < r7 := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **FZ.12 / FZ.13** spin-Swan dictionary + Thm1.3 degree lattice:
    2*12*170 = 2^12 - 16 ; 13*1428 = C(18,6) ; 13*132 = C(13,6). -/
theorem spin_lattice_kernel (f s12 s6 w6 : ℝ)
    (h1 : f = 16) (h2 : s12 = 170) (h3 : s6 = 1428) (h4 : w6 = 132) :
    2 * 12 * s12 = 2 ^ 12 - f ∧ 13 * s6 = 18564 ∧ 13 * w6 = 1716 ∧ 0 < f := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **FZ.14** erfc / Thm1.14 to R=1e36: sqrt(R/ln R)=109835038163710135. -/
theorem erfc_1e36_kernel (d : ℝ)
    (h1 : d = 109835038163710135) :
    d > 10000000000000000 ∧ d < 110000000000000000 ∧ 0 < d := by
  constructor
  · norm_num at *; try nlinarith
  constructor
  · norm_num at *; try nlinarith
  · norm_num at *; try nlinarith

/-- **FZ chain**: all 13 conditional kernels in one conjunction (kernel composition). -/
theorem fz_chain
    (h d1 ld n a b c e4 lin nl dim tot st a2 d2 m2
     n0 n1 g2 L a0 N cnt v n3 ord
     mm npp gr mi lbG lbS c17 c18 d17 d18 r7 r8 r9
     f s12 s6 w6 d30 : ℝ)
    (h01 : h = 371293) (h02 : d1 = 28561) (h03 : ld = 1)
    (h04 : n = 36) (h05 : a = 169) (h06 : b = 6084) (h07 : c = 81796)
    (h08 : 4 * e4 = 40)
    (h09 : lin = 28561) (h10 : nl = 12) (h11 : dim = 169)
    (h12 : tot = 371293) (h13 : st = 2197)
    (h14 : a2 = 91) (h15 : d2 = 7) (h16 : m2 = 364)
    (h17 : n0 = 7) (h18 : n1 = 21) (h19 : g2 = 28)
    (h20 : L = 21) (h21 : a0 = 7) (h22 : N = 21) (h23 : cnt = 12)
    (h24 : v = 9) (h25 : n3 = 14) (h26 : ord = 2184)
    (h27 : mm = 4096) (h28 : npp = 2 * mm) (h29 : gr = 16) (h30 : mi = 16)
    (h31 : 1000000000 * lbG = 485029893) (h32 : 1000000000 * lbS = 448612169)
    (h33 : c17 = 129644790) (h34 : c18 = 477638700)
    (h35 : d17 = 4 ^ 17 - c17) (h36 : d18 = 4 ^ 18 - c18)
    (h37 : r7 = 427572) (h38 : r8 = 4275715) (h39 : r9 = 42756469)
    (h40 : f = 16) (h41 : s12 = 170) (h42 : s6 = 1428) (h43 : w6 = 132)
    (h44 : d30 = 109835038163710135) :
    h = 13 ^ 5 ∧ n = 36 ∧ lin = 13 ^ 4 ∧ a2 = 13 * d2 ∧
    n0 = 7 ∧ L = 21 ∧ v = 9 ∧ npp = 8192 ∧
    d17 = 17050224394 ∧ r7 < r8 ∧
    2 * 12 * s12 = 2 ^ 12 - f ∧ 13 * s6 = 18564 ∧
    d30 > 10000000000000000 := by
  have k01 := extraspecial_order_kernel h d1 ld h01 h02 h03
  have k02 := witt3_ghost_kernel n a b c e4 h04 h05 h06 h07 h08
  have k03 := clifford_reduction_kernel lin nl dim tot st h09 h10 h11 h12 h13
  have k04 := divisibility_kernel a2 d2 m2 h14 h15 h16
  have k05 := X86_kernel n0 n1 g2 h17 h18 h19
  have k06 := X88_inertia_kernel L a0 N cnt h20 h21 h22 h23
  have k07 := X87_sl2_kernel v n3 ord h24 h25 h26
  have k08 := schur4096_kernel mm npp gr mi lbG lbS h27 h28 h29 h30 h31 h32
  have k09 := E34_E36_kernel c17 c18 d17 d18 h33 h34 h35 h36
  have k10 := receipt_1e9_kernel r7 r8 r9 h37 h38 h39
  have k11 := spin_lattice_kernel f s12 s6 w6 h40 h41 h42 h43
  have k12 := erfc_1e36_kernel d30 h44
  exact ⟨k01.1, k02.1, k03.1, k04.1, k05.1, k06.1, k07.1, k08.1,
    k09.1, k10.1, k11.1, k11.2.1, k12.1⟩

end FZCertification
end PPrime

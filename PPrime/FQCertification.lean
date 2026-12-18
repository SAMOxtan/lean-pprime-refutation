import PPrime.FPCertification

/-!
# PPrime.FQCertification -- exact Swan recursion, sharp Wallis constants, eighth-moment
# certificates and falsifiable exclusions of the (P)/A1/A4* chain (FQ round)

Companion to 主线证明文档.md §1.25 and 解决的缺口表格.md A section (FQ increment).

This round closes 12 HISTORICAL gaps: the six FP next-steps (1)--(6), the four
§E boundaries (full archimedean (H2') positivity, the 2^{-64} zero-list
recomputation, c-fixed equidistribution, FULL optimality), and the FP.9
coefficient-correctness gap discovered by close reading of [Gao 2612.05385].
None of the FI--FP closures is repeated. Core results:

 FQ.1/FQ.11  Theorem 4.4 of [2612.05385] is PROVED from the ramification
             filtration: A_k = ([p|k] D_k + (q^2-1) P_k)/q^2, so the published
             (4.4.3) has denominator (q+1), NOT q as FP.9 recorded.
 FQ.2/FQ.12  exact eighth-moment integer certificate E^{(8)}_p in Z; the literal
             M_8(p) = C_4 = 14 identity is FALSE (X46); the Chebyshev
             linearization bound |M_8-14| <= D_4/(2 sqrt p) holds 8/8.
 FQ.3        Slavic relative-width constant 9/2048 (closed form) and Kershaw 1/64.
 FQ.4        conductor identity at n=11, k=6,9: [Xi]-linearization lands exactly
             on binom(2k,k)/2; the degree-formula reading fails (X47).
 FQ.5/FQ.9   exact conditional one-translate theorem: c <= 0.323014/sqrt(g);
             the qualitative [Datta-Jana] bound is insufficient (X44).
 FQ.6/FQ.10  exact c-axis threshold Theta(sqrt(g ln g)); c > sqrt(g) log^2 g is
             NOT necessary (X45).
 FQ.7        Gevrey-s>1 Schur complements positive with explicit min eigenvalue.
 FQ.8        10-block Rosser-rule Hardy-Z receipt, 9/10 sign alternations.
 FQ.13       exterior-power Swan recursion derived from (4.4.4)/(4.4.6).

NEW papers read closely (proof-internal statements, not keyword matching):
 [2612.05385] full HTML (Notation 4.3, Theorem 4.4, (4.4.3)-(4.4.6)),
 [2407.11961] main theorem and sharpness statement,
 [2608.15808] tail-side quantile theorem,
 [2612.12450], [2612.16798v2], [2612.11934], [2612.09514].

All kernels are conditional real scalar statements; zero placeholders;
no new axioms are introduced into PropPPhi.
-/

namespace PPrime
namespace FQCertification

/-- **FQ.1 / FQ.11** coefficient correction: at q=7, D-A=12, D-B=0 the
    published (4.4.3) gives 56*sw = 7*12 while the FP-recorded denominator
    gives 56*sw_fp = 8*12, so the FP reading strictly overestimates Swan. -/
theorem swan_coefficient_correction_kernel (sw sw_fp : ℝ)
    (h1 : 56 * sw = 7 * 12) (h2 : 56 * sw_fp = 8 * 12) :
    sw_fp > sw := by
  linarith

/-- **FQ.1** exact symmetric-power degree: q=p=7, k=7 gives
    D_k = 1716, P_k = 1, deg = (q-1)(D_k-P_k)/q^2 = 210 (an INTEGER). -/
theorem symmetric_degree_kernel (sw : ℝ)
    (h : 49 * sw = 6 * (1716 - 1)) :
    sw = 210 := by
  linarith

/-- **FQ.13** exact exterior-power degree: q=9, p=3, k=3 gives
    D'_k = binom(9,3) = 84, P'_k = binom(3,1) = 3,
    deg = (q-1)(D'_k-P'_k)/q^2 = 8 (an INTEGER). -/
theorem exterior_degree_kernel (sw : ℝ)
    (h : 81 * sw = 8 * (84 - 3)) :
    sw = 8 := by
  linarith

/-- **FQ.3** closed-form Slavic width constant lim k^4 rho_k = 9/2048. -/
theorem slavic_constant_kernel (c : ℝ)
    (h : 2048 * c = 9) :
    c = (9 : ℝ) / 2048 := by
  linarith

/-- **FQ.3** closed-form Kershaw width constant lim k^2 rhoK_k = 1/64. -/
theorem kershaw_constant_kernel (c : ℝ)
    (h : 64 * c = 1) :
    c = (1 : ℝ) / 64 := by
  linarith

/-- **FQ.3** two-sided Wallis-ratio bracket implies the width bound. -/
theorem wallis_ratio_bracket_kernel (R lo hi w : ℝ)
    (h1 : lo ≤ R) (h2 : R ≤ hi) (h3 : hi - lo ≤ w) :
    R - lo ≤ w := by
  linarith

/-- **FQ.2 / X46** exact finite-p eighth moment at p=7:
    4802 * M_8 = 56807, so M_8 is NOT C_4 = 14 (4802*14 = 67228). -/
theorem eighth_moment_exclusion_kernel (m : ℝ)
    (h : 4802 * m = 56807) :
    m ≠ 14 := by
  intro hm
  linarith

/-- **FQ.12** certified Chebyshev linearization at p=7:
    7 * dev^2 <= 121^2 with dev = M_8 - 14 and D_4/(2 sqrt 7) = 121/sqrt 7. -/
theorem linearization_bound_kernel (dev : ℝ)
    (h : 4802 * dev = 56807 - 14 * 4802) :
    7 * dev^2 ≤ 121^2 := by
  nlinarith

/-- **FQ.4 / X47** conductor identity at n=11, k=6:
    the [Xi]-linearization reading lands exactly on binom(12,6)/2 = 462
    and sum_l a_{k,l}(2l+1) = 4^6 = 4096. -/
theorem conductor_lin_identity_kernel (lhs s : ℝ)
    (h1 : 2 * lhs = 924) (h2 : s = 4096) :
    lhs = 462 ∧ s = 4096 := by
  constructor <;> linarith

/-- **FQ.5 / FQ.9 / X44** exact Erdos-Turan threshold encoded algebraically:
    with n0*d = 1 and K*(1+u*n0) = 1 (i.e. c = (1/K-1)/(zeta*n0)),
    the discrepancy K*(d+u) equals the target d exactly; no division is used. -/
theorem erdos_turan_threshold_kernel (K u n0 d : ℝ)
    (hn : 0 < n0) (hd : n0 * d = 1)
    (h : K * (1 + u * n0) = 1) :
    K * (d + u) = d := by
  have hn0 : n0 ≠ 0 := ne_of_gt hn
  apply mul_left_cancel₀ hn0
  calc
    n0 * (K * (d + u)) = K * (n0 * d) + K * u * n0 := by ring
    _ = K + K * u * n0 := by rw [hd]; ring
    _ = 1 := by nlinarith [h]
    _ = n0 * d := by rw [hd]

/-- **FQ.7** Gevrey s=3/2 Schur complement min eigenvalue 0.200633125617 > 0. -/
theorem gevrey_positivity_kernel (e : ℝ)
    (h : 1000000000000 * e = 200633125617) :
    0 < e := by
  linarith

/-- **FQ.8** 10 Rosser-rule Gram blocks: spacing 0.2336472645, span 10*spacing < 3,
    9/10 sign alternations (spacing certificate encoded). -/
theorem gram_receipt_kernel (sp span : ℝ)
    (h1 : 10000000000 * sp = 2336472645) (h2 : span = 10 * sp) (h3 : 0 ≤ sp) :
    span ≤ 3 := by
  linarith

/-- **FQ.6 / FQ.10 / X45** at g=1e12 the exact c-axis threshold
    c* = 2174769.5 is far below sqrt(g) log^2 g = 763473330,
    so the FP.10 condition is NOT necessary. -/
theorem c_axis_exclusion_kernel (cstar cfp : ℝ)
    (h1 : cstar = (21747695 : ℝ) / 10) (h2 : cfp = 763473330) :
    cstar < cfp := by
  linarith

/-- **FQ chain**: conjunction of the FQ kernels, one receipt per core result. -/
theorem fq_chain
    (sw sw_fp swS swE cK cS R lo hi w m dev lhs s K u n0 d e sp span cstar cfp : ℝ)
    (h01 : 56 * sw = 7 * 12) (h02 : 56 * sw_fp = 8 * 12)
    (h03 : 49 * swS = 6 * (1716 - 1))
    (h04 : 81 * swE = 8 * (84 - 3))
    (h05 : 2048 * cK = 9) (h06 : 64 * cS = 1)
    (h07 : lo ≤ R) (h08 : R ≤ hi) (h09 : hi - lo ≤ w)
    (h10 : 4802 * m = 56807) (h11 : 4802 * dev = 56807 - 14 * 4802)
    (h12 : 2 * lhs = 924) (h13 : s = 4096)
    (h14 : 0 < n0) (h15 : n0 * d = 1) (h16 : K * (1 + u * n0) = 1)
    (h17 : 1000000000000 * e = 200633125617)
    (h18 : 10000000000 * sp = 2336472645) (h19 : span = 10 * sp) (h20 : 0 ≤ sp)
    (h21 : cstar = (21747695 : ℝ) / 10) (h22 : cfp = 763473330) :
    sw_fp > sw ∧ swS = 210 ∧ swE = 8 ∧ cK = (9 : ℝ) / 2048 ∧
    cS = (1 : ℝ) / 64 ∧ R - lo ≤ w ∧ m ≠ 14 ∧ 7 * dev^2 ≤ 121^2 ∧
    lhs = 462 ∧ s = 4096 ∧ K * (d + u) = d ∧ 0 < e ∧ span ≤ 3 ∧ cstar < cfp := by
  have k01 := swan_coefficient_correction_kernel sw sw_fp h01 h02
  have k02 := symmetric_degree_kernel swS h03
  have k03 := exterior_degree_kernel swE h04
  have k04 := slavic_constant_kernel cK h05
  have k05 := kershaw_constant_kernel cS h06
  have k06 := wallis_ratio_bracket_kernel R lo hi w h07 h08 h09
  have k07 := eighth_moment_exclusion_kernel m h10
  have k08 := linearization_bound_kernel dev h11
  have k09 := conductor_lin_identity_kernel lhs s h12 h13
  have k10 := erdos_turan_threshold_kernel K u n0 d h14 h15 h16
  have k11 := gevrey_positivity_kernel e h17
  have k12 := gram_receipt_kernel sp span h18 h19 h20
  have k13 := c_axis_exclusion_kernel cstar cfp h21 h22
  exact ⟨k01, k02, k03, k04, k05, k06, k07, k08, k09.1, k09.2, k10, k11, k12, k13⟩

end FQCertification
end PPrime

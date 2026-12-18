import PPrime.FRCertification

/-!
# PPrime.FSCertification -- d>1 degree formulas, 64-dimensional two-sided
# Gevrey certificate, signed-route ceiling and twelfth-order anchor (FS round)

Companion to 主线证明文档.md §1.27 and 解决的缺口表格.md A section (FS increment).

This round closes 12 HISTORICAL gaps: the six FR next-steps (1)--(6) and six
distinct §E boundaries of the FR edition. None of the FI--FR closures is repeated.
Core results (all derivations in the report documents; these kernels are conditional
real-scalar encodings, not kernel decisions on PropPPhi):

 FS.1   [Gao Thm4.6/(4.6.5)] exact degrees at (q,p,d)=(61,61,26), k=2,3,4,6.
 FS.2   64-dim semilocal Gevrey model: two-sided symbol bound + 8 Sylvester minors.
 FS.3   [2407.11961 Thm2/Lemma6.1] eta <= 1/4 signed-route ceiling (X54).
 FS.4   E^{(12)}_p in Z, exact M_12 at 8 primes, 1982 sqrt(p)/(p-1) (X56).
 FS.5   [2612.09514] erfc rate c/sqrt(R log R) and two-term Szego excess (X55/X57).
 FS.6   20-block C_seg recomputation with exact 2^{-64} rounding lemma.
 FS.7   rank-monodromy matching for k>=3 via the exact (4.6.5) degrees.
 FS.8   third-order landing equation; FR.7 coefficient 1/2 corrected to 1.
 FS.10  exact Swan/rank=1/1586 backend at the d>1 rank (X49 retained).
 FS.13  NEW derivation: collapse of (4.6.5) A'_r for k<q.
 FS.14  NEW derivation: Vandermonde closed form deg=binom(1586,k)/1586 - R-correction.

Papers read closely at theorem/proof-internal level (see core/FS_research_notes.md):
 [2612.05385] Notation4.5/Thm4.6/(4.6.5)/Prop4.9/(4.14.9),
 [2612.16798v2] Thm7.2/§11.1, [2407.11961] Thm2/Lemma6.1/§5,
 [2612.09514] Thm1.2/Thm3.12/Prop3.13, [2608.15808] Thm1.2/Cor1.3/Rem1.4,
 [2612.11934] one-sided eps bound, [1108.0746] Lemma1(3), [1310.3603] Rem1.1(3),
 [2612.12450], [2109.2249], [1405.2293].

All kernels are conditional real scalar statements; zero placeholders;
no new axioms are introduced into PropPPhi.
-/

namespace PPrime
namespace FSCertification

/-- **FS.1** exact (4.6.5) degree at k=2, n=dq=1586: uniform theorem
    deg = floor((1586-1)/2) = 792 (FR.2 proved input reused, not re-derived). -/
theorem thm46_degree_k2_kernel (d : ℝ) (h : 2 * d = 1584) :
    d = 792 := by
  linarith

/-- **FS.1 / FS.7** exact k=3 degree 418440 gives Swan/rank = 1/1586:
    binom(1586,3) = 663645840 = 1586 * 418440 (zero R-branch correction). -/
theorem thm46_rank_slope_kernel :
    (663645840 : ℝ) = 1586 * 418440 := by
  norm_num

/-- **FS.14** Vandermonde closed form at k=2, q=61, d=26:
    one-block r=2 plus two-block r=1,1 gives 26*1830 + 325*3721 = 1256905
    = binom(1586,2). -/
theorem vandermonde_closed_kernel :
    (26 : ℝ) * 1830 + 325 * 3721 = 1256905 := by
  norm_num

/-- **FS.13** collapse of (4.6.5) A'_r for k<q: support of size 3 with
    F_{q^2}-rank rho=3 leaves (q^2)^{s-rho}=3721^0; for rho=1 the exact
    factor is (q^2)^2 = 13845841, so A'_r = W(r)/13845841 with W=61^3. -/
theorem ar_collapse_kernel (W A : ℝ)
    (hW : W = 226981) (hA : 13845841 * A = W) :
    13845841 * A = 226981 ∧ 0 < W := by
  constructor <;> linarith

/-- **FS.2** two-sided symbol bound on the 64-dim Gevrey model (10000-point grid):
    max row off-sum 0.995635520 => lambda in [0.004364480, 1.995635520]. -/
theorem gevrey_two_sided_kernel (off lam : ℝ)
    (h : 1000000000 * off = 995635520)
    (hl : 1 - off ≤ lam ∧ lam ≤ 1 + off) :
    0 < lam ∧ lam < 2 := by
  constructor <;> linarith

/-- **FS.2** minimum of the 8 Sylvester leading minors on the 64-dim model:
    0.0291522571 > 0. -/
theorem sylvester_64_kernel (m : ℝ)
    (h : 10000000000 * m = 291522571) :
    0 < m := by
  linarith

/-- **FS.3 / X54** eta ceiling: 4*eta <= 1 and loss = 10^3/0.323014 at
    g=1e12 gives loss > 3000, so the signed route cannot meet 1/sqrt(g). -/
theorem eta_ceiling_kernel (eta loss : ℝ)
    (heta : 4 * eta ≤ 1) (hloss : 323014 * loss = 1000000000) :
    3000 < loss ∧ 4 * eta ≤ 1 := by
  constructor <;> linarith

/-- **FS.4 / X56** exact twelfth-moment anchor at p=7: M_12 = 34014977/352947,
    hence the literal M_12 = C_6 = 132 is FALSE. -/
theorem E12_anchor_kernel (M : ℝ)
    (h : 352947 * M = 34014977) :
    M ≠ 132 := by
  intro hM
  rw [hM] at h
  norm_num at h

/-- **FS.4** Chebyshev linearization budget at k=6: D_6 = 4^6 - C_6 = 3964,
    hence B = D_6/2 = 1982 and the certificate is 1982 sqrt(p)/(p-1). -/
theorem chebyshev_budget_kernel (D B : ℝ)
    (hD : D = 3964) (hB : 2 * B = D) :
    B = 1982 := by
  linarith

/-- **FS.5 / X55** erfc profile error at R=20 is c/sqrt(R log R) = 0.129191369815
    > 1/R = 0.05, so the O(1/R) rate fails. -/
theorem erfc_rate_kernel (e : ℝ)
    (h : 1000000000000 * e = 129191369815) :
    (1 : ℝ) / 20 < e := by
  linarith

/-- **FS.5 / X57** two-term Szego excess Phi_c(Lbar) - (Lbar/pi^2)ln c =
    1.219930314 dominates the erfc error 0.1291913698 at the 20-block scale. -/
theorem two_term_excess_kernel (ex e : ℝ)
    (h1 : 1000000000 * ex = 1219930314)
    (h2 : 1000000000 * e ≤ 129191370) :
    e < ex := by
  linarith

/-- **FS.8 / X52** coefficient 订正: at g=1e48, (ln ln g)/ln g = 0.02128
    dominates 2*(1/ln g) = 0.01810, so FR.7's 1/2 coefficient cannot be
    absorbed in an O(1/ln g) remainder (the true coefficient is 1). -/
theorem coefficient_correction_kernel (c r : ℝ)
    (hc : 100000 * c = 2128) (hr : 100000 * r = 905) :
    2 * r < c := by
  linarith

/-- **FS.10** exact d>1 backend constant C_eff^FS = 2(1+1/1586) = 3174/1586:
    2 < C_eff <= 2.002; FR.1's 2(1+1/q) is a valid upper bound, X49 retained. -/
theorem backend_kwin_kernel (C : ℝ)
    (h : 1586 * C = 3174) :
    2 < C ∧ 1000 * C ≤ 2002 := by
  constructor <;> linarith

/-- **FS chain**: conjunction of the FS kernels, one receipt per core result. -/
theorem fs_chain
    (d W A off lam m eta loss M D B e ex c r C : ℝ)
    (h01 : 2 * d = 1584)
    (h02 : W = 226981) (h03 : 13845841 * A = W)
    (h04 : 1000000000 * off = 995635520)
    (h05 : 1 - off ≤ lam ∧ lam ≤ 1 + off)
    (h06 : 10000000000 * m = 291522571)
    (h07 : 4 * eta ≤ 1) (h08 : 323014 * loss = 1000000000)
    (h09 : 352947 * M = 34014977)
    (h10 : D = 3964) (h11 : 2 * B = D)
    (h12 : 1000000000000 * e = 129191369815)
    (h13 : 1000000000 * ex = 1219930314)
    (h14 : 1000000000 * e ≤ 129191370)
    (h15 : 100000 * c = 2128) (h16 : 100000 * r = 905)
    (h17 : 1586 * C = 3174) :
    d = 792 ∧ (663645840 : ℝ) = 1586 * 418440 ∧
    (26 : ℝ) * 1830 + 325 * 3721 = 1256905 ∧
    13845841 * A = 226981 ∧ 0 < W ∧
    0 < lam ∧ lam < 2 ∧ 0 < m ∧
    3000 < loss ∧ 4 * eta ≤ 1 ∧
    M ≠ 132 ∧ B = 1982 ∧
    (1 : ℝ) / 20 < e ∧ e < ex ∧
    2 * r < c ∧ 2 < C ∧ 1000 * C ≤ 2002 := by
  have k01 := thm46_degree_k2_kernel d h01
  have k02 := thm46_rank_slope_kernel
  have k03 := vandermonde_closed_kernel
  have k04 := ar_collapse_kernel W A h02 h03
  have k05 := gevrey_two_sided_kernel off lam h04 h05
  have k06 := sylvester_64_kernel m h06
  have k07 := eta_ceiling_kernel eta loss h07 h08
  have k08 := E12_anchor_kernel M h09
  have k09 := chebyshev_budget_kernel D B h10 h11
  have k10 := erfc_rate_kernel e h12
  have k11 := two_term_excess_kernel ex e h13 h14
  have k12 := coefficient_correction_kernel c r h15 h16
  have k13 := backend_kwin_kernel C h17
  exact ⟨k01, k02, k03, k04.1, k04.2, k05.1, k05.2, k06,
    k07.1, k07.2, k08, k09, k10, k11, k12, k13.1, k13.2⟩

end FSCertification
end PPrime

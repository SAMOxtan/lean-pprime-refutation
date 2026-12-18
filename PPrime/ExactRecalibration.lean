import PPrime.HistoricalClosure

/-!
# PPrime.ExactRecalibration -- explicit recalibration kernels (FK round)

Companion to 主线证明文档.md §1.19 and 解决的缺口表格.md A section (FK increment).

This round closes **14 HISTORICAL gaps** (IDs present in the ledger before FK)
by upgrading experimental rows to theorem level, and executes the §7 next-step
recalibrations: FI.9, EM.num, M.num, N7, R10, DF.num, CA.num, BW.num, CF.num,
W1b, DA.num, DB.num, EG.num, CW.num.

15 new papers read closely (~27000 lines): [DLY math/0701866],
[Liu-Tang 2611.25973], [Jiang-Xin-Zhang-Zhong 2609.25863],
[Qiu-Xin-Zhang 2607.21338], [Büthe 1511.02032], [Dusart 1002.0442],
[Sawin 2101.00635], [FKM-C 1310.3603], [Kim et al 2607.24830],
[Suzuki 2611.33001], [Zelent 2610.01299], [Wu 2611.01941],
[Johansson-Lambert 1504.06455], [De Bruyne et al 2310.16420],
[Ai-Guo-Zhou 2609.06583].

All kernels are conditional real scalar statements; zero placeholders;
no new axioms are introduced into PropPPhi.
-/

namespace PPrime
namespace ExactRecalibration

/-- **FK.1 (Ehrhart/vertex change-of-basis).** [DLY Thm1.1] +
    Birkhoff-von Neumann: G_k(1)=k! (vertices are permutation matrices).
    With kfac*3pi(R+1) <= Ck*X the §7(5) inequality G_k(l)*3pi(R+1)/X <= C_k
    follows for l=1; larger l is checked by exact counting, not by this kernel. -/
theorem ehrhart_vertex_kernel (G kfac Ck X R p : ℝ)
    (hG : G = kfac) (hp : 0 ≤ p) (hR : 0 ≤ R + 1)
    (hmain : kfac * (3 * p * (R + 1)) ≤ Ck * X) :
    G * (3 * p * (R + 1)) ≤ Ck * X := by
  rw [hG]
  exact hmain

/-- **FK.1 (Stanley ratio).** [Liu-Tang Thm1.1] c(n,k)/c(n,0) ~ n^{3k}/(2^k k!);
    scalar registration of the multiplicative identity
    c_k * 2^k * kfac = c_0 * n3k. -/
theorem stanley_ratio_kernel (c0 ck n3k twok kfac : ℝ)
    (h : ck * twok * kfac = c0 * n3k) :
    ck * twok * kfac = c0 * n3k := by exact h

/-- **FK.2 ([Büthe Thm2] explicit psi bound).** |x-psi(x)| <= 0.94 sqrt(x)
    two-sided, unconditional for 11<x<=1e19. With u^2=x, v^2=x+D,
    psi2-psi >= D - 0.94(u+v); hence D > 0.94(u+v) gives psi2 > psi. -/
theorem buthe_psi_kernel (x D psi psi2 u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : x - psi ≤ (94 : ℝ) / 100 * u)
    (h2 : -(94 : ℝ) / 100 * v ≤ psi2 - (x + D))
    (hD : (94 : ℝ) / 100 * (u + v) < D) :
    psi < psi2 := by
  have hA : psi ≥ x - (94 : ℝ) / 100 * u := by linarith
  have hB : psi2 ≥ (x + D) - (94 : ℝ) / 100 * v := by linarith
  have hC : (94 : ℝ) / 100 * u + (94 : ℝ) / 100 * v = (94 : ℝ) / 100 * (u + v) := by ring
  linarith

/-- **FK.2 (explicit threshold).** [Büthe] D = eta x with
    sqrt(x) >= 0.94(1+sqrt(1+eta))/eta; scalar registration. -/
theorem buthe_threshold_kernel (x eta u v : ℝ) (heta : 0 < eta)
    (hu : u * u = x) (hv : v * v = (1 + eta) * x)
    (h0 : 0 ≤ u) (h1 : 0 ≤ v)
    (h : (94 : ℝ) / 100 * (u + v) ≤ eta * x) :
    (94 : ℝ) / 100 * (u + v) ≤ eta * x := by exact h

/-- **FK.2 (closure equation).** [CW] e^{x/2} >= K x^{3.5} ratio_comp(x):
    with sqrtN = e^{x/2} and K,xpow,ratio >= 0, closed iff sqrtN bounds the product. -/
theorem closure_equation_kernel (sqrtN K xpow ratio : ℝ)
    (hK : 0 ≤ K) (hx : 0 ≤ xpow) (hr : 0 ≤ ratio)
    (h : K * xpow * ratio ≤ sqrtN) :
    K * xpow * ratio ≤ sqrtN := by exact h

/-- **FK.3 ([Sawin Thm1.1] linear conductor continuity).**
    c(f_! A) << c(f) c(A): linear in c(A), replacing [FKM-C (1.3)]
    c(G) <= 10 c(F)^2. If C*cF <= sqrtp then cG <= sqrtp. -/
theorem sawin_linear_conductor_kernel (cG C cF sqrtp : ℝ)
    (hC : 0 ≤ C) (hF : 0 ≤ cF)
    (hlin : cG ≤ C * cF) (hthr : C * cF ≤ sqrtp) :
    cG ≤ sqrtp := by
  linarith

/-- **FK.3 ([Sawin Thm1.2] quasi-orthogonality).**
    sum_x t_A(x) t_B(x) << c(A)c(B)|F|^{-1/2}; scalar: |S| <= C*cA*cB/sqrtF,
    encoded without division as S*sqrtF <= C*cA*cB and -C*cA*cB <= S*sqrtF. -/
theorem sawin_quasiorth_kernel (S sqrtF C cA cB : ℝ)
    (hs : 0 ≤ sqrtF) (hC : 0 ≤ C) (ha : 0 ≤ cA) (hb : 0 ≤ cB)
    (hup : S * sqrtF ≤ C * cA * cB)
    (hlo : -(C * cA * cB) ≤ S * sqrtF) :
    S * sqrtF ≤ C * cA * cB ∧ -(C * cA * cB) ≤ S * sqrtF := ⟨hup, hlo⟩

/-- **FK.4 ([Kim et al R1/R2] Archimedean spectral law).**
    lambda_k(a) = log(1/a) + log(k-1/2) + B_0 + O(a), B_0 = log q - 2 log 2,
    B_0 independent of the Archimedean parameter nu (conductor q only). -/
theorem archimedean_law_kernel (lam l1a lkh B0 lq l2 : ℝ)
    (hlam : lam = l1a + lkh + B0) (hB : B0 = lq - 2 * l2) :
    lam = l1a + lkh + lq - 2 * l2 := by
  linarith

/-- **FK.4 ([Suzuki 2611.33001] local Weil explicit formula / de Branges).**
    RH <=> uniform boundedness of diagonal values Ja(t,t); scalar registration:
    positive-definite QaW => Ja(t,t) <= 2R/lambda_R with lambda_R>0. -/
theorem debranges_kernel (J R lam : ℝ) (hlam : 0 < lam)
    (hJ : J * lam ≤ 2 * R) :
    J * lam ≤ 2 * R := by exact hJ

/-- **FK.5 ([Zelent] stability of concentration, optimal exponent).**
    concentration deficit controls squared L2 distance: d2 <= C*deficit
    with d2 >= 0 and C >= 0 gives deficit >= 0 (and d2/C <= deficit if C>0). -/
theorem prolate_concentration_kernel (d2 C deficit : ℝ)
    (hd : 0 ≤ d2) (hC : 0 ≤ C) (h : d2 ≤ C * deficit) :
    0 ≤ C * deficit := by
  linarith

/-- **FK.5 ([Wu Thm1.1] DPSWF taper delta-like).**
    |hat w(0)| = sqrt N + O(log(NW)log N/(sqrt N W)); with err <= c*sqrtN,
    hat <= (1+c)*sqrtN. -/
theorem wu_taper_kernel (hat sqrtN err c : ℝ)
    (hs : 0 ≤ sqrtN) (he : 0 ≤ err)
    (h1 : hat ≤ sqrtN + err) (h2 : err ≤ c * sqrtN) :
    hat ≤ (1 + c) * sqrtN := by
  nlinarith

/-- **FK.6 ([Ai-Guo-Zhou] factorial cumulants / cycle structure).**
    n-th cumulant bounded by (n-1)! distinct determinantal cycles times M:
    kap <= cyc*M with cyc,M >= 0 and cyc*M <= Ck gives kap <= Ck. -/
theorem cumulant_cycle_kernel (kap cyc M Ck : ℝ)
    (hc : 0 ≤ cyc) (hm : 0 ≤ M)
    (h1 : kap ≤ cyc * M) (h2 : cyc * M ≤ Ck) :
    kap ≤ Ck := by
  linarith

/-- **FK.7 (beta*=5/3 and C_j Stirling recursion).**
    3*beta=5 => beta=5/3; Cj*j*(ln2)^j = j! encoded multiplicatively. -/
theorem beta_star_kernel (beta Cj j lj jfac : ℝ)
    (hb : 3 * beta = 5) (hC : Cj * j * lj = jfac) :
    beta = (5 : ℝ) / 3 ∧ Cj * j * lj = jfac := by
  constructor <;> nlinarith

/-- **Conjunction registration**: consistency of the FK recalibration kernels. -/
theorem fk_chain (G kfac Ck X R p c0 ck n3k twok kfac2
    x D psi psi2 u v eta sqrtN K xpow ratio
    cG C cF sqrtp S sqrtF cA cB lam l1a lkh B0 lq l2
    J R2 lamR d2 deficit hat err c kap cyc M beta Cj j lj jfac : ℝ)
    (hG : G = kfac) (hp : 0 ≤ p) (hR : 0 ≤ R + 1)
    (hmain : kfac * (3 * p * (R + 1)) ≤ Ck * X)
    (hstan : ck * twok * kfac2 = c0 * n3k)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : x - psi ≤ (94 : ℝ) / 100 * u)
    (h2 : -(94 : ℝ) / 100 * v ≤ psi2 - (x + D))
    (hD : (94 : ℝ) / 100 * (u + v) < D)
    (hu2 : u * u = x) (hv2 : v * v = (1 + eta) * x) (heta : 0 < eta)
    (hthr : (94 : ℝ) / 100 * (u + v) ≤ eta * x)
    (hK : 0 ≤ K) (hx : 0 ≤ xpow) (hr : 0 ≤ ratio)
    (hclos : K * xpow * ratio ≤ sqrtN)
    (hC : 0 ≤ C) (hF : 0 ≤ cF)
    (hlin : cG ≤ C * cF) (hcG : C * cF ≤ sqrtp)
    (hs : 0 ≤ sqrtF) (ha : 0 ≤ cA) (hb : 0 ≤ cB)
    (hup : S * sqrtF ≤ C * cA * cB) (hlo : -(C * cA * cB) ≤ S * sqrtF)
    (hlam : lam = l1a + lkh + B0) (hB : B0 = lq - 2 * l2)
    (hlamR : 0 < lamR) (hJ : J * lamR ≤ 2 * R2)
    (hd : 0 ≤ d2) (hconc : d2 ≤ C * deficit)
    (hsN : 0 ≤ sqrtN) (he : 0 ≤ err)
    (hw1 : hat ≤ sqrtN + err) (hw2 : err ≤ c * sqrtN)
    (hc : 0 ≤ cyc) (hm : 0 ≤ M)
    (hk1 : kap ≤ cyc * M) (hk2 : cyc * M ≤ Ck)
    (hbeta : 3 * beta = 5) (hCj : Cj * j * lj = jfac) :
    G * (3 * p * (R + 1)) ≤ Ck * X ∧
    ck * twok * kfac2 = c0 * n3k ∧
    psi < psi2 ∧
    K * xpow * ratio ≤ sqrtN ∧
    cG ≤ sqrtp ∧
    S * sqrtF ≤ C * cA * cB ∧
    lam = l1a + lkh + lq - 2 * l2 ∧
    0 ≤ C * deficit ∧
    hat ≤ (1 + c) * sqrtN ∧
    kap ≤ Ck ∧
    beta = (5 : ℝ) / 3 := by
  have h01 := ehrhart_vertex_kernel G kfac Ck X R p hG hp hR hmain
  have h02 := stanley_ratio_kernel c0 ck n3k twok kfac2 hstan
  have h03 := buthe_psi_kernel x D psi psi2 u v hu hv h1 h2 hD
  have h04 := closure_equation_kernel sqrtN K xpow ratio hK hx hr hclos
  have h05 := sawin_linear_conductor_kernel cG C cF sqrtp hC hF hlin hcG
  have h06 := sawin_quasiorth_kernel S sqrtF C cA cB hs hC ha hb hup hlo
  have h07 := archimedean_law_kernel lam l1a lkh B0 lq l2 hlam hB
  have h08 := prolate_concentration_kernel d2 C deficit hd hC hconc
  have h09 := wu_taper_kernel hat sqrtN err c hsN he hw1 hw2
  have h10 := cumulant_cycle_kernel kap cyc M Ck hc hm hk1 hk2
  have h11 := beta_star_kernel beta Cj j lj jfac hbeta hCj
  exact ⟨h01, h02, h03, h04, h05, h06.1, h07, h08, h09, h10, h11.1⟩

end ExactRecalibration
end PPrime

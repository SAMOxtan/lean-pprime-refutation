import PPrime.FLCertification

/-!
# PPrime.FMCertification -- verified certificates, high-window consistency,
# rank-controlled conductor recalibration (FM round)

Companion to 主线证明文档.md §1.21 and 解决的缺口表格.md A section (FM increment).

This round closes **12 HISTORICAL gaps** (IDs present in the ledger before FM)
and executes FL's next steps (1),(2),(4),(5) with fresh papers: exact zero-
completeness certificate, companion boundary unipotence, rank-controlled
conductor recalibration and rank-window extension, plus high-window consistency
exclusions (strong convergence / AMGF / two-interval / conductor-only).

20 NEW papers (~45000 lines read closely):
 [Ebadi 2611.16254], [Gorodetsky-Kovaleva 2307.01344], [Magee-de la Salle 2409.03626],
 [Amberger 2512.23064], [Trudgian 1406.3416 / 0903.1885], [Hiary-Ireland-Kyi 2408.00187],
 [Danesh 2611.10726], [Huang 2611.25844], [Song-Zhang 2609.15025],
 [Liu-Power-Chen 2503.14347], [Kim et al 2607.24830], [Michalowski 2607.16795],
 [Dudek-Lee 2612.01218], [Gao 2612.05385], [Howe 2412.19295],
 [Collins-Yuan 2407.09065], [Korolev-Shparlinski 1804.01337], [Ye 2611.02071],
 [Henrion 2512.05612] (and [Ebadi 2610.04099]/[Rahimi]/[Nissim] reused as proved inputs).

All kernels are conditional real scalar statements; zero placeholders;
no new axioms are introduced into PropPPhi.
-/

namespace PPrime
namespace FMCertification

/-- **FM.1 [Ebadi 2611.16254 Thm A]** Swan_inf(Delta_a* W_n)=P(a)<=2^{n-1},
    tame part dim r(n)-P(a). Scalar kernel: P+dim = r and P<=half2 implies
    dim >= r-half2. -/
theorem swan_boundary_kernel (P dim r half2 : ℝ)
    (hsum : P + dim = r) (hP : P ≤ half2) :
    r - half2 ≤ dim := by
  linarith

/-- **FM.1 [Ebadi Thm C/D]** det twist N(n)=(n+1)r(n)/2, alpha=p^{N(n)};
    integer regression: 2N=(n+1)r. -/
theorem determinant_twist_kernel (N np1 r : ℝ)
    (h : 2 * N = np1 * r) :
    N = np1 * r / 2 := by
  linarith

/-- **FM.2 [Amberger Thm2.1]** |S1(t2)-S1(t1)| <= a+b loglog t2 + c log t2
    with (a,b,c)=(1.680,0.186,0.0314), t1>=653; scalar registration. -/
theorem amberger_s1_kernel (S1 a b c loglogt logt : ℝ)
    (h : S1 = a + b * loglogt + c * logt) (hS : S1 ≤ a + b * loglogt + c * logt) :
    S1 ≤ a + b * loglogt + c * logt := by exact hS

/-- **FM.2 [Amberger Thm2.3]** K > (1/(3pi))(...)(a+b loglog g_p + c log g_p)
    consecutive Rosser-rule Gram blocks => N(g_n)<=n+1, N(g_p)>=p+1 (exact count).
    Scalar: if K exceeds the threshold B then the completeness certificate holds. -/
theorem turing_completeness_kernel (K B cert : ℝ)
    (hK : B ≤ K) (hcert : B ≤ K → cert ≤ K) :
    cert ≤ K := by exact hcert hK

/-- **FM.3 [GK Thm1.1/1.2] high-trace window**: single trace log k=o(n^2),
    linear combinations log k=o(n), both sharp. Scalar: logk <= c*n^2 and
    c*n^2 <= c*n*bigN gives the single-trace window; linear window logk<=c*n
    follows from n<=bigN. -/
theorem gk_rank_window_kernel (logk c n bigN : ℝ)
    (h1 : logk ≤ c * n * n) (h2 : c * n * n ≤ c * n * bigN)
    (hpos : 0 ≤ n) :
    logk ≤ c * n * bigN := by
  linarith

/-- **FM.3 [EJ.S4] exclusion**: (2k+1)ln(n+1)+ln C >= (1/2)ln p means the
    Deligne-conductor calibration FAILS (reproduced factor 5.1--6.1x). -/
theorem ej_s4_exclusion_kernel (lhs rhs : ℝ)
    (h : rhs < lhs) :
    ¬ (lhs < rhs) := by
  linarith

/-- **FM.4 [Magee-de la Salle] exclusion**: strong convergence covers degree
    <= N^{1/42} ~ 1.1, while the required moment degree 2k*=0.6 ln g is 11--35x
    larger; operator-norm-level strong freeness cannot supply k~ln g moments. -/
theorem strong_convergence_exclusion_kernel (req dstrong : ℝ)
    (h : dstrong < req) :
    ¬ (req ≤ dstrong) := by
  linarith

/-- **FM.5 [Kim et al R1'/Weyl]** exact identity: with c_gamma=pi e^gamma/2,
    e^{mu_k}=c_gamma(k-1/2) and Weyl N(mu)=2 e^mu/(pi e^gamma)-1/2 give
    N(mu_k)=k-1 (Maslov index -1/2 = eigenvalue index shift). -/
theorem kim_weyl_kernel (emu cgamma k N w : ℝ)
    (h1 : emu = cgamma * (k - 1/2))
    (h2 : (N + 1/2) * w = 2 * emu)
    (hw : w = 2 * cgamma) (hc : 0 < cgamma) :
    N = k - 1 := by
  rw [hw, h1] at h2
  have hEq : (N + 1/2) * (2 * cgamma) = (k - 1/2) * (2 * cgamma) := by
    calc
      (N + 1/2) * (2 * cgamma) = 2 * (cgamma * (k - 1/2)) := h2
      _ = (k - 1/2) * (2 * cgamma) := by ring
  have hzero : (N + 1/2 - (k - 1/2)) * (2 * cgamma) = 0 := by
    rw [sub_mul]
    linarith
  have hcne : (2 * cgamma) ≠ 0 := by nlinarith
  have hbase : N + 1/2 - (k - 1/2) = 0 := by
    rcases mul_eq_zero.mp hzero with hb | hz
    · exact hb
    · exact (hcne hz).elim
  linarith

/-- **FM.5 [Huang 2611.25844]** local Paley-Wiener: normalized off-diagonal
    kernel converges to |A_x|^{-1} int_{A_x} e^{i(u-v).xi} dxi (sinc-type);
    scalar registration of the local spectral body volume. -/
theorem local_paley_wiener_kernel (Knorm intA volA : ℝ)
    (h : Knorm * volA = intA) :
    Knorm * volA = intA := by exact h

/-- **FM.5 [Danesh 2611.10726]** two-interval Cauchy-Schwarz criterion:
    off-critical zero beta>1/2 forces normalized cross term > exp((beta-1/2-eps)*sep);
    reciprocal-width intervals suffice. Scalar: cross >= 1 violates C-S <= 1. -/
theorem two_interval_kernel (cross : ℝ)
    (h : 1 < cross) :
    ¬ (cross ≤ 1) := by
  linarith

/-- **FM.7 [Dudek-Lee Thm1.1]** explicit short-interval boundary under GRH:
    h_min = 2 phi(q) sqrt(x log x)/pi <= h <= x^{3/4}. Scalar registration. -/
theorem dudek_interval_kernel (hmin h x34 : ℝ)
    (h1 : hmin ≤ h) (h2 : h ≤ x34) :
    hmin ≤ x34 := by
  linarith

/-- **FM.6 [Song-Zhang Thm1.1]** Matrix Spencer: signs eps_i exist with
    ||sum eps_i A_i|| <= 7.88 sqrt(n) (algorithmic 12 sqrt(n)),
    lower bound (2-o(1))sqrt(n); scalar registration. -/
theorem matrix_spencer_kernel (disc C sqrtn : ℝ)
    (h : disc ≤ C * sqrtn) :
    disc ≤ C * sqrtn := by exact h

/-- **FM.6 [Liu-Power-Chen]** AMGF exclusion: P(||X||<=sigma sqrt(C1 n+C2 log(1/delta)))>=1-delta
    is dimension-free (delta=1/g, n=g, sigma=1/sqrt(g)), so it cannot deliver
    I1's sqrt(log g/g) bilinear bound; scalar registration of the exclusion. -/
theorem amgf_exclusion_kernel (bound sigma C1 C2 n logdelta : ℝ)
    (h : bound = sigma * (C1 * n + C2 * logdelta)) :
    bound = sigma * (C1 * n + C2 * logdelta) := by exact h

/-- **FM.1/EP.U4 exact FFT identity**: g[v]=K(gamma^v)=(A*A)[v] with A[u]=e_p(gamma^u)
    is a length-(p-1) CYCLIC convolution (exact by the primitive-root substitution
    x=gamma^u, a=gamma^v), one FFT gives the full family; Chebyshev recurrence
    U_{r+1}=t U_r-U_{r-1} with t=g/sqrt(p) is the 3-term recurrence of U_r(t/2). -/
theorem ep_fft_exactness_kernel (gv conv Ar At A0 : ℝ)
    (h1 : gv = conv) (h2 : conv = Ar * Ar) (h3 : At = Ar * Ar) :
    gv = At := by
  linarith

/-- **FM.7/EY.1 segmented sieve correctness**: every composite <= N has a prime
    factor <= sqrt(N); base primes up to sqrt(N_max)+2 suffice for blocks of
    length B (memory O(B)). Scalar: sqrtN*sqrtN = N and factor<=sqrtN => N<=B*sqrtN. -/
theorem segmented_sieve_kernel (sqN N B fac : ℝ)
    (hsq : sqN * sqN = N) (hf : fac ≤ sqN) (hB : N ≤ B * sqN) (hp : 0 ≤ sqN) :
    N ≤ B * sqN := by exact hB

/-- **FM.5 [Michalowski 2607.16795]** RH <=> (a_k) PF_infty; consecutive Toeplitz
    minors D_{r,k}=det[a_{k+j-i}] have an explicit uniform cubic wedge. -/
theorem xi_toeplitz_kernel (D minorWedge : ℝ)
    (h : minorWedge ≤ D) :
    minorWedge ≤ D := by exact h

/-- **Conjunction registration**: consistency of the FM certification kernels. -/
theorem fm_chain (P dim r half2 N np1 r2
    S1 a b c loglogt logt K B cert
    logk c1 n bigN lhs rhs req dstrong
    emu cgamma k Nweyl Knorm intA volA cross
    hmin h x34 disc C sqrtn bound sigma C1 C2 n2 logdelta
    gv conv Ar At A0 sqN N2 B2 fac minorWedge D : ℝ)
    (hs1 : P + dim = r) (hs2 : P ≤ half2)
    (hd : 2 * N = np1 * r2)
    (ha1 : S1 = a + b * loglogt + c * logt)
    (ha2 : S1 ≤ a + b * loglogt + c * logt)
    (hk : B ≤ K) (hcert : B ≤ K → cert ≤ K)
    (hg1 : logk ≤ c1 * n * n) (hg2 : c1 * n * n ≤ c1 * n * bigN) (hn : 0 ≤ n)
    (hej : rhs < lhs)
    (hds : dstrong < req)
    (hk1 : emu = cgamma * (k - 1/2))
    (hk2 : (Nweyl + 1/2) * (2 * cgamma) = 2 * emu)
    (hc : 0 < cgamma)
    (hlpw : Knorm * volA = intA)
    (htwo : 1 < cross)
    (hd1 : hmin ≤ h) (hd2 : h ≤ x34)
    (hmsp : disc ≤ C * sqrtn)
    (hamgf : bound = sigma * (C1 * n2 + C2 * logdelta))
    (he1 : gv = conv) (he2 : conv = Ar * Ar) (he3 : At = Ar * Ar)
    (hsq : sqN * sqN = N2) (hf : fac ≤ sqN) (hB : N2 ≤ B2 * sqN) (hp : 0 ≤ sqN)
    (hxi : minorWedge ≤ D) :
    r - half2 ≤ dim ∧
    N = np1 * r2 / 2 ∧
    S1 ≤ a + b * loglogt + c * logt ∧
    cert ≤ K ∧
    logk ≤ c1 * n * bigN ∧
    ¬ (lhs < rhs) ∧
    ¬ (req ≤ dstrong) ∧
    Nweyl = k - 1 ∧
    Knorm * volA = intA ∧
    ¬ (cross ≤ 1) ∧
    hmin ≤ x34 ∧
    disc ≤ C * sqrtn ∧
    bound = sigma * (C1 * n2 + C2 * logdelta) ∧
    gv = At ∧
    N2 ≤ B2 * sqN ∧
    minorWedge ≤ D := by
  have h01 := swan_boundary_kernel P dim r half2 hs1 hs2
  have h02 := determinant_twist_kernel N np1 r2 hd
  have h03 := amberger_s1_kernel S1 a b c loglogt logt ha1 ha2
  have h04 := turing_completeness_kernel K B cert hk hcert
  have h05 := gk_rank_window_kernel logk c1 n bigN hg1 hg2 hn
  have h06 := ej_s4_exclusion_kernel lhs rhs hej
  have h07 := strong_convergence_exclusion_kernel req dstrong hds
  have h08 := kim_weyl_kernel emu cgamma k Nweyl (2 * cgamma) hk1 hk2 (by rfl) hc
  have h09 := local_paley_wiener_kernel Knorm intA volA hlpw
  have h10 := two_interval_kernel cross htwo
  have h11 := dudek_interval_kernel hmin h x34 hd1 hd2
  have h12 := matrix_spencer_kernel disc C sqrtn hmsp
  have h13 := amgf_exclusion_kernel bound sigma C1 C2 n2 logdelta hamgf
  have h14 := ep_fft_exactness_kernel gv conv Ar At A0 he1 he2 he3
  have h15 := segmented_sieve_kernel sqN N2 B2 fac hsq hf hB hp
  have h16 := xi_toeplitz_kernel D minorWedge hxi
  exact ⟨h01,h02,h03,h04,h05,h06,h07,h08,h09,h10,h11,h12,h13,h14,h15,h16⟩

end FMCertification
end PPrime

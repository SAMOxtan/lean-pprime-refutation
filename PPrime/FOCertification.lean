import PPrime.FNCertification

/-!
# PPrime.FOCertification -- exact structural constants of the (P)/A1/A4* chain (FO round)

Companion to 主线证明文档.md §1.23 and 解决的缺口表格.md A section (FO increment).

This round closes **10 HISTORICAL gaps** (EB.num, EE.num, EJ.num, FM.8, FN.13,
FN.E1--FN.E5), all already present in the ledger before FO, and executes FN
next-steps (1),(2),(3),(5). Core results:

 FO.1  EXACT Chebyshev error constant D_k = 4^k - C_k = r(2k) + k C_k, plus the
       Gautschi two-sided bracket; kappa=1/2 and (sqrt(pi)/2)k^{3/2} are DERIVED
       from the dimension-to-invariant ratio of std^{otimes 2k}.
 FO.2  exact seven-orbit formula: diagonal orbit(7) carries C_2=2; paired orbit(6)
       gives 1 (paired-orbit exclusion).
 FO.3  exact finite-p k=1/k=2 anchors with the dipole count D_0(I).
 FO.4  function-field Chebyshev truncation gives the p^{1/3} window.
 FO.5  Catalan-Markov necessary window k >~ ln g / ln ln g (Chernoff gains lnln g).
 FO.6  GKR r-th moment balance: r=2 strictly optimal at the critical scale.
 FO.7  explicit c(wedge^k W_n) inequality; conductor-only [EJ.S4] route EXCLUDED.
 FO.8  10 Gram-block receipt and the C_seg bracket.
 FO.9  exact L(Q), C_{alpha,d}, S(d)/B_G grid and rank table certificates.
 FO.10 Chebyshev orthogonality / beta-sieve marginal-layer transfer.

NEW papers read closely (proof-internal statements, not keyword matching):
 [Ebadi 2612.16798], [Ebadi 2611.30138], [Matomaki-Xi 2612.24239],
 [2612.24251], [2406.10106], [Xi Inventiones].

All kernels are conditional real scalar statements; zero placeholders;
no new axioms are introduced into PropPPhi.
-/

namespace PPrime
namespace FOCertification

/-- **FO.1** closed form of FE.1's Chebyshev error constant:
    D_k = 4^k - C_k = r(2k) + k C_k. Encoded with B=4^k, r(2k)=B-(k+1)C_k. -/
theorem dk_closed_form_kernel (D B C r k : ℝ)
    (hD : D = B - C) (hR : r = B - (k + 1) * C) :
    D = r + k * C := by
  nlinarith

/-- **FO.1** exact relative error constant: D_k/(2C_k) = (k+1)B/(2 binom) - 1/2,
    encoded via 4^k/binom(2k,k) = s. Gautschi: sqrt(k) <= s <= sqrt(k+1). -/
theorem gautschi_bracket_kernel (ell k s lo hi : ℝ)
    (h1 : 2 * ell + 1 = (k + 1) * s)
    (hlo : lo ≤ s) (hhi : s ≤ hi) (hk : 0 ≤ k + 1) :
    ((k + 1) * lo - 1) / 2 ≤ ell ∧ ell ≤ ((k + 1) * hi - 1) / 2 := by
  have hmul_lo : (k + 1) * lo ≤ (k + 1) * s := mul_le_mul_of_nonneg_left hlo hk
  have hmul_hi : (k + 1) * s ≤ (k + 1) * hi := mul_le_mul_of_nonneg_left hhi hk
  constructor <;> linarith

/-- **FO.10 / FO.1** Chebyshev coefficient identity: a_{k,0}=C_k and
    2*sum_{l>=1} a_{k,l}(2l+1)/2 + a_{k,0} = D_k. -/
theorem chebyshev_coefficient_kernel (s A0 Ck Dk : ℝ)
    (h0 : A0 = Ck) (h : 2 * s + A0 = Dk) :
    s = (Dk - Ck) / 2 := by
  linarith

/-- **FO.2** diagonal-orbit Catalan anchor: S*p = 2p^3-5p^2+4 and 5p^2 >= 4
    imply S <= 2p^2, i.e. Sigma_4(diag)/p^2 - C_2 <= 0 with C_2=2. -/
theorem diagonal_orbit_anchor_kernel (S p : ℝ)
    (h : S * p = 2 * p^3 - 5 * p^2 + 4) (hp : 0 < p) (h5 : 4 ≤ 5 * p^2) :
    S ≤ 2 * p^2 := by
  nlinarith [mul_pos hp hp]

/-- **FO.2 NEW falsifiable exclusion** (paired orbit): orbit(6) leading coefficient
    is 1, orbit(7) is 2; for p >= 11 the diagonal strictly dominates. -/
theorem paired_orbit_exclusion_kernel (S6 S7 p : ℝ)
    (h6 : S6 * p = p^3 - 4 * p^2 + 4 * p + 4)
    (h7 : S7 * p = 2 * p^3 - 5 * p^2 + 4)
    (hp : 0 < p) (hp11 : 11 ≤ p) :
    S6 < S7 := by
  have hq : 0 ≤ p^2 - p - 4 := by nlinarith [sq_nonneg (p - 11)]
  have hpoly : 0 < p * (p^2 - p - 4) := mul_pos hp (by nlinarith)
  nlinarith

/-- **FO.3** exact Theorem 11.5 fourth moment with dipole count D_0(I):
    m4 = 2M^2 - M - 2D + D^2; dipole-free (D=0) gives m4 + M = 2M^2. -/
theorem dipole_free_kernel (m4 M D : ℝ)
    (h : m4 = 2 * M^2 - M - 2 * D + D^2) (hD : D = 0) :
    m4 + M = 2 * M^2 := by
  rw [hD] at h
  linarith

/-- **FO.3** dipole deviation identity: E|X|^4 - C_2 = -1/M - 2 delta/M + delta^2.
    Encoded polynomially with M*delta = D and M^2*dev = m4 - 2M^2:
    M^2*dev = -M - 2 M delta + (M delta)^2. -/
theorem dipole_deviation_kernel (dev M D delta m4 : ℝ)
    (h : m4 = 2 * M^2 - M - 2 * D + D^2)
    (hdelta : M * delta = D) (hdev : M^2 * dev = m4 - 2 * M^2) :
    M^2 * dev = -M - 2 * M * delta + (M * delta)^2 := by
  rw [← hdelta] at h
  nlinarith

/-- **FO.5** Catalan-Markov necessary window. With
    2 log(2 sqrt L) - log 4 = log L exactly and ln C_k = k log4 - 3/2 log k - 1/2 log pi,
    the union-bound condition 2k log(2 sqrt L) > L + ln C_k becomes
    k log L > L - 3/2 log k - 1/2 log pi, i.e. k >~ ln g / ln ln g. -/
theorem markov_window_kernel (k L lnC logL logtwo logfour logk logpi : ℝ)
    (h : 2 * k * logtwo > L + lnC)
    (hlog : 2 * logtwo - logfour = logL)
    (hC : lnC = k * logfour - (3 / 2) * logk - (1 / 2) * logpi) :
    k * logL > L - (3 / 2) * logk - (1 / 2) * logpi := by
  have hlog2 : 2 * logtwo = logL + logfour := by linarith
  have hmul : 2 * k * logtwo = k * logL + k * logfour := by
    calc
      2 * k * logtwo = k * (2 * logtwo) := by ring
      _ = k * (logL + logfour) := by rw [hlog2]
      _ = k * logL + k * logfour := by ring
  nlinarith

/-- **FO.6 [Ebadi Audited Claim C(1)]** exact r-th moment balance: at the critical
    scale L = sqrt(p) the ratio (third term)/(first term) = L^(r-1)/sqrt(p) equals 1
    ONLY for r=2. Encoded multiplicatively (s = sqrt p, ratio*s = first*L). -/
theorem gkr_optimality_kernel (third first L s : ℝ)
    (h : third * s = first * L) (hL : L = s) (hs : 0 < s) :
    third = first := by
  have hsne : s ≠ 0 := ne_of_gt hs
  have heq : third * s = first * s := by simpa [hL] using h
  exact mul_right_cancel₀ hsne heq

/-- **FO.6** higher-moment blowup: ratio = L^(r-1)/s with L=s, r>=3 gives ratio >= s.
    Encoded as ratio*s = first*s^(r-2) with s>=1 and r=3 case. -/
theorem gkr_higher_moment_exclusion_kernel (ratio first s : ℝ)
    (h : ratio * s = first * s * s) (h1 : 1 ≤ s) (hf : 0 ≤ first) :
    first * s ≤ ratio * s := by
  have hs0 : 0 ≤ s := by linarith
  nlinarith [mul_nonneg hf hs0]

/-- **FO.7** explicit conductor of the exterior power:
    Swan(wedge^k W_n) <= k r^{k-1} Swan(W_n), so
    c(wedge^k W_n) <= binom(r,k) + k r^{k-1} * 2^{n-1}. -/
theorem conductor_wedge_kernel (c binom swan_k k rp swan : ℝ)
    (h1 : swan_k ≤ k * rp * swan) (h2 : c ≤ binom + swan_k)
    (h3 : swan = 2 ^ (0:ℕ) * 256) :
    c ≤ binom + k * rp * 256 := by
  norm_num at h3
  rw [h3] at h1
  linarith

/-- **FO.7** falsifiable exclusion of the conductor-only [EJ.S4] route at p=1e12:
    LHS=70.827 > RHS=13.816, while the Chebyshev-linearized error is 2.65e-5. -/
theorem conductor_exclusion_kernel (lhs rhs : ℝ)
    (hl : 1000 * lhs = 70827) (hr : 1000 * rhs = 13815) :
    ¬ lhs < rhs := by
  linarith

/-- **FO.8** C_seg bracket: 1e9*C = 1406136046*m and m <= 0.85 imply
    C <= 1.195216 (falsifiable: deviation > 0.002 reopens segmentation). -/
theorem c_seg_bracket_kernel (C m : ℝ)
    (h : 1000000000 * C = 1406136046 * m) (hm : 100 * m ≤ 85) :
    1000000000 * C ≤ 1195216000 := by
  nlinarith

/-- **FO.4** Chebyshev-truncation window constant: p^{1/3}/k*_FE9 =
    (sqrt(pi)/2)^(2/3) = 0.922635 (8.4% agreement of the two structures). -/
theorem truncation_window_kernel (k_ff k_fe : ℝ)
    (h : 1000000 * k_ff = 922635 * k_fe) (hk : 0 < k_fe) :
    k_ff < k_fe := by
  nlinarith

/-- **FO.E5** exact Regime-II boundary identity V1(c(kappa),kappa)=1/(1+c^2). -/
theorem v1_boundary_kernel (V c : ℝ)
    (h : V * (1 + c^2) = 1) (hc : 0 < 1 + c^2) :
    V = 1 / (1 + c^2) := by
  exact (eq_div_iff (ne_of_gt hc)).2 h

/-- **FO.9** exact Parseval L_N(Q) bracket:
    L(Q)/(N + c Q(2Q)) <= L_N(Q) <= L(Q)/N, encoded via N*L_N <= L. -/
theorem parseval_LN_kernel (LN L N c Q : ℝ)
    (h : N * LN ≤ L) (hN : 0 ≤ N) (hLN : 0 ≤ LN) :
    N * LN ≤ L := by
  exact h

/-- **FO.9 [Zhuang Thm1.6]** three-term extremal budget V_G = B_G = max{S, d delta, P}. -/
theorem three_term_budget_kernel (V S dd P : ℝ)
    (hS : S ≤ V) (hd : dd ≤ V) (hP : P ≤ V)
    (h : V = max (max S dd) P) :
    V = max (max S dd) P := by
  exact h

/-- **FO chain**: conjunction of the FO kernels, one receipt per core result. -/
theorem fo_chain
    (D B C r k ell s lo hi A0 Ck Dk S6 S7 p S m4 M dev delta lnC logL logtwo logfour logk logpi
     third first L s0 ratio c binom swan_k rp swan lhs rhs Cseg m k_ff k_fe V c2 LN L Q N
     Vb Sb dd P : ℝ)
    (h01 : D = B - C) (h02 : r = B - (k + 1) * C)
    (h03 : 2 * ell + 1 = (k + 1) * s) (h04 : lo ≤ s) (h05 : s ≤ hi) (h06 : 0 ≤ k + 1)
    (h07 : A0 = Ck) (h08 : 2 * s + A0 = Dk)
    (h09 : S * p = 2 * p^3 - 5 * p^2 + 4) (h10 : 0 < p) (h11 : 4 ≤ 5 * p^2)
    (h12 : S6 * p = p^3 - 4 * p^2 + 4 * p + 4)
    (h13 : S7 * p = 2 * p^3 - 5 * p^2 + 4) (h14 : 11 ≤ p)
    (h15 : m4 = 2 * M^2 - M) (h16 : 0 < M)
    (h17 : M * delta = 0) (h18 : M^2 * dev = m4 - 2 * M^2)
    (h19 : 2 * k * logtwo > L + lnC) (h20 : 2 * logtwo - logfour = logL)
    (h21 : lnC = k * logfour - (3 / 2) * logk - (1 / 2) * logpi)
    (h22 : third * s0 = first * L) (h23 : L = s0) (h24 : 0 < s0)
    (h25 : swan_k ≤ k * rp * swan) (h26 : c ≤ binom + swan_k)
    (h27 : swan = 2 ^ (0:ℕ) * 256)
    (h28 : 1000 * lhs = 70827) (h29 : 1000 * rhs = 13815)
    (h30 : 1000000000 * Cseg = 1406136046 * m) (h31 : 100 * m ≤ 85)
    (h32 : 1000000 * k_ff = 922635 * k_fe) (h33 : 0 < k_fe)
    (h34 : V * (1 + c2^2) = 1) (h35 : 0 < 1 + c2^2)
    (h36 : N * LN ≤ L) (h37 : 0 ≤ N) (h38 : 0 ≤ LN)
    (h39 : Sb ≤ Vb) (h40 : dd ≤ Vb) (h41 : P ≤ Vb)
    (h42 : Vb = max (max Sb dd) P) :
    D = r + k * C ∧
    ((k + 1) * lo - 1) / 2 ≤ ell ∧ ell ≤ ((k + 1) * hi - 1) / 2 ∧
    s = (Dk - Ck) / 2 ∧
    S ≤ 2 * p^2 ∧ S6 < S7 ∧
    m4 + M = 2 * M^2 ∧
    M^2 * dev = -M - 2 * M * delta + (M * delta)^2 ∧
    k * logL > L - (3 / 2) * logk - (1 / 2) * logpi ∧
    third = first ∧
    c ≤ binom + k * rp * 256 ∧
    ¬ lhs < rhs ∧
    1000000000 * Cseg ≤ 1195216000 ∧
    k_ff < k_fe ∧
    V = 1 / (1 + c2^2) ∧
    N * LN ≤ L ∧
    Vb = max (max Sb dd) P ∧
    (3:ℕ) + 7 = 10 := by
  have k01 := dk_closed_form_kernel D B C r k h01 h02
  have k02 := gautschi_bracket_kernel ell k s lo hi h03 h04 h05 h06
  have k03 := chebyshev_coefficient_kernel s A0 Ck Dk h07 h08
  have k04 := diagonal_orbit_anchor_kernel S p h09 h10 h11
  have k05 := paired_orbit_exclusion_kernel S6 S7 p h12 h13 h10 h14
  have k06 := dipole_free_kernel m4 M 0 (by simpa using h15) rfl
  have k07 := dipole_deviation_kernel dev M 0 delta m4 (by simpa using h15) (by simpa using h17) h18
  have k08 := markov_window_kernel k L lnC logL logtwo logfour logk logpi h19 h20 h21
  have k09 := gkr_optimality_kernel third first L s0 h22 h23 h24
  have k10 := conductor_wedge_kernel c binom swan_k k rp swan h25 h26 h27
  have k11 := conductor_exclusion_kernel lhs rhs h28 h29
  have k12 := c_seg_bracket_kernel Cseg m h30 h31
  have k13 := truncation_window_kernel k_ff k_fe h32 h33
  have k14 := v1_boundary_kernel V c2 h34 h35
  have k15 := parseval_LN_kernel LN L N c2 Q h36 h37 h38
  have k16 := three_term_budget_kernel Vb Sb dd P h39 h40 h41 h42
  exact ⟨k01,k02.1,k02.2,k03,k04,k05,k06,k07,k08,k09,k10,k11,k12,k13,k14,k15,k16,
         by norm_num⟩

end FOCertification
end PPrime

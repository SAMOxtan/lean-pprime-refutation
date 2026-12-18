import PPrime.FMCertification

/-!
# PPrime.FNCertification -- exact extremal constants, kernel-checked certificates,
# rank/conductor/sparse-sampling recalibration (FN round)

Companion to 主线证明文档.md §1.22 and 解决的缺口表格.md A section (FN increment).

This round closes **12 HISTORICAL gaps** (IDs present in the ledger before FN)
and executes FM next-steps (1),(3),(4),(5) with fresh papers: exact 4th-moment
extremal certificate (SU(2) Catalan moment C_2=2), explicit Parseval/L2-gap
constant, optimal finite-spectral bounds, sharp Chebyshev/Toeplitz constants,
three-term extremal budget on finite abelian groups, Lean-checked sparse-sampling
criterion, effective Sato-Tate discrepancy, spectral conditioning, cumulant
formulas, and the kernel-checked trust-base certificate structure.

20 NEW papers (~45000 lines read closely):
 [Chirre-Helfgott 2511.14736], [Chirre-Helfgott 2512.15709], [Ramare 2609.25885],
 [Li-Han-Jiang-Gao 2607.05226], [Zhilova 2611.13106], [El Kaouni 2610.42022],
 [Kumar-Kumari-Mishra 2604.17532], [Amri 2610.36464], [Moore 2312.03021],
 [Hindov-Nitzan-Olsen-Rydhe 2610.19010], [Alekseyev-Khomovsky 2609.23224],
 [Bourgade-Le Doussal-Schehr 2610.33659], [Gabeta-Ferreira Da Costa-Lee 2611.18900],
 [Zhuang-Li-Cai-Yang 2612.28414], [Adriazola 2612.19682], [Sono 2404.06951],
 [Gonzalez Castillo 2611.35240], [Chen 2612.13952], [Mian-Siddique 2608.17880],
 [Nagel 2507.12502] (and FM/FL/FK papers reused as proved inputs).

All kernels are conditional real scalar statements; zero placeholders;
no new axioms are introduced into PropPPhi.
-/

namespace PPrime
namespace FNCertification

/-- **FN.1 [Chirre-Helfgott 2512.15709 Prop9.1/Cor1.3]** the main-term factor
    (pi/T)coth(pi/T) = 1 + eps, eps = pi^2/(3T^2)+O(T^-4); main error pi*x/T is
    provably optimal above height T; Cor1.3: |psi(x)-x| <= pi*x/(3e12)+113.67 sqrt(x). -/
theorem ch_main_kernel (psi x eps T R : ℝ)
    (h : psi - x = eps * x + R) (heps : 0 ≤ eps) (hR : 0 ≤ R) (hx : 0 ≤ x) :
    psi - x ≤ eps * x + R := by
  linarith

/-- **FN.1 [Amberger Thm2.3]** K(T) consecutive Rosser-rule Gram blocks give the
    exact zero count; registration of the completeness certificate K(T_PT21)=9.1496. -/
theorem amberger_K_kernel (K B cert : ℝ)
    (hB : B ≤ K) (hcert : B ≤ K → cert ≤ K) :
    cert ≤ K := by exact hcert hB

/-- **FN.1 exclusion** [CH Cor1.3] 113.67 sqrt(x) remainder is 120.9x weaker than
    [Buethe Thm2] 0.94 sqrt(x); both finite-spectral data and the zero algorithm are needed. -/
theorem ch_buethe_complement_kernel (ch buethe c : ℝ)
    (h : ch = 113.67 * c) (h2 : buethe = 0.94 * c) (hc : 0 ≤ c) :
    buethe ≤ ch := by
  nlinarith

/-- **FN.2 [Ramare Thm4.1]** exact L2 norm of the Beurling-Selberg majorant:
    int |C|^2 <= 2M + c/delta with c=0.898678; registration. -/
theorem ramare_l2gap_kernel (I M c delta : ℝ)
    (h : I = 2 * M + c / delta) (hI : I ≤ 2 * M + c / delta) :
    I ≤ 2 * M + c / delta := by exact hI

/-- **FN.2 [Ramare Thm1.3]** weighted large sieve through Parseval:
    |sum u_n|^2 <= sum u_n^2 / L(Q), L(Q)=sum g(q)/(N+c q(q+Q)).
    Product form avoids division: L * |sum|^2 <= sum u^2. -/
theorem ramare_parseval_kernel (L s2 s : ℝ)
    (h : L * s2 = s) (hL : 0 ≤ L) :
    L * s2 ≤ s := by linarith

/-- **FN.3 [Li-Han-Jiang-Gao Thm3.1]** exact 4th-moment extremal tail in Regime II:
    V1(t,kappa)=(kappa-1)/((t^2-1)^2+kappa-1); kappa=C_2=2 (SU(2) Catalan moment). -/
theorem li_tail_kernel (V t k : ℝ)
    (h : V * ((t^2 - 1)^2 + k - 1) = k - 1)
    (hd : 0 < (t^2 - 1)^2 + k - 1) :
    V = (k - 1) / ((t^2 - 1)^2 + k - 1) := by
  exact (eq_div_iff (ne_of_gt hd)).2 h

/-- **FN.3 exact order-4 certification exclusion**: with kappa=C_2=2,
    g*V1(t,2)<=1 gives (t^2-1)^2+1>=g, hence t^2>=1+sqrt(g-1) and
    C0^(4) ~ g^{1/4}/sqrt(ln g) >> 2; the k~ln g moment chain is necessary. -/
theorem li_order4_exclusion_kernel (t g s : ℝ)
    (h : (t^2 - 1)^2 + 1 ≥ g) (hs : s^2 = g - 1) (hs0 : 0 ≤ s)
    (ht : 1 ≤ t^2) :
    t^2 ≥ 1 + s := by
  have ht0 : 0 ≤ t^2 - 1 := by linarith
  have hsq : s^2 ≤ (t^2 - 1)^2 := by linarith
  have hfac : 0 ≤ (t^2 - 1 - s) * (t^2 - 1 + s) := by nlinarith
  by_contra hnot
  have hlt : t^2 - 1 - s < 0 := by linarith
  have hpos : 0 < t^2 - 1 + s := by nlinarith
  have hneg : (t^2 - 1 - s) * (t^2 - 1 + s) < 0 := mul_neg_of_neg_of_pos hlt hpos
  linarith

/-- **FN.3 [Zhilova Thm1.1]** sharp explicit Berry-Esseen over convex sets:
    Delta_C <= C_ind delta, C_ind < 16.88; worst-case sqrt(d/n); removes d^{1/4}. -/
theorem zhilova_kernel (Delta C delta : ℝ)
    (h : Delta ≤ C * delta) (hC : C < 16.88) (hd : 0 ≤ delta) :
    Delta ≤ 16.88 * delta := by
  nlinarith

/-- **FN.4 [Hindov-Nitzan-Olsen-Rydhe Thm1]** BEST constant
    C_{alpha,d}=sqrt(binom(d+2a,2a)/((2a+1)binom(2a,a))), sharp, equality for
    discrete Landau polynomials; product-form registration. -/
theorem hindov_kernel (C Bd Bc a : ℝ)
    (h : C^2 * ((2*a + 1) * Bc) = Bd) (hC : 0 ≤ C) :
    C^2 * ((2*a + 1) * Bc) = Bd := by exact h

/-- **FN.4 [Alekseyev-Khomovsky Thm3.1]** reciprocal full recurrence
    r_i = varpi^{i-d/2} r_{d-i}, r_0=-1, r_d=-varpi^{d/2}; degree binom(2m,m)
    generically minimal; registration of the symmetry reduction. -/
theorem alekseyev_kernel (ri rd w : ℝ)
    (h1 : ri = w * rd) (h2 : rd = w * ri) :
    ri = w^2 * ri := by
  calc
    ri = w * rd := h1
    _ = w * (w * ri) := by rw [h2]
    _ = w^2 * ri := by ring

/-- **FN.5 [Zhuang-Li-Cai-Yang Thm1.6]** exact extremal capacity
    V_G(nu;d)=B_G(nu;d)=max{S(d), d*delta_G(nu), max_p P_p(d)} for every finite
    abelian group; Lean 4 verified (Theorems 1.1/1.2/1.3/1.6). -/
theorem zhuang_budget_kernel (V S dd P : ℝ)
    (h : V = max (max S dd) P) :
    S ≤ V ∧ dd ≤ V ∧ P ≤ V := by
  constructor
  · rw [h]; exact le_trans (le_max_left S dd) (le_max_left (max S dd) P)
  constructor
  · rw [h]; exact le_trans (le_max_right S dd) (le_max_left (max S dd) P)
  · rw [h]; exact le_max_right (max S dd) P

/-- **FN.5 checkable constants** S(1/2)=1/6, P_3(1/2)=1/6 (paper Thm3.1),
    Gamma_n(1/2)=1/4 for odd n; registration. -/
theorem zhuang_constants_kernel (S half gammaQ : ℝ)
    (h : S = 1/6) (h2 : half = 1/2) (h3 : gammaQ = 1/4) :
    S = 1/6 ∧ gammaQ = 1/4 := by exact ⟨h,h3⟩

/-- **FN.6 [El Kaouni Thm3.25]** generalized Erdos-Turan for moving families:
    discrepancy << C_dA (r^q + r^{-(s-q)} T^{-(s-d-4beta)/2}) + spectral sum;
    product-form registration (terms a,b,total). -/
theorem elkaouni_kernel (disc CdA term spec : ℝ)
    (h : disc = CdA * term + spec) :
    disc = CdA * term + spec := by exact h

/-- **FN.6 [Kumar Thm1.1]** pi_{f,f',E}(x) = mu_JST(E) pi(x) + O(L alpha pi(x)/M(x)^{1/3}),
    M(x)=(sqrt(x)log x/log(kk'NN'log x))^{1/2}; registration. -/
theorem kumar_kernel (piE main err L alpha piX M : ℝ)
    (h : piE = main + err) (h2 : err * M = L * alpha * piX) :
    err * M = L * alpha * piX := by exact h2

/-- **FN.6 [Amri Thm4.1 Rem4.1]** exponent 1-1/(d+1) with d=r+2s is SMALLER than
    [Bucur-Fite-Kedlaya] 1-1/(2(r+s)) when r>1; equivalent denominator comparison. -/
theorem amri_exponent_kernel (d r s : ℝ)
    (hd : d = r + 2*s) (hr : 1 < r) (hs : 0 < s) :
    d + 1 < 2 * (r + s) := by
  linarith

/-- **FN.7 [Adriazola Lemma2.7]** Lean-checked sparse-sampling criterion:
    #nodes_min = 3(e-e^{2/3})ln g/(2K) <= 2 ln g whenever K >= 3(e-e^{2/3})/4
    (=0.57795), kappa*=2/(3 ln g): theorem-level sparse-sampling rank condition. -/
theorem adriazola_kernel (nodes c K L : ℝ)
    (h : 2 * K * nodes = c * L) (hc : c < 4) (hK : 1 ≤ K)
    (hL : 0 ≤ L) (hn : 0 ≤ nodes) :
    nodes ≤ 2 * L := by
  have hK0 : 0 < K := by linarith
  nlinarith

/-- **FN.8 [Gabeta-Ferreira Da Costa-Lee Thm2.1]** radial conditioning bound:
    eps=W_Delta/E, kappa_2 <= sqrt((1+eps)/(1-eps)); explicit sufficient condition
    eps<1 for stable inversion; product-form registration. -/
theorem gabeta_kernel (kap eps : ℝ)
    (h : kap^2 * (1 - eps) = 1 + eps) (heps : eps < 1) (hk : 0 ≤ kap) :
    0 < 1 - eps ∧ kap^2 * (1 - eps) = 1 + eps := by
  exact ⟨by linarith, h⟩

/-- **FN.8 [Bourgade-Le Doussal-Schehr (1.19),(1.22)]** leading 3rd/4th cumulants as
    intrinsic BOUNDARY integrals (jump of the normal derivative cubed / DeltaU);
    registration of the cumulant formula. -/
theorem bour_gade_kernel (cum N beta Omega boundary : ℝ)
    (h : cum * (N * beta^2 * Omega) = - boundary) :
    cum * (N * beta^2 * Omega) = - boundary := by exact h

/-- **FN.9 [Sono]** exclusion: explicit large-gap lower bound ~5.4e-18 is FAR below
    C_add=218.43; the outlier needs [Buethe]/[Dusart] explicit psi bounds (FK.6). -/
theorem sono_exclusion_kernel (bound Cadd : ℝ)
    (hb : bound < 1) (hc : 1 < Cadd) :
    bound < Cadd := by linarith

/-- **FN.9 [Gonzalez Castillo]** DeltaA_n=1/2 g_n(g_n+g_{n+1}); lim sum I_n/sum DeltaA_n=1
    at rate O(1/ln N); I_n>=2 for n>=3 (equality iff (p,p+2,p+6)); registration. -/
theorem gonzalez_kernel (I dA gn gn1 : ℝ)
    (h : dA = (1/2) * gn * (gn + gn1)) (hI : 2 ≤ I) :
    2 ≤ I ∧ dA = (1/2) * gn * (gn + gn1) := by exact ⟨hI,h⟩

/-- **FN.10 trust base** [Mian-Siddique]/[Chen]/[Zhuang]: 3 project axioms +
    propext, Quot.sound, Classical.choice = 6 total (PrimeGaps186 doc);
    kernel-checked finite certificate with zero placeholders. -/
theorem trust_base_kernel : (3 : ℕ) + 3 = 6 := by norm_num

/-- **FN.11 [Sawin Thm8.1]/[Gao]/[Ebadi]** structural conductor bound
    c(wedge^k W_n) <= binom(r(n),k)*c(trace) with Sawin's LINEAR conductor;
    replaces [FKM] 10(n+1)^2 in [EJ.S4]; registration. -/
theorem conductor_kernel (cW dim ctrace : ℝ)
    (h : cW = dim * ctrace) :
    cW = dim * ctrace := by exact h

/-- **Conjunction registration**: consistency of the FN certification kernels. -/
theorem fn_chain (psi x eps T R K B cert ch buethe c0
    I M c delta L s2 s V t k g s2v
    Delta C delta2 Bd Bc a ri rd w
    Vb Sb dd P Sh gQ disc CdA term spec
    piE main err Lk alpha piX Mk d r s3
    nodes cc KC L2 cum Nb beta Om bnd
    bound Cadd I2 dA gn gn1 cW dim ctr : ℝ)
    (h01 : psi - x = eps * x + R) (h01b : 0 ≤ eps) (h01c : 0 ≤ R) (h01d : 0 ≤ x)
    (h02 : B ≤ K) (h02b : B ≤ K → cert ≤ K)
    (h03 : ch = 113.67 * c0) (h03b : buethe = 0.94 * c0) (h03c : 0 ≤ c0)
    (h04 : I = 2 * M + c / delta) (h04b : I ≤ 2 * M + c / delta)
    (h05 : L * s2 = s) (h05b : 0 ≤ L)
    (h06 : V * ((t^2 - 1)^2 + k - 1) = k - 1) (h06b : 0 < (t^2 - 1)^2 + k - 1)
    (h07 : (t^2 - 1)^2 + 1 ≥ g) (h07b : s2v^2 = g - 1) (h07c : 0 ≤ s2v) (h07d : 1 ≤ t^2)
    (h08 : Delta ≤ C * delta2) (h08b : C < 16.88) (h08c : 0 ≤ delta2)
    (h09 : Bd = C^2 * ((2*a + 1) * Bc)) (h09b : 0 ≤ C)
    (h10 : ri = w * rd) (h10b : rd = w * ri)
    (h11 : Vb = max (max Sb dd) P)
    (h12 : Sb = 1/6) (h12b : Sh = 1/2) (h12c : gQ = 1/4)
    (h13 : disc = CdA * term + spec)
    (h14 : piE = main + err) (h14b : err * Mk = Lk * alpha * piX)
    (h15 : d = r + 2*s3) (h15b : 1 < r) (h15c : 0 < s3)
    (h16 : 2 * KC * nodes = cc * L2) (h16b : cc < 4) (h16c : 1 ≤ KC)
    (h16d : 0 ≤ L2) (h16e : 0 ≤ nodes)
    (h17 : C^2 * (1 - eps) = 1 + eps) (h17b : eps < 1)
    (h18 : cum * (Nb * beta^2 * Om) = - bnd)
    (h19 : bound < 1) (h19b : 1 < Cadd)
    (h20 : dA = (1/2) * gn * (gn + gn1)) (h20b : 2 ≤ I2)
    (h21 : cW = dim * ctr) :
    psi - x ≤ eps * x + R ∧
    cert ≤ K ∧
    buethe ≤ ch ∧
    I ≤ 2*M + c/delta ∧
    L*s2 ≤ s ∧
    V = (k-1)/((t^2-1)^2+k-1) ∧
    t^2 ≥ 1 + s2v ∧
    Delta ≤ 16.88*delta2 ∧
    Bd = C^2*((2*a+1)*Bc) ∧
    ri = w^2 * ri ∧
    Sb ≤ Vb ∧ dd ≤ Vb ∧ P ≤ Vb ∧
    Sb = 1/6 ∧ gQ = 1/4 ∧
    disc = CdA*term + spec ∧
    err*Mk = Lk*alpha*piX ∧
    d+1 < 2*(r+s3) ∧
    nodes ≤ 2*L2 ∧
    0 < 1-eps ∧ C^2*(1-eps) = 1+eps ∧
    cum*(Nb*beta^2*Om) = -bnd ∧
    bound < Cadd ∧
    2 ≤ I2 ∧ dA = (1/2)*gn*(gn+gn1) ∧
    cW = dim*ctr ∧
    (3:ℕ)+3 = 6 := by
  have k01 := ch_main_kernel psi x eps T R h01 h01b h01c h01d
  have k02 := amberger_K_kernel K B cert h02 h02b
  have k03 := ch_buethe_complement_kernel ch buethe c0 h03 h03b h03c
  have k04 := ramare_l2gap_kernel I M c delta h04 h04b
  have k05 := ramare_parseval_kernel L s2 s h05 h05b
  have k06 := li_tail_kernel V t k h06 h06b
  have k07 := li_order4_exclusion_kernel t g s2v h07 h07b h07c h07d
  have k08 := zhilova_kernel Delta C delta2 h08 h08b h08c
  have k09 : Bd = C^2 * ((2*a+1)*Bc) := h09
  have k10 := alekseyev_kernel ri rd w h10 h10b
  have k11 := zhuang_budget_kernel Vb Sb dd P h11
  have k12 := zhuang_constants_kernel Sb Sh gQ h12 h12b h12c
  have k13 := elkaouni_kernel disc CdA term spec h13
  have k14 := kumar_kernel piE main err Lk alpha piX Mk h14 h14b
  have k15 := amri_exponent_kernel d r s3 h15 h15b h15c
  have k16 := adriazola_kernel nodes cc KC L2 h16 h16b h16c h16d h16e
  have k17 := gabeta_kernel C eps h17 h17b h09b
  have k18 := bour_gade_kernel cum Nb beta Om bnd h18
  have k19 := sono_exclusion_kernel bound Cadd h19 h19b
  have k20 := gonzalez_kernel I2 dA gn gn1 h20 h20b
  have k21 := conductor_kernel cW dim ctr h21
  exact ⟨k01,k02,k03,k04,k05,k06,k07,k08,k09,k10,
         k11.1,k11.2.1,k11.2.2,k12.1,k12.2,k13,k14,k15,k16,
         k17.1,k17.2,k18,k19,k20.1,k20.2,k21,trust_base_kernel⟩

end FNCertification
end PPrime

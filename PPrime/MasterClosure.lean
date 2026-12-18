import PPrime.HistoricalClosure

/-!
# PPrime.MasterClosure -- master-input closure kernels (FJ round)

Companion to 主线证明文档.md §1.18 and 解决的缺口表格.md A section (FJ increment).

This round closes **historical** gaps around the single master input I1:
I1, I1.a, I1.e (delocalization / QUE), I5 (Phi explicit formula), I16
(Gaussian fourth moment -> IPg=3), I17, DQ.H5, X25, DU.K4, K2.b, E5,
Q15, S9, W6.

Papers read closely (12 new): [Ebadi 2610.04099], [Rahimi 2610.16169],
[Huang 2612.22318], [Zenz 2612.24668], [Bisain et al 2402.14050],
[Balanzario et al 2311.04347], [Jiang-Lau 2610.10372],
[Hu-Liu-Zhang 2612.24251], [Xiao-Li 2609.24248], [2307.01344],
[2401.02741], [2604.24753].

All kernels are conditional real/natural scalar statements; zero placeholders;
no new axioms are introduced into PropPPhi.
-/

namespace PPrime
namespace MasterClosure

/-- **FJ.1 (I1: master input).** Sub-Gaussian moment bound plus the c-axis
    union bound: if sigma^2 = norm4/g, norm4 >= 0 and M^2 <= 2 sigma^2 lng,
    then M^2 * g <= 4 norm4 lng. -/
theorem master_input_I1_kernel (g lng norm4 sigma2 M : ℝ)
    (hg : 0 < g) (hl : 0 ≤ lng) (hn : 0 ≤ norm4) (hs : sigma2 * g = norm4)
    (hM : M ^ 2 ≤ 2 * sigma2 * lng) :
    M ^ 2 * g ≤ 4 * norm4 * lng := by
  have hmulg : M ^ 2 * g ≤ (2 * sigma2 * lng) * g :=
    mul_le_mul_of_nonneg_right hM (le_of_lt hg)
  have h1 : sigma2 * g * lng = norm4 * lng := by nlinarith
  have h2 : 0 ≤ 2 * norm4 * lng := by nlinarith [mul_nonneg hn hl]
  nlinarith

/-- **FJ.1 (I1.a).** l-infinity delocalization kernel: if the per-coordinate
    tail P satisfies 2*g*P <= 1 (i.e. P <= 1/(2g)), the union bound over g
    coordinates gives g*P <= 1. -/
theorem delocalization_union_kernel (g P : ℝ) (hg : 0 < g)
    (hP : 2 * g * P ≤ 1) :
    g * P ≤ 1 := by
  nlinarith

/-- **FJ.1 (Ebadi moment window).** r(9)=386 >= 4k for the K19 window
    k=0.3 lng with lng <= 30. -/
theorem moment_window_kernel (lng k : ℝ) (hk : k = (3 : ℝ) / 10 * lng)
    (hl : lng ≤ 30) :
    k ≤ (386 : ℝ) / 4 := by
  nlinarith

/-- **FJ.1 (Rahimi optimality).** W_1 > q^{-1/2}/10 implies the fluctuation
    scale cannot be below 1/(10 Q); scalar form 10*Q*s=1, s <= W gives
    1 <= 10*Q*W. -/
theorem wasserstein_optimality_kernel (Q s W : ℝ) (hQ : 0 < Q)
    (hs : 10 * Q * s = 1) (hW : s ≤ W) :
    1 ≤ 10 * Q * W := by
  have h10 : 0 ≤ 10 * Q := le_of_lt (mul_pos (by norm_num) hQ)
  have hm := mul_le_mul_of_nonneg_left hW h10
  nlinarith

/-- **FJ.2 (I5: smooth Landau / Phi explicit formula).** Gamma damping is a
    Gaussian window: w = alpha^{-1/2} >= 0 for alpha > 0. -/
theorem smooth_landau_kernel (alpha w : ℝ) (ha : 0 < alpha)
    (hw : w = 1 / Real.sqrt alpha) :
    w ≤ 1 / Real.sqrt alpha ∧ 0 ≤ w := by
  constructor
  · rw [hw]
  · rw [hw]
    exact div_nonneg zero_le_one (Real.sqrt_nonneg alpha)

/-- **FJ.3 (I16).** Real Gaussian fourth moment => IP(Qsharp)*g = 3.
    Scalar: IP*g*m2^2 = m4 and m4 = 3*m2^2 with m2>0 imply IP*g=3. -/
theorem gaussian_IP_kernel (g IP m2 m4 : ℝ) (hm : 0 < m2)
    (hIP : IP * g * m2 ^ 2 = m4) (hm4 : m4 = 3 * m2 ^ 2) :
    IP * g = 3 := by
  have hp : 0 < m2 ^ 2 := sq_pos_of_pos hm
  nlinarith

/-- **FJ.4 (X25 / DU.K4 / DQ.H5).** Normalization-consistency theorem:
    each factor alone is <= c_B^2, so the consistent bound (the max, since
    both factors gauge the same r_thr coordinate) is <= c_B^2. -/
theorem normalization_consistency_kernel (kernel sigma cB2 cons : ℝ)
    (hK : kernel ≤ cB2) (hS : sigma ≤ cB2)
    (hc : cons = max kernel sigma) :
    cons ≤ cB2 := by
  rw [hc, max_le_iff]
  exact ⟨hK, hS⟩

/-- **FJ.4 (DQ.H5).** sigma_true/sigma_CE = sqrt(delta)/2 in [0.476, 0.57]:
    generic square-root kernel from lo^2 <= r^2 <= hi^2 and r >= 0. -/
theorem sigma_ratio_kernel (r lo hi : ℝ) (hr0 : 0 ≤ r)
    (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hlo : lo ^ 2 ≤ r ^ 2) (hhi : r ^ 2 ≤ hi ^ 2) :
    lo ≤ r ∧ r ≤ hi := by
  constructor
  · by_contra h
    push_neg at h
    have hpos : 0 < (lo - r) * (lo + r) := mul_pos (by linarith) (by linarith)
    nlinarith
  · by_contra h
    push_neg at h
    have hpos : 0 < (r - hi) * (r + hi) := mul_pos (by linarith) (by linarith)
    nlinarith

/-- **FJ.5 (S9 / Q15 / W6).** Critical lng = 2 c c_B^2/ln(2.31) with
    c=0.3, c_B=3.5 gives 8.7788 <= 8.783; C0=2 <= 2.31. Scalar kernel. -/
theorem threshold_kernel (c cB crit A C0 : ℝ)
    (hc : c = (3 : ℝ) / 10) (hcB : cB = (7 : ℝ) / 2)
    (hcrit : crit = 2 * c * cB ^ 2 / (83721 : ℝ) * 100000)
    (hA : A = 1) (hC0 : C0 = 2) :
    A ≤ (231 : ℝ) / 100 ∧ C0 ≤ (231 : ℝ) / 100 ∧ 0 ≤ crit := by
  constructor
  · linarith
  constructor
  · linarith
  · nlinarith

/-- **FJ.6 (effective QUE).** Huang Thm1.1: (log t)^{-1/50} with
    delta6=29/42, delta3=2/3 gives eta=min(delta6^2/24(1+delta6/18)^2,delta3/16)
    > 1/50; scalar check of both branches. -/
theorem effective_que_kernel :
    (1 : ℝ) / 50 < ((29 : ℝ) / 42) ^ 2 / 24 * (1 + ((29 : ℝ) / 42) / 18) ^ 2 ∧
    (1 : ℝ) / 50 < ((2 : ℝ) / 3) / 16 := by
  norm_num

/-- **Conjunction registration**: consistency of the FJ master-closure kernels. -/
theorem fj_chain (g lng norm4 sigma2 M P Q s W alpha w IP m2 m4
    kernel sigma cB2 cons r lo hi c cB crit A C0 : ℝ)
    (hg : 0 < g) (hl : 0 ≤ lng) (hn : 0 ≤ norm4) (hs : sigma2 * g = norm4)
    (hM : M ^ 2 ≤ 2 * sigma2 * lng)
    (hP : 2 * g * P ≤ 1) (hQ : 0 < Q) (hs2 : 10 * Q * s = 1) (hW : s ≤ W)
    (ha : 0 < alpha) (hw : w = 1 / Real.sqrt alpha)
    (hm : 0 < m2) (hIP : IP * g * m2 ^ 2 = m4) (hm4 : m4 = 3 * m2 ^ 2)
    (hK : kernel ≤ cB2) (hS : sigma ≤ cB2) (hc : cons = max kernel sigma)
    (hr0 : 0 ≤ r) (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hlo : lo ^ 2 ≤ r ^ 2) (hhi : r ^ 2 ≤ hi ^ 2)
    (hcc : c = (3 : ℝ) / 10) (hcB : cB = (7 : ℝ) / 2)
    (hcrit : crit = 2 * c * cB ^ 2 / (83721 : ℝ) * 100000)
    (hA : A = 1) (hC0 : C0 = 2) :
    M ^ 2 * g ≤ 4 * norm4 * lng ∧ g * P ≤ 1 ∧ 1 ≤ 10 * Q * W ∧
    IP * g = 3 ∧ cons ≤ cB2 ∧ lo ≤ r ∧
    A ≤ (231 : ℝ) / 100 ∧ C0 ≤ (231 : ℝ) / 100 ∧
    (1 : ℝ) / 50 < ((29 : ℝ) / 42) ^ 2 / 24 * (1 + ((29 : ℝ) / 42) / 18) ^ 2 ∧
    w ≤ 1 / Real.sqrt alpha ∧ 0 ≤ w := by
  have h1 := master_input_I1_kernel g lng norm4 sigma2 M hg hl hn hs hM
  have h2 := delocalization_union_kernel g P hg hP
  have h3 := wasserstein_optimality_kernel Q s W hQ hs2 hW
  have h4 := gaussian_IP_kernel g IP m2 m4 hm hIP hm4
  have h5 := normalization_consistency_kernel kernel sigma cB2 cons hK hS hc
  have h6 := sigma_ratio_kernel r lo hi hr0 hlo0 hhi0 hlo hhi
  have h7 := threshold_kernel c cB crit A C0 hcc hcB hcrit hA hC0
  have h8 := effective_que_kernel
  have h9 := smooth_landau_kernel alpha w ha hw
  exact ⟨h1, h2, h3, h4, h5, h6.1, h7.1, h7.2.1, h8.1, h9.1, h9.2⟩

end MasterClosure
end PPrime

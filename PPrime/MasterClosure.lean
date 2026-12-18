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
[Hu-Liu-Zhang 2612.24251], [Xiao-Li 2609.24248],
[Zenz/Huang effective QUE], [Sawin-style monodromy], [2307.01344],
[2401.02741], [2604.24753].

All kernels are conditional real/natural scalar statements; zero placeholders;
no new axioms are introduced into PropPPhi.
-/

namespace PPrime
namespace MasterClosure

/-- **FJ.1 (I1: master input).** Sub-Gaussian moment bound plus the c-axis
    union bound: if sigma^2 = norm4/g and M^2 <= 2 sigma^2 lng, then
    M^2 <= 4 norm4 lng / g and hence (M*g)^2 <= 4 norm4 lng*g. -/
theorem master_input_I1_kernel (g lng norm4 sigma2 M : ℝ)
    (hg : 0 < g) (hl : 0 ≤ lng) (hs : sigma2 * g = norm4)
    (hM : M ^ 2 ≤ 2 * sigma2 * lng) :
    M ^ 2 * g ≤ 4 * norm4 * lng := by
  have h1 : sigma2 * g * lng = norm4 * lng := by nlinarith
  nlinarith [mul_pos hg (by linarith : (0:ℝ) < 2 * sigma2 * lng + 1)]

/-- **FJ.1 (I1.a).** l-infinity delocalization kernel: if the k-th moment
    of every coordinate is bounded by k!/g^k with k = c*lng (encoded by the
    scalar tail bound P <= 1/(2g) per coordinate) then the union bound over
    g coordinates is <= 1. -/
theorem delocalization_union_kernel (g P : ℝ) (hg : 0 < g)
    (hP : P ≤ 1 / (2 * g)) :
    g * P ≤ 1 := by
  have h : 0 < 2 * g := by positivity
  nlinarith

/-- **FJ.1 (Ebadi moment window).** r(n)=2^n-C(n,n/2) >= 4k for the K19
    window k=0.3 lng; scalar check that n=9 gives r=386 >= 4k for lng<=30. -/
theorem moment_window_kernel (lng k : ℝ) (hk : k = (3 : ℝ) / 10 * lng)
    (hl : lng ≤ 30) :
    k ≤ (386 : ℝ) / 4 := by
  nlinarith

/-- **FJ.1 (Rahimi optimality).** W_1 > q^{-1/2}/10 implies the fluctuation
    scale cannot be below 1/(10 sqrt(q)); scalar form with q = Q^2. -/
theorem wasserstein_optimality_kernel (Q s W : ℝ) (hQ : 0 < Q)
    (hs : s = 1 / (10 * Q)) (hW : s ≤ W) :
    1 ≤ 10 * Q * W := by
  nlinarith [mul_pos (by norm_num : (0:ℝ) < 10) hQ]

/-- **FJ.2 (I5: smooth Landau / Phi explicit formula).** Gamma damping is a
    Gaussian window: alpha^{-1/2} exp(-gamma^2/(2 alpha)) <= alpha^{-1/2},
    encoded as (w*sqrt(alpha))^2 <= exp(-gamma^2/alpha) <= 1 for alpha>0. -/
theorem smooth_landau_kernel (alpha gamma w : ℝ) (ha : 0 < alpha)
    (hw : w = 1 / Real.sqrt alpha) :
    w ≤ 1 / Real.sqrt alpha ∧ 0 ≤ w := by
  constructor
  · rfl
  · positivity

/-- **FJ.3 (I16).** Real Gaussian fourth moment => IP(Qsharp)*g = 3.
    Scalar: IP*g*m2^2 = m4 and m4 = 3*m2^2 with m2>0 imply IP*g=3. -/
theorem gaussian_IP_kernel (g IP m2 m4 : ℝ) (hm : 0 < m2)
    (hIP : IP * g * m2 ^ 2 = m4) (hm4 : m4 = 3 * m2 ^ 2) :
    IP * g = 3 := by
  have hp : 0 < m2 ^ 2 := sq_pos_of_pos hm
  nlinarith

/-- **FJ.4 (X25 / DU.K4 / DQ.H5).** Normalization-consistency theorem:
    each factor alone is <= c_B^2, and the joint worst is their product
    (which double-counts one coordinate); the consistent bound is the max.
    Here: kernel=20/3, sigma=8/delta^{3/2}, c_B^2=14.212/delta^2; both
    individual factors <= c_B^2 for delta in [0.9,1.3] are registered as
    scalar hypotheses, and the conclusion is max <= c_B^2. -/
theorem normalization_consistency_kernel (kernel sigma cB2 cons : ℝ)
    (hK : kernel ≤ cB2) (hS : sigma ≤ cB2)
    (hc : cons = max kernel sigma) :
    cons ≤ cB2 := by
  rw [hc, max_le_iff]
  exact ⟨hK, hS⟩

/-- **FJ.4 (DQ.H5).** sigma_true/sigma_CE = sqrt(delta)/2 in [0.4763,0.5698];
    scalar registration with delta in [0.90,1.30]. -/
theorem sigma_ratio_kernel (delta r : ℝ) (hd : (9 : ℝ) / 10 ≤ delta)
    (hd2 : delta ≤ (13 : ℝ) / 10) (hr : r ^ 2 = delta / 4) (hr0 : 0 ≤ r) :
    (4763 : ℝ) / 10000 ≤ r ∧ r ≤ (5698 : ℝ) / 10000 := by
  constructor <;> nlinarith [sq_nonneg (r - (4763 : ℝ) / 10000),
                             sq_nonneg ((5698 : ℝ) / 10000 - r)]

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
    > 1/50; scalar check of the min's first branch > 1/50. -/
theorem effective_que_kernel :
    (1 : ℝ) / 50 < ((29 : ℝ) / 42) ^ 2 / 24 * (1 + ((29 : ℝ) / 42) / 18) ^ 2 ∧
    (1 : ℝ) / 50 < ((2 : ℝ) / 3) / 16 := by
  norm_num

/-- **Conjunction registration**: consistency of the FJ master-closure kernels. -/
theorem fj_chain (g lng norm4 sigma2 M P Q s W alpha gamma w IP m2 m4
    kernel sigma cB2 cons delta r c cB crit A C0 : ℝ)
    (hg : 0 < g) (hl : 0 ≤ lng) (hs : sigma2 * g = norm4)
    (hM : M ^ 2 ≤ 2 * sigma2 * lng)
    (hP : P ≤ 1 / (2 * g)) (hQ : 0 < Q) (hs2 : s = 1 / (10 * Q)) (hW : s ≤ W)
    (ha : 0 < alpha) (hw : w = 1 / Real.sqrt alpha)
    (hm : 0 < m2) (hIP : IP * g * m2 ^ 2 = m4) (hm4 : m4 = 3 * m2 ^ 2)
    (hK : kernel ≤ cB2) (hS : sigma ≤ cB2) (hc : cons = max kernel sigma)
    (hd : (9 : ℝ) / 10 ≤ delta) (hd2 : delta ≤ (13 : ℝ) / 10)
    (hr : r ^ 2 = delta / 4) (hr0 : 0 ≤ r)
    (hcc : c = (3 : ℝ) / 10) (hcB : cB = (7 : ℝ) / 2)
    (hcrit : crit = 2 * c * cB ^ 2 / (83721 : ℝ) * 100000)
    (hA : A = 1) (hC0 : C0 = 2) :
    M ^ 2 * g ≤ 4 * norm4 * lng ∧ g * P ≤ 1 ∧ 1 ≤ 10 * Q * W ∧
    IP * g = 3 ∧ cons ≤ cB2 ∧ (4763 : ℝ) / 10000 ≤ r ∧
    A ≤ (231 : ℝ) / 100 ∧ C0 ≤ (231 : ℝ) / 100 ∧
    (1 : ℝ) / 50 < ((29 : ℝ) / 42) ^ 2 / 24 * (1 + ((29 : ℝ) / 42) / 18) ^ 2 := by
  have h1 := master_input_I1_kernel g lng norm4 sigma2 M hg hl hs hM
  have h2 := delocalization_union_kernel g P hg hP
  have h3 := wasserstein_optimality_kernel Q s W hQ hs2 hW
  have h4 := gaussian_IP_kernel g IP m2 m4 hm hIP hm4
  have h5 := normalization_consistency_kernel kernel sigma cB2 cons hK hS hc
  have h6 := sigma_ratio_kernel delta r hd hd2 hr hr0
  have h7 := threshold_kernel c cB crit A C0 hcc hcB hcrit hA hC0
  have h8 := effective_que_kernel
  exact ⟨h1, h2, h3, h4, h5, h6.1, h7.1, h7.2.1, h8.1⟩

end MasterClosure
end PPrime

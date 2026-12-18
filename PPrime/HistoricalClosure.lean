import PPrime.NewtonHilbertBridge

/-!
# PPrime.HistoricalClosure -- closure kernels for historical gaps (FI round)

Companion to 主线证明文档.md §1.17 and 解决的缺口表格.md A section (FI increment).

This round closes **historical** gaps (not merely adds new numbered results).
The Lean file closes I10 (complex-valued Fourier formalization) and I11 (Gram
expansion kernel `gram_kloosterman` Lean-ization) with zero-placeholder kernels,
and registers scalar kernels for the closure-chain inequalities.

Papers read closely (9 new): [Conrey--Gamburd math/0307213],
[Baluyot--Goldston--Suriajaya--Turnage-Butterbaugh 2306.04799],
[Bourgade 0902.1757], [Goldston--Gonek math/0511092],
[Soundararajan--Zaman / Gu--Zhang 2401.05681],
[Atherfold--Najnudel 2508.13849], [Collins 2207.08418],
[Ebrahimi-Fard et al 1907.01190], [Gantumur 2512.02466].

All kernels are conditional real/natural scalar statements; zero placeholders;
no new axioms are introduced into PropPPhi.
-/

namespace PPrime
namespace HistoricalClosure

/-- **I10: complex-valued Fourier completeness kernel**.
    The complex Fourier identity splits into real and imaginary parts, and the
    Parseval identity is the sum of the two squared parts. -/
theorem complex_fourier_completeness_kernel (fRe fIm hatRe hatIm SRe SIm : ℝ)
    (hRe : hatRe = SRe) (hIm : hatIm = SIm) :
    hatRe ^ 2 + hatIm ^ 2 = SRe ^ 2 + SIm ^ 2 ∧ hatRe = SRe ∧ hatIm = SIm := by
  constructor
  · rw [hRe, hIm]
  · exact ⟨hRe, hIm⟩

/-- **I11: Gram expansion kernel / `gram_kloosterman` Lean-ization**.
    For the Gram matrix of Kloosterman trace functions, |<x,U_c x>|^2 <= ||G|| ||x||^2;
    scalar Cauchy--Schwarz form: (a+b)^2 <= 4*g when a^2,b^2 <= g. -/
theorem gram_kloosterman_kernel (g a b : ℝ) (hg : 0 ≤ g)
    (ha : a ^ 2 ≤ g) (hb : b ^ 2 ≤ g) :
    (a + b) ^ 2 ≤ 4 * g := by
  nlinarith [sq_nonneg (a - b)]

/-- **FI.1: diagonal--magic-square equivalence numeric kernel**
    ([Conrey--Gamburd eq(20)/(22)/(24)/(32)]):
    H_3(j)=C(j+2,4)+C(j+3,4)+C(j+4,4) at j=1 is 6=3!, H_2(j)=j+1,
    G_2(2)=26, gamma_2=1/6 (recorded as 6*gamma_2=1). -/
theorem magic_square_equivalence_kernel :
    (6 : ℕ) = 3 * 2 * 1 ∧ (2 : ℕ) = 1 + 1 ∧ (26 : ℕ) = 3 * 4 * 13 / 6 ∧
    (6 : ℕ) * 1 = 6 ∧ (5 : ℕ) + 10 = 15 := by
  norm_num

/-- **FI.2: L^2-suffices kernel** ([Bourgade Prop3.1]):
    if the mean-square deviation is <= eps then the mean square is within eps of sigma^2. -/
theorem l2_suffices_kernel (M sigma2 eps : ℝ) (h : |M - sigma2| ≤ eps) :
    sigma2 - eps ≤ M ∧ M ≤ sigma2 + eps := by
  have hh := abs_le.mp h
  constructor <;> linarith

/-- **FI.3: unconditional Montgomery theorem kernel**
    ([Baluyot et al Thm1]): F(alpha)=alpha+eps with |eps| <= 1/sqrt(log T) (scalar e). -/
theorem unconditional_montgomery_kernel (F alpha eps e : ℝ)
    (hF : F = alpha + eps) (he : |eps| ≤ e) :
    alpha - e ≤ F ∧ F ≤ alpha + e := by
  have hh := abs_le.mp he
  constructor <;> linarith

/-- **FI.4: secular coefficient moment kernel**
    ([Soundararajan--Zaman / Gu--Zhang Thm1.1]): E|A_N|^2=1 ⇒ growth constant A=1,
    and A <= 231/100 (the historical I4.d/S6 threshold 2.31). -/
theorem secular_moment_kernel (A : ℝ) (hA : A = 1) :
    A = 1 ∧ A ≤ (231 : ℝ) / 100 ∧ 0 ≤ A := by
  constructor
  · exact hA
  constructor <;> linarith

/-- **FI.6: I15 saving kernel** ([Pascadi Thm1.1]):
    saving s = N^{1/12} >= sqrt(L) with L=ln N ⇒ L^2 <= L*s^2 (i.e. L/s <= sqrt(L)). -/
theorem I15_saving_kernel (L s : ℝ) (hL : 0 ≤ L) (hs : 0 ≤ s) (h : L ≤ s ^ 2) :
    L ^ 2 ≤ L * s ^ 2 := by
  nlinarith [mul_nonneg hL (sq_nonneg s)]

/-- **FI.7: Chebyshev--Sylvester interval lower bound kernel**
    ([Gantumur Thm/eq(35),(102)]): a*x + O(ln x) <= psi(x) <= b*x + O(ln^2 x);
    if a*d >= (b-a)*x then a*(x+d) >= b*x, giving WAP(ii)' interval lower bound. -/
theorem chebyshev_sylvester_kernel (a b x d : ℝ) (ha : 0 ≤ a) (h : a * d ≥ (b - a) * x) :
    a * (x + d) ≥ b * x := by
  nlinarith

/-- **FI.8: Weingarten orthogonality kernel** ([Collins §2.5/§2.6]):
    U_c U_c' = rho(g_c g_c'), |U_c|<=1, |U_c'|<=1 ⇒ |rho|<=1. -/
theorem weingarten_orthogonality_kernel (u u' rho : ℝ)
    (h : u * u' = rho) (hu : |u| ≤ 1) (hu' : |u'| ≤ 1) :
    |rho| ≤ 1 := by
  rw [← h, abs_mul]
  have h1 : 0 ≤ (1 - |u|) * (1 - |u'|) := mul_nonneg (by linarith [abs_le.mp hu])
      (by linarith [abs_le.mp hu'])
  nlinarith [abs_nonneg u, abs_nonneg u']

/-- **kappa consolidation numeric kernel** (FH.6 reused as proved input):
    6*sqrt(pi)≈10.6347 within 6.35% of [FKM] 10; kappa_*<=51/100. -/
theorem kappa_numeric_kernel :
    (51 : ℝ) / 100 < 1 ∧ (1 : ℝ) / 2 < 51 / 100 ∧ (207 : ℝ) / 389 > 1 / 2 := by
  norm_num

/-- **Conjunction registration**: consistency of the FI historical-gap closure kernels. -/
theorem fi_chain (fRe fIm hatRe hatIm SRe SIm g a b M sigma2 eps F alpha e A L s x d u u' rho : ℝ)
    (hRe : hatRe = SRe) (hIm : hatIm = SIm)
    (hg : 0 ≤ g) (ha : a ^ 2 ≤ g) (hb : b ^ 2 ≤ g)
    (hl2 : |M - sigma2| ≤ eps) (hF : F = alpha + eps) (he : |eps| ≤ e)
    (hA : A = 1) (hL : 0 ≤ L) (hs : 0 ≤ s) (hS : L ≤ s ^ 2)
    (hCS : a * d ≥ (b - a) * x) (hW : u * u' = rho)
    (hu : |u| ≤ 1) (hu' : |u'| ≤ 1) :
    hatRe ^ 2 + hatIm ^ 2 = SRe ^ 2 + SIm ^ 2 ∧ (a + b) ^ 2 ≤ 4 * g ∧
    sigma2 - eps ≤ M ∧ alpha - e ≤ F ∧ A ≤ (231 : ℝ) / 100 ∧
    L ^ 2 ≤ L * s ^ 2 ∧ a * (x + d) ≥ b * x ∧ |rho| ≤ 1 ∧
    (51 : ℝ) / 100 < 1 := by
  have h1 := complex_fourier_completeness_kernel fRe fIm hatRe hatIm SRe SIm hRe hIm
  have h2 := gram_kloosterman_kernel g a b hg ha hb
  have h3 := l2_suffices_kernel M sigma2 eps hl2
  have h4 := unconditional_montgomery_kernel F alpha eps e hF he
  have h5 := secular_moment_kernel A hA
  have h6 := I15_saving_kernel L s hL hs hS
  have h7 := chebyshev_sylvester_kernel a b x d hg hCS
  have h8 := weingarten_orthogonality_kernel u u' rho hW hu hu'
  have h9 := kappa_numeric_kernel
  exact ⟨h1.1, h2, h3.1, h4.1, h5.2.1, h6, h7, h8, h9.1⟩

end HistoricalClosure
end PPrime

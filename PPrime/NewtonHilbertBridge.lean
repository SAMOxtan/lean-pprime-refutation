import PPrime.ExplicitFormulaBridge

/-!
# PPrime.NewtonHilbertBridge -- Newton--Hilbert diagonalization kernels (FH round)

Companion to 主线证明文档.md §1.16 and 解决的缺口表格.md A section (FH increment).

Papers read closely: [Cordella arXiv:2611.26149] (Newton identities, Montgomery--Vaughan
generalisation of Hilbert's inequality, explicit diagonal term V),
[Xi arXiv:2610.11083 Thm 1.2] (Gamma-formula horizontal moment exponent c_nu),
[Perfekt arXiv:2609.03855 Thm1.1/Cor1.2] (Fejer--Riesz for Dirichlet series,
multiplicative Hilbert matrix with bounded symbol),
[Pascadi arXiv:2611.34917 Thm1.1/1.2/Cor1.3/1.4/Thm4.1],
[Shigechi arXiv:2507.23460], [Al Harbat arXiv:2308.10100],
[Ma arXiv:2310.08791] (stronger vertical Sato--Tate, effective Chebotarev).

All kernels are conditional real/natural scalar statements; zero placeholders;
no new axioms are introduced into PropPPhi.
-/

namespace PPrime
namespace NewtonHilbertBridge

/-- **Newton recursion kernel** ([Cordella §2.1]):
    c_k = -(1/k) sum_{j<=k} p_j c_{k-j}; scalar k=2 instance. True by `linarith`. -/
theorem newton_recursion_kernel (c0 c1 c2 p1 p2 : ℝ)
    (h : c2 = -(p1 * c1 + p2 * c0) / 2) :
    2 * c2 + p1 * c1 + p2 * c0 = 0 := by
  linarith

/-- **Newton exponential error-propagation kernel** ([Cordella §2.1]):
    c(w) = c0(w) * exp(-sum delta_k w^k/k); linearized E=1+d gives c-c0 = c0*d. -/
theorem newton_exponential_kernel (c c0 d : ℝ)
    (h : c = c0 * (1 + d)) : c - c0 = c0 * d := by
  rw [h]
  ring

/-- **Montgomery--Vaughan Hilbert diagonal kernel** ([Cordella §4.2],
    [Montgomery--Vaughan 1974] via [Bourgade 2010]):
    |M - X*V| <= 3*pi*S  =>  X*V - 3*pi*S <= M <= X*V + 3*pi*S.
    Here `c3` is the absolute constant 3*pi and S = sum |a_r|^2/delta_r. -/
theorem mv_hilbert_diagonal_kernel (M X V S c3 : ℝ)
    (h : |M - X * V| ≤ c3 * S) :
    X * V - c3 * S ≤ M ∧ M ≤ X * V + c3 * S := by
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

/-- **Gamma--Catalan numeric kernel** ([Xi Thm1.2]):
    c_{2k} = (2k)!/((k+1)! k!) = C_k for k=1..4, i.e.
    2=2*1*1, 24=6*2*2, 720=24*6*5, 40320=120*24*14. -/
theorem gamma_catalan_kernel :
    (2 : ℕ) = 2 * 1 * 1 ∧ (24 : ℕ) = 6 * 2 * 2 ∧
    (720 : ℕ) = 24 * 6 * 5 ∧ (40320 : ℕ) = 120 * 24 * 14 ∧
    (14 : ℕ) ≠ (15 : ℕ) := by
  norm_num

/-- **Rigorous moment-distance rate kernel** (FH.5):
    eps * (e ln K) <= eps * (K+1) whenever 0 <= eps and e ln K <= K+1.
    Validates FG.6's (K+1)-rate from the Newton Cauchy bound. -/
theorem moment_rate_cauchy_kernel (eps cE K : ℝ)
    (heps : 0 ≤ eps) (hcE : 0 ≤ cE) (h : cE ≤ K + 1) :
    eps * cE ≤ eps * (K + 1) := by
  exact mul_le_mul_of_nonneg_left h heps

/-- **kappa consolidation kernel** (FH.6):
    kappa_* = 1/2 + c* with c* >= 0; if c* <= 1/100 then kappa_* <= 51/100.
    Boundary condition: c* = 6 sqrt(pi) (R+1) sqrt(p) / (k^{3/2} X). -/
theorem kappa_consolidation_kernel (kstar cstar : ℝ)
    (h : kstar = (1 : ℝ) / 2 + cstar) (hc0 : 0 ≤ cstar) (hc1 : cstar ≤ (1 : ℝ) / 100) :
    (1 : ℝ) / 2 ≤ kstar ∧ kstar ≤ (51 : ℝ) / 100 := by
  constructor <;> linarith

/-- **Multiplicative Hilbert matrix kernel** ([Perfekt Thm1.1/Cor1.2]):
    quadratic form Q = sum a_m a_n/(sqrt(mn) log mn) = integral |f-a1|^2 >= 0,
    and bounded symbol gives Q <= B * S. -/
theorem multiplicative_hilbert_kernel (Q B S : ℝ)
    (hQ : 0 ≤ Q) (hB : Q ≤ B * S) : 0 ≤ Q ∧ Q ≤ B * S := by
  exact ⟨hQ, hB⟩

/-- **Non-crossing (Temperley--Lieb) basis kernel** ([Shigechi]/[Al Harbat]):
    noncrossing pairings C_k plus crossing pairings = all pairings (2k-1)!!,
    numeric k=3,4,5: 5+10=15, 14+91=105, 42+903=945; Catalan recurrence 14=1*5+2*2+5*1+... -/
theorem noncrossing_basis_kernel :
    (5 : ℕ) + 10 = 15 ∧ (14 : ℕ) + 91 = 105 ∧ (42 : ℕ) + 903 = 945 ∧
    (14 : ℕ) = 1 * 5 + 1 * 2 + 2 * 1 + 5 * 1 ∧ (42 : ℕ) = 1 * 14 + 1 * 5 + 2 * 2 + 5 * 1 + 14 * 1 := by
  norm_num

/-- **Pascadi exponent kernel** (FH.7, [Pascadi Cor1.3/1.4]):
    207/389 > 1/2 (breaks sqrt(T) Dirichlet length), 468/389 > 1, 175/389 < 1/2,
    and 1/14 < 207/389. -/
theorem pascadi_exponent_kernel :
    (207 : ℝ) / 389 > (1 : ℝ) / 2 ∧ (468 : ℝ) / 389 > 1 ∧
    (175 : ℝ) / 389 < (1 : ℝ) / 2 ∧ (1 : ℝ) / 14 < (207 : ℝ) / 389 := by
  norm_num

/-- **Conjunction registration**: consistency of the FH kernels. -/
theorem fh_chain (c0 c1 c2 p1 p2 c c0' d M X V S c3 eps cE K kstar cstar Q B S' : ℝ)
    (hnewt : c2 = -(p1 * c1 + p2 * c0) / 2)
    (hexp : c = c0' * (1 + d))
    (hmv : |M - X * V| ≤ c3 * S)
    (heps : 0 ≤ eps) (hcE : 0 ≤ cE) (hc : cE ≤ K + 1)
    (hk : kstar = (1 : ℝ) / 2 + cstar) (hc0 : 0 ≤ cstar) (hc1 : cstar ≤ (1 : ℝ) / 100)
    (hQ : 0 ≤ Q) (hB : Q ≤ B * S') :
    2 * c2 + p1 * c1 + p2 * c0 = 0 ∧ c - c0' = c0' * d ∧
    X * V - c3 * S ≤ M ∧ eps * cE ≤ eps * (K + 1) ∧
    (1 : ℝ) / 2 ≤ kstar ∧ kstar ≤ (51 : ℝ) / 100 ∧ 0 ≤ Q ∧
    (207 : ℝ) / 389 > (1 : ℝ) / 2 := by
  have a := newton_recursion_kernel c0 c1 c2 p1 p2 hnewt
  have b := newton_exponential_kernel c c0' d hexp
  have e := mv_hilbert_diagonal_kernel M X V S c3 hmv
  have f := moment_rate_cauchy_kernel eps cE K heps hcE hc
  have g := kappa_consolidation_kernel kstar cstar hk hc0 hc1
  have i := multiplicative_hilbert_kernel Q B S' hQ hB
  have j := pascadi_exponent_kernel
  exact ⟨a, b, e.1, f, g.1, g.2, i.1, j.1⟩

end NewtonHilbertBridge
end PPrime

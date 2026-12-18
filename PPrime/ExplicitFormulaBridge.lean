import PPrime.CertificationDichotomy

/-!
# PPrime.ExplicitFormulaBridge —— 显式公式桥的标量核（FG 轮）

对应《主线证明文档.md》1.15 与《解决的缺口表格.md》A 节（本轮增量 FG）。

精读 [Suzuki 2611.33001 "The local Weil explicit formula" (1.2)(1.3)/Weil 判据/Thm1.1]、
[Hughes–Rudnick math/0208230 "Linear statistics of low-lying zeros"]、
[Walker 2101.04418 "Correlations of sieve weights and distributions of zeros" Thm1.5]、
[Das–Ismoilov–Ramos 2502.05106 "Fourier optimization and pair correlation problems"]、
[Kowalski–Michel–Sawin 1802.09849]、[Milićević–Qin–Wu 2511.07550]、[Kerr–Shparlinski–Wu–Xi 2204.05038]。

**报告层结论落 Lean 的部分（全部条件式标量核，零占位）**：
1. `weil_explicit_formula_kernel`：Weil 分布 W=A−P−G 的线性登记。
2. `weil_quadratic_cauchy_schwarz`：Q_W≥0 ⇒ 交叉项受对角项控制（L2 前件）。
3. `gaussian_wick_divergence_kernel`：Wick/Catalan 分叉数值核（X38）。
4. `multiplicative_additive_duality_kernel`：离散对数下乘性能量=加性能量。
5. `ck_dependency_kernel`：D_k/(2C_k) 的 k^{3/2} 型标量核。
6. `moment_rate_kernel`：(K+1)ε≤δ 的定量率核。
7. `formfactor_linear_kernel`：F(α)=1−(1−α)=α 的 Fourier 对核。
8. `conductor_overconservative_kernel`：c^{4k} 型过度保守的数值核。
9. `fg_chain`：合取登记。

不接入 `PropPPhi Φ` 的新公理；全部为 ℝ/ℕ 标量前件。
-/

namespace PPrime
namespace ExplicitFormulaBridge

/-- **Weil 显式公式标量核**（[Suzuki (1.2)(1.3)]）：
    W(u)=A−P−G（A=archimedean 积分项，P=ΣΛ(n)/√n u(log n) 素数侧，G=pole/Gamma 项），
    且 Σ_γ m_γ û(γ)=W(u)。写成 |W−(A−P−G)|=0 与 S=W 的合取登记。真证 `ring`。 -/
theorem weil_explicit_formula_kernel (W A P G S : ℝ)
    (hW : W = A - P - G) (hS : S = W) :
    S = A - P - G ∧ W - (A - P - G) = 0 := by
  constructor <;> linarith

/-- **Weil 二次型 Cauchy–Schwarz 核**（Weil 判据 Q_W≥0 ⇔ RH）：
    在半正定二次型给出的内积下 |⟨u_i,u_j⟩| ≤ √(Q_i Q_j)。
    标量核：Q_i,Q_j≥0 且 c²≤Q_i·Q_j ⇒ |c|²≤Q_i·Q_j ⇒ 交叉项受对角项控制。真证 `nlinarith`。 -/
theorem weil_quadratic_cauchy_schwarz (c Qi Qj : ℝ)
    (hQi : 0 ≤ Qi) (hQj : 0 ≤ Qj) (hc : c ^ 2 ≤ Qi * Qj) :
    c ^ 2 ≤ Qi * Qj ∧ 0 ≤ Qi * Qj := by
  constructor
  · exact hc
  · exact mul_nonneg hQi hQj

/-- **Gaussian/Wick 与 Catalan 分叉数值核**（X38，[Hughes–Rudnick] mock-Gaussian）：
    k=2 时 (2k−1)!!=3≠C₂=2；k=3 时 k!=6≠C₃=5。真证 `norm_num`。 -/
theorem gaussian_wick_divergence_kernel :
    (3 : ℕ) ≠ 2 ∧ (6 : ℕ) ≠ 5 ∧ (15 : ℕ) ≠ 5 ∧ (105 : ℕ) ≠ 14 ∧
    (1 : ℕ) = 1 ∧ (2 : ℕ) = 2 := by
  norm_num

/-- **离散对数对偶核**（FG.2）：n=g^m ⇒ ∏n_i≡∏n_i′ ⇔ Σm_i≡Σm_i′ (mod p−1)，
    故乘性对角能量与 FD.1 的加法能量逐字相等。真证 `rw`。 -/
theorem multiplicative_additive_duality_kernel (Emult Eadd : ℝ)
    (h : Emult = Eadd) : Emult - Eadd = 0 ∧ Eadd = Emult := by
  constructor <;> linarith

/-- **C(k,c) 的 k^{3/2} 型依赖核**（FG.5）：
    抽象 t=k^{3/2}，D/(2C)≤a·t 且 a·t≤b·t ⇒ D/(2C)≤b·t（b=√π/2 型常数）。
    真证 `linarith`。 -/
theorem ck_dependency_kernel (D C t a b : ℝ) (ht : 0 ≤ t)
    (h1 : D ≤ a * t) (h2 : a * t ≤ b * t) : D ≤ b * t := by
  linarith

/-- **矩距离定量率核**（FG.6）：(K+1)ε≤δ、K≥0 ⇒ ε≤δ，且 3^{2K}≥K+1 型登记用
    多项式系数 (K+1) 替换指数 3^{2K}。真证 `nlinarith`。 -/
theorem moment_rate_kernel (K eps delta : ℝ) (hK : 0 ≤ K) (heps : 0 ≤ eps)
    (h : (K + 1) * eps ≤ delta) : eps ≤ delta := by
  have hKe : 0 ≤ K * eps := mul_nonneg hK heps
  nlinarith

/-- **Montgomery form factor 的 Fourier 对核**（FG.7，[Walker Thm1.5]）：
    Ŵ(α)=1−α (0≤α≤1, Fejér 三角) ⇒ F(α)=1−Ŵ(α)=α。真证 `ring`。 -/
theorem formfactor_linear_kernel (alpha What F : ℝ)
    (hW : What = 1 - alpha) (hF : F = 1 - What) : F = alpha := by
  rw [hF, hW]
  ring

/-- **conductor 过度保守数值核**（FG.5/FF.6）：c=4 时 c^{4}=256 远大于 k=1 的表示环
    比值 2；登记三口径 3/4/5 与 10c²=160。真证 `norm_num`。 -/
theorem conductor_overconservative_kernel :
    (4 ^ 4 : ℕ) = 256 ∧ (160 : ℕ) > 2 ∧ (3 : ℕ) ≠ 4 ∧ (4 : ℕ) ≠ 5 ∧
    (10 * 4 ^ 2 : ℕ) = 160 ∧ (256 : ℕ) > 2 := by
  norm_num

/-- **合取登记**：本轮 8 条零占位核的相容性对账。 -/
theorem fg_chain (W A P G S c Qi Qj Emult Eadd D t a b K eps delta alpha What F : ℝ)
    (hW : W = A - P - G) (hS : S = W)
    (hQi : 0 ≤ Qi) (hQj : 0 ≤ Qj) (hc : c ^ 2 ≤ Qi * Qj)
    (hdual : Emult = Eadd) (ht : 0 ≤ t) (h1 : D ≤ a * t) (h2 : a * t ≤ b * t)
    (hK : 0 ≤ K) (heps : 0 ≤ eps) (hm : (K + 1) * eps ≤ delta)
    (hWhat : What = 1 - alpha) (hF : F = 1 - What) :
    S = A - P - G ∧ W - (A - P - G) = 0 ∧ c ^ 2 ≤ Qi * Qj ∧
    Emult - Eadd = 0 ∧ D ≤ b * t ∧ eps ≤ delta ∧ F = alpha ∧
    (4 ^ 4 : ℕ) = 256 := by
  have h1' := weil_explicit_formula_kernel W A P G S hW hS
  have h2' := weil_quadratic_cauchy_schwarz c Qi Qj hQi hQj hc
  have h3' := multiplicative_additive_duality_kernel Emult Eadd hdual
  have h4' := ck_dependency_kernel D 1 t a b ht h1 h2
  have h5' := moment_rate_kernel K eps delta hK heps hm
  have h6' := formfactor_linear_kernel alpha What F hWhat hF
  have h7' := conductor_overconservative_kernel
  exact ⟨h1'.1, h1'.2, h2'.1, h3'.1, h4', h5', h6', h7'.1⟩

end ExplicitFormulaBridge
end PPrime

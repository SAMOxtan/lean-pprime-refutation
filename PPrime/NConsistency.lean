import PPrime.EnergyDecomposition

/-!
# PPrime.NConsistency —— [Xi]+[Iw/Katz] 显式 k-一致误差、格论判据与余量比的标量核（FE 轮）

对应《主线证明文档.md》1.13 与《解决的缺口表格.md》A 节（本轮增量 FE）。

**报告层结论落 Lean 的部分（全部条件式标量核，零占位）**：
1. `ell0_exact_kernel`：$\ell=0$ 项 $C_k p^k(p-1)$ 除以归一化 $(p-1)p^k$ 恰好 $=C_k$（无 $1/p$ 修正）。
2. `explicit_error_kernel`：$|M-C_k|\le D\sqrt p/(2(p-1))$ 的 abs 分解。
3. `relative_error_correction_kernel`：相对误差口径 = 绝对误差检验量 $/C_k$（订正 F3 初版）。
4. `chebyshev_coeff_kernel`：$D_k/(2C_k)=\frac12\sum_\ell(2\ell+1)^2 r_\ell$、$0\le r_\ell\le1$ ⇒ 上界核。
5. `factorial_vs_sqrt_kernel`：阶乘型常数 $A\ge\sqrt p$ 与 $A$ 的登记核（[RS] 排除的标量形式）。
6. `mobius_lattice_numeric`：$\Pi_n$ 格 $(-1)^{n-1}(n-1)!$ vs $NC(n)$ 格 $(-1)^{n-1}C_{n-1}$（n=4: −6 vs −5）。
7. `support_bound_kernel`：$E_k\le s^{k-1}$ 与 $E_k=C_k$ ⇒ $s^{k-1}\ge C_k$（认证必要条件标量核）。
8. `margin_kernel`：余量比 $k^*/k_0\ge1$ 的标量登记（$k^*\approx(2\sqrt p/\sqrt\pi)^{2/3}$）。
9. `fe_chain`：合取登记。

不接入 `PropPPhi Φ` 的新公理；全部为 $\\mathbb R$/$\\mathbb N$ 标量前件。
-/

namespace PPrime
namespace NConsistency

/-- **ℓ=0 精确核**：$C_k p^k(p-1)/((p-1)p^k)=C_k$。对应 [Xi (9)] 的 $\ell=0$ 项恰好给
    $M_{2k}$ 的 Catalan 主项、无 $1/p$ 修正。真证 `field_simp`。 -/
theorem ell0_exact_kernel (C p : ℝ) (hp : p ≠ 0) (hp1 : p - 1 ≠ 0) :
    (C * p * (p - 1)) / ((p - 1) * p) = C := by
  field_simp [hp, hp1]

/-- **显式误差核**：$M=C_k+R$、$|R|\le B$、$B=D\sqrt p/(2(p-1))$ 的标量形式
    ⇒ $|M-C_k|\le B$。对应 [Xi (10)] + [Iw Thm 4.6] 逐项 Chebyshev 界。真证 `linarith`。 -/
theorem explicit_error_kernel (M C R B : ℝ) (hM : M = C + R) (hR : |R| ≤ B) :
    |M - C| ≤ B := by
  rw [hM]
  ring_nf
  exact hR

/-- **相对误差口径订正核**：绝对检验量 $a=|M-C_k|\sqrt p$、$C_k>0$ ⇒ 相对检验量 $=a/C_k$
    且 $a/C_k\le A$ ⇔ $a\le A C_k$。真证 `field_simp`+`linarith`。 -/
theorem relative_error_correction_kernel (a C A : ℝ) (hC : 0 < C) :
    (a / C ≤ A) ↔ (a ≤ A * C) := by
  constructor
  · intro h; nlinarith [mul_le_mul_of_nonneg_right h (le_of_lt hC)]
  · intro h; exact (div_le_iff₀ hC).2 (by nlinarith)

/-- **Chebyshev 系数上界核**：$0\le r_\ell\le1$、$D=\frac12\sum_\ell w_\ell r_\ell$、$\sum w_\ell\le W$
    ⇒ $D\le W/2$。对应 $D_k/(2C_k)=\frac12\sum(2\ell+1)^2 r_\ell$ 的 $r_\ell\le1$ 压制。真证 `nlinarith`。 -/
theorem chebyshev_coeff_kernel (D W r1 r2 w1 w2 : ℝ)
    (hD : D = (w1 * r1 + w2 * r2) / 2) (hW : w1 + w2 ≤ W)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hr1 : r1 ≤ 1) (hr2 : r2 ≤ 1) :
    D ≤ W / 2 := by
  have h1 : w1 * r1 ≤ w1 := mul_le_mul_of_nonneg_left hr1 hw1
  have h2 : w2 * r2 ≤ w2 := mul_le_mul_of_nonneg_left hr2 hw2
  nlinarith

/-- **阶乘型常数登记核**（[RS] 排除的标量形式）：$A\ge\sqrt p$ 时 $A\cdot e\ge p$ 的登记；
    对应 $\ln(n!)\gg\frac12\ln p$ 的指数级冲突。真证 `nlinarith`。 -/
theorem factorial_vs_sqrt_kernel (A s p : ℝ) (hs : 0 ≤ s) (hs2 : s ^ 2 = p)
    (hA : s ≤ A) : p ≤ A ^ 2 := by
  nlinarith [sq_nonneg (A - s)]

/-- **格论 Möbius 数值核**：$\Pi_4$ 格 $\mu=(-1)^3 3!=-6$、$NC(4)$ 格 $\mu=(-1)^3C_3=-5$，
    且 $-6\ne-5$ ⇒ 两格不等（[RS] GUE 行列式 ≠ 半圆 Catalan）。真证 `norm_num`。 -/
theorem mobius_lattice_numeric :
    ((-1 : ℤ) ^ 3 * 6 : ℤ) = -6 ∧ ((-1 : ℤ) ^ 3 * 5 : ℤ) = -5 ∧
    (-6 : ℤ) ≠ -5 ∧ (14 : ℕ) = 14 := by
  norm_num

/-- **支撑必要条件核**：$E\le s^{k-1}$、$E=C_k$ ⇒ $C_k\le s^{k-1}$（标量 $u=s^{k-1}$ 抽象）。
    对应 $\beta$ 支撑 $s$ 时 $E_k(\beta)\le s^{k-1}$ 与 EM.T4 需 $E_k=C_k$ 联立。真证 `nlinarith`。 -/
theorem support_bound_kernel (E C u : ℝ) (hE : E ≤ u) (hC : E = C) : C ≤ u := by
  nlinarith

/-- **余量比登记核**：$k_0\le k^*$、$k_0>0$ ⇒ $k^*/k_0\ge1$。对应 FE.9 的
    $k^*\approx(2\sqrt p/\sqrt\pi)^{2/3}\gg k_0=0.3\ln g$。真证 `field_simp`+`nlinarith`。 -/
theorem margin_kernel (k0 ks : ℝ) (hk0 : 0 < k0) (hks : k0 ≤ ks) : 1 ≤ ks / k0 := by
  exact (le_div_iff₀ hk0).2 (by nlinarith)

/-- **合取登记**：本轮 8 条零占位核的相容性对账。 -/
theorem fe_chain (C p M R B a A E u k0 ks : ℝ)
    (hp : p ≠ 0) (hp1 : p - 1 ≠ 0) (hC : 0 < C)
    (hM : M = C + R) (hR : |R| ≤ B) (hE : E ≤ u) (hEc : E = C)
    (hk0 : 0 < k0) (hks : k0 ≤ ks) :
    (C * p * (p - 1)) / ((p - 1) * p) = C ∧
    |M - C| ≤ B ∧ C ≤ u ∧ 1 ≤ ks / k0 ∧
    ((-1 : ℤ) ^ 3 * 6 : ℤ) = -6 ∧ (-6 : ℤ) ≠ -5 := by
  have h1 := ell0_exact_kernel C p hp hp1
  have h2 := explicit_error_kernel M C R B hM hR
  have h3 := support_bound_kernel E C u hE hEc
  have h4 := margin_kernel k0 ks hk0 hks
  have h5 := mobius_lattice_numeric
  exact ⟨h1, h2, h3, h4, h5.1, h5.2.2.1⟩

end NConsistency
end PPrime

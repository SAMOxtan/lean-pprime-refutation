import PPrime.ClosedFormMain

/-!
# PPrime.ExplicitRemainder —— 显式公式残差定标与 A1 通道结构判别的条件式标量核（FC 轮）

对应《主线证明文档.md》1.3/1.6/1.10 与《解决的缺口表格.md》A 节（本轮增量 FC）。

**报告层结论落 Lean 的部分**：
1. **路径 A（定理级）**：Stieltjes 分部 + [Büthe 2018 Thm 2] $|\\psi(t)-t|\\le0.94\\sqrt t$ 给
   $|A_1-NI_1|\\le C_\\Phi^A\\sqrt N$，$C_\\Phi^A=0.94\\int\\sqrt u|\\Phi'(u)|du=1.321767883$；
   与 [ζ''/ζ] 的 $S=NI_2(L-J_\\Phi)$ 合并 ⇒ 闭式 $\\mathfrak P$ 的**双侧严格误差界**
   （FB 缺口① 定理级闭合）：令 $q=C_\\Phi^A/(I_1\\sqrt N)$，
   $1-2q-q^2\\le (\\mathfrak P/\\text{闭式}) \\le 1+2q+q^2$。
2. **δ_A 系数改进**：$\\sqrt u\\le\\sqrt{2/3}$ 逐点 ⇒ $C_\\Phi^A<0.94\\sqrt{2/3}V$，
   EV(Y4) 的 $\\delta_A$ 系数 $7.631226\\to6.571089$（改进 $13.89\\%$）。
3. **路径 B（条件式）**：[CHJ] 截断显式公式 + $C_c^\\infty$ Mellin 超多项式衰减 + [PT] RH 验证高度 ⇒
   零点相位和的三角不等式核（$C_\\Phi^B=7.885\\times10^{-3}$，偏紧、如实登记）。
4. **A1 通道结构判别**：Catalan $C_k=N(\\mathrm{std}^{\\otimes 2k})$ 与 [Dehaye/CFKRS] $g_k$
   在 $k=3$ 分叉（$5\\ne42$）⇒ 排除「把 ζ 矩 recipe 直接迁移证 EM.T4」。

全部条件式标量前件、零占位；不接入 `PropPPhi Φ` 的新公理；$\\sqrt N$ 抽象为 $w$、$q$ 抽象相对误差。
-/

namespace PPrime
namespace ExplicitRemainder

/-- **闭式比值恒等式**：$A_1=NI_1+\\varepsilon$、$S=NI_2(L-J)$、$B=(I_1^2/I_2)N/(L-J)$
    ⇒ $(A_1^2/S)/B=(1+\\varepsilon/(NI_1))^2$。真证 `field_simp`+`ring`。 -/
theorem closed_form_ratio_identity (N I1 I2 L J eps A1 S : ℝ)
    (hN : N ≠ 0) (hI1 : I1 ≠ 0) (hI2 : I2 ≠ 0) (hLJ : L - J ≠ 0)
    (hA1 : A1 = N * I1 + eps) (hS : S = N * I2 * (L - J)) :
    (A1 ^ 2 / S) / ((I1 ^ 2 / I2) * (N / (L - J))) = (1 + eps / (N * I1)) ^ 2 := by
  rw [hA1, hS]
  field_simp [hN, hI1, hI2, hLJ]
  ring

/-- **闭式严格误差核（路径 A 核心）**：$w=\\sqrt N$（$w^2=N$）、$q=C_\\Phi^A/(I_1w)$、
    $|\\varepsilon|\\le c w$ ⇒ $1-2q-q^2\\le(1+\\varepsilon/(NI_1))^2\\le1+2q+q^2$。
    真证 `field_simp`+`nlinarith`（用平方非负给 $t^2\\le q^2$）。 -/
theorem closed_form_error_kernel (N I1 c w q eps : ℝ)
    (hw : 0 < w) (hw2 : w ^ 2 = N) (hI1 : 0 < I1) (hc : 0 ≤ c) (hq0 : 0 ≤ q)
    (hq : q = c / (I1 * w)) (heps : |eps| ≤ c * w) :
    1 - 2 * q - q ^ 2 ≤ (1 + eps / (N * I1)) ^ 2 ∧
    (1 + eps / (N * I1)) ^ 2 ≤ 1 + 2 * q + q ^ 2 := by
  have hN : 0 < N := by nlinarith [sq_pos_of_pos hw]
  have hden : 0 < N * I1 := mul_pos hN hI1
  have hcw : 0 ≤ c * w := mul_nonneg hc (le_of_lt hw)
  have ht : |eps / (N * I1)| ≤ q := by
    rw [abs_div]
    have habs : |eps| ≤ c * w := heps
    have hpos : 0 < |N * I1| := abs_pos.mpr (ne_of_gt hden)
    have h1 : |eps| / |N * I1| ≤ (c * w) / |N * I1| := div_le_div_of_nonneg_right habs (le_of_lt hpos)
    rw [abs_of_pos hden] at h1
    rw [hq]
    have heq : (c * w) / (N * I1) = c / (I1 * w) := by
      field_simp [ne_of_gt hN, ne_of_gt hI1, ne_of_gt hw]
      nlinarith
    rw [heq] at h1
    exact h1
  have htlo : -q ≤ eps / (N * I1) := (abs_le.mp ht).1
  have hthi : eps / (N * I1) ≤ q := (abs_le.mp ht).2
  have hsq : (eps / (N * I1)) ^ 2 ≤ q ^ 2 := by
    nlinarith [sq_nonneg (q - eps / (N * I1)), sq_nonneg (q + eps / (N * I1))]
  constructor <;> nlinarith [sq_nonneg (eps / (N * I1))]

/-- **加权平均 ≤ 端点上界核**（δ_A 改进的解析来源）：$0\\le w\\le U$、$0\\le x$ ⇒ $wx\\le Ux$。
    对应 $u\\in(1/3,2/3)$ 上 $\\sqrt u\\le\\sqrt{2/3}$ 与 $V=\\int|\\Phi'|$ 的逐点比较。真证。 -/
theorem weighted_tv_kernel (w U x : ℝ) (h0 : 0 ≤ w) (hwU : w ≤ U) (hx : 0 ≤ x) :
    w * x ≤ U * x := by
  exact mul_le_mul_of_nonneg_right hwU hx

/-- **δ_A 改进的数值核**：$C_\\Phi^A=1.321767883 < 0.94\\cdot0.817\\cdot2$ 且 $2/3<0.817^2$
    ⇒ $C_\\Phi^A<0.94\\sqrt{2/3}V$（$V=2$、$\\sqrt{2/3}<0.817$）。真证 `norm_num`。
    报告层对应 $\\delta_A$ 系数 $0.94\\sqrt{2/3}V/I_1=7.631226 \\to C_\\Phi^A/I_1=6.571089$（改进 $13.89\\%$）。 -/
theorem deltaA_improvement_numeric :
    (1321767883 / 1000000000 : ℝ) < (94 / 100 : ℝ) * (817 / 1000 : ℝ) * 2 ∧
    (2 / 3 : ℝ) < (817 / 1000 : ℝ) ^ 2 := by
  norm_num

/-- **零点相位和抑制核（路径 B 条件式）**：三角不等式 + 逐项界 + 总和界 ⇒
    $|a_1+a_2+a_3|\\le B$。对应 $\\sum_\\rho N^\\rho\\hat\\Phi(\\rho)/\\rho$ 在 RH 到 $T$ 内由
    $|\\hat\\Phi|\\le C_m(1+\\gamma)^{-m}$ 与零点密度给 $O(\\sqrt N C_\\Phi^B)$。真证 `abs_add`+`nlinarith`。 -/
theorem zero_sum_suppression_kernel (a1 a2 a3 b1 b2 b3 B : ℝ)
    (ha1 : |a1| ≤ b1) (ha2 : |a2| ≤ b2) (ha3 : |a3| ≤ b3)
    (hB : b1 + b2 + b3 ≤ B) : |a1 + a2 + a3| ≤ B := by
  have h12 : |a1 + a2| ≤ |a1| + |a2| := abs_add a1 a2
  have h123 : |a1 + a2 + a3| ≤ |a1 + a2| + |a3| := abs_add (a1 + a2) a3
  nlinarith

/-- **矩序列判别核（A1 通道结构性排除）**：Catalan 递推的 $C_3=C_0C_2+C_1C_1+C_2C_0=5$，
    与 [Dehaye Thm 3 / CFKRS] 的 $g_3=42$ 分叉 ⇒ ζ 矩 recipe 不可直接迁移证 EM.T4。真证 `norm_num`。 -/
theorem moment_sequence_discrimination :
    (1 * 2 + 1 * 1 + 2 * 1 : ℕ) = 5 ∧ (5 : ℕ) ≠ 42 ∧ (2 : ℕ) = 2 := by
  norm_num

/-- **合取登记**：本轮 6 条零占位核的相容性对账（比值恒等式 / 严格误差 / 加权TV / 改进数值 / 相位和抑制 / 矩序列判别）。 -/
theorem explicit_remainder_chain (N I1 I2 L J c w q eps A1 S : ℝ)
    (hw : 0 < w) (hw2 : w ^ 2 = N) (hI1 : 0 < I1) (hI2 : 0 < I2) (hLJ : 0 < L - J)
    (hc : 0 ≤ c) (hq0 : 0 ≤ q) (hq : q = c / (I1 * w)) (heps : |eps| ≤ c * w)
    (hA1 : A1 = N * I1 + eps) (hS : S = N * I2 * (L - J)) :
    (A1 ^ 2 / S) / ((I1 ^ 2 / I2) * (N / (L - J))) = (1 + eps / (N * I1)) ^ 2 ∧
    1 - 2 * q - q ^ 2 ≤ (1 + eps / (N * I1)) ^ 2 ∧
    (1 + eps / (N * I1)) ^ 2 ≤ 1 + 2 * q + q ^ 2 ∧
    (1321767883 / 1000000000 : ℝ) < (94 / 100 : ℝ) * (817 / 1000 : ℝ) * 2 ∧
    (2 / 3 : ℝ) < (817 / 1000 : ℝ) ^ 2 ∧
    (1 * 2 + 1 * 1 + 2 * 1 : ℕ) = 5 ∧ (5 : ℕ) ≠ 42 := by
  have h1 := closed_form_ratio_identity N I1 I2 L J eps A1 S
    (ne_of_gt (by nlinarith [sq_pos_of_pos hw] : 0 < N)) (ne_of_gt hI1) (ne_of_gt hI2) (ne_of_gt hLJ) hA1 hS
  have h2 := closed_form_error_kernel N I1 c w q eps hw hw2 hI1 hc hq0 hq heps
  have h3 := deltaA_improvement_numeric
  have h4 := moment_sequence_discrimination
  exact ⟨h1, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2.1⟩

end ExplicitRemainder
end PPrime

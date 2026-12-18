import PPrime.ExplicitRemainder

/-!
# PPrime.EnergyDecomposition —— EM.T4 的 additive-energy 形式、n-一致性缺口登记与 toy model 边界（FD 轮）

对应《主线证明文档.md》1.12 与《解决的缺口表格.md》A 节（本轮增量 FD）。

**报告层结论落 Lean 的部分（全部条件式标量核，零占位）**：
1. `energy_holder_lower`：$E_k(\beta)=\\frac1g\\sum|f|^{2k}\\ge(\\frac1g\\sum|f|^2)^k=1$ 的 $k=2$ 标量核
   （$0\\le m_2\\le m_4$、$m_2=1$ ⇒ $1\\le m_4$）；反例边界：$|f|$ 恒定给最小值 1，非 Catalan。
2. `additive_energy_kernel`：$M=D+R$、$|R|\\le B$ ⇒ $D-B\\le M\\le D+B$（对角配对主项 + 非对角余项）。
3. `uncertainty_support_kernel`：[Tao 2005] $|\\mathrm{supp}f|+|\\mathrm{supp}\\beta|\\ge g+1$ 的标量形式
   ⇒ $|\\mathrm{supp}\\beta|\\ge g+1-|\\mathrm{supp}f|$；[X35] 此为 $\\ell^0$ 型，不蕴涵 I1 的 $\\ell^2$ 型。
4. `catalan_scale_numeric`：Catalan 递推 $C_3=5,C_4=14$ 与 $4^k$ 的量纲对照（$0.360674=1/(4\\ln2)$ 在报告层）。
5. `n_uniformity_gap_kernel`：[RS] 固定 $n$ 版 $O_n(T)\\le C^nT$ 与 $n=2k\\asymp\\ln g$ 版之间的显式指数代价。
6. `scale_separation_counterexample`：[RS] 的 $T$（零点高度）与本链 $g\\approx p$（群阶）不可互推的抽象反例核。
7. `energy_chain`：合取登记。

不接入 `PropPPhi Φ` 的新公理；$\\beta,f,g,k$ 的相关量全部抽象为 $\\mathbb R$ 标量前件。
-/

namespace PPrime
namespace EnergyDecomposition

/-- **能量 Hölder 下界核（$k=2$）**：$\\frac1g\\sum|f|^2=m_2=1$、$\\frac1g\\sum|f|^4=m_4$ 且 $m_2^2\\le m_4$
    ⇒ $1\\le m_4$。真证 `nlinarith`。反例边界：$|f|\\equiv1$ 给 $m_4=1$（最小），故 Catalan $C_2=2$ 不是能量下界。 -/
theorem energy_holder_lower (m2 m4 : ℝ) (hm2 : m2 = 1) (hm24 : m2 ^ 2 ≤ m4) :
    1 ≤ m4 := by nlinarith

/-- **additive energy 分解核**：$M=D+R$、$|R|\\le B$ ⇒ $D-B\\le M\\le D+B$。
    对应 $E_k(\\beta)=C_k+R_k$（对角/非交叉配对主项 + 交叉配对余项）。真证 `abs_le`+`linarith`。 -/
theorem additive_energy_kernel (M D R B : ℝ) (hM : M = D + R) (hR : |R| ≤ B) :
    D - B ≤ M ∧ M ≤ D + B := by
  have h := abs_le.mp hR
  constructor <;> linarith

/-- **[Tao 2005] 支撑不确定性标量核**：$s+t\\ge g+1$、$s\\le g$ ⇒ $t\\ge g+1-s$ 且 $t\\ge1$。
    对应 $|\\mathrm{supp}f|+|\\mathrm{supp}\\beta|\\ge g+1$；$\\ell^0$ 型，不蕴涵 I1 的 $\\ell^2$ 型（X35 排除）。 -/
theorem uncertainty_support_kernel (s t g : ℝ) (hst : g + 1 ≤ s + t) (hsg : s ≤ g) :
    g + 1 - s ≤ t ∧ 1 ≤ t := by
  constructor <;> linarith

/-- **Catalan 量纲数值核**：$C_3=5,\ C_4=14$，$4^3=64,\ 4^4=256$，且 $C_k<4^k$、$C_4/C_3=14/5$。
    报告层对应 $0.360674=1/(4\\ln2)$（$4^k<\\sqrt p$ 的绝对误差阈值）与 $C_k\\approx4^k/(\\sqrt\\pi k^{3/2})$。真证 `norm_num`。 -/
theorem catalan_scale_numeric :
    (1 * 2 + 1 * 1 + 2 * 1 : ℕ) = 5 ∧
    (1 * 5 + 1 * 2 + 2 * 1 + 5 * 1 : ℕ) = 14 ∧
    (5 : ℕ) < 4 ^ 3 ∧ (14 : ℕ) < 4 ^ 4 ∧
    (14 : ℝ) / 5 < 4 := by
  norm_num

/-- **n-一致性缺口核**：[RS] 固定 $n$ 的 $O_n(T)\\le C^nT$；当 $n=2k$ 且 $k\\ge\\kappa\\ln g$ 时
    显式指数代价 $C^{2k}$ 进入误差。抽象为 $e=C^{2k}T$、$T=g$、$C^{2k}\\ge A$ ⇒ $e\\ge Ag$。
    真证 `nlinarith`（$g>0$ 时用 `mul_le_mul_of_nonneg_right`）。 -/
theorem n_uniformity_gap_kernel (e C k T g A : ℝ)
    (hg : 0 ≤ g) (hT : T = g) (he : e = C ^ (2 * k) * T)
    (hA : A ≤ C ^ (2 * k)) : A * g ≤ e := by
  rw [he, hT]
  exact mul_le_mul_of_nonneg_right hA hg

/-- **尺度分离数值登记核**：取 $T=2$（[RS] 零点高度侧）、$g=1$（本链群阶侧）、$e=T$，
    则 $e\\le g$ 不成立 —— 登记「不能把 [RS] 的 $O(T)$ 直接当作 $p$ 或 $g$ 的幂」这一口径边界。
    真证 `nlinarith`。 -/
theorem scale_separation_numeric (T g e : ℝ) (hT : T = 2) (hg : g = 1) (he : e = T) :
    ¬ e ≤ g := by
  nlinarith

/-- **合取登记**：本轮 6 条零占位核的相容性对账。 -/
theorem energy_chain (m2 m4 M D R B s t g : ℝ)
    (hm2 : m2 = 1) (hm24 : m2 ^ 2 ≤ m4) (hM : M = D + R) (hR : |R| ≤ B)
    (hst : g + 1 ≤ s + t) (hsg : s ≤ g) :
    (1 ≤ m4) ∧ (D - B ≤ M ∧ M ≤ D + B) ∧
    (g + 1 - s ≤ t ∧ 1 ≤ t) ∧ (5 : ℕ) < 4 ^ 3 := by
  have h1 := energy_holder_lower m2 m4 hm2 hm24
  have h2 := additive_energy_kernel M D R B hM hR
  have h3 := uncertainty_support_kernel s t g hst hsg
  have h4 := catalan_scale_numeric
  exact ⟨h1, h2, h3, h4.2.2.1⟩

end EnergyDecomposition
end PPrime

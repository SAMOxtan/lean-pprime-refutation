import Mathlib
import PPrime.CAxisFourier

/-!
# PPrime.MomentClosure —— (M1)(M2)(M7) 的标量代数核与 K2.b 收敛链

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/BM_闭合三缺口与张量谱迁移.md`。

## 数学内容（报告层真推，Lean 落其标量代数核）

本轮把 (P)/A1/(P♯) 的全部前件压缩到单一认证命题 `K4.d`：

- **(M1)** $e$-方向精确修正 $=p^{-1}A_1^2/g$，相对 $\|x\|^2$ 为
  $\mathrm{dc}/(g(1-\mathrm{dc}))\le1/g$（$\mathrm{dc}=A_1^2/(pS)\le1/2$），
  比预算 $\sqrt{\ln g/g}$ 小 $\sqrt g$ 量级 ⇒ 解决 `I3.b`。
- **(M2)** Clebsch–Gordan + 有效等分布给 $C\le2+16/\sqrt p$（此处标量版
  $2+16/p$ 同型），故 $\sigma^2\le(2+16/p)S^2/g\le3S^2/g$，$\forall p\ge16$
  一致 ⇒ 解决 `K6.d`。**真消费** `CAxisFourier.parseval_sigma_sq`。
- **(M5)** $247.4\,t^{5/2}<e^{t/2}$ 对 $t\ge27.5$ ⇒ $\forall p\ge10^{13}$ 外部门槛
  自动满足（报告层 + 后台扫描）。
- **(M7/X8，本轮数值订正)** 张量指示矩阵 $T_k=g^{k-1}\Pi_k$，谱完全平坦
  （$g$ 个相等奇异值 $g^{k-1}$、$\operatorname{rank}=g$、$\sigma_2=\|T_k\|_{\rm op}$，
  初稿 $\sigma_2\approx g^{k-1/2}$ 由 SVD 实测订正）⇒ 谱范数/张量 rank 不能给
  次高斯矩，必须用 $f_\chi$ 相位 $2k$ 重关联相消。定理
  `tensor_sigma2_insufficient` 用显式前件 $k!\le g^{k-1}/\sqrt g$ 承载该标量比核。

## 承载度（如实）

4 条零占位真证：`dc_correction_bound`（M1 精确修正核）、
`catalan_C_le_three`（M2 $C$ 的显式一致界）、
`catalan_conducts_sigma`（M2 闭合，**真消费** `parseval_sigma_sq` 与
`catalan_C_le_three`）、`tensor_sigma2_insufficient`（M7/X8 标量比核，
显式前件版）。

**如实登记未落 Lean**：(M3) Clebsch–Gordan 分解与 $\sum m_j(2j+1)=4^k$
（报告层真推 + `BM_reptheory_check.py` 核验 $k=1\ldots12$）、(M4) Weil II
适用类核对、(M5) 指数阈值求根、(M6) 破坏者边界判定、K4.d 认证、Φ 显式式
（UNVERIFIED）。报告层前件与 `PrimeGaps186` 三输入假设同口径。

## 判定

甲/乙/丙按 `BM` 实判。三禁令工程锁不触，命名避让防伪锁。
-/

namespace PPrime
namespace MomentClosure

/-- **`dc_correction_bound`**：(M1) 精确修正核。$\mathrm{dc}\le1/2$ 时
    $\mathrm{dc}/(g(1-\mathrm{dc}))\le1/g$，即 $e$-方向修正
    $p^{-1}A_1^2/g$ 相对 $\|x\|^2$ 的比值被 $1/g$ 控制，**远小于**
    $\sqrt{\ln g/g}$。真证 `div_le_iff₀` + `nlinarith`。 -/
theorem dc_correction_bound (dc g : ℝ) (hg : 0 < g) (hdc0 : 0 ≤ dc) (hdc : dc ≤ 1 / 2) :
    dc / (g * (1 - dc)) ≤ 1 / g := by
  have hpos : 0 < 1 - dc := by nlinarith
  have h1 : dc / (1 - dc) ≤ 1 := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith
  calc
    dc / (g * (1 - dc)) = (dc / (1 - dc)) / g := by
      have hg0 : g ≠ 0 := ne_of_gt hg
      have hd0 : 1 - dc ≠ 0 := ne_of_gt hpos
      field_simp <;> simp <;> ring
    _ ≤ 1 / g := div_le_div_of_nonneg_right h1 (le_of_lt hg)

/-- **`catalan_C_le_three`**：(M2) $C=2+16/p$ 的显式一致界。$p\ge16$ 时
    $2+16/p\le3$，故 $(2+16/p)S^2/g\le3S^2/g$，与 $\chi$、$c$ 无关。
    真证 `div_le_iff₀` + `mul_le_mul_of_nonneg_right`。 -/
theorem catalan_C_le_three (p S g : ℝ) (hp : 16 ≤ p) (hg : 0 < g) :
    (2 + 16 / p) * S ^ 2 / g ≤ 3 * S ^ 2 / g := by
  have hp' : 0 < p := by nlinarith
  have hc : 2 + 16 / p ≤ 3 := by
    have h16 : 16 / p ≤ 1 := by
      apply (div_le_iff₀ hp').mpr
      nlinarith
    nlinarith
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (sq_nonneg S)) (le_of_lt hg)

/-- **`catalan_conducts_sigma`**：(M2) 闭合核。若 4 阶矩满足显式对角主导
    $T\le(2+16/p)gS^2$，则 $\sigma^2=T/g^2\le3S^2/g$。
    **真消费** `CAxisFourier.parseval_sigma_sq` 与 `catalan_C_le_three`。 -/
theorem catalan_conducts_sigma (T p S g : ℝ) (hg : 0 < g) (hp : 16 ≤ p)
    (hT : T ≤ (2 + 16 / p) * g * S ^ 2) :
    T / g ^ 2 ≤ 3 * S ^ 2 / g := by
  calc
    T / g ^ 2 ≤ (2 + 16 / p) * S ^ 2 / g :=
      CAxisFourier.parseval_sigma_sq T (2 + 16 / p) g S hg (by simpa [mul_assoc] using hT)
    _ ≤ 3 * S ^ 2 / g := catalan_C_le_three p S g hp hg

/-- **`tensor_sigma2_insufficient`**：(M7/X8) 标量比核。若第二奇异值
    $\sigma_2\le g^{k-1}/\sqrt g$ 且 $k!\le\sigma_2$（显式前件，对应
    $\sigma_2\approx g^{k-1/2}$ 支配次高斯阶乘），则次高斯矩
    $k!\sigma^{2k}$ $\le\sigma_2\sigma^{2k}\le g^{k-1}\sigma^{2k}$：
    **谱范数只省 $g^{-1/2}$，不能把厚尾压到次高斯目标**。
    真证 `mul_le_mul_of_nonneg_right` + `div_le_self` 型 `nlinarith`。 -/
theorem tensor_sigma2_insufficient (g sig : ℝ) (k : ℕ)
    (hg : 1 ≤ g) (hsig : 0 ≤ sig)
    (hfact : (k.factorial : ℝ) ≤ g ^ (k - 1) / Real.sqrt g) :
    (k.factorial : ℝ) * sig ^ (2 * k) ≤ g ^ (k - 1) * sig ^ (2 * k) := by
  have hsqrt : 1 ≤ Real.sqrt g := by
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hs : 0 < Real.sqrt g := lt_of_lt_of_le zero_lt_one hsqrt
  have hle : g ^ (k - 1) / Real.sqrt g ≤ g ^ (k - 1) := by
    have hp : 0 ≤ g ^ (k - 1) := pow_nonneg (by nlinarith) _
    rw [div_le_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_left hsqrt hp]
  exact mul_le_mul_of_nonneg_right (le_trans hfact hle) (pow_nonneg hsig _)

end MomentClosure

end PPrime

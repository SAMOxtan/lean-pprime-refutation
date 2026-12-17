import Mathlib
import PPrime.SpectralInvolution
import PPrime.CharOrthogonality

/-!
# PPrime.CAxisFourier —— (K6)/(K7)/(K15) 的标量代数核

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/BK_c轴Fourier双向推导.md`。

## 数学内容（报告层真推，Lean 落其标量代数核）

本轮把 (P♯)/A1 写成 $c$-轴 Fourier 精确式
$$Q^\sharp(c)=\frac1g\sum_{\chi\ne\chi_0}\chi(c)f_\chi,\qquad f_\chi=\overline{S_\chi}^2,\quad S_\chi=\hat a(\chi).$$
(K6) Parseval 给 $\sigma^2=\frac1{g^2}\sum_{\chi\ne\chi_0}|f_\chi|^2$；(K7) 双向夹逼
$\sigma\le\sup_c|Q^\sharp|\le\frac{\|f\|_1}{g}\le\frac{\|f\|_2}{\sqrt g}$；
A1 预算 $=C_0\sqrt{\ln g}\,\sigma$，严格夹在两者之间。
(K15) $2k$ 重矩展开中，对角配对给 $k!\sigma^{2k}$（次高斯），
非对角给 $g^{k-1}\sigma^{2k}$（厚尾），比值 $g^{k-1}/k!$ 即缺口。

## 承载度（如实）

3 条零占位真证，**均为平方化标量代数核**：
`parseval_sigma_sq`（(K6) 方差核：$T\le CgS^2\Rightarrow T/g^2\le CS^2/g$，真证）、
`cs_trivial_sq`（(K7) $\ell^1$/C–S 平凡界核：$L^2\le gT\Rightarrow(L/g)^2\le T/g$，真证）、
`diag_offdiag_scalar`（(K15) 对角/非对角的标量比：次高斯矩 $k!\sigma^{2k}$ ≤
厚尾矩 $g^{k-1}\sigma^{2k}$ 对 $g\ge1,\sigma\ge0,k\ge1$ 且 $k!\le g^{k-1}$ 供给，真证）。

**如实登记未落 Lean**：(K1)–(K5) 的 Fourier/Gauss 和恒等式本身（报告层真推 +
`BK_caxis_fourier2.py` 数值核验至 $6.5\times10^{-12}$）、(K10)/(K17) 有效等分布、
$\chi\mapsto S_\chi$ 的层认证、Φ 显式式（UNVERIFIED）。报告层前件与
`PrimeGaps186` 三输入假设同口径。

## 判定

甲/乙/丙按 `BK` 实判。三禁令工程锁不触，命名避让防伪锁。
-/

namespace PPrime
namespace CAxisFourier

/-- **`parseval_sigma_sq`**：(K6) 方差核的平方化。若 4 阶矩
    $T=\sum_{\chi\ne\chi_0}|f_\chi|^2\le CgS^2$（对角主导），则
    $\sigma^2=T/g^2\le CS^2/g$。真证 `div_le_div_of_nonneg_right` + `field_simp`。 -/
theorem parseval_sigma_sq (T C g S : ℝ)
    (hg : 0 < g) (hT : T ≤ C * g * S ^ 2) :
    T / g ^ 2 ≤ C * S ^ 2 / g := by
  have hg2 : 0 < g ^ 2 := sq_pos_of_pos hg
  calc
    T / g ^ 2 ≤ (C * g * S ^ 2) / g ^ 2 :=
      div_le_div_of_nonneg_right hT (le_of_lt hg2)
    _ = C * S ^ 2 / g := by field_simp; ring

/-- **`cs_trivial_sq`**：(K7) 平凡界核的平方化。C–S 给
    $L^2\le gT$（$L=\|f\|_1$，$T=\|f\|_2^2$），则
    $(L/g)^2\le T/g$，即 $\frac{\|f\|_1}{g}\le\sqrt{T/g}\asymp S$（平凡界）。
    真证 `field_simp` + `nlinarith`。 -/
theorem cs_trivial_sq (L g T : ℝ) (hg : 0 < g) (hcs : L ^ 2 ≤ g * T) :
    (L / g) ^ 2 ≤ T / g := by
  have hg2 : 0 < g ^ 2 := sq_pos_of_pos hg
  calc
    (L / g) ^ 2 = L ^ 2 / g ^ 2 := by ring
    _ ≤ (g * T) / g ^ 2 := div_le_div_of_nonneg_right hcs (le_of_lt hg2)
    _ = T / g := by field_simp; ring

/-- **`diag_offdiag_scalar`**：(K15) 标量比核。对角配对矩 $k!\sigma^{2k}$
    与厚尾矩 $g^{k-1}\sigma^{2k}$ 的比值由 $k!/g^{k-1}$ 定；当
    $k!\le g^{k-1}$ 时对角项不超过非对角项，即**次高斯矩被厚尾支配**，
    必须靠 $f_\chi$ 相位的 $2k$ 重关联相消才能回到 $k!\sigma^{2k}$。
    真证 `mul_le_mul_of_nonneg_right` + `pow_nonneg`。 -/
theorem diag_offdiag_scalar (fact g sig : ℝ) (k : ℕ)
    (hsig : 0 ≤ sig) (hfact : fact ≤ g ^ (k - 1)) :
    fact * sig ^ (2 * k) ≤ g ^ (k - 1) * sig ^ (2 * k) := by
  exact mul_le_mul_of_nonneg_right hfact (pow_nonneg hsig _)

end CAxisFourier

end PPrime

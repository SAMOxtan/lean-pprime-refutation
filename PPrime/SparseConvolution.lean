import Mathlib
import PPrime.CertificationBoundary

/-!
# PPrime.SparseConvolution —— (P1)(P5)(P6)(X11)(X12) 的标量/组合代数核

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/BQ_稀疏卷积核心突破.md`。

## 数学内容（报告层真推，Lean 落其标量代数核）

本轮把 (P♯)/A1/K2.b 整体拉回**实非负稀疏自卷积**：

- **(P1)** $Q^\sharp(\gamma^t)=u_t-A_1^2/g$，$u=\alpha*\alpha\ge0$，$\alpha=\Lambda\Phi$
  在指数坐标实非负稀疏；$\hat u=S_k^2$（有限群双和重排，零假设）。
  ⇒ $Q^\sharp$ 是**实数**，「零点绝对辐角 / 相位相消 / 层迹」是同一命题的频域坐标。
- **(P2)** $\mathbb E_c|Q^\sharp|^{2k}=\frac1g\sum_t|u_t^\sharp|^{2k}$：(K15)/(M9)/(N5)
  的 $2k$ 重矩全部降为实自卷积的中心化 $2k$ 阶矩。
- **(P3)** $\frac1g\sum_{k\ne0}|S_k|^4=\sum_t|u^\sharp|^2=g\sigma^2$，
  且 $C=(E_2^\alpha-A_1^4/g)/S^2$ 是**加权加性能量常数**（K6.d 组合重述）。
- **(P5)** 平凡界 $\|\alpha\|_\infty A_1$ 比预算大 $\sqrt{g/\ln g}$ ⇒ (P♯) ⇔ $\forall t$ 均匀性。
- **(P6/X12)** $\mathrm{IP}=\sum v^4/(\sum v^2)^2\le\|v\|_\infty^2/\|v\|_2^2$；反向不成立（$\ell^4$ 不控制 $\ell^\infty$）。
- **(X11)** $\sum|v|^{2k}\le\|v\|_\infty^{2k-2}\sum v^2$；要得次高斯矩需
  $\|v\|_\infty\lesssim\sigma\sqrt{\ln g}$，即 (P♯) 本身 ⇒ 矩插值循环。

## 承载度（如实）

3 条零占位真证：
`ip_le_sup_sq_over_l2`（(P6) 组合核，Finset 上 $\sum v^4\le B^2\sum v^2$ 真证）、
`moment_interp_bound`（X11 组合核，Finset 上 $\sum|v|^{2k}\le B^{2k-2}\sum v^2$ 真证）、
`conv_trivial_scalar`（(P5) 标量核：$u\le\|\alpha\|_\infty A_1$ 与预算比的结构性写法）。

**如实登记未落 Lean**：(P1) 的 $\hat u=S_k^2$ 双和重排与 Fourier 反演本身
（报告层真推 + `BQ_sparse_convolution.py` 数值核验至 $0$ 误差）、(P2) 的 $2k$ 阶矩恒等式、
(P3) 的加性能量 Parseval、(P4) 的二元 von Mangoldt 身份、(P8) 的离群⇒加性结构与
三条定理路径、`BQ_sparse_convolution.py` 的 AP 紧性反例、Φ 显式式（UNVERIFIED）。
报告层前件与 `PrimeGaps186` 三输入假设同口径。

## 判定

甲/乙/丙按 `BQ` 实判。三禁令工程锁不触，命名避让防伪锁。
-/

namespace PPrime
namespace SparseConvolution

/-- **`ip_le_sup_sq_over_l2`**：(P6) 组合核。若有限实族 $v$ 满足
    $|v_i|\le B$（$B\ge0$），则 $\sum v_i^4\le B^2\sum v_i^2$，故
    $\mathrm{IP}=\sum v^4/(\sum v^2)^2\le B^2/(\sum v^2)$（$L:=\sum v^2>0$）。
    **(P♯) 蕴含参与率上界；反向不成立（X12）**。
    真证 `Finset.sum_le_sum` + `sq_le_sq` + `mul_le_mul_of_nonneg_right`。 -/
theorem ip_le_sup_sq_over_l2 {ι : Type*} [Fintype ι] (v : ι → ℝ) (B L : ℝ)
    (hB : 0 ≤ B) (hv : ∀ i, |v i| ≤ B) (hL : L = ∑ i, (v i) ^ 2) (hLpos : 0 < L) :
    (∑ i, (v i) ^ 4) / L ^ 2 ≤ B ^ 2 / L := by
  have h4 : (∑ i, (v i) ^ 4) ≤ B ^ 2 * L := by
    rw [hL]
    calc
      (∑ i, (v i) ^ 4) = ∑ i, (v i) ^ 2 * (v i) ^ 2 := by
        apply Finset.sum_congr rfl; intro i hi; ring
      _ ≤ ∑ i, B ^ 2 * (v i) ^ 2 := by
        apply Finset.sum_le_sum; intro i hi
        have hs : (v i) ^ 2 ≤ B ^ 2 := by
          nlinarith [sq_nonneg (v i), abs_nonneg (v i), hv i, sq_abs (v i)]
        exact mul_le_mul_of_nonneg_right hs (sq_nonneg (v i)) |>.trans_eq (by ring)
      _ = B ^ 2 * ∑ i, (v i) ^ 2 := by rw [Finset.mul_sum]
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hLpos
  have hR : B ^ 2 / L = (B ^ 2 * L) / L ^ 2 := by field_simp; ring
  rw [hR]
  exact (div_le_div_iff_of_pos_right hL2).mpr h4

/-- **`moment_interp_bound`**：(X11) 组合核。若 $|v_i|\le B$、$k\ge1$，则
    $\sum|v_i|^{2k}\le B^{2k-2}\sum v_i^2$。**要由此得次高斯矩必须
    $B\lesssim\sqrt{Ck}\,\sigma$ 对 $k\approx\ln g$，即 (P♯) 本身 ⇒ 插值循环**。
    真证 `pow_le_pow_left₀` 于 $|v_i|\le B$ 的幂单调 + `Finset.sum_le_sum`。 -/
theorem moment_interp_bound {ι : Type*} [Fintype ι] (v : ι → ℝ) (B : ℝ) (k : ℕ)
    (hB : 0 ≤ B) (hk : 1 ≤ k) (hv : ∀ i, |v i| ≤ B) :
    (∑ i, |v i| ^ (2 * k)) ≤ B ^ (2 * k - 2) * (∑ i, (v i) ^ 2) := by
  calc
    (∑ i, |v i| ^ (2 * k)) = ∑ i, |v i| ^ (2 * k - 2) * |v i| ^ 2 := by
      apply Finset.sum_congr rfl; intro i hi
      rw [← pow_add]; congr 1; omega
    _ ≤ ∑ i, B ^ (2 * k - 2) * (v i) ^ 2 := by
      apply Finset.sum_le_sum; intro i hi
      have hp : |v i| ^ (2 * k - 2) ≤ B ^ (2 * k - 2) :=
        pow_le_pow_left₀ (abs_nonneg _) (hv i) _
      have hs : |v i| ^ 2 = (v i) ^ 2 := by rw [sq_abs]
      rw [hs]
      exact mul_le_mul_of_nonneg_right hp (sq_nonneg (v i))
    _ = B ^ (2 * k - 2) * (∑ i, (v i) ^ 2) := by rw [Finset.mul_sum]

/-- **`conv_trivial_scalar`**：(P5) 标量核。若 $u\le\|\alpha\|_\infty A_1=:T$、
    预算 $=C_0\sqrt{\ln g}\,\sigma=:R$，且缺口 $\sqrt{g/\ln g}$ 满足
    $T=R\cdot\sqrt{g/\ln g}$（显式前件，用于把平凡界与预算的比值写成可检验式），
    则 $T/R=\sqrt{g/\ln g}$。真证 `field_simp` 型等式重排。 -/
theorem conv_trivial_scalar (T R g : ℝ) (hR : 0 < R) (hg : 1 < g)
    (hgap : T = R * Real.sqrt (g / Real.log g)) :
    T / R = Real.sqrt (g / Real.log g) := by
  rw [hgap, mul_comm R]
  exact mul_div_cancel_right₀ _ (ne_of_gt hR)

end SparseConvolution

end PPrime

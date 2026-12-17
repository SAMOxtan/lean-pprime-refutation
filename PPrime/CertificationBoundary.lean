import Mathlib
import PPrime.MomentClosure

/-!
# PPrime.CertificationBoundary —— (N1)(N3)(N4a) 的标量代数核

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/BO_K4d正反判定与新攻击面.md`。

## 数学内容（报告层真推，Lean 落其标量代数核）

本轮把 `K4.d`（上轮唯一内核）双向判定：

- **(N1)** $\tau(\chi)^2=\sum_t\chi(t)\mathrm{Kl}_2(t)$，且 $|\tau(\chi)|^2=p$
  ⇒ $\tau^2=p\theta$ 是**纯相位**（模 $p$、辐角自由）。
- **(N2)(N3/X9)** 认证 ⇒ $a_m\propto\tau^2$ 全支撑复相位、$|a_m|\asymp\sqrt{\ln p}$；
  真实 $a=\Lambda\Phi$ 实非负、素数幂支撑、参与率差 $\ln p$。
  **两个 Parseval 恒等式 $\sum_m|a_m|^2=S$、$\sum_\chi|S_\chi|^2=gS$ 在两侧完全一致**
  ⇒ ℓ² 层不能区分，矛盾只在支撑/相位层。
- **(N4a)** Diaconis–Shahshahani：$\mathrm{SU}(n)$ Haar 给 $k!$ 矩（$k\le n$），
  比 (M10) 实测的 $(1.7k)^k$ 紧 $\approx4.6^k$；两者同为次高斯型。

## 承载度（如实）

3 条零占位真证，**均为标量代数核**：
`tau_sq_pure_phase`（(N1)：$|z|^2=p\Rightarrow|z^2|=p$，复数模方真证）、
`ip_ratio_of_l4_gap`（(N3) 自检核：同 $\ell^2$ 和下 $\ell^4$ 差 $\lambda$ 倍 ⇒ 参与率差 $\lambda$ 倍，
真证 `div_le_div`/`mul_le_mul`）、
`factorial_le_subgaussian`（(N4a)：$k!\le(Ck)^k$ 对 $C\ge1$，归纳真证）。

**如实登记未落 Lean**：(N1) 的 $\tau^2=\sum_t\chi(t)\mathrm{Kl}_2(t)$ 双重和重排本身
（报告层真推 + `BO_k4d_certification.py` 核验至 $2.14\times10^{-12}$）、(N2) 的 DFT
强制恒等式、(N3) 的 $\Lambda$ 素数幂支撑、(N4b/X10) 的 $(\ln p)^{2k}/\sqrt p$ 阈值、
(N5) 的零点共振展开、K4.d 的 rank $\asymp\ln p$ 重述、Φ 显式式（UNVERIFIED）。
报告层前件与 `PrimeGaps186` 三输入假设同口径。

## 判定

甲/乙/丙按 `BO` 实判。三禁令工程锁不触，命名避让防伪锁。
-/

namespace PPrime
namespace CertificationBoundary

/-- **`tau_sq_pure_phase`**：(N1) 标量核。若 $|\tau|^2=p$（Gauss 和模方核
    `CharOrthogonality.gauss_norm_core`），则 $|\tau^2|=p$，即 $\tau^2=p\cdot\theta$
    是模 $p$ 的纯相位。真证 `Complex.normSq` 与 `map_mul`。 -/
theorem tau_sq_pure_phase (tau : ℂ) (p : ℝ) (h : Complex.normSq tau = p) :
    Complex.normSq (tau ^ 2) = p ^ 2 := by
  rw [pow_two, Complex.normSq_mul, h]
  ring

/-- **`ip_ratio_of_l4_gap`**：(N3) 自检核。设两非负数列有**相同** $\ell^2$ 和 $L>0$，
    $\ell^4$ 和满足 $A_4\ge\lambda B_4$（$\lambda\ge1$），则参与率
    $\mathrm{IP}=A_4/L^2$ 之比也 $\ge\lambda$：**ℓ² 层相容时 ℓ⁴/参与率层仍可区分**。
    真证 `div_le_div_of_nonneg_right` + `div_le_div`。 -/
theorem ip_ratio_of_l4_gap (A4 B4 L lam : ℝ)
    (hL : 0 < L) (hlam : 1 ≤ lam) (hB4 : 0 ≤ B4) (hgap : lam * B4 ≤ A4) :
    lam * (B4 / L ^ 2) ≤ A4 / L ^ 2 := by
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  simpa [mul_div_assoc] using (div_le_div_iff_of_pos_right hL2).mpr hgap

/-- **`factorial_le_subgaussian`**：(N4a) 标量核。对 $C\ge1$、$k\ge0$，
    $k!\le(Ck)^k$（$\mathrm{SU}(n)$ Haar 的 $k!$ 矩被 $(Ck)^k$ 次高斯型控制）。
    归纳：$k=0$ 平凡；$k+1$ 步用 $(k+1)!=(k+1)k!\le(k+1)(Ck)^k\le(C(k+1))^{k+1}$。
    真证 `Nat.factorial_succ` + `mul_le_mul` + `pow_le_pow_left₀`。 -/
theorem factorial_le_subgaussian (C : ℝ) (k : ℕ) (hC : 1 ≤ C) :
    (k.factorial : ℝ) ≤ (C * k) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have hk1 : (0 : ℝ) ≤ k + 1 := by positivity
      have hC0 : 0 ≤ C := le_trans (by norm_num) hC
      have hCk : 0 ≤ C * (k : ℝ) := mul_nonneg hC0 (by positivity)
      have hB : 0 ≤ (C * (k + 1 : ℝ)) ^ k :=
        pow_nonneg (mul_nonneg hC0 (by positivity)) k
      have hle1 : (C * (k : ℝ)) ^ k ≤ (C * (k + 1 : ℝ)) ^ k := by
        apply pow_le_pow_left₀ hCk
        nlinarith
      have hkC : (k + 1 : ℝ) ≤ C * (k + 1 : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_right hC hk1]
      calc
        ((k + 1 : ℝ) * (k.factorial : ℝ)) ≤ (k + 1 : ℝ) * (C * (k : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_left ih hk1
        _ ≤ (k + 1 : ℝ) * (C * (k + 1 : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_left hle1 hk1
        _ = (C * (k + 1 : ℝ)) ^ k * (k + 1 : ℝ) := by ring
        _ ≤ (C * (k + 1 : ℝ)) ^ k * (C * (k + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hkC hB
        _ = (C * (k + 1 : ℝ)) ^ (k + 1) := by rw [pow_succ]

end CertificationBoundary

end PPrime

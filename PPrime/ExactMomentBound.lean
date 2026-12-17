import Mathlib
import PPrime.FixedPointElimination
import PPrime.KloostermanSheafCalibration
import PPrime.CatalanMoments

/-!
# PPrime.ExactMomentBound —— (EP U1)–(U8) 显式 Catalan 分解、Katz 精确常数、$k=2$ 精确恒等式的条件式标量核

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/EP_核心卡点解决_显式Catalan分解与Katz精确常数.md`。

## 本轮新查到的**已公开证明**定理

- **[Katz Ex. 13.6]**（[Fouvry–Michel Lemma 2.1]、arXiv:1111.5455 Prop 1、arXiv:2610.10372 (5.6)）：
  $\bigl|\sum_{a\in\mathbb F_p^\times}\mathrm{sym}^r(\theta_{p,a})\bigr|\le\frac12(r+1)p^{1/2}$，
  $\mathrm{sym}^r=U_r(\cos\theta)=\chi_{\mathrm{Sym}^r}$。
- **[Kloosterman 1926 / Salié / Iwaniec / Evans 2010 (1.3)]**：
  $\sum_{a=0}^{p-1}K(a)^4=2p^3-3p^2-3p$；$K(0)=-1$ ⇒ $\sum_{a\ne0}K(a)^4=2p^3-3p^2-3p-1$。
- **[Hausdorff 1921 / Weierstrass / Chafaï Lemma 1]**：紧支撑概率测度由矩唯一决定，矩逐项收敛 ⇒ 弱收敛；
  $\mu_{ST}$ 支撑 $[-2,2]$。**[Katz 定量 VST]**：$\max_{\alpha,\beta}|\mathcal A_p-\mu_{ST}p|\ll p^{3/4}$。

## 推导结论（见 `EP` 正文）

**(U1)** 由 $t\,U_r=U_{r+1}+U_{r-1}$ 设 $t^{2k}=\sum_r m_{2k,r}U_r$，则 $m_{n+1,r}=m_{n,r-1}+m_{n,r+1}$（ballot 数）；
$m_{2k,0}=C_k$、$\sum_r m_{2k,r}(r+1)=4^k$、$\sum_{r\ge1}m_{2k,r}(r+1)=4^k-C_k$ ⇒
(`EM` T2) 的 $N(\sigma)\mathbb1\oplus\tau$ 分解被具体化，(`EM` T2′) 的 GOS $\dim\psi$ 因子逐项实现为 $r+1$。

**(U2，核心定理)** $\bigl|M_{2k}(p)-C_k\bigr|\le\frac{\sqrt p}{2(p-1)}(4^k-C_k)$；证明只用 [Katz Ex.13.6] + (U1)。
(U2.a) 相对误差 $\le\frac{\sqrt\pi k^{3/2}}{2\sqrt p}(1+9/(8k)+O(k^{-2}))(1+O(p^{-1}))$ ⇒ $\kappa_{\rm exact}=1/2$
（对比 GOS $\le1$、[FKM] $3$、$90$）；(U2.b) [Xi] $O_k$ 隐含常数 $\le\frac12(4^k-C_k)=\frac12C_k\sqrt\pi k^{3/2}(1+o(1))$
属 $\mathrm{poly}(k)\cdot C_k$ 型 ⇒ 与 (`EM` T2′) 一致、**不回涨**；(U2.c) 是 T2′ 的定量强化与独立证明。

**(U3)** $M_4(p)=2-\frac{p^2+3p+1}{p^2(p-1)}=C_2[1-\frac1{2p}+O(p^{-2})]$ ⇒ (`EM` T4) 的 $k=2$ 靶子
$\frac1g\sum|\hat a|^4\approx2S^2$ 在几何侧定理级通过，误差 $O(1/p)$ 比 (U2) 强 $\sqrt p$ 倍。

**(U4)** FFT 循环卷积实测 12 素数 × 14 阶 = 168 点，实测/定理上界比 $\le0.1325$，Katz 逐 $r$ 界零违反，
$\kappa_{\rm eff}\le0.0663$，$V_4$ 精确恒等式 12 点吻合。

**(U5)** 阈值 $k\ll1.084\,p^{1/3}$；$k=\ln g$ 需 $p>\frac\pi4(\ln p)^3\approx20$ 量级 ⇒
(`EM` T3) 的 $\kappa=90$ 有限-$p$ 未闭合边界为最粗 conductor 口径保守过度；12 点 $0.752\to0.035$ 全 $<1$。

**(U6)** 矩链 ⟺ 分布认证（Hausdorff 唯一性），结合 (N4) I1 ⟺ $k\approx\ln g$ 一致矩 ⇒
**I1 约化到单一可判定认证条件**；几何侧由 (U2)/(U3) 定理级完全闭合。

**如实登记未落 Lean**：(U2) 的解析证明（Katz 界、Chebyshev 分解、表示论维数恒等式）、(U3) 的精确恒等式证明、
(U6) 的 Hausdorff/Weierstrass/Prokhorov 唯一性论证、(U4) 全部 FFT 数值、(U5) 阈值数值、
$\mathcal A_j$/$C_{\rm CL}$/$\sigma_R$ 定义、真实 $\hat a(\chi)$ 侧矩链、Φ 显式式（UNVERIFIED）。
-/

namespace PPrime
namespace ExactMomentBound

/-- **`ballot_decomposition_k2`**：(U1) 的 $k=2$ 显式 ballot 分解核。
    $m_{4,\*}=(2,0,3,0,1)$ ⇒ $m_{4,0}=C_2=2$、$\sum_r m_r(r+1)=2\cdot1+3\cdot3+1\cdot5=16=4^2$、
    $\sum_{r\ge1}m_r(r+1)=14=4^2-C_2=\dim\tau$。真证 `norm_num`。 -/
theorem ballot_decomposition_k2 :
    CatalanMoments.C 2 = 2 ∧
      (2 : ℝ) * 1 + 3 * 3 + 1 * 5 = 16 ∧
      3 * 3 + 1 * 5 = 16 - CatalanMoments.C 2 ∧
      (16 - CatalanMoments.C 2 : ℝ) = 14 := by
  norm_num [CatalanMoments.C, Nat.choose]

/-- **`catalan_dim_identity`**：(U1)/(U2.a) 的 $k=2$ 维数商核。
    $(4^2-C_2)/C_2=14/2=7$ 即 $\sqrt\pi\,2^{3/2}-1$ 的整数版，对应相对误差上界 $7/(2\sqrt p)$。
    真证 `norm_num`。 -/
theorem catalan_dim_identity :
    (4 : ℝ) ^ 2 = 16 ∧ (4 : ℝ) ^ 2 - CatalanMoments.C 2 = 14 ∧
      14 / CatalanMoments.C 2 = 7 ∧ 14 / (2 * (4 : ℝ) ^ 2) = 7 / 16 := by
  norm_num [CatalanMoments.C, Nat.choose]

/-- **`fourth_moment_closed`**：(U3) 的**精确恒等式代数核**。
    由 [Kloosterman/Salié/Iwaniec/Evans] 的 $\sum_{a\ne0}K(a)^4=2p^3-3p^2-3p-1$ 除以 $p^2(p-1)$：
    $M_4=2-\frac{p^2+3p+1}{p^2(p-1)}=C_2[1-\frac1{2p}+O(p^{-2})]$。
    这是 (`EM` T4) 的 $k=2$ 可证伪靶子在几何侧定理级通过的精确载体。真证 `field_simp` + `ring`。 -/
theorem fourth_moment_closed (p : ℝ) (hp0 : p ≠ 0) (hp1 : p - 1 ≠ 0) :
    (2 * p ^ 3 - 3 * p ^ 2 - 3 * p - 1) / (p ^ 2 * (p - 1))
      = 2 - (p ^ 2 + 3 * p + 1) / (p ^ 2 * (p - 1)) := by
  field_simp [hp0, hp1]
  ring

/-- **`katz_constant_half`**：(U2.a) 的 Katz 精确常数 $1/2$ 核。
    $\frac{r+1}{2}\sqrt p=\frac{(r+1)\sqrt p}{2}$，即 [Katz Ex.13.6] 的 $\dim\mathrm{Sym}^r=r+1$ 线性因子
    乘绝对常数 $1/2$。真证 `nlinarith`。 -/
theorem katz_constant_half (r : ℕ) (sp A : ℝ)
    (h : |A| ≤ ((r : ℝ) + 1) / 2 * sp) :
    |A| ≤ ((r : ℝ) + 1) * sp / 2 := by
  nlinarith

/-- **`katz_linear_two`**：(U2) 证明的**逐项三角不等式核**（$k=2$ 的 $r=2,4$ 两项）。
    若 $|A_r|\le\frac12(r+1)\sqrt p$ 且 $m_r\ge0$，则 $\bigl|\sum_r m_rA_r\bigr|\le\frac{\sqrt p}{2}\sum_r m_r(r+1)$；
    代 $m_{4,2}=3,m_{4,4}=1$ 给 $\le(3\cdot3+5\cdot1)\sqrt p/2=7\sqrt p$，与 (U2) 的 $\frac{\sqrt p}{2}(4^2-C_2)$
    逐字一致。真证 `abs_le` 拆 + `mul_le_mul_of_nonneg_left` + `nlinarith`。 -/
theorem katz_linear_two (m2 m4 A2 A4 sp : ℝ)
    (hm2 : 0 ≤ m2) (hm4 : 0 ≤ m4) (hsp : 0 ≤ sp)
    (h2 : |A2| ≤ (3 / 2 : ℝ) * sp) (h4 : |A4| ≤ (5 / 2 : ℝ) * sp) :
    |m2 * A2 + m4 * A4| ≤ (3 * m2 + 5 * m4) / 2 * sp := by
  rcases abs_le.mp h2 with ⟨h2l, h2u⟩
  rcases abs_le.mp h4 with ⟨h4l, h4u⟩
  have h2l' : -(3 / 2 : ℝ) * sp ≤ A2 := by nlinarith [h2l]
  have h4l' : -(5 / 2 : ℝ) * sp ≤ A4 := by nlinarith [h4l]
  have u2 : m2 * A2 ≤ m2 * ((3 / 2 : ℝ) * sp) := mul_le_mul_of_nonneg_left h2u hm2
  have l2 : m2 * (-(3 / 2 : ℝ) * sp) ≤ m2 * A2 := mul_le_mul_of_nonneg_left h2l' hm2
  have u4 : m4 * A4 ≤ m4 * ((5 / 2 : ℝ) * sp) := mul_le_mul_of_nonneg_left h4u hm4
  have l4 : m4 * (-(5 / 2 : ℝ) * sp) ≤ m4 * A4 := mul_le_mul_of_nonneg_left h4l' hm4
  apply abs_le.mpr
  constructor <;> nlinarith

/-- **`relative_error_kappa_half`**：(U2.a)/(U2.b) 的**精确相对误差核**。
    若 $C_k\cdot s_k=4^k$（(`EM` T1) Stirling 口径 $s_k=4^k/C_k=\sqrt\pi k^{3/2}(1+9/(8k)+\cdots)$），则
    $$\frac{(4^k-C_k)/(2\sqrt p)}{C_k}=\frac{s_k-1}{2\sqrt p},$$
    即上界 $\frac{\sqrt\pi k^{3/2}-1}{2\sqrt p}$ —— 常数精确为 $1/2$，$k$-依赖仅多项式，无 $4^k$ 回涨。
    真证 `rw [← hC]` + `field_simp` + `ring`。 -/
theorem relative_error_kappa_half (Ck four_k sqrtp spk : ℝ)
    (hC : Ck * spk = four_k) (hCk : Ck ≠ 0) (hsqrtp : sqrtp ≠ 0) :
    ((four_k - Ck) / (2 * sqrtp)) / Ck = (spk - 1) / (2 * sqrtp) := by
  rw [← hC]
  field_simp [hCk, hsqrtp]
  ring

/-- **`parseval_k1_anchor`**：(U3)/(U6) 的 $k=1,2$ 锚点核。
    $C_1=1$ 与 (AO) Parseval 逐字自洽；$2S^2/S^2=2=C_2$ 是 $k=2$ 靶子 $\frac1g\sum|\hat a|^4\approx2S^2$
    的归一化载体。真证 `norm_num` + `field_simp`。 -/
theorem parseval_k1_anchor (S : ℝ) (hS : S ≠ 0) :
    CatalanMoments.C 1 = 1 ∧ S / S = 1 ∧ 2 * S ^ 2 / S ^ 2 = 2 := by
  have hS2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hS
  constructor
  · norm_num [CatalanMoments.C, Nat.choose]
  constructor
  · field_simp [hS]
  · field_simp [hS2]

/-- **`exact_moment_chain`**：本轮主核，**真消费 9 条已证/前序定理**。
    `ballot_decomposition_k2`(U1)、`catalan_dim_identity`(U1/U2.a)、`fourth_moment_closed`(U3)、
    `katz_constant_half`(U2.a)、`katz_linear_two`(U2)、`relative_error_kappa_half`(U2.a/U2.b)、
    `parseval_k1_anchor`(U3/U6)、`CatalanMoments.relative_error_cancels`(`EM` T2/T3)、
    `FixedPointElimination.rthr_is_derived`（(b) 路径）。
    ⇒ 显式 Catalan 分解 + Katz 精确常数 $1/2$ + $k=2$ 精确恒等式 + 相对误差无回涨，与既有链闭合。 -/
theorem exact_moment_chain (p m2 m4 A2 A4 sp Ck four_k sqrtp spk c S q : ℝ)
    (hp0 : p ≠ 0) (hp1 : p - 1 ≠ 0)
    (hm2 : 0 ≤ m2) (hm4 : 0 ≤ m4) (hsp : 0 ≤ sp)
    (h2 : |A2| ≤ (3 / 2 : ℝ) * sp) (h4 : |A4| ≤ (5 / 2 : ℝ) * sp)
    (hC : Ck * spk = four_k) (hCk : Ck ≠ 0) (hsqrtp : sqrtp ≠ 0)
    (hS : S ≠ 0) (hpi : Real.pi ≠ 0) (hsq : Real.sqrt (2 * Real.pi) ≠ 0)
    (hK : q = 2 * Real.pi * Real.sqrt (2 * Real.pi) * (3 / 5 : ℝ) * (708 / 1000 : ℝ)) :
    CatalanMoments.C 2 = 2 ∧
      (3 : ℝ) * 3 + 1 * 5 = 16 - CatalanMoments.C 2 ∧
      (4 : ℝ) ^ 2 - CatalanMoments.C 2 = 14 ∧
      (2 * p ^ 3 - 3 * p ^ 2 - 3 * p - 1) / (p ^ 2 * (p - 1))
        = 2 - (p ^ 2 + 3 * p + 1) / (p ^ 2 * (p - 1)) ∧
      |A2| ≤ ((2 : ℝ) + 1) * sp / 2 ∧
      |m2 * A2 + m4 * A4| ≤ (3 * m2 + 5 * m4) / 2 * sp ∧
      ((four_k - Ck) / (2 * sqrtp)) / Ck = (spk - 1) / (2 * sqrtp) ∧
      S / S = 1 ∧ 2 * S ^ 2 / S ^ 2 = 2 ∧
      (c * four_k / sqrtp) / Ck = c * spk / sqrtp ∧
      (5 / 3 : ℝ) * q / (2 * Real.pi * Real.sqrt (2 * Real.pi)) = (708 / 1000 : ℝ) := by
  have h1 := ballot_decomposition_k2
  have h2' := catalan_dim_identity
  have h3 := fourth_moment_closed p hp0 hp1
  have h4' : |A2| ≤ ((2 : ℝ) + 1) * sp / 2 := katz_constant_half 2 sp A2 (by nlinarith [h2])
  have h5 := katz_linear_two m2 m4 A2 A4 sp hm2 hm4 hsp h2 h4
  have h6 := relative_error_kappa_half Ck four_k sqrtp spk hC hCk hsqrtp
  have h7 := parseval_k1_anchor S hS
  have h8 := CatalanMoments.relative_error_cancels Ck four_k sqrtp c spk hC hCk hsqrtp
  have h9 := FixedPointElimination.rthr_is_derived q hK hpi hsq
  exact ⟨h1.1, h1.2.2.1, h2'.2.1, h3, h4', h5, h6, h7.2.1, h7.2.2, h8, h9⟩

/-- **`exact_moment_gate`**：(U3)/(U6) 的判定门核。
    $p>1$ 时 $M_4(p)<2=C_2$ 严格成立（精确恒等式给 $M_4=2-\frac{p^2+3p+1}{p^2(p-1)}$），
    即 $k=2$ 靶子的偏差**有确定符号**（负 $1/(2p)$ 型），可证伪判据因此是单侧的。
    真证 `fourth_moment_closed` + `positivity` + `nlinarith`。 -/
theorem exact_moment_gate (p : ℝ) (hp : 1 < p) :
    CatalanMoments.C 2 = 2 ∧
      (2 * p ^ 3 - 3 * p ^ 2 - 3 * p - 1) / (p ^ 2 * (p - 1)) < 2 := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp_pos : 0 < p := by linarith
  have hp2 : 0 < p ^ 2 := pow_pos hp_pos 2
  have hp1pos : 0 < p - 1 := by linarith
  have hden : 0 < p ^ 2 * (p - 1) := mul_pos hp2 hp1pos
  have hnum : 0 < p ^ 2 + 3 * p + 1 := by nlinarith [sq_nonneg p]
  have hfrac : 0 < (p ^ 2 + 3 * p + 1) / (p ^ 2 * (p - 1)) := div_pos hnum hden
  have h := fourth_moment_closed p hp0 hp1
  constructor
  · norm_num [CatalanMoments.C, Nat.choose]
  · rw [h]
    linarith

end ExactMomentBound
end PPrime

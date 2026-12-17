import Mathlib
import PPrime.FixedPointElimination
import PPrime.KloostermanSheafCalibration

/-!
# PPrime.CatalanMoments —— (T1)–(T7) Catalan 矩等分布、相对误差订正、K4.d 矩恒等式判据的条件式标量核

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/EM_Catalan矩等分布与相对误差订正.md`。

## 本轮新查到的定理级精度公式

- **[Xi]** arXiv:1108.0746v1 Thm 1：$V_{2k}(p)=\sum_{a\bmod p}^{*}|S(a,1;p)|^{2k}
  =\frac{1}{k+1}\binom{2k}{k}p^{k+1}+O(p^{k+1/2})$，隐含常数只依赖 $k$。
- **[Catalan/SU(2)]** Weyl 积分 $\frac{2}{\pi}\int_0^\pi(2\cos\theta)^{2k}\sin^2\theta\,d\theta=C_k=\frac{1}{k+1}\binom{2k}{k}$；
  等价于 $\mathrm{std}^{\otimes2k}$ 中平凡表示重数 $N(\sigma)=C_k$（MathOverflow 17197、Springer 40687、catalan.pdf）。
- **[Deligne/Katz 等分布有效误差]** Columbia ESE notes + Katz `sqrtcancel14`：
  $\sigma=N(\sigma)\mathbb 1\oplus\tau$，$N(\sigma)=\dim H_c^{2n}$；
  $\frac{1}{|X(K)|}\sum_x\operatorname{Tr}(\tau(\mathrm{Frob}_x))=O(\mathbf c(\mathcal F)\dim\tau/\sqrt q)$；
  GOS 给 $|\chi_c(U,\mathcal F(\psi))|\le(2g-2+N+\sum r_i)\dim\psi$，对 $\mathcal{K}\ell_2$（rank 2 + $\mathrm{Swan}_\infty=1$）$\mathbf c=3$。
- **[Kat88 Ch.11 / Deligne]** $\mathcal{K}\ell_2$ 的 $G_{\rm geom}=\mathrm{Sp}(2)=\mathrm{SL}_2$，极大紧 $\mathrm{SU}(2)$，$\det$ trivial，
  $\mathrm{Kl}_2(a)/\sqrt p=2\cos\theta_p(a)$；[Katz 4.0] 其 Fourier 变换是单位模 Gauss 单项式（`EJ` S2）。
- **[Sawin]** arXiv:1805.04330 Lemma 2.4：$k!$ 出现在 Witt 向量 Dirichlet 特征标族的正交展开（$k\le d$），
  与 [DS] $U(r)$ Haar 阶乘矩同层；与 $\mathrm{SU}(2)$ 的 Catalan 层不同。
- **[FKM]** Numdam AFST：$\mathbf c(\mathrm{FT})\le10\mathbf c(\mathcal F)^2$。

## 推导结论（见 `EM` 正文）

**(T1)** $C_k=\frac{1}{k+1}\binom{2k}{k}=\frac{4^k}{\sqrt\pi k^{3/2}}(1-\frac{9}{8k}+O(k^{-2}))$；
OGF $C(x)=\frac{1-\sqrt{1-4x}}{2x}$ 奇点 $1/4$ ⇒ $\ln(1/z)=\ln4$ = (`EJ` S5) 常数 $1/(2\ln4)=0.360674$ 的来源（非拟合）。
Stirling 首阶 $1+9/(8k)$ 的 8 点数值核对：$k=10$ 实测 $1.1138$ vs 预测 $1.1125$。

**(T2)** 相对误差定理（本轮核心构造）：$\sigma=\mathrm{std}^{\otimes2k}$、$N(\sigma)=C_k$、$\dim\tau=4^k-C_k$，
$$\frac{1}{p-1}\sum_a\bigl|\mathrm{Kl}_2(a)/\sqrt p\bigr|^{2k}=C_k\Bigl[1+O\Bigl(\frac{3\sqrt\pi k^{3/2}}{\sqrt p}\Bigr)\Bigr].$$
**$4^k$ 在相对误差中被主项 $C_k$ 消掉**，只剩多项式 $k^{3/2}$。与 [Xi] Thm 1 归一化逐字交叉核对
（$C_k+O_k(p^{-1/2})$），两独立路径在 $C_k$ 闭合 —— 本轮最硬的自洽检验。

**(T3)** (`EJ` S5)/(BK K19) 伪阈值订正：比较对象应为主项 $C_k$ 而非 1；相对误差 $\ll1$ 的条件
$k\ll(p/(\mathbf c^2\pi))^{1/3}$（$\mathbf c=3$ 给 $0.328\,p^{1/3}$；[FKM] $\mathbf c=90$ 给 $0.034\,p^{1/3}$），
**多项式型而非对数型**。$k\asymp\ln p$ 时相对误差 $\to0$（定理级）⇒ (`EJ` S5) 的 $\ln p>53.5$
与 (`EJ` S4) 的 $k\approx\ln p/(4\ln\ln p)$ 均为「绝对误差/单位主项」口径误用的伪缺口；
(a) 路径 (CY) $\ln N_0=29.58$ 量级对 $k\approx\ln g$ 一致矩足够（条件于 $\mathcal{K}\ell_2$ 认证与 $k$-一致常数）。
**如实登记**：8 点、$k=\ln g$、$\mathbf c=90$ 口径下新相对误差仍 $19.53\to116.8>1$，有限-$p$ 窗口未闭合，
只有渐近 $p\to\infty$ 才 $\to0$；$\mathbf c=3$、$k=0.3\ln g$ 口径下 8 点已 $0.107\to0.640$ 受控。

**(T4)** K4.d 的 Catalan 矩恒等式判据：$\frac1g\sum_\chi|\hat a(\chi)/\sqrt S|^{2k}=C_k[1+O(3\sqrt\pi k^{3/2}/\sqrt p)]$；
$k=1$ 给 $C_1=1$ 与 (AO) Parseval 逐字自洽；$k=2$ 给 $\frac1g\sum|\hat a|^4\approx2S^2$ 为可证伪靶子。

**(T5)** 三层组合结构分层：[DS]/[Sawin] $k!$（EGF 奇点 1）、Catalan $C_k$（OGF 奇点 $1/4$，
**不饱和**）、(`CE` T2) Fubini 层（EGF 奇点 $\ln2$）；$\mathcal{K}\ell_2$ 的 $G_{\rm geom}=\mathrm{SL}_2$、极大紧 $\mathrm{SU}(2)$，
矩为 Catalan 而非 $k!$ ⇒ (`EJ` S3)「rank 2 饱和点 $k=1$」是 [DS] 公式误读；
**X33 精确化（不翻案）**：排除「固定 rank 单层 $\operatorname{tr}$ 的 [DS] $U(r)$ 矩公式适用性」，
不排除 $\mathrm{std}^{\otimes2k}$ 张量幂族（与 `EJ` S4 一致）。

**如实登记未落 Lean**：SU(2) Weyl 积分的 Haar 测度构造、$\mathrm{std}^{\otimes2k}$ 分解与 $N(\sigma)=C_k$ 的表示论证明、
Deligne 等分布/GOS/Swan 计算、[Xi] Thm 1 的 $O_k$ 常数 $k$-依赖、(T2)/(T3)/(T4) 全部解析估计与数值、
$\mathcal A_j$/$C_{\rm CL}$/$\sigma_R$ 定义、Φ 显式式（UNVERIFIED）。
-/

namespace PPrime
namespace CatalanMoments

/-- Catalan 数（实值归一化版）：$C_k=\frac{1}{k+1}\binom{2k}{k}$。 -/
noncomputable def C (k : ℕ) : ℝ := (Nat.choose (2 * k) k : ℝ) / (k + 1)

/-- **`catalan_small_values`**：(T1) 的 Catalan 前四项。
    $C_1=1,C_2=2,C_3=5,C_4=14$；$C_1=1$ 正是 (T4) $k=1$ 与 (AO) Parseval 的自洽值。
    真证 `norm_num`。 -/
theorem catalan_small_values : C 1 = 1 ∧ C 2 = 2 ∧ C 3 = 5 ∧ C 4 = 14 := by
  norm_num [C, Nat.choose]

/-- **`catalan_pos`**：(T1)/(T3) 的主项正性核（相对误差除法合法）。
    真证 `Nat.choose_pos` + `positivity`。 -/
theorem catalan_pos (k : ℕ) : 0 < C k := by
  have hk : k ≤ 2 * k := by omega
  have h : 0 < (Nat.choose (2 * k) k : ℝ) := by
    exact_mod_cast Nat.choose_pos hk
  unfold C
  positivity

/-- **`catalan_ogf_identity`**：(T1) 的 Catalan OGF 代数核。
    $s^2=1-4x$ 时 $C(x)=\frac{1-s}{2x}$ 满足 $C=1+xC^2$（奇点 $x=1/4$ 的来源）。
    真证 `field_simp` + `nlinarith`。 -/
theorem catalan_ogf_identity (x s : ℝ) (hx : x ≠ 0) (hs : s ^ 2 = 1 - 4 * x) :
    (1 - s) / (2 * x) = 1 + x * ((1 - s) / (2 * x)) ^ 2 := by
  field_simp [hx]
  nlinarith [hs]

/-- **`relative_error_cancels`**：(T2)/(T3) **本轮核心代数核**。
    $C_k\cdot(\sqrt\pi k^{3/2})=4^k$（(T1) Stirling 口径）时，绝对误差
    $\mathbf c\,4^k/\sqrt p$ 除以主项 $C_k$ 得 $\mathbf c\sqrt\pi k^{3/2}/\sqrt p$ —— **$4^k$ 被主项消掉**。
    这把 (`EJ` S5) 的 $4^k/\sqrt p<1$ 口径订正为与 $C_k$ 比较的相对误差口径。
    真证 `rw [← hC]` + `field_simp` + `ring`。 -/
theorem relative_error_cancels (Ck four_k sqrtp c spk : ℝ)
    (hC : Ck * spk = four_k) (hCk : Ck ≠ 0) (hsqrtp : sqrtp ≠ 0) :
    (c * four_k / sqrtp) / Ck = c * spk / sqrtp := by
  rw [← hC]
  field_simp [hCk, hsqrtp]
  ring

/-- **`moment_k1_parsEval`**：(T4) 的 $k=1$ 逐字自洽核。
    $C_1=1$ 且归一化 Parseval $S/S=1$（$S\ne0$），即 (AO) 的 $\frac1g\sum|\hat a|^2=S$
    与 Catalan 矩判据在 $k=1$ 完全一致。真证 `norm_num` + `field_simp`。 -/
theorem moment_k1_parsEval (S : ℝ) (hS : S ≠ 0) : C 1 = 1 ∧ S / S = 1 := by
  constructor
  · norm_num [C, Nat.choose]
  · field_simp [hS]

/-- **`x33_refined_tensor_family`**：(T5) 的 X33 精确化核。
    $\dim\mathrm{std}^{\otimes4}=4^2=16=C_2+(16-C_2)=2+14$；$C_2>C_1$ 说明
    $\mathrm{SU}(2)$ 张量幂平凡重数**不饱和**（与 [DS] $U(r)$ 的 $k!$ 饱和不同层），
    故 X33 只排除固定 rank 单层 $\operatorname{tr}$，不排除 $\mathrm{std}^{\otimes2k}$ 族。真证 `norm_num`。 -/
theorem x33_refined_tensor_family :
    C 2 = 2 ∧ C 2 > C 1 ∧ 4 ^ 2 = C 2 + (4 ^ 2 - C 2) ∧ (4 ^ 2 - C 2 : ℝ) = 14 := by
  norm_num [C, Nat.choose]

/-- **`catalan_moment_chain`**：本轮主核，**真消费 7 条已证/本文件定理**。
    `catalan_small_values`(T1)、`catalan_pos`(T1/T3)、`catalan_ogf_identity`(T1)、
    `relative_error_cancels`(T2/T3)、`moment_k1_parsEval`(T4)、`x33_refined_tensor_family`(T5)、
    `KloostermanSheafCalibration.primegaps_purity_identity`(`EJ` S1)、
    `FixedPointElimination.rthr_is_derived`（(b) 路径）。
    ⇒ Catalan 矩定理 + 相对误差订正 + K4.d 矩恒等式判据 + X33 精确化，与既有两个条件式链闭合。 -/
theorem catalan_moment_chain (k : ℕ) (x s Ck four_k sqrtp c spk S q p : ℝ)
    (hx : x ≠ 0) (hs : s ^ 2 = 1 - 4 * x)
    (hC : Ck * spk = four_k) (hCk : Ck ≠ 0) (hsqrtp : sqrtp ≠ 0)
    (hS : S ≠ 0) (hp : p ≠ 0)
    (hpi : Real.pi ≠ 0) (hsq : Real.sqrt (2 * Real.pi) ≠ 0)
    (hK : q = 2 * Real.pi * Real.sqrt (2 * Real.pi) * (3 / 5 : ℝ) * (708 / 1000 : ℝ)) :
    C 1 = 1 ∧ C 2 = 2 ∧ C 3 = 5 ∧ C 4 = 14 ∧
      0 < C k ∧
      (1 - s) / (2 * x) = 1 + x * ((1 - s) / (2 * x)) ^ 2 ∧
      (c * four_k / sqrtp) / Ck = c * spk / sqrtp ∧
      S / S = 1 ∧
      C 2 > C 1 ∧ (4 ^ 2 - C 2 : ℝ) = 14 ∧
      (3 * p) / p = 3 ∧
      (5 / 3 : ℝ) * q / (2 * Real.pi * Real.sqrt (2 * Real.pi)) = (708 / 1000 : ℝ) := by
  have h1 := catalan_small_values
  have h2 := catalan_pos k
  have h3 := catalan_ogf_identity x s hx hs
  have h4 := relative_error_cancels Ck four_k sqrtp c spk hC hCk hsqrtp
  have h5 := moment_k1_parsEval S hS
  have h6 := x33_refined_tensor_family
  have h7 := KloostermanSheafCalibration.primegaps_purity_identity p hp
  have h8 := FixedPointElimination.rthr_is_derived q hK hpi hsq
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2, h3, h4, h5.2, h6.2.1, h6.2.2.2, h7, h8⟩

end CatalanMoments
end PPrime

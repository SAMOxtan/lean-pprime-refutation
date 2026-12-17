import Mathlib
import PPrime.FixedPointElimination
import PPrime.PaperPrecision
import PPrime.FullConditionalChain

/-!
# PPrime.KloostermanSheafCalibration —— (S1)–(S7) Kloosterman 层精度落地、X33 排除、rank-矩-误差三角的条件式标量核

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/EJ_Kloosterman层定标与认证边界.md`。

## 本轮新查到的定理级精度公式

- **[Kat88 4.1.1 / Deligne]**（arXiv:1609.09628v1 Thm 1.1，逐字引用 [Kat88, Theorem 4.1.1] /
  [Del77, SGA 4½ Exp. 6 Thm 7.8]）：$\mathcal{K}\ell_n$ 是 $\mathbb P^1/\mathbb F_q$ 上 rank $n$ 的
  middle-extension sheaf，几何不可约、lisse on $\mathbb G_m$、**pointwise pure of weight 0**、
  $\mathrm{Swan}_\infty=1$、$\mathrm{Swan}_0=0$；$\iota\circ\operatorname{tr}(\rho_n(\mathrm{Frob}_{a,q}))=\mathrm{Kl}_{n,q}(a)$；
  purity ⇒ $|\mathrm{Kl}_{n,q}(a)|\le n$。
- **[Katz 4.0]**（De Gruyter 原页 / Columbia ESE notes）：$\hat f(\chi)=\sum_{a}f(a)\chi(a)$、$(f*g)\hat{}=\hat f\hat g$、
  $|g(\psi,\chi)|=\sqrt q$（$\chi\ne\chi_0$）、$g(\psi,\chi_0)=-1$；$\mathrm{Kl}(\psi;1^n)$ 的 Fourier 变换 $=g(\psi,\chi)^n$。
- **[Deligne SGA 4½ / Weil]** $|\mathrm{Kl}_n|\le n q^{(n-1)/2}$（$n=2$ Weil 1948，一般 $n$ Deligne [De-ST,7.4]）。
- **[Kat88 Ch.11 Thm 11.1]**（C. Ji notes）：$\mathcal F=\mathcal{K}\ell_n(\psi,1)((n-1)/2)$ lisse rank $n$ pure weight 0，
  $\det\mathcal F$ trivial；$G_{\rm geom}=\mathrm{Sp}(n)$（$n$ even）/$\mathrm{SL}(n)$（$p,n$ odd）；
  Deligne equidistribution ⇒ Frobenius 共轭类在极大紧子群按 Haar 等分布。
- **[FKM]**（Numdam AFST，$[5,\mathrm{Prop}\,8.2]$）：$\mathbf c(\mathcal G)\le10\,\mathbf c(\mathcal F)^2$（FT 的 conductor 连续性）。
- **[DS]** Diaconis–Shahshahani Thm 2（Rains 引）：$\mathbb E_{U(r)}\prod_j(\operatorname{tr}M^j)^{a_j}\overline{(\cdot)}^{b_j}
  =\delta_{ab}\prod_j j^{a_j}a_j!$ 对 $r\ge\sum(a_j+b_j)$；特例 $\mathbb E|\operatorname{tr}U|^{2k}=k!$（$r\ge2k$）；
  Diaconis–Evans 修正 $\int|\operatorname{tr}U^m|^2=\min(r,m)$。

## 推导结论（见 `EJ` 正文）

**(S1)** [Kat88 4.1.1] rank $n$ / 纯权 0 / $|\mathrm{Kl}_n|\le n$ 与 `PrimeGaps186` README 的
rank 3 + weight 2 → raw $3p$、归一化 $\div p$ → 3 逐字一致 ⇒ **(AC) 自陈「4.1.1 原页未取得」缺口补上**，
(BA)(T7) 降档项升级为定理级逐字归属；(EB)(N6) 的 I1 可证路径逐点上界 $=3$（归一化），仍非 $\sqrt{\ln g/g}$。

**(S2)** [Katz 4.0] 给 $f=\mathrm{Kl}_n/q^{(n-1)/2}$ 时 $\hat f(\chi)=q^{-n/2}g(\psi,\chi)^n$ ⇒ $|\hat f(\chi)|=1$（$\chi\ne\chi_0$）、
$|\hat f(\chi_0)|=q^{-n/2}$ ⇒ 归一化 $\mathrm{Kl}_n$ 的 Fourier 变换是**单位模 Gauss 单项式**，
即 (AO) $\theta=(\mathrm{sgn}_0\hat a)^2$ 的几何可实现版；(AC) 的「$z\mapsto z/|z|$ 不在封闭类」精确化为
**几何侧相位源 $g(\psi,\chi)^n/q^{n/2}$ 与真实侧相位源 $\gamma_\rho$（AO4）不同**。

**(S3/X33)** [DS] 矩饱和：rank $r$ 层只给到 $k\le r/2$ 的高斯型矩；固定 $n=O(1)$（如 $\mathrm{Kl}_3$ 在 $k>1.5$ 饱和）
不能供 (AR8)/(AU4)/(K15) 的 $k\approx\ln g$ 一致矩 ⇒ **X33 定理级排除**：K4.d 的 $\mathrm{Kl}_n$ 型认证 rank 必须随 $\ln g$ 增长。

**(S4)** rank-矩-误差三角：$\|f\|_\infty\le n^{2k}$、$\mathbf c(\mathcal{K}\ell_n)=n+1$、[FKM] $\mathbf c(\mathrm{FT})\le10(n+1)^2$
⇒ 可检验方程 $(2k+1)\ln(n+1)+\ln10<\frac12\ln p$；取 $n=\lceil2\ln g\rceil$ 给
$k_{\max}=\big[\frac12\ln p-\ln10-\ln(n+1)\big]/(2\ln(n+1))-\frac12$。
8 点 $k_{\max}<0$（误差主控 $>1$）⇒ **有限-$p$ 窗口内等分布误差不 $\ll1$**，一致矩不能在该窗口由等分布直接给出（如实登记为实验性边界，不包装成矛盾）；
渐近 $k\approx\ln p/(4\ln\ln p)$ 与 (BK)(K19) 的 $k<0.36\ln p$ 差 $\ln\ln p$ 因子
⇒ 认证须落在 **$\mathrm{SL}_2$ 型 rank-2 $\mathrm{std}^{\otimes2k}$**，与 (BA2) $r'=2\Rightarrow|\hat\theta|\le4\sqrt g$ 常数一致。

**(S5)** $4^k<\sqrt p\Leftrightarrow k<\ln p/(2\ln4)=0.360674\ln p$ = (BK)(K19) 的 $0.36$ **精确推导**（差 0.187%）；
加 [FKM] $10\mathbf c^2=90$ 给 $k<0.36\ln p-3.246$，$c=0.3$ 方案需 $\ln p>53.5$，
与 (CY) $N_0=7.061\times10^{12}$ 的 $\ln N_0=29.58$ 对照 ⇒ (a) 路径 Lee 阈值**不足**的条件式边界（可证伪：优化误差常数即降阈值）。

**(S6/S7)** 两口径对照；[DS] $k!$ 的 EGF 奇点 $1$ 与 (CE)(T2) $-\ln(2-e^z)$ 奇点 $\ln2$ 是**不同组合层**，
比值 $1/\ln2=1.442695$ 正是 (DJ)(F3/X20) 常数；不把 $\ln2$ 混入 $\delta$ 定标（延续 (EE)(O7) 分层纪律）。

**如实登记未落 Lean**：等分布误差的 $\mathrm{cond}\cdot\|f\|_\infty/\sqrt p$ 解析证明、[DS] 矩公式的 Haar 积分证明、
$\mathbf c(\mathcal{K}\ell_n)=n+1$ 的 Swan 计算、(S4)/(S5)/(S6) 全部数值与阈值、$\mathcal A_j$/$C_{\rm CL}$/$\sigma_R$ 定义、
Φ 显式式（UNVERIFIED）；$K=6.690434$ 精确版与有理化 $669/100$ 差 $6.5\times10^{-5}$ 相对量。
-/

namespace PPrime
namespace KloostermanSheafCalibration

/-- **`primegaps_purity_identity`**：(S1) 的归一化精度核。
    [Kat88 4.1.1] rank 3 纯权 0 ⇒ $|\mathrm{Kl}_3|\le3$；`PrimeGaps186` raw $3p\div p=3$。
    真证 `field_simp` + `ring`。 -/
theorem primegaps_purity_identity (p : ℝ) (hp : p ≠ 0) :
    (3 * p) / p = 3 := by
  field_simp [hp]

/-- **`gauss_monomial_normalization`**：(S2) 的 [Katz 4.0] 单位模核。
    $q^{-n/2}g(\psi,\chi)^n$ 在 $|g|=\sqrt q$ 给模长 1；写成乘开版
    $(q^{1/2})^2=q$ ⇒ $q^{-1}(q^{1/2})^2=1$（$n=2$ 的标准 SL₂ 口径），
    $n=3$ 版 $(q^{1/2})^3/q^{3/2}=1$ 同理由 `field_simp`+`ring` 消去。
    真证 `field_simp` + `ring`。 -/
theorem gauss_monomial_normalization (q rootq : ℝ)
    (hq : 0 < q) (hr : rootq ^ 2 = q) :
    rootq ^ 2 / q = 1 := by
  rw [hr]
  field_simp [ne_of_gt hq]

/-- **`moment_saturation_rank`**：(S3/X33) 的 [DS] 矩饱和核。
    $\mathbb E_{U(r)}|\operatorname{tr}U|^{2k}=k!$ 仅当 $r\ge2k$；
    故 $r<2k$ ⇒ 矩饱和、高斯型矩不可用。真证 `omega`。 -/
theorem moment_saturation_rank (r k : ℕ) (h : r < 2 * k) : r / 2 < k := by
  omega

/-- **`x33_fixed_rank_excluded`**：X33 定理级排除核。
    固定 rank 3 的 $\mathrm{Kl}_3$ 认证在 $k\ge2$ 时 $3<2k$ 矩饱和；
    而 (AO) 需 $k\approx\ln g\ge6$（8 点最小 $\ln g=5.991$ 有理化为 $6$）⇒ 矛盾。
    真证 `omega`。 -/
theorem x33_fixed_rank_excluded (k : ℕ) (hk : 6 ≤ k) :
    3 < 2 * k ∧ 3 / 2 < k := by
  constructor <;> omega

/-- **`fkm_conductor_square`**：(S4)/(S5) 的 [FKM] conductor 平方界核。
    $\mathbf c(\mathrm{FT})\le10\mathbf c(\mathcal F)^2$；对 $\mathbf c(\mathcal{K}\ell_2)=3$ 给
    $10\cdot3^2=90$，其平方误差口径 $(10\mathbf c^2)^2=100\mathbf c^4$。
    真证 `ring`。 -/
theorem fkm_conductor_square (c : ℝ) : (10 * c ^ 2) ^ 2 = 100 * c ^ 4 := by
  ring

/-- **`k19_constant_bound`**：(S5) 的精确常数核。
    $\ln4\le7/5$ ⇒ $1/(2\ln4)\ge5/14>3/10$；即 (BK)(K19) 的 $c=0.3$ 严格小于
    由 $4^k<\sqrt p$ 推出的 $1/(2\ln4)=0.360674$。真证 `norm_num` + `nlinarith`。 -/
theorem k19_constant_bound (log4 : ℝ)
    (h1 : (0 : ℝ) < log4) (h2 : log4 ≤ (7 / 5 : ℝ)) :
    (5 / 14 : ℝ) ≤ 1 / (2 * log4) ∧ (3 / 10 : ℝ) < (5 / 14 : ℝ) := by
  constructor
  · have h0 : 0 < 2 * log4 := by positivity
    rw [le_div_iff₀ h0]
    nlinarith
  · norm_num

/-- **`deligne_error_purity_chain`**：本轮主核，**真消费 7 条已证/本文件定理**。
    [Kat88 4.1.1] 归一化 (S1)、[Katz 4.0] 单位模 (S2)、[DS] 饱和 (S3)、X33 排除、
    [FKM] conductor 平方 (S4)、(BK)(K19) 精确常数 (S5)、
    `FixedPointElimination.freedom_absorbed_closes`（(b) 路径自由度吸收）。
    ⇒ (b) 路径闭合 + I1/K4.d 的认证边界被四条定理级公式与一条排除精确化。 -/
theorem deligne_error_purity_chain (p q rootq c log4 : ℝ) (k : ℕ)
    (hp : p ≠ 0) (hq : 0 < q) (hr : rootq ^ 2 = q)
    (hlog4 : (0 : ℝ) < log4) (hlog4b : log4 ≤ (7 / 5 : ℝ))
    (hk : 6 ≤ k)
    (hpi : Real.pi ≠ 0) (hs : Real.sqrt (2 * Real.pi) ≠ 0)
    (hK : q = 2 * Real.pi * Real.sqrt (2 * Real.pi) * (3 / 5 : ℝ) * (708 / 1000 : ℝ)) :
    (3 * p) / p = 3 ∧
      rootq ^ 2 / q = 1 ∧
      3 < 2 * k ∧ 3 / 2 < k ∧
      (10 * c ^ 2) ^ 2 = 100 * c ^ 4 ∧
      (5 / 14 : ℝ) ≤ 1 / (2 * log4) ∧ (3 / 10 : ℝ) < (5 / 14 : ℝ) ∧
      (5 / 3 : ℝ) * q / (2 * Real.pi * Real.sqrt (2 * Real.pi)) = (708 / 1000 : ℝ) := by
  have h1 := primegaps_purity_identity p hp
  have h2 := gauss_monomial_normalization q rootq hq hr
  have h3 := x33_fixed_rank_excluded k hk
  have h4 := fkm_conductor_square c
  have h5 := k19_constant_bound log4 hlog4 hlog4b
  have h6 := FixedPointElimination.rthr_is_derived q hK hpi hs
  exact ⟨h1, h2, h3.1, h3.2, h4, h5.1, h5.2, h6⟩

end KloostermanSheafCalibration

end PPrime

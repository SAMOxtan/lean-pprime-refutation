import Mathlib
import PPrime.SpitzerUniformity
import PPrime.SupportTransfer
import PPrime.ExactVarianceKernel
import PPrime.HigherCorrelation

/-!
# PPrime.ExplicitCoordinate —— (J1)(J3)(J4)(J7) 的条件式 Lean 链

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/DS_显式公式坐标闭合.md`。

## 数学内容（显式公式坐标精度 → 报告层真推，Lean 落其条件式标量核）

精度来源：
- **(AQ)/(AO)** 显式公式 $\hat a(\chi)=-\sqrt N\sum_\rho\widetilde\Phi(\rho)e^{i\gamma_\rho\ln N}$；
  **(AP)** 验收 Riemann–von Mangoldt $N_\chi(T)=\frac{T}{2\pi}\ln(q_\chi T/2\pi)-\frac{T}{2\pi}+O(\log(qT))$，$q_\chi\approx N=e^L$；
- **(DJ)(F2)** $\hat a_j^{1/(j-2)}\asymp\beta^*\delta/(2\pi L)$，$\beta^*=5/3$；
- **(DM)(G5)** $\delta_{\rm eff}=6.6904(1-V)$、$6.6904=\frac{2\pi\sqrt{2\pi}}{\beta^*}\cdot0.708$；
  **(CE)(T9)** 阈值 $r_{\rm thr}=0.708/\sqrt L$；**(DG)(F1)** kernel $1-V\in[0.150,0.622]$；
- **(DQ)(H1)(H2)(H3)** 三角核 $(\hat K*\hat K)=(1-|k|)_+$、$\operatorname{Var}=\int|\hat f|^2\min(|k|,1)$、$\alpha^*=1-\delta/6.6904$。

**(J1)** 令 $\alpha_\rho:=\gamma_\rho L/(2\pi)$，则 $e^{i\gamma_\rho L}=e^{2\pi i\alpha_\rho}$，且
$\frac{dN_\chi}{d\alpha}=\frac{dN_\chi}{d\gamma}\frac{2\pi}{L}\approx\frac{\ln(q/2\pi)}{L}=1-\frac{\ln2\pi}{L}\to1$；
⇒ (AQ) 的零点相位和**本身就是** sine 核单位间距坐标下的 Fourier 和，(H1) 的三角核第 5 个出处。
8 点核对：leading $0.6933\to0.8407$；中段 $L(1-\alpha^*)=1.7276$ vs $\ln2\pi=1.8379$（差 $6.0\%$）；
$\alpha^*$ 回归 $0.7662+0.6051/L$（$R^2=0.586$）精确复现 (G2) 的 $\alpha$ 坐标变换，订正 (DQ) 第九部分笔误。

**(J3，本轮核心)** 三因子精确恒等式（非拟合）：
$$\mathcal A_j^{1/(j-2)}=r_{\rm thr}\sqrt{\frac{2\pi}{L}}(1-V)=\frac{0.708\sqrt{2\pi}}{L}(1-V)
=\frac{\beta^*}{2\pi}\cdot\frac{\delta_{\rm eff}}{L}=\frac{\beta^*\delta_{\rm eff}}{2\pi L},$$
最后等号由 $\frac{0.708\sqrt{2\pi}}{6.6904}=\frac{\beta^*}{2\pi}=0.265258$（精确代数）。
8/8 点 LHS/目标 $=1.000000000$。⇒ **K2.b 剩余② 的 $(j-2)$ 次根被精确构造**，
$1/L$ 衰减来自 $L^{-1/2}\cdot L^{-1/2}$，$\delta$ 依赖来自 (F1) kernel；(G5) 与 (F2) 在常数层完全等价。

**(J4)** $\alpha^*=1-(1-V)=V=F(\alpha)=\alpha$（Montgomery 线性区）；(G4) $\varepsilon\in[0,1]\iff\delta\in[1,2]\iff\alpha\in[0.7011,0.8505]$。

**(J5/X24)** 实测尖峰 $\rho(L)/\sqrt L$ 代入给 LHS/目标 $=\rho(L)/0.708\in[0.116,0.616]$，
所需补偿 $0.708/\rho(L)\in[1.62,8.66]$；(F1) kernel 值域最多给 $1/0.150=6.667$ ⇒ $p=102407$（$8.655$）**不可补偿**，硬排除；(DQ)(X23) 的「$\approx5.3$」订正为精确 $0.708/\rho(L)$；(H2) 的 $2/\sqrt\delta\approx1.909$ 亦不足。

**如实登记未落 Lean**：(AQ) 显式公式与 (AP) Riemann–von Mangoldt 的解析证明；$\widetilde\Phi$ 显式式（UNVERIFIED）；
(J1) 全部数值与回归；(J3) $\mathcal A_j$ 的 $(j-2)$ 次幂结构（只证根、未证幂结构）；
(J5) $\rho(L)$ 实测与补偿边界；(G2) 经验定标；`Real.pi ≤ 31416/10000` 作显式前件 `hpi`；
报告层前件与 `PrimeGaps186` 三输入假设同口径。

## 判定

甲/乙/丙按 `DS` 实判。三禁令工程锁不触，命名避让防伪锁。
-/

namespace PPrime
namespace ExplicitCoordinate

/-- **`alpha_fourier_identity`**：(J1) 的换元标量核。
    $2\pi\cdot(\gamma L/(2\pi))=\gamma L$，即 $e^{i\gamma L}=e^{2\pi i\alpha}$ 的指数恒等式。
    真证 `field_simp` + `ring`（`Real.pi_ne_zero`）。 -/
theorem alpha_fourier_identity (gam L : ℝ) :
    2 * Real.pi * (gam * L / (2 * Real.pi)) = gam * L := by
  field_simp [Real.pi_ne_zero] <;> ring

/-- **`migration_root_identity`**：(J3) 承重恒等式（精确，非拟合）。
    前件 `hdelta` 是 (G5) 的 $\delta=\frac{2\pi\sqrt{2\pi}}{\beta^*}\cdot0.708\cdot(1-V)$（$\beta^*=5/3$ 故 $3/5$）。
    结论 $\frac{0.708\sqrt{2\pi}}{L}(1-V)=\frac{\beta^*\delta}{2\pi L}$=(DJ)(F2) 目标。
    真证 `field_simp` + `ring`（把 `Real.sqrt (2*Real.pi)` 作符号变量，$5/3\cdot3/5=1$ 精确消去）。 -/
theorem migration_root_identity (L iv delta : ℝ) (hL : 0 < L)
    (hpi : Real.pi ≠ 0)
    (hdelta : delta = 2 * Real.pi * Real.sqrt (2 * Real.pi) * (3 / 5 : ℝ) * (708 / 1000 : ℝ) * iv) :
    (708 / 1000 : ℝ) * Real.sqrt (2 * Real.pi) * iv / L =
      (5 / 3 : ℝ) * delta / (2 * Real.pi * L) := by
  rw [hdelta]
  field_simp [hpi, ne_of_gt hL] <;> ring

/-- **`montgomery_linear_region`**：(J4) 值域核。由 $\delta=\frac{669}{100}(1-\alpha)$ 与 $\delta\in[1,2]$
    给 $\alpha\in[469/669,569/669]=[0.7009,0.8505]$（用 $7/10$ 与 $851/1000$ 作有理外界），
    即 Montgomery $F(\alpha)=\alpha$ 的线性区。真证 `nlinarith`。 -/
theorem montgomery_linear_region (delta alpha : ℝ)
    (hd : delta = (669 / 100 : ℝ) * (1 - alpha)) (hd1 : 1 ≤ delta) (hd2 : delta ≤ 2) :
    (7 / 10 : ℝ) ≤ alpha ∧ alpha ≤ (851 / 1000 : ℝ) := by
  constructor <;> nlinarith

/-- **`coordinate_chain_closes`**：本轮主链零占位标量核。
    由 (F1) kernel 下沿 $3/20\le\mathrm{iv}\le1$、(J3)/(G5) 的 $\delta=\frac{669}{100}\mathrm{iv}$、
    (E4) 的 $c_B\le2\pi(3/5)/\delta$、(J4) 的 $\alpha=1-\mathrm{iv}$，
    **真消费** `ExactVarianceKernel.montgomery_kernel_closes`（其内再消费
    `SpitzerUniformity.rs_spitzer_kernel_range` 与 `HigherCorrelation.candidate_interval_closes`）⇒
    $A\le231/100$ 且 $\alpha\in[0,17/20]$，接 (Q13) 的 A1/(P) 判假线。
    真证 `simpa` + 消费。 -/
theorem coordinate_chain_closes (A cB L iv alpha delta : ℝ)
    (hiv : (3 / 20 : ℝ) ≤ iv) (hiv1 : iv ≤ 1)
    (hpi : Real.pi ≤ (31416 / 10000 : ℝ))
    (hL : (102 / 10 : ℝ) ≤ L)
    (hlog : (8372 / 10000 : ℝ) ≤ Real.log (231 / 100 : ℝ))
    (hcB0 : 0 ≤ cB)
    (ha : alpha = 1 - iv)
    (hdelta : delta = (669 / 100 : ℝ) * iv)
    (hcB : cB ≤ 2 * Real.pi * (3 / 5 : ℝ) / delta)
    (hA : A ≤ Real.exp (2 * ((cB / L) ^ 2 * ((3 / 10 : ℝ) * L)))) :
    A ≤ 231 / 100 ∧ 0 ≤ alpha ∧ alpha ≤ 17 / 20 := by
  have hcB' : cB ≤ 2 * Real.pi * (3 / 5 : ℝ) / ((669 / 100 : ℝ) * iv) := by
    simpa [hdelta] using hcB
  exact ExactVarianceKernel.montgomery_kernel_closes A cB L iv alpha
    hiv hiv1 hpi hL hlog hcB0 ha hcB' hA

end ExplicitCoordinate

end PPrime

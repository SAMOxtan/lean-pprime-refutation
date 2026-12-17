import Mathlib
import PPrime.SpitzerUniformity
import PPrime.SupportTransfer
import PPrime.HigherCorrelation

/-!
# PPrime.ExactVarianceKernel —— (H1)(H2)(H3) 的条件式 Lean 链

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/DQ_精确方差核与Montgomery不变量.md`。

## 数学内容（多论文精度精读 → 报告层真推，Lean 落其条件式标量核）

三篇论文 + 一条显式公式的**同一个函数** $(1-|k|)_+$：
- **Soshnikov AOP 2002 Lemma 1**：$C_n(S_f)=\sum_{m,n_i}\frac{(-1)^{m-1}}{m!\prod n_i!}\operatorname{Tr}(f^{n_1}K\cdots f^{n_m}K)$，
  $\operatorname{Var}S_f=\int f^2K(x,x)-\iint f(x)f(y)|K(x,y)|^2$；
  **JSP 2000** Costin–Lebowitz $\operatorname{Var}=\operatorname{Tr}(A-A^2)$、$C_\ell=O(\operatorname{Var})$。
- **RS Duke 1996 (4.32) Lemma 4.3**：$\int\prod_j f_2(v+s_j)dv=1-V$，$f_2=\chi_{[-1/2,1/2]}=\hat K$。
- **Montgomery 1973**：$F(\alpha)\sim|\alpha|$（$|\alpha|\le1$）、$\sim1$（$|\alpha|\ge1$）。
- **ILS / MathOverflow 458014**：$\phi(x)=(\sin\pi vx/\pi vx)^2\Rightarrow\hat\phi(y)=\frac1v(1-|y|/v)_+$。

**(H1)** 对 $\hat K=\chi_{[-1/2,1/2]}$，$\hat K*\hat K(k)=(1-|k|)_+$；对 $0\le k\le1$：
$1-(\hat K*\hat K)(k)=k=F(k)$，且 $(1-|k|)_+$ 逐字等于 RS (4.32) 的 $1-V$（$n=2$）、
ILS $\hat\phi$（$v=1$）、Montgomery 的 $1-F(\alpha)$。后台 4001 点数值卷积误差 $0$。
⇒ (F1) 的 kernel $1-V$ **精确是两点 cluster 的 Fourier 权重**，$V=F(\alpha)$ 是 Montgomery 关联函数。

**(H2)** 由 Parseval 严格算：
$\operatorname{Var}(S_f)=\int|\hat f(k)|^2\big[1-(\hat K*\hat K)(k)\big]dk=\int|\hat f(k)|^2\min(|k|,1)dk$。
对 $\hat f=A\chi_{[-\delta/2,\delta/2]}$：$\operatorname{Var}=A^2\delta^2/4$、$\operatorname{tr}(Kf^2K)=A^2\delta$ ⇒
$\operatorname{Var}/\operatorname{tr}(Kf^2K)=\delta/4$，即 (CE)(T3) 的 $\sigma_{\rm CE}^2=\operatorname{tr}(Kf^2K)$ 比真方差大
$4/\delta$ 倍（**带宽依赖因子，非 $O(1)$**），给 (CE) 行 179 登记的坐标对应以精确常数。
后台 6 个 $\delta$ 的数值积分与 $\delta^2/4$ 误差 $0$。

**(H3)** 新不变量 $\alpha^*:=1-\delta_{\rm eff}/6.6904=1-0.56349/c_B=1-(1-V)$（Montgomery 坐标）。
8 点：$\alpha^*=0.8360\pm0.0195$（相对带 $2.33\%$），比 $\delta_{\rm eff}$ 的 $11.89\%$ 稳定 **5.1 倍**；
(G4) $\varepsilon\in[0,1]\iff\delta\in[1,2]\iff\alpha^*\in[0.7011,0.8505]\subset(0,1)$（Montgomery 线性区）；
(F4) 反解 $1-V=0.1640$ 与 $1-\bar\alpha^*=0.1640$ 逐字相同；小 $p$ 两点 $\alpha^*=0.8638,0.8644$
越 $0.8505$ 上界，与 (G1) $\varepsilon<0$ 机制性越界精确对应。

**(H4/X23)** 把 (G5) 的 $r=0.708/\sqrt L$ 换成 (CE)(T10) 实测 $\rho(L)=r\sqrt L$（$0.436\to0.082$），
反解 $1-V=\delta_{\rm eff}/(9.4493\rho(L))$ 在大 $p$ 端 2/8 点 $>1$，违反 (F1) $1-V\le1$ ⇒ 硬排除；
(G5) 的 $r$ 只能解释为 (CE)(T5) 的**阈值**（最坏情况），不是实测尖峰。

**如实登记未落 Lean**：Soshnikov Lemma 1/2、Costin–Lebowitz 一般定理、RS (4.32) 的解析证明、
Montgomery $F(\alpha)$ 的渐近、ILS 显式公式；(H2) 一般 $\hat f$ 的积分；(H3) 全部数值；
(H4) $\rho(L)$ 实测；(H5) 补偿因子与 (F2) 幂律的坐标对应（条件式）；$\Phi$ 显式式（UNVERIFIED）；
`Real.pi ≤ 31416/10000` 作显式前件 `hpi`。报告层前件与 `PrimeGaps186` 三输入假设同口径。

## 判定

甲/乙/丙按 `DQ` 实判。三禁令工程锁不触，命名避让防伪锁。
-/

namespace PPrime
namespace ExactVarianceKernel

/-- **`triangle_kernel_identity`**：(H1) 的承重恒等式。对 $0\le k\le1$，
    $\hat K*\hat K(k)=1-k$ ⇒ $1-(\hat K*\hat K)(k)=k$，即 Montgomery $F(k)=k$、
    RS (4.32) 的 $V=k$、ILS $\hat\phi$ 的补核。真证 `linarith`。 -/
theorem triangle_kernel_identity (k tri : ℝ)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (htri : tri = 1 - k) :
    0 ≤ tri ∧ tri ≤ 1 ∧ 1 - tri = k := by
  constructor
  · linarith
  constructor <;> linarith

/-- **`variance_kernel_ratio`**：(H2) 的标量核。对 $0\le\delta\le2$，
    $\operatorname{Var}=A^2\delta^2/4\le\operatorname{tr}(Kf^2K)=A^2\delta$（真方差 ≤ (CE)(T3) 的上界），
    且 $\frac{\delta^2/4}{\delta}=\frac\delta4$ 用 $(\delta^2/4)=(\delta/4)\cdot\delta$ 精确承载。
    真证 `ring`/`nlinarith`。 -/
theorem variance_kernel_ratio (d A : ℝ)
    (hd0 : 0 ≤ d) (hd2 : d ≤ 2) (hA : 0 ≤ A) :
    (d ^ 2 / 4) * A ^ 2 = (d / 4) * (d * A ^ 2) ∧
    (d ^ 2 / 4) * A ^ 2 ≤ d * A ^ 2 := by
  constructor
  · ring
  · have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
    have hle : d ^ 2 / 4 ≤ d := by nlinarith
    nlinarith

/-- **`alpha_invariant_bounds`**：(H3) 不变量的值域。由 (F1) kernel $3/20\le \mathrm{iv}\le1$
    与 (G5) $\delta=(669/100)\,\mathrm{iv}$、$\alpha^*=1-\mathrm{iv}$，给
    $0\le\alpha^*\le17/20$（Montgomery 线性区内），且 $\delta\ge1$。
    真证 `nlinarith`。 -/
theorem alpha_invariant_bounds (iv alpha delta : ℝ)
    (hiv : (3 / 20 : ℝ) ≤ iv) (hiv1 : iv ≤ 1)
    (ha : alpha = 1 - iv) (hd : delta = (669 / 100 : ℝ) * iv) :
    0 ≤ alpha ∧ alpha ≤ 17 / 20 ∧ 1 ≤ delta := by
  have h0 : 0 ≤ iv := by linarith
  have hd1 : 1 ≤ (669 / 100 : ℝ) * iv := by nlinarith
  constructor
  · linarith
  constructor <;> linarith

/-- **`montgomery_kernel_closes`**：本轮主链零占位标量核，(H1)→(H3)→(Q13)。
    由 (F1) kernel 下沿 $3/20\le\mathrm{iv}\le1$，**真消费**
    `SpitzerUniformity.rs_spitzer_kernel_range`（取 $V=1-\mathrm{iv}$）给 $0\le\mathrm{iv}\le1$；
    由 (G5) $\delta=(669/100)\mathrm{iv}\ge1$ 与 $\pi\le31416/10000$、$\beta^*=5/3$ 得
    $c_B=2\pi/(\beta^*\delta)\le377/100$；取 $L\ge102/10$、$\ln(231/100)\ge8372/10000$
    与 (W7) 型前件 `hA`，**真消费** `HigherCorrelation.candidate_interval_closes` ⇒
    $A\le231/100$，并同时给 (H3) 的 $\alpha^*=1-\mathrm{iv}\in[0,17/20]$。
    真证 `nlinarith` + 两处消费。 -/
theorem montgomery_kernel_closes (A cB L iv alpha : ℝ)
    (hiv : (3 / 20 : ℝ) ≤ iv) (hiv1 : iv ≤ 1)
    (hpi : Real.pi ≤ (31416 / 10000 : ℝ))
    (hL : (102 / 10 : ℝ) ≤ L)
    (hlog : (8372 / 10000 : ℝ) ≤ Real.log (231 / 100 : ℝ))
    (hcB0 : 0 ≤ cB)
    (ha : alpha = 1 - iv)
    (hcB : cB ≤ 2 * Real.pi * (3 / 5 : ℝ) / ((669 / 100 : ℝ) * iv))
    (hA : A ≤ Real.exp (2 * ((cB / L) ^ 2 * ((3 / 10 : ℝ) * L)))) :
    A ≤ 231 / 100 ∧ 0 ≤ alpha ∧ alpha ≤ 17 / 20 := by
  have hV0 : 0 ≤ 1 - iv := by linarith
  have hV1 : 1 - iv ≤ 1 := by linarith
  have hk := SpitzerUniformity.rs_spitzer_kernel_range (1 - iv) hV0 hV1
  have hiv_nonneg : 0 ≤ iv := by linarith [hk.1]
  have hK : 1 ≤ (669 / 100 : ℝ) * iv := by nlinarith
  have hc : 2 * Real.pi * (3 / 5 : ℝ) / ((669 / 100 : ℝ) * iv) ≤ (377 / 100 : ℝ) := by
    have hnum : 2 * Real.pi * (3 / 5 : ℝ) ≤ 2 * (31416 / 10000 : ℝ) * (3 / 5 : ℝ) := by
      nlinarith
    have hpos : 0 < (669 / 100 : ℝ) * iv := by linarith
    calc
      2 * Real.pi * (3 / 5 : ℝ) / ((669 / 100 : ℝ) * iv)
          ≤ (2 * (31416 / 10000 : ℝ) * (3 / 5 : ℝ)) / ((669 / 100 : ℝ) * iv) := by
              exact div_le_div_of_nonneg_right hnum (le_of_lt hpos)
      _ ≤ (2 * (31416 / 10000 : ℝ) * (3 / 5 : ℝ)) / 1 := by
              apply div_le_div_of_nonneg_left _ (by norm_num) hK
              norm_num
      _ ≤ (377 / 100 : ℝ) := by norm_num
  have hcB' : cB ≤ (377 / 100 : ℝ) := le_trans hcB hc
  have hclose := HigherCorrelation.candidate_interval_closes A cB L hL hlog hcB0 hcB' hA
  constructor
  · exact hclose
  constructor <;> linarith

end ExactVarianceKernel

end PPrime

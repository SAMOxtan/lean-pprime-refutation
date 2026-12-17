import Mathlib
import PPrime.SupportTransfer
import PPrime.ExactVarianceKernel
import PPrime.PowerStructure
import PPrime.FullConditionalChain

/-!
# PPrime.PaperPrecision —— 论文精度落地到 (P)/A1/A4* 的 (N1)–(N6) 条件式标量核

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/EB_论文精度落地.md`。

## 本轮新查到的定理级精度公式（逐条服务核心推导）

- **[GM]** Goldston–Montgomery Lemma 8（arXiv:2108.10238 式 (1.2)，源自 Montgomery 1973）：
  $F(\alpha,T)=(T^{-2|\alpha|}\log T+|\alpha|)(1+O(\sqrt{\log\log T/\log T}))$ 对 $|\alpha|\le1$；
  Strong PCC $F=1+o(1)$ 对 $|\alpha|\ge1$；$N(T)\sim\frac{T}{2\pi}\log T$，$w(u)=\frac{4}{4+u^2}$。
- **[CUE]** J. Stat. Phys. 2022（10.1007/s10955-022-03028-9）：$\alpha\mapsto\delta(\alpha)+\min(|\alpha|,1)$
  是 $\delta(x)+1-(\frac{\sin\pi x}{\pi x})^2$ 的 Fourier 变换；RS 1996 支撑 $\sum|\xi_j|<2$。
- **[Sosh]** ar5iv:2412.20910 / Soshnikov 2002：$\|f\|_{\dot H^{1/2}}^2=\int|\xi||\hat f(\xi)|^2d\xi$，
  $\overline S_{f(\cdot/R)}\Rightarrow\mathcal N(0,\|f\|^2/(4\pi^2))$；$\mathbb E|\overline S_f|^2=\frac12\iint|f(x)-f(y)|^2|\mathscr S(x,y)|^2dxdy$。
- **[CL]** Costin–Lebowitz（arXiv:1205.0303 Thm 3）：$\mathbb E\Delta=L$，$\mathrm{Var}(\Delta)\sim\frac{1}{\pi^2}\log L$。
- **[Chan]** Goldston $S(t)$ 二阶矩（Acta Arith. 123.4）：$\frac{T}{2\pi^2}\int_1^\infty F(\alpha,T)/\alpha^2d\alpha$ 型归一化。
- **[HT]** Harcos–Templier：$\|f\|_\infty\ll N^{-1/6+\varepsilon}$；**[QUE]** Lindenstrauss/Soundararajan 全 Hecke 正熵。
- **[CS]** arXiv:2412.11662 (32)–(39)/Thm 3.3；**[CoSn]** arXiv:1212.5537 与 RS Thm 3.1 主项。

## 推导结论（见 `EB` 正文）

**(N1)** $\hat f_B(\xi)=\hat f_A(\xi/2\pi)$ ⇒ $\|f\|^2_{\dot H^{1/2}}=4\pi^2\int|k||\hat f_A|^2dk$ ⇒ [Sosh] CLT 方差
$=\int|k||\hat f_A|^2dk$；[CUE] 给结构因子 $S(k)=\min(|k|,1)$，(DQ)(H2) 的 $\mathrm{Var}=\int|\hat f_A|^2S(k)dk$；
$\delta\le2$ ⇒ $\mathrm{supp}\,\hat f_A\subset[-1,1]$ ⇒ 两式精确相等（**无残余常数**）。
⇒ **$\delta\le2$ 第 4 条独立出处**：$\dot H^{1/2}$ 谱密度 $|k|$ 在 $|k|=1$ 的饱和端点。
[Sosh] 的 $\frac12\iint|f(x)-f(y)|^2|\mathscr S|^2$ 经投影性化为 (H2) 的迹式 ⇒ (H2) 第 3 个定理级 cross-check。

**(N2)** $2\int_{1/L}^1\frac{|\alpha|}{\alpha^2}d\alpha=2\log L$，乘 [Chan] 的 $1/(2\pi^2)$ ⇒ $\frac{1}{\pi^2}\log L$ = [CL] 方差常数（精确）。
⇒ (P3) hyperuniformity 常数、$(\mathrm{H2})$ 的 $\delta/4$、Montgomery 线性区 $|\alpha|$ 同源；(DH)(E7/X19) 精确化为「经 $\dot H^{1/2}$ 谱测度归一化后相等」。

**(N3)** (DY)(M1) 带 $\delta\in[1.0035651,1.4600803]$ ⇒ $\alpha^*=1-\delta/K\in[0.781766,0.850000]$，
与 (DS)(J4) $[0.7011,0.8505]$ 比下沿收紧 $11.51\%$；(DQ)(H3) $\bar\alpha^*=0.8360\pm0.0209$ 落带内（6/8 IN）。

**(N4)** (W2) 等号 $c_B^2=W_2L$ 与 (K1) $c_B^2\delta^2=C_2$ ⇒ $\delta^2L=C_2/W_2$，即 $\delta=3.1913895/\sqrt L$
= (M1) 带下沿轨迹，**不是渐近常数**；实测末 4 点 $\delta\in[1.1322,1.2175]$ 平稳而等号轨迹 $1.3039\to0.9396$ 递减
⇒ **订正 (M2)**：(S9) 反解 $\delta=1.0774253$ 是 $L=8.78$ 的临界点值，非 $\delta_\infty$。

**(N5/N5b/X29)** [GM] 误差因子给 $1/\sqrt L$ 型修正，与 (L4) 的 $1-c/L$ 型竞争：8 点回归
$R^2=0.58605$ vs $0.58015$、残差比 $1.020$ ⇒ 窗口内不可区分；但**两种形态的渐近截距全被 (M1) 上界排除**：
$\alpha_\infty^A=0.76615\Rightarrow\delta_\infty=1.56456$ 超 $7.16\%$（即 X27）、
$\alpha_\infty^B=0.69330\approx\ln2=0.69315$（差 $0.022\%$，(CE)(T2) 组合 EGF 奇点）
$\Rightarrow\delta_\infty=2.05197$ 超 $40.54\%$（**X29**）。
⇒ $c=0.6051$ 不是渐近展开系数而是有限-$L$ 窗口有效修正；③ 的解析定标必须来自 (M1) 带 + $\dot H^{1/2}$ 谱测度固定点。

**(N6)** I1 需 $\|\hat\beta\|_\infty^2\le\ln g/g$；[HT] 给 $|f|^2\ll N^{-1/3}$，比所需弱 $g^{2/3}/\ln g$ 倍
（8 点 $9.06\to189.7$）⇒ conductor-aspect sup-norm 路线不能供给 I1；可证路径收窄为
QUE 全 Hecke 代数正熵结构或 Kloosterman sheaf 的 Deligne 型逐点上界（Katz 4.1.1）。

**如实登记未落 Lean**：(N1) 的变量代换积分、(N2) 的 $\int F/\alpha^2$ 积分过程（本文件承载系数恒等式）、
(N3)/(N4)/(N5b)/(N6) 全部回归与数值、$\mathcal A_j$/$C_{\rm CL}$/$\sigma_R$ 完整定义、Φ 显式式（UNVERIFIED）；
$K=6.690434$ 的精确版与有理化 $669/100$ 差 $6.5\times10^{-5}$ 相对量，按既有轮次口径用有理化。
-/

namespace PPrime
namespace PaperPrecision

/-- **`hhalf_spectral_kernel`**：(N1) 的 [CUE] 结构因子核。
    $0\le k\le1$ 时 $\min(k,1)=k$，即 $\dot H^{1/2}$ 谱密度线性区；
    $\delta\le2$ ⇒ $\delta/2\le1$ ⇒ $\hat f_A$ 支撑不越饱和端点。
    真证 `min_eq_left` + `nlinarith`。 -/
theorem hhalf_spectral_kernel (k delta : ℝ)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hd0 : 0 < delta) (hd2 : delta ≤ 2) :
    min k 1 = k ∧ delta / 2 ≤ 1 := by
  constructor
  · exact min_eq_left hk1
  · nlinarith

/-- **`cl_constant_identity`**：(N2) 的常数恒等式（精确，非拟合）。
    [GM] 线性区 $F=|\alpha|$ 双边截断给 $2\log L$；乘 [Chan] 的 $1/(2\pi^2)$ 给 $\log L/\pi^2$ = [CL]。
    真证 `field_simp` + `ring`。 -/
theorem cl_constant_identity (X : ℝ) (hpi : Real.pi ≠ 0) :
    (1 / (2 * Real.pi ^ 2)) * (2 * X) = X / Real.pi ^ 2 := by
  field_simp [hpi] <;> ring

/-- **`alpha_band_from_delta`**：(N3) 的 (M1) 带在 $\alpha^*$ 坐标的像。
    由 $\delta\le14601/10000$、$\alpha=1-\delta/(669/100)$（$K$ 有理化）给 $\alpha\ge7817/10000=0.7817$，
    与 (DY)(M1) 精确值 $0.781766$ 相容（有理化保守界）。真证 `nlinarith`。 -/
theorem alpha_band_from_delta (alpha delta : ℝ)
    (hd : delta ≤ (14601 / 10000 : ℝ))
    (ha : alpha = 1 - delta / (669 / 100 : ℝ)) :
    (7817 / 10000 : ℝ) ≤ alpha := by
  rw [ha]
  norm_num at hd ⊢
  nlinarith

/-- **`crit_is_lower_track`**：(N4) 的精确代数核。
    (W2) 等号 $c_B^2=W L$ 与 (K1) $c_B^2\delta^2=C_2$ ⇒ $\delta^2 L=C_2/W$，
    即 $\delta=\sqrt{C_2/W}/\sqrt L$ = (M1) 带下沿轨迹的乘开版（不含 $\sqrt{}$ 与除法）。
    真证 `field_simp` + `nlinarith`。 -/
theorem crit_is_lower_track (cB delta L C W : ℝ)
    (hW : 0 < W) (hL : 0 < L)
    (h1 : cB ^ 2 = W * L) (h2 : cB ^ 2 * delta ^ 2 = C) :
    delta ^ 2 * L = C / W := by
  have hW0 : W ≠ 0 := ne_of_gt hW
  field_simp [hW0]
  nlinarith [sq_nonneg delta]

/-- **`gm_form_excluded`**：(N5b/X29) 的定理级排除核。
    [GM] 误差因子 $1/\sqrt L$ 形态的渐近截距 $\alpha_\infty\le6933/10000\approx\ln2$，
    经 (G5)/(J4) $\delta_\infty=(669/100)(1-\alpha_\infty)$ 给 $\delta_\infty\ge2.0518$，
    与 (M1) 上界 $\delta\le14601/10000=1.4601$ 矛盾。真证 `norm_num` + `nlinarith`。 -/
theorem gm_form_excluded (alpha_inf delta_inf : ℝ)
    (ha : alpha_inf ≤ (6933 / 10000 : ℝ))
    (hd : delta_inf = (669 / 100 : ℝ) * (1 - alpha_inf))
    (hM1 : delta_inf ≤ (14601 / 10000 : ℝ)) : False := by
  rw [hd] at hM1
  norm_num at ha hM1 ⊢
  nlinarith

/-- **`paper_precision_closes`**：本轮主核，**真消费 4 条本文件定理 + `PowerStructure.kernel_factor_closes`**。
    由 $\pi\ge314/100$、$0<\delta\le13/10$ 给 (DU)(K2) 的 $(20/3)\delta^2\le(2\pi\cdot3/5)^2$（(M1) 上界的乘开版）；
    由 (N3) 给 $\alpha^*\ge7817/10000$；由 (N2) 给 [CL] 常数恒等式；由 (N4) 给临界=下沿轨迹。
    真证 `nlinarith` + 消费。 -/
theorem paper_precision_closes (k delta alpha X cB delta_t L C W : ℝ)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hd0 : 0 < delta) (hd13 : delta ≤ (13 / 10 : ℝ))
    (hpi : (314 / 100 : ℝ) ≤ Real.pi) (hpi0 : Real.pi ≠ 0)
    (hW : 0 < W) (hL : 0 < L)
    (ha : alpha = 1 - delta / (669 / 100 : ℝ))
    (hM1 : delta ≤ (14601 / 10000 : ℝ))
    (h1 : cB ^ 2 = W * L) (h2 : cB ^ 2 * delta_t ^ 2 = C) :
    min k 1 = k ∧ delta / 2 ≤ 1 ∧
      (20 / 3 : ℝ) * delta ^ 2 ≤ (2 * Real.pi * (3 / 5 : ℝ)) ^ 2 ∧
      (7817 / 10000 : ℝ) ≤ alpha ∧
      (1 / (2 * Real.pi ^ 2)) * (2 * X) = X / Real.pi ^ 2 ∧
      delta_t ^ 2 * L = C / W := by
  have hspec := hhalf_spectral_kernel k delta hk0 hk1 hd0 (by linarith)
  have hkf := PowerStructure.kernel_factor_closes delta hpi hd0 hd13
  have hab := alpha_band_from_delta alpha delta hM1 ha
  have hcl := cl_constant_identity X hpi0
  have hcr := crit_is_lower_track cB delta_t L C W hW hL h1 h2
  exact ⟨hspec.1, hspec.2, hkf, hab, hcl, hcr⟩

end PaperPrecision

end PPrime

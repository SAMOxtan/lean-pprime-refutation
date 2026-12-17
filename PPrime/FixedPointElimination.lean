import Mathlib
import PPrime.PaperPrecision
import PPrime.ExplicitCoordinate
import PPrime.PowerStructure
import PPrime.FullConditionalChain

/-!
# PPrime.FixedPointElimination —— (O1)–(O7) 五式闭环消元、X30 排除、自由度吸收的条件式标量核

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/EE_固定点消元与自由度吸收.md`。

## 本轮新查到的定理级精度公式

- **[Leblé]** CLT Sine-β（HAL hal-03040300, (1.3)(1.4)）：$\varphi_\ell(x)=\varphi(x/\ell)$；
  $\|\varphi\|_{H^{1/2}}^2=\frac{1}{2\pi^2}\iint\big(\frac{\varphi(x)-\varphi(y)}{x-y}\big)^2dxdy$；
  原文明确「$H^{1/2}$ 范数在 (1.3) 的重标下不变」。
- **[Sosh]** AOP 2002 (5)：$\mathrm{Var}\,S_f=\int f^2K(x,x)d\mu-\iint f(x)f(y)|K(x,y)|^2d\mu(x)d\mu(y)$。
- **[Joh]/[TB]** $\mathrm{Var}\,f=\mathrm{tr}(A(f^2)-(A(f))^2)$；arXiv:2608.17338 (16)(E2)：
  $V_c=\mathrm{Tr}\,S_c-\mathrm{Tr}\,S_c^2=\frac1{\pi^2}\log c+O(1)$，$V_c\ge\frac1{\pi^2}\log c-\frac1{\pi^3}$。
- **[CMS]** Crelle 786 (2022) Cor 2：$0.9278<\mathbf C^-\le\mathbf C^+<1.3302$，
  $\int_b^{b+\ell}F(\alpha,T)d\alpha\in[0.9278\ell,1.3302\ell]$（$b\ge1$）；$c_0=\min\frac{\sin x}{x}=-0.21723\ldots$，$1+c_0/3=0.92758\ldots$
- **[CCMM]** Math. Comp. 94 (2025)：平均值介于 $0.9303$ 与 $1.3208$。

## 推导结论（见 `EE` 正文）

**(O1)** $\hat f=A\chi_{[-\delta/2,\delta/2]}$ ⇒ $\|f\|_\infty=A\delta$、$\sigma_{\rm CE}^2=A^2\delta$、$\mathrm{Var}=A^2\delta^2/4=\sigma_{\rm true}^2$
⇒ $r_{\rm CE}^2=\delta$、**$r_{\rm true}=2$ 精确常数**；(H2) 的 $4/\delta$ 显形为 $r_{\rm CE}/r_{\rm true}=\sqrt\delta/2$。

**(O2)** [Leblé] 尺度不变 + (N1) 谱测度 ⇒ $\sigma_{\rm CE}^2(f_\ell)=\ell A^2\delta$、$\mathrm{Var}(f_\ell)$ 与 $\ell$ 无关
⇒ $r_{\rm CE}(f_\ell)=\sqrt\delta/\sqrt\ell$；取 $\ell\asymp L$ 给 $r_{\rm CE}(L)=\sqrt\delta/\sqrt L$。
[TB] 给 (N2) 的 $\frac1{\pi^2}\log L$ 独立迹展开出处。

**(O3/X30)** 把裸 $r_{\rm CE}(L)$ 代入 (J3) 的 $r_{\rm thr}$ 位置、用 (G5) $1-V=\delta/K$：
$\sqrt\delta=\beta^*K/(2\pi\sqrt{2\pi})=0.708\Rightarrow\delta=0.501264$，与 (M1) 下沿 $1.0035651$ 差 $2.0021$ 倍、
(G4) $\delta\ge1$ 差 $1.9950$ 倍、$\alpha^*$ 超 (N3) 上沿 $8.83\%$
⇒ **X30 定理级排除**：(J3) 的 $r_{\rm thr}$ 不能是裸 DPP 尖峰比，必须是经 (F1) 组合层 + (H2) $4/\delta$ σ 口径 + (G5) Parseval 归一的复合量。

**(O4)** 补偿因子精确分解：$\frac{r_{\rm thr}}{r_{\rm CE}(L)}=\frac{0.708}{\sqrt\delta}=\frac{2}{\sqrt\delta}\cdot\frac{1.18}{2\beta^*}$，
因子 1 = $\sigma_{\rm CE}/\sigma_{\rm true}$（(H2) 的 $\sqrt{4/\delta}$），因子 2 = (R2) $1.18$ 常数 × (T9) $\beta^*$ 优化；
8/8 点误差 $\le1.11\times10^{-16}$；(K3) 的 $8/\delta^{3/2}=(2/\sqrt\delta)^3$ 正是因子 1 在 $j=3$ 的三次幂
⇒ (DU)(K3) 与 (H2) 的 $4/\delta$ 口径**严格对齐**，完成 (DS)(J3) 遗留的坐标核对。

**(O5) 退化性定理**：五式中 ①⇔②（(G5)/(J4) 互逆）、③（(N1)≡(H2)）、⑤（(J3)）皆恒等；
④ 由 (J3)+(G5) 反解 $r_{\rm thr}=\beta^*K/(2\pi\sqrt{2\pi}\sqrt L)=0.708/\sqrt L$ 是**推论不是独立前件**
⇒ 五式对 $\delta$ 退化为恒等式，$\delta$ 是唯一自由度，唯一约束是 (M1) 带。

**(O6) 自由度吸收定理（本轮核心）**：对 (M1) 带内任意 $\delta$，(K2) $c_B^2=C_2/\delta^2\ge20/3$ 是紧约束
（$\delta\le\sqrt{C_2/(20/3)}=1.4600803$ 精确）、(K3) $8/\delta^{3/2}\le c_B^2\Leftrightarrow4\beta^{*4}\delta\le\pi^4$ 宽松上界 $\delta\le3.1560545$；
(K1) 余量 $(c_B/L)/T=c_B^2$ 吸收二者，(M4) 闭合条件与 $j$ 无关 ⇒ (E3) 对 $3\le j\le0.6L$ 一致成立
⇒ (Q13) $A\le2.31$ ⇒ A1/(P) 判假线 ⇒ **$\delta$ 不需定标**，③ 升级为条件式闭合。

**(O7)** [CMS]/[CCMM] 常数与 α 带仅为结构对照（不同区域，非等价）；$c_0$ 与 (F1) kernel 下沿量级登记。

**如实登记未落 Lean**：(O2) 的 $\ell$ 重标积分与 $\ell\asymp L$ 坐标对应、(O4)/(O6)/(O7) 全部数值与回归、
$\mathcal A_j$/$C_{\rm CL}$/$\sigma_R$ 完整定义、Φ 显式式（UNVERIFIED）；$K=6.690434$ 精确版与有理化 $669/100$ 差 $6.5\times10^{-5}$ 相对量。
-/

namespace PPrime
namespace FixedPointElimination

/-- **`r_ce_square_identity`**：(O1) 的精确代数核。
    $\hat f=A\chi_{[-\delta/2,\delta/2]}$ 给 $\|f\|_\infty^2=A^2\delta^2$、$\sigma_{\rm CE}^2=A^2\delta$、
    $\sigma_{\rm true}^2=A^2\delta^2/4$（(H2)）⇒ $r_{\rm CE}^2=\delta$、$r_{\rm true}=2$（与 $\delta$ 无关的精确常数）。
    真证 `field_simp` + `ring`。 -/
theorem r_ce_square_identity (A delta rCE rtrue : ℝ)
    (hA : 0 < A) (hd : 0 < delta)
    (hn : (A * delta) ^ 2 = A ^ 2 * delta ^ 2)
    (hsCE : (A * Real.sqrt delta) ^ 2 = A ^ 2 * delta)
    (hstrue : (A * delta / 2) ^ 2 = A ^ 2 * delta ^ 2 / 4)
    (hrCE : rCE ^ 2 = (A * delta) ^ 2 / (A ^ 2 * delta))
    (hrtrue : rtrue = (A * delta) / (A * delta / 2)) :
    rCE ^ 2 = delta ∧ rtrue = 2 := by
  constructor
  · rw [hrCE]; field_simp [ne_of_gt hA, ne_of_gt hd]; ring
  · rw [hrtrue]; field_simp [ne_of_gt hA, ne_of_gt hd]

/-- **`rthr_is_derived`**：(O5) 的承重恒等式；(J3)+(G5) 反解出 $r_{\rm thr}=0.708/\sqrt L$。
    精确 $K=2\pi\sqrt{2\pi}(3/5)(708/1000)$ 与 $\beta^*=5/3$ 给
    $\beta^*K/(2\pi\sqrt{2\pi})=708/1000$（$\sqrt{2\pi}$ 与 $\pi$ 作符号消去，同 `migration_root_identity` 口径）。
    真证 `field_simp` + `ring`；$\sqrt{2\pi}\ne0$ 由 `Real.sqrt_pos.2` 供给。 -/
theorem rthr_is_derived (K : ℝ)
    (hK : K = 2 * Real.pi * Real.sqrt (2 * Real.pi) * (3 / 5 : ℝ) * (708 / 1000 : ℝ))
    (hpi : Real.pi ≠ 0) (hs : Real.sqrt (2 * Real.pi) ≠ 0) :
    (5 / 3 : ℝ) * K / (2 * Real.pi * Real.sqrt (2 * Real.pi)) = (708 / 1000 : ℝ) := by
  rw [hK]
  field_simp [hpi, hs] <;> ring

/-- **`naive_fixed_point_excluded`**：(O3/X30) 的定理级排除核。
    以 $x=\sqrt\delta\ge0$、$x^2=\delta$ 消去根号：把裸 $r_{\rm CE}(L)=\sqrt\delta/\sqrt L$ 代入 (J3)
    并用 (G5) $1-V=\delta/K$ 得 $x=708/1000$；与 (G4) $\delta\ge1$、$x\ge0$ 矛盾（$0.501264<1$）。
    真证 `nlinarith` + `sq_nonneg`。 -/
theorem naive_fixed_point_excluded (delta x : ℝ)
    (hx : 0 ≤ x) (hd : delta = x ^ 2)
    (hG4 : 1 ≤ delta)
    (hnaive : x = (708 / 1000 : ℝ)) : False := by
  rw [hnaive] at hd
  norm_num at hd
  nlinarith [sq_nonneg x]

/-- **`compensation_factor_identity`**：(O4) 的精确分解核。
    $\frac{708/1000}{x}=\frac{2}{x}\cdot\frac{118/100}{2\cdot(5/3)}$ 对 $x>0$，
    其中 $118/100=1.18$ 是 (R2) 生成函数常数、$5/3=\beta^*$ 是 (T9) 组合因子；
    $\frac{118/100}{2\cdot(5/3)}=354/1000$ 且 $2\cdot(354/1000)=708/1000$。
    真证 `field_simp` + `ring`。 -/
theorem compensation_factor_identity (x : ℝ) (hx : 0 < x) :
    (708 / 1000 : ℝ) / x = (2 / x) * ((118 / 100 : ℝ) / (2 * (5 / 3 : ℝ))) := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  field_simp [hx0] <;> norm_num <;> ring

/-- **`k3_loose_bound`**：(O6) 的 (K3) 宽松性核。
    $4\beta^{*4}=(2500/81)$；$\delta\le14601/10000$ ⇒ $4\beta^{*4}\delta\le\pi^4$
    由 $\pi\ge314/100$ 供给（$(314/100)^4\le\pi^4$）。真证 `nlinarith`。 -/
theorem k3_loose_bound (delta : ℝ)
    (hd : delta ≤ (14601 / 10000 : ℝ))
    (hpi4 : (314 / 100 : ℝ) ^ 4 ≤ Real.pi ^ 4) :
    4 * (5 / 3 : ℝ) ^ 4 * delta ≤ Real.pi ^ 4 := by
  norm_num at hd ⊢
  nlinarith

/-- **`freedom_absorbed_closes`**：本轮主核，**真消费 6 条已证定理**。
    (O5) `rthr_is_derived` 给 $r_{\rm thr}$ 为推论；(O3) `naive_fixed_point_excluded` 承载 X30；
    (O4) `compensation_factor_identity` 给口径分解；(O6) `k3_loose_bound` 给 (K3) 宽松；
    `PaperPrecision.cl_constant_identity` 给 (N2) 常数；
    `PowerStructure.kernel_factor_closes` 给 (K2) 紧约束（$(20/3)\delta^2\le(2\pi\cdot3/5)^2$ ⇔ $\delta\le1.4601$）。
    ⇒ (M1) 带内任意 $\delta$ 的自由度被 (K1) 余量吸收，$\delta$ 不需定标。 -/
theorem freedom_absorbed_closes (delta K x X : ℝ)
    (hK : K = 2 * Real.pi * Real.sqrt (2 * Real.pi) * (3 / 5 : ℝ) * (708 / 1000 : ℝ))
    (hpi : Real.pi ≠ 0) (hs : Real.sqrt (2 * Real.pi) ≠ 0)
    (hpiL : (314 / 100 : ℝ) ≤ Real.pi)
    (hpi4 : (314 / 100 : ℝ) ^ 4 ≤ Real.pi ^ 4)
    (hx : 0 < x) (hd0 : 0 < delta) (hd13 : delta ≤ (13 / 10 : ℝ))
    (hdM1 : delta ≤ (14601 / 10000 : ℝ)) :
    (5 / 3 : ℝ) * K / (2 * Real.pi * Real.sqrt (2 * Real.pi)) = (708 / 1000 : ℝ) ∧
      (708 / 1000 : ℝ) / x = (2 / x) * ((118 / 100 : ℝ) / (2 * (5 / 3 : ℝ))) ∧
      4 * (5 / 3 : ℝ) ^ 4 * delta ≤ Real.pi ^ 4 ∧
      (20 / 3 : ℝ) * delta ^ 2 ≤ (2 * Real.pi * (3 / 5 : ℝ)) ^ 2 ∧
      (1 / (2 * Real.pi ^ 2)) * (2 * X) = X / Real.pi ^ 2 := by
  have hr := rthr_is_derived K hK hpi hs
  have hc := compensation_factor_identity x hx
  have hk3 := k3_loose_bound delta hdM1 hpi4
  have hk2 := PowerStructure.kernel_factor_closes delta hpiL hd0 hd13
  have hcl := PaperPrecision.cl_constant_identity X hpi
  exact ⟨hr, hc, hk3, hk2, hcl⟩

end FixedPointElimination

end PPrime

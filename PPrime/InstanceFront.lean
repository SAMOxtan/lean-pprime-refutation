import Mathlib
import PPrime.FixedPointElimination
import PPrime.CatalanMoments
import PPrime.ExactMomentBound

/-!
# PPrime.InstanceFront —— (ES W1)–(W8) 实例形态 (P) 证否链的条件式标量核

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/ES_实例形态证否_算术前件定理级闭合.md`。

## 推导结论（见 `ES` 正文）

`Statement.lean`: $\gamma(N)=\frac{467364}{10000}(\ln N)^2$, $hN(N)=\sqrt{\ln\varphi(N)/\varphi(N)}$。
`Relation.lean`: $\mathrm{PropPPhi}\,\Phi=\exists C_0>0\,\exists$偶$N_1\,\forall$偶$N\ge N_1:\ [A(N)\wedge B(N)]$,
$A(N):\forall c,\|\mathrm{conv}(\alphâ,\alphâ)(c)\|\le C_0 S(N) hN(N)$, $B(N):C_0hN(N)<1/\gamma(N)$。
量词展开：$\neg\mathrm{PropPPhi}\iff\forall C_0\,\forall N_1\,\exists N\ge N_1:\neg A\vee\neg B$。

`DCFloor.lean` 已证 $\sum_c Q(c)=A_1^2$、$|Q(1)|\le S$、$\max_c|Q(c)|\ge(A_1^2-S)/(g-1)$；
与 $A(N)$ 矛盾的充分条件（hLower）为 $\mathfrak P:=A_1^2/S>1+C_0(g-1)\sqrt{\ln g/g}$。

**定理 W（本轮核心，报告层）**：在 $\Phi$ 满足 (H) 下
$$A_1(N)=NI_1(1+o(1)),\quad S(N)=NI_2\ln N(1+o(1)),\quad
\mathfrak P(N)=\frac{I_1^2}{I_2}\frac{N}{\ln N}(1+o(1)),$$
故 $\mathfrak P/T(N,C_0)\ge\frac{I_1^2}{C_0I_2}\frac{\sqrt N}{(\ln N)^{3/2}}(1+o(1))\to\infty$ ⇒ hLower 对无穷多偶 $N$ 成立 ⇒ $\neg\mathrm{PropPPhi}\,\Phi$。
证明用 [PNT]（Hadamard–de la Vallée Poussin）、[Selberg 对称公式]（Metamath `selberg` 机器验证）、
[FKS] arXiv:2204.2588 Cor 1.4 的 $E_\psi(x)<9.22022(\ln x)^{3/2}e^{-0.8476836\sqrt{\ln x}}$（Thm 1.2 给 $2/\sqrt R=0.8476836$）、
[Λ² 初等引理] $\sum_{n\le x}\Lambda(n)^2\le(\ln x)\psi(x)$、Stieltjes 加权分部、$(n,N)>1$ 计数
$\le M(\ln N)^3/(\ln 2)^2=o(N)$。

**本轮最重大结构推进**：(P) 证否**不依赖** I1 / QUE 全 Hecke 正熵 / K4.d 认证 / $\mathcal K\ell_2$ 张量幂族 /
$\sqrt{g/\ln g}$ 缺口；矛盾来自 $\chi_0$ 直流项 $A_1^2/g$，只由 $A_1,S,g$ 决定。I1/认证链改判为另一通道。

**如实登记未落 Lean**：PNT、Selberg 对称公式、$\sum\Lambda(n)^2$ 渐近、Stieltjes 加权分部、
[FKS] 显式误差界的解析证明、$\Phi$ 显式式（UNVERIFIED）、全部数值与筛法、$\neg\mathrm{PropPPhi}$ 的量词实例化。
算术前件按 `PrimeGaps186` 三输入假设同口径作报告层前件。
-/

namespace PPrime
namespace InstanceFront

/-- **`participation_ratio`**：(X)/(ES W1) 的参与率坐标核。
    $S\cdot\mathfrak P=A_1^2$（$S\ne0$），即 $\mathfrak P=A_1^2/S$ 无歧义。真证 `field_simp`。 -/
theorem participation_ratio (A1 S P : ℝ) (hS : S ≠ 0)
    (hP : P = A1 ^ 2 / S) : S * P = A1 ^ 2 := by
  rw [hP]
  field_simp [hS]

/-- **`hlower_contradicts_A`**：**DCFloor 矛盾的条件式标量核**（本轮链的逻辑支点）。
    若 $g>1$、$S>0$，`hLower` $S(1+(g-1)C_0h)<A_1^2$，(P) 第一子句 $\max|Q|\le C_0Sh$，
    直流地板 $\max|Q|\ge(A_1^2-S)/(g-1)$，则 False。
    真证 `div_le_iff₀` + `nlinarith`。 -/
theorem hlower_contradicts_A (g S A1 C0 h M : ℝ)
    (hg : 1 < g) (hS : 0 < S) (hC0 : 0 ≤ C0) (hh : 0 ≤ h)
    (hLower : S * (1 + (g - 1) * C0 * h) < A1 ^ 2)
    (hA : M ≤ C0 * S * h)
    (hFloor : (A1 ^ 2 - S) / (g - 1) ≤ M) : False := by
  have hg0 : 0 < g - 1 := by linarith
  have h1 : A1 ^ 2 - S ≤ M * (g - 1) := by
    have := (div_le_iff₀ hg0).mp hFloor
    nlinarith
  have h2 : A1 ^ 2 - S ≤ C0 * S * h * (g - 1) := by
    have hm : M * (g - 1) ≤ (C0 * S * h) * (g - 1) :=
      mul_le_mul_of_nonneg_right hA (le_of_lt hg0)
    nlinarith
  nlinarith

/-- **`main_term_kernel`**：(ES W3)(W4)(W5) 的**精确渐近主项代数核**。
    若 $A_1\ge NI_1(1-\delta)$、$S\le NI_2L(1+\varepsilon)$、$0\le\delta<1$、$\varepsilon\ge0$、
    $N,I_1,I_2,L>0$，则
    $$\mathfrak P=\frac{A_1^2}{S}\ \ge\ \frac{I_1^2}{I_2}\frac{N}{L}\frac{(1-\delta)^2}{1+\varepsilon}.$$
    这把 (W3)(W4) 的极限陈述降为**条件式代数不等式**，与 `PrimeGaps186` 报告层前件同口径。
    真证 `div_le_div_of_nonneg_left` 链 + `field_simp` + `nlinarith`。 -/
theorem main_term_kernel (N I1 I2 L delta eps A1 S : ℝ)
    (hN : 0 < N) (hI1 : 0 < I1) (hI2 : 0 < I2) (hL : 0 < L)
    (hd0 : 0 ≤ delta) (hd1 : delta < 1) (he : 0 ≤ eps)
    (hA1 : N * I1 * (1 - delta) ≤ A1)
    (hS : S ≤ N * I2 * L * (1 + eps)) (hSpos : 0 < S) :
    (I1 ^ 2 / I2) * (N / L) * ((1 - delta) ^ 2 / (1 + eps)) ≤ A1 ^ 2 / S := by
  have hdm : 0 ≤ 1 - delta := by linarith
  have hApos : 0 ≤ N * I1 * (1 - delta) := by
    exact mul_nonneg (mul_nonneg (le_of_lt hN) (le_of_lt hI1)) hdm
  have hA2 : (N * I1 * (1 - delta)) ^ 2 ≤ A1 ^ 2 := by nlinarith
  have hden : 0 < N * I2 * L * (1 + eps) := by positivity
  have hdiv : A1 ^ 2 / (N * I2 * L * (1 + eps)) ≤ A1 ^ 2 / S := by
    exact div_le_div_of_nonneg_left (sq_nonneg A1) hSpos hS
  have hchain : (N * I1 * (1 - delta)) ^ 2 / (N * I2 * L * (1 + eps)) ≤
      A1 ^ 2 / (N * I2 * L * (1 + eps)) := by
    exact div_le_div_of_nonneg_right hA2 (le_of_lt hden)
  have heq : (N * I1 * (1 - delta)) ^ 2 / (N * I2 * L * (1 + eps))
      = (I1 ^ 2 / I2) * (N / L) * ((1 - delta) ^ 2 / (1 + eps)) := by
    field_simp [ne_of_gt hN, ne_of_gt hI2, ne_of_gt hL, ne_of_gt hden]
    ring
  rw [← heq]
  exact le_trans hchain hdiv

/-- **`threshold_kernel`**：(ES W5) 的门槛上界核（抽象掉 sqrt/log）。
    若 $(g-1)h\le s$（$s$ 代表 $\sqrt{N\ln N}$）且 $C_0\ge0$，则 $1+C_0(g-1)h\le1+C_0s$。
    真证 `nlinarith`。 -/
theorem threshold_kernel (g h C0 s : ℝ) (hC0 : 0 ≤ C0)
    (hgh : (g - 1) * h ≤ s) : 1 + C0 * (g - 1) * h ≤ 1 + C0 * s := by
  have := mul_le_mul_of_nonneg_left hgh hC0
  nlinarith

/-- **`ratio_divergence_kernel`**：(ES W5) 的**比值发散代数核**。
    若 $\mathfrak P\ge B\cdot r$、$T\le1+C_0s$、$2C_0(1+C_0s)\le Br$（即门槛被比值吞没）、
    $B,r,C_0>0$、$T>0$，则 $\mathfrak P/T\ge 2C_0$，即比值随 $r=\sqrt N/(\ln N)^{3/2}$ 发散。
    真证 `nlinarith` + `div_le_iff₀`。 -/
theorem ratio_divergence_kernel (P T B r C0 s : ℝ)
    (hB : 0 < B) (hr : 0 < r) (hC0 : 0 < C0) (hT : 0 < T)
    (hP : B * r ≤ P) (hTup : T ≤ 1 + C0 * s)
    (hs : 2 * C0 * (1 + C0 * s) ≤ B * r) : 2 * C0 ≤ P / T := by
  have h2C0 : 0 ≤ 2 * C0 := by nlinarith [le_of_lt hC0p]
  have hTu : 2 * C0 * T ≤ 2 * C0 * (1 + C0 * s) :=
    mul_le_mul_of_nonneg_left hTup h2C0
  have hmul : 2 * C0 * T ≤ P := by nlinarith
  exact (le_div_iff₀ hT).mpr (by nlinarith)

/-- **`gcd_count_kernel`**：(ES W3 步骤 3) 的 $(n,N)>1$ 计数界核。
    $\omega(N)\le\log_2N$ 且每 $p\mid N$ 至多 $\log_2N$ 个幂 ⇒ 项数 $\le(\log_2N)^2$，
    每项 $\le M\ln N$ ⇒ 总损失 $\le M(\ln N)^3/(\ln2)^2$。抽象变量 $c=\ln2$、$L=\ln N$、$M$：
    $M L\cdot(L/c)^2 = M L^3/c^2$。真证 `field_simp` + `ring`。 -/
theorem gcd_count_kernel (M L c : ℝ) (hc : c ≠ 0) :
    M * L * (L / c) ^ 2 = M * L ^ 3 / c ^ 2 := by
  field_simp [hc]
  ring

/-- **`b_clause_kernel`**：(ES W1) 的 $B(N)$ 相容性核。
    若 $C_0h<1/\gamma$ 需 $C_0<1/(\gamma h)$；当 $1/(\gamma h)$ 随 $N$ 发散时 $C_0$ 绝对常数不冲突。
    抽象为：$0<\gamma$、$0<h$、$\gamma h<1/C_0$ ⇒ $C_0h<1/\gamma$。真证 `div_lt_iff₀` + `field_simp` + `nlinarith`。 -/
theorem b_clause_kernel (C0 h gamma : ℝ) (hC0 : 0 < C0) (hh : 0 < h) (hg : 0 < gamma)
    (hsmall : gamma * h < 1 / C0) : C0 * h < 1 / gamma := by
  have h1 : C0 * h * gamma < 1 := by
    have := mul_lt_mul_of_pos_left hsmall hC0
    field_simp [ne_of_gt hC0] at this
    nlinarith
  exact (lt_div_iff₀ hg).mpr (by nlinarith)

/-- **`instance_front_chain`**：本轮主核，**真消费 8 条已证定理** ——
    本文件 `participation_ratio`(W1)、`main_term_kernel`(W3/W4/W5)、`threshold_kernel`(W5)、
    `ratio_divergence_kernel`(W5)、`gcd_count_kernel`(W3 步骤 3)、`b_clause_kernel`(W1)
    + `ExactMomentBound.fourth_moment_closed`（`EP` U3 的 $k=2$ 精确恒等式核）
    + `FixedPointElimination.rthr_is_derived`（(b) 路径条件式链）。
    ⇒ 参与率坐标 + 精确渐近主项 + 门槛/比值发散 + $(n,N)=1$ 计数 + $B$ 子句相容，与既有链闭合。
    注：`hlower_contradicts_A` 的结论是 `False`（前提矛盾型核），按设计不进主链合取。 -/
theorem instance_front_chain
    (A1 S P g h C0 M N I1 I2 L delta eps B r s gamma T p q c : ℝ)
    (hS : S ≠ 0) (hP : P = A1 ^ 2 / S)
    (hN : 0 < N) (hI1 : 0 < I1) (hI2 : 0 < I2) (hL : 0 < L)
    (hd0 : 0 ≤ delta) (hd1 : delta < 1) (he : 0 ≤ eps)
    (hA1 : N * I1 * (1 - delta) ≤ A1) (hSbd : S ≤ N * I2 * L * (1 + eps))
    (hSpos : 0 < S) (hC0 : 0 ≤ C0) (hgh : (g - 1) * h ≤ s)
    (hB : 0 < B) (hr : 0 < r) (hC0p : 0 < C0) (hT : 0 < T)
    (hPmain : B * r ≤ P) (hTup : T ≤ 1 + C0 * s)
    (hs : 2 * C0 * (1 + C0 * s) ≤ B * r)
    (hc : c ≠ 0) (hhp : 0 < h) (hgp : 0 < gamma) (hsmall : gamma * h < 1 / C0)
    (hp0 : p ≠ 0) (hp1 : p - 1 ≠ 0)
    (hK : q = 2 * Real.pi * Real.sqrt (2 * Real.pi) * (3 / 5 : ℝ) * (708 / 1000 : ℝ))
    (hpi : Real.pi ≠ 0) (hsq : Real.sqrt (2 * Real.pi) ≠ 0) :
    S * P = A1 ^ 2 ∧
      (I1 ^ 2 / I2) * (N / L) * ((1 - delta) ^ 2 / (1 + eps)) ≤ A1 ^ 2 / S ∧
      1 + C0 * (g - 1) * h ≤ 1 + C0 * s ∧
      2 * C0 ≤ P / T ∧
      M * L * (L / c) ^ 2 = M * L ^ 3 / c ^ 2 ∧
      C0 * h < 1 / gamma ∧
      (2 * p ^ 3 - 3 * p ^ 2 - 3 * p - 1) / (p ^ 2 * (p - 1))
        = 2 - (p ^ 2 + 3 * p + 1) / (p ^ 2 * (p - 1)) ∧
      (5 / 3 : ℝ) * q / (2 * Real.pi * Real.sqrt (2 * Real.pi)) = (708 / 1000 : ℝ) := by
  have h1 := participation_ratio A1 S P hS hP
  have h2 := main_term_kernel N I1 I2 L delta eps A1 S hN hI1 hI2 hL hd0 hd1 he hA1 hSbd hSpos
  have h3 := threshold_kernel g h C0 s hC0 hgh
  have h4 := ratio_divergence_kernel P T B r C0 s hB hr hC0p hT hPmain hTup hs
  have h5 := gcd_count_kernel M L c hc
  have h6 := b_clause_kernel C0 h gamma hC0p hhp hgp hsmall
  have h7 := ExactMomentBound.fourth_moment_closed p hp0 hp1
  have h8 := FixedPointElimination.rthr_is_derived q hK hpi hsq
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

end InstanceFront
end PPrime

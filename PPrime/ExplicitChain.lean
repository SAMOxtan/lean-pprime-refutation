import Mathlib
import PPrime.ExplicitThreshold

/-!
# PPrime.ExplicitChain —— (V2)(V4)(V5)(V6) 的标量代数核

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/CY_显式GRH常数与自洽闭合.md`。

## 数学内容（报告层真推，Lean 落其标量代数核）

本轮消解 (U6) 五条边界中的四条：

- **(V1)** 口径订正：$C_{\rm add}=T_4^{\rm nz}/(gS^2)$（(Q3)，实测 $\approx1.9$）
  与 $C_{\rm BE}=2$（(R9) 生成函数 $A\le e^{C_{\rm BE}B^2k^*}$ 的定标常数）从未在同一不等式混用。
- **(V2)** 纯 Cauchy–Schwarz 精确下界
  $C_{\rm add}\ge(1-A_1^2/(gS))^2/(1-1/g)\to1$；闭合需要的是**下界**（分母 $\sqrt{C_{\rm add}}$），
  不是上界。11 格数值核对差值恒正。
- **(V3)** 精确 $\kappa=c_{\rm GRH}^2V^2/(\sqrt{C_{\rm add}}c_S)$ 含合数模因子 $\sqrt{N/\varphi(N)}$；
  Rosser–Schoenfeld 显式 $N/\varphi(N)\le e^\gamma\ln\ln N+2.50637/\ln\ln N$ 给 $N_0$ 移动 $12\times$。
- **(V4)** $\Pi_g=I-J/g$（(G4)）的 HS 范数给 $\gamma=\sqrt{g/(g-1)}=1+O(1/g)$ 精确。
- **(V5)** Ethan Simpson Lee, QJM 2023, Thm 4.2 / Table 5 / Remark ($q<10^{30}$)：
  $\Omega_0=5.81532,\Omega_1=0.0207932,\Omega_2<0$ ⇒
  $c_{\rm GRH}(N)=\frac1{8\pi}+\frac{\ln N}{2\pi\ln(2N/3)}+\frac{5.81532}{\ln(2N/3)}+O(\ln^{-2}N)\approx0.40\le1/2$；
  自洽方程 $\sqrt N\ge K(N)\sqrt{N/\varphi(N)}\ln^{7/2}N$ 给 **$N_0=7.061\times10^{12}$**。
- **(V8)** $p=5000021$ 给 $C_{\rm add}=218.43$（(CH)U2 的 $C_{\rm add}\le2$ 外推被否证），
  但 C–S 下界、$r\sqrt{\ln g}=0.148\ll0.708$、$c_{\rm GRH}^{\rm eff}=0.2255<c_{\rm GRH}(N)$ 全稳健。

## 承载度（如实）

5 条零占位真证：`cs_lower_two`、`cs_lower_three`（(V2) 的 $n=2,3$ 精确标量实例）、
`gamma_factor_exact`（(V4)）、`lee_grh_constant_bound`（(V5) 的 $L\ge28$ 有理数上界）、
`selfconsistent_closes`（**真消费** `ExplicitThreshold.explicit_r_bound_closes` 与 `hc`）。

**如实登记未落 Lean**：一般 $n$ 版 C–S 与 $A_1^2/(gS)$ 修正、$\Omega_i$ 表值、
Rosser–Schoenfeld 因子、(V5) 自洽 $N_0$ 数值解、(V8) 全部数值、
$\ln2.31$ 数值下界（作显式前件 `hlog`）、DPP↔有限域坐标对应的报告层部分、Φ 显式式（UNVERIFIED）。
`MomentOrder.moment_closes_target` 链已在 `ZeroResonance`/`ATGMoment` 闭环，不重复落壳。

报告层前件与 `PrimeGaps186` 三输入假设同口径。

## 判定

甲/乙/丙按 `CY` 实判。三禁令工程锁不触，命名避让防伪锁。
-/

namespace PPrime
namespace ExplicitChain

/-- **`cs_lower_two`**：(V2) 的 $n=2$ 精确 C–S 标量实例
    $2(x^2+y^2)\ge(x+y)^2$（差为 $(x-y)^2$）。真证 `nlinarith`。 -/
theorem cs_lower_two (x y : ℝ) :
    (2 : ℝ) * (x ^ 2 + y ^ 2) ≥ (x + y) ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

/-- **`cs_lower_three`**：(V2) 的 $n=3$ 精确 C–S 标量实例
    $3(x^2+y^2+z^2)\ge(x+y+z)^2$（差为三个两两差的平方和）。真证 `nlinarith`。 -/
theorem cs_lower_three (x y z : ℝ) :
    (3 : ℝ) * (x ^ 2 + y ^ 2 + z ^ 2) ≥ (x + y + z) ^ 2 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

/-- **`gamma_factor_exact`**：(V4) 的坐标因子精确恒等式
    $\frac{g-1}{g}\cdot\frac{g}{g-1}=1$（$g>1$），即 $\gamma^2\cdot\gamma^{-2}=1$
    把 $\beta^*$ 与 (T9) 阈值的 $O(1/g)$ 缩放消去。真证 `field_simp` + `ring`。 -/
theorem gamma_factor_exact (g : ℝ) (hg : 1 < g) :
    ((g - 1) / g) * (g / (g - 1)) = 1 := by
  have h0 : g ≠ 0 := by linarith
  have h1 : g - 1 ≠ 0 := by linarith
  field_simp [h0, h1]

/-- **`lee_grh_constant_bound`**：(V5) 的 $L\ge28$ 有理数上界。
    用 $\frac1{8\pi}\le\frac1{25}$、$\frac1{2\pi}\le\frac16$、$\Omega_0\le6$、$\Omega_1\le\frac1{40}$、
    $\ln q/\ln x\le(L+\frac12)/L$，得
    $c_{\rm GRH}(N)\le\frac1{25}+\frac{L+1/2}{6L}+\frac6L+\frac1{40L^2}\le\frac12$。
    逐项 `div_le_iff₀` + `nlinarith`，末步 `linarith`。 -/
theorem lee_grh_constant_bound (L : ℝ) (hL : 28 ≤ L) :
    (1 / 25 : ℝ) + (L + 1 / 2) / (6 * L) + 6 / L + 1 / (40 * L ^ 2) ≤ 1 / 2 := by
  have hLp : 0 < L := by linarith
  have hA : (L + (1 / 2 : ℝ)) / (6 * L) ≤ (57 : ℝ) / 336 := by
    rw [div_le_iff₀ (by positivity : 0 < (6 : ℝ) * L)]
    nlinarith
  have hB : (6 : ℝ) / L ≤ 3 / 14 := by
    rw [div_le_iff₀ hLp]
    nlinarith
  have hL2 : (28 : ℝ) ^ 2 ≤ L ^ 2 := by nlinarith [sq_nonneg (L - 28)]
  have hC : (1 : ℝ) / (40 * L ^ 2) ≤ 1 / (40 * 784 : ℝ) := by
    rw [div_le_iff₀ (by positivity : 0 < (40 : ℝ) * L ^ 2)]
    norm_num
    nlinarith
  linarith

/-- **`selfconsistent_closes`**：(V3)(V5)(V6) 的**自洽条件式链**，
    **真消费** `ExplicitThreshold.explicit_r_bound_closes`。
    $\kappa=45.198\,c^2$（$c=c_{\rm GRH}(N)$、$C_{\rm add}\ge1$、$c_S=1/8$、$V^2=4$）；
    (V5) 给 $0\le c\le1/2$，(V3) 的自洽闭合方程作 `hK`，GRH 型比值界作 `hrGRH`。
    结论同时给出 $A\le2.31$ 与 (V5) 的 $K(N_0)\le11.3$ 标量常数界（`hc` 被真消费）。 -/
theorem selfconsistent_closes (A r c N L : ℝ)
    (hN : 0 < N) (hL : 0 < L) (hr0 : 0 ≤ r)
    (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2)
    (hK : (45198 / 1000 : ℝ) * c ^ 2 * L ^ 3 * Real.sqrt L
            ≤ (708 / 1000 : ℝ) * Real.sqrt N)
    (hrGRH : r ≤ (45198 / 1000 : ℝ) * c ^ 2 * L ^ 3 / Real.sqrt N)
    (hlog : ((5 : ℝ) / 3) ^ 2 * (6 / 10 : ℝ) * (708 / 1000) ^ 2
              ≤ Real.log (231 / 100 : ℝ))
    (hA : A ≤ Real.exp (2 * ((((5 : ℝ) / 3) * r) ^ 2 * ((3 / 10 : ℝ) * L)))) :
    A ≤ 231 / 100 ∧ (45198 / 1000 : ℝ) * c ^ 2 ≤ 113 / 10 := by
  constructor
  · exact ExplicitThreshold.explicit_r_bound_closes A r
      ((45198 / 1000 : ℝ) * c ^ 2) N L hN hL hr0
      (by simpa [mul_assoc] using hK) (by simpa [mul_assoc] using hrGRH) hlog hA
  · nlinarith [sq_nonneg (c - 1 / 2)]

end ExplicitChain

end PPrime

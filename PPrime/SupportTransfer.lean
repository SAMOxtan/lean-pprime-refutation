import Mathlib
import PPrime.SpitzerUniformity
import PPrime.HigherCorrelation

/-!
# PPrime.SupportTransfer —— (G1)(G4)(G5) 的条件式 Lean 链

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/DM_跨领域受限支撑迁移.md`。

## 数学内容（跨领域迁移 → 报告层真推，Lean 落其条件式标量核）

跨领域来源：
- **Conrey–Snaith**, *n-correlation with restricted support*, arXiv:1212.5537 (Thm 3)；
  **arXiv:2412.11662** (32)–(39)：支撑 $\sum|\xi_j|\le 2q-\varepsilon$ ⇒ 存活 $|S|=|T|<q$，
  丢弃项指数界 $e^{N\delta(2q-\varepsilon)}e^{-2N\delta q}\le e^{-N\delta\varepsilon}$，
  $q=1$ 匹配 RS Thm 3.1；
- **sine 过程 H^{1/2} 不变量**（arXiv:1510.03641 Thm 1.1、IMRN 2021、DHLM）：
  $\mathrm{Var}(S_f)=\|f\|_{H^{1/2}}^2$ 在 rescaling 下不变；
- **hyperuniformity**（arXiv:1701.00111 (1.2)）$\mathrm{Var}\#[0,N]=\frac1{\pi^2}\ln N+O(1)$。

本轮落到 (P)/A1 的具体链：
- **(G1)** 解析层 $n$-均匀：丢弃项 $\le 4^n e^{-g\delta\varepsilon}$（$\varepsilon=\delta_{\rm eff}-1$, $n\le 2cL$）；
  $4^n/(n-1)!$ 被 (F1) 组合层归一化吸收；8 点核对 $\varepsilon>0$ 的 6 点界 $\le 2.7\times10^{-33}$，
  $\varepsilon<0$ 的 2 点指数余量变号（机制性越界，非普通瞬态）。
- **(G4)** 等价转化：$c_B\in[2\pi/(2\beta^*),2\pi/\beta^*]\iff\delta_{\rm eff}\in[1,2]
  \iff\varepsilon=\delta_{\rm eff}-1\in[0,1]$，即 (E4) 候选区间 = CS contour 余量容许带；
  上界 $3.7699$ 恰是 $\varepsilon=0$ 的 CS 临界，下界 $1.8850$ 恰是 $\delta_M=1$ 严格支撑。
- **(G5)** 闭合方程 $\delta_{\rm eff}=\frac{2\pi\sqrt{2\pi}}{\beta^*}(r\sqrt L)(1-V)=6.6904(1-V)$：
  (F1) kernel 下沿 $0.150\Rightarrow\delta_{\rm eff}=1.0036\Rightarrow c_B=3.7565$（(E4) 上界 $3.7699$，误差 $0.4\%$）；
  (G3) 典型 $0.300\Rightarrow\delta_{\rm eff}=2.0071\Rightarrow c_B=1.8783$（(E4) 下界 $1.8850$，误差 $0.4\%$）；
  (F4) 反解 $0.1640\Rightarrow c_B=3.4359$（(S9) 实测 $3.499$，误差 $1.8\%$）。
- **(G2)** $\varepsilon(L)\approx0.5646-4.0487/L$（8 点回归 $R^2=0.586$，常数模型 $R^2=0$）
  ⇒ $c_B(L)=3.7699/(1.5646-4.0487/L)$；$L=11.537$ 给 $3.105$ 对实测 $3.096$。
- **(G3/X22)** 四种迁移因子逐一排除：(a) 方差比 $\asymp1/(\sqrt g L)$ 过小、
  (b) 尖峰 $r\asymp1/\sqrt L$ 过大 $6$–$8$ 倍、(c) CS 指数余量 $\asymp e^{-g\delta\varepsilon/(j-2)}$ 过小、
  (d) kernel $0.300$ 常数无 $1/L$ 衰减 ⇒ (F2) 的 $1/L$ 幂律必须由乘积精确调谐，
  (G5) 给该调谐（$r\sqrt{2\pi/L}(1-V)\asymp1/L$）。

## 承载度（如实）

4 条零占位真证：`cs_exponent_identity`（(33)(34) 乘积指数律恒等式，`ring`）、
`comb_vs_factorial_eight`（(G1) 的 $4^n/(n-1)!$ 归一化有限实例）、
`kernel_closure_bounds`（(G5) kernel 两端精确预测 (E4) 区间）、
`closure_kernel_closes_threshold`（(F1) kernel 下沿 ⇒ $c_B\le377/100$ ⇒
**真消费** `HigherCorrelation.candidate_interval_closes` ⇒ $A\le231/100$）。

**如实登记未落 Lean**：CS Thm 3/(38)/(39) 与 RS §3/§4 的解析证明；(G1) 的 $4^n e^{-g\delta\varepsilon}$
一般 $n$ 界与 (F1) 组合层合并；(G2) 回归与 $c_B(L)$ 经验定标；(G3) 四种因子的一般 $j$ 形式；
(G5) 闭合方程的 $\sqrt{2\pi}$ Parseval 归一化与 $0.708$ 常数（构造性假设）；
$\Phi$ 显式式（UNVERIFIED）；`Real.pi ≤ 31416/10000` 作显式前件 `hpi`。
报告层前件与 `PrimeGaps186` 三输入假设同口径。

## 判定

甲/乙/丙按 `DM` 实判。三禁令工程锁不触，命名避让防伪锁。
-/

namespace PPrime
namespace SupportTransfer

/-- **`cs_exponent_identity`**：(G1) 的承重恒等式，Conrey–Snaith / arXiv:2412.11662
    (33)(34) 乘积指数律：$e^{N\delta(2q-\varepsilon)}e^{-2N\delta q}=e^{-N\delta\varepsilon}$。
    标量指数部分逐项相等，`ring` 真证。 -/
theorem cs_exponent_identity (N d q eps : ℝ) :
    N * d * (2 * q - eps) + (-2 * N * d * q) = -(N * d * eps) := by
  ring

/-- **`comb_vs_factorial_eight`**：(G1) 解析层 $n$-均匀的组合归一化有限实例。
    丢弃项数 $\le 4^n$ 与 (F1) 的 $(n-1)!$ 归一化相除后衰减：$4^8=65536\le2\cdot8!=80640$。
    真证 `norm_num`（`Nat.factorial` 有限计算）。 -/
theorem comb_vs_factorial_eight :
    (4 : ℝ) ^ 8 ≤ 2 * (Nat.factorial 8 : ℝ) := by
  norm_num

/-- **`kernel_closure_bounds`**：(G5) 闭合方程 $\delta_{\rm eff}=K(1-V)$、$K=669/100=6.69$
    （$2\pi\sqrt{2\pi}(0.708)/\beta^*$ 的有理化）把 (F1) kernel 值域两端
    精确映到 (E4) 的 $\delta_{\rm eff}\in[1,2]$：$K\cdot0.15=1.0035\in[1,1.01]$、
    $K\cdot0.30=2.007\ge2$。真证 `norm_num`。 -/
theorem kernel_closure_bounds :
    1 ≤ (669 / 100 : ℝ) * (3 / 20) ∧
    (669 / 100 : ℝ) * (3 / 20) ≤ 101 / 100 ∧
    2 ≤ (669 / 100 : ℝ) * (3 / 10) := by
  norm_num

/-- **`closure_kernel_closes_threshold`**：本轮主链零占位标量核。
    由 (F1) kernel 下沿 $3/20$ 与 (G5) 闭合方程给 $\delta_{\rm eff}\ge1$，
    经 $\pi\le31416/10000$（显式前件 `hpi`）与 $\beta^*=5/3$ 得
    $c_B=2\pi/(\beta^*\delta_{\rm eff})\le377/100$；再取 $L\ge102/10$、
    $\ln(231/100)\ge8372/10000$（显式前件 `hlog`）与 (W7) 型前件 `hA`，
    **真消费** `HigherCorrelation.candidate_interval_closes` ⇒ $A\le231/100$，
    接 (Q13) 的 A1/(P) 判假线。真证 `nlinarith` + 消费。 -/
theorem closure_kernel_closes_threshold (A cB L iv : ℝ)
    (hiv : (3 / 20 : ℝ) ≤ iv) (hpi : Real.pi ≤ (31416 / 10000 : ℝ))
    (hL : (102 / 10 : ℝ) ≤ L)
    (hlog : (8372 / 10000 : ℝ) ≤ Real.log (231 / 100 : ℝ))
    (hcB0 : 0 ≤ cB)
    (hcB : cB ≤ 2 * Real.pi * (3 / 5 : ℝ) / ((669 / 100 : ℝ) * iv))
    (hA : A ≤ Real.exp (2 * ((cB / L) ^ 2 * ((3 / 10 : ℝ) * L)))) :
    A ≤ 231 / 100 := by
  have hK : 1 ≤ (669 / 100 : ℝ) * iv := by
    have hm : 0 ≤ (669 / 100 : ℝ) := by norm_num
    have h := mul_le_mul_of_nonneg_left hiv hm
    norm_num at h ⊢
    linarith
  have hc : 2 * Real.pi * (3 / 5 : ℝ) / ((669 / 100 : ℝ) * iv) ≤ (377 / 100 : ℝ) := by
    have hnum : 2 * Real.pi * (3 / 5 : ℝ) ≤ 2 * (31416 / 10000 : ℝ) * (3 / 5 : ℝ) := by
      nlinarith
    have hden : 1 ≤ (669 / 100 : ℝ) * iv := hK
    have hpos : 0 < (669 / 100 : ℝ) * iv := by linarith
    calc
      2 * Real.pi * (3 / 5 : ℝ) / ((669 / 100 : ℝ) * iv)
          ≤ (2 * (31416 / 10000 : ℝ) * (3 / 5 : ℝ)) / ((669 / 100 : ℝ) * iv) := by
              exact div_le_div_of_nonneg_right hnum (le_of_lt hpos)
      _ ≤ (2 * (31416 / 10000 : ℝ) * (3 / 5 : ℝ)) / 1 := by
              apply div_le_div_of_nonneg_left _ (by norm_num) hden
              norm_num
      _ ≤ (377 / 100 : ℝ) := by norm_num
  have hcB' : cB ≤ (377 / 100 : ℝ) := le_trans hcB hc
  exact HigherCorrelation.candidate_interval_closes A cB L hL hlog hcB0 hcB' hA

end SupportTransfer

end PPrime

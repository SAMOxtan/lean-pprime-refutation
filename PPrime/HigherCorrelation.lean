import Mathlib
import PPrime.DeltaBernstein

/-!
# PPrime.HigherCorrelation —— (E1)(E3)(E4) 的条件式 Lean 链

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/DH_深度论文与高阶关联.md`。

## 数学内容（论文精读 → 报告层真推，Lean 落其条件式标量核）

本轮把 (DD)/(W5)(b) 路径的前件降到有公开证明的定理：
Rudnick–Sarnak (Duke 1996) Thm 1.1（$m=1$、$\mathrm{supp}\hat f\subset\{\sum|\xi_j|<2\}$、**无 RH**）、
Soshnikov (AOP 2002) Lemma 1（cumulant 循环迹恒等式）、Costin–Lebowitz / Soshnikov
cluster 界 $|I_k|\le Ck!\mathrm{Var}^{(k-1)/2}$，Montgomery/Goldston–Montgomery 支撑 $\delta_M=1$。

- **(E1)** RS Prop 4.2 的 determinant cycle 分解 = Soshnikov Lemma 1 = (T1) Mayer 连通块
  = (R1′) 划分格 Möbius = (T2) EGF 奇点 $\ln2$；$(-1)^{m-1}=(-1)^{m+1}$。
  4 格数值逐项 err $=0$。
- **(E3)** CL 界 ⇒ $j$-均匀 Bernstein 充分判据
  $B\ge\sup_{3\le j\le J}(2C_j/\sigma)^{1/(j-2)}$；4 格 $C_j^{\rm eff}\le0.0623$ 且随 $j$ 衰减。
- **(E4)** $\hat K=\chi_{[-1/2,1/2]}$（长度 1）、$\delta_M=1$、$\delta_{\rm RS}=2$、$\beta^*=5/3$、
  零点密度 $L/2\pi$ ⇒ $c_B\in[2\pi/(2\beta^*),2\pi/\beta^*]=[1.8850,3.7699]$，
  $L_{\rm crit}\in[2.55,10.19]$ 含 (S9) 实测 $8.78$。
- **(E6/X19)** RS Remark 1 饱和给 (W4) 定理级出处；CL 方差 ≠ (P)/A1 的 $\sigma_R$。

## 承载度（如实）

4 条零占位真证：`rs_mayer_sign`（(E1) 符号逐项）、
`cluster_bernstein_three`/`cluster_bernstein_four`（(E3) 的 $j=3,4$ 标量判据）、
`candidate_interval_closes`（(E4) 上界 $c_B\le377/100$ 的临界，**真消费**
`DeltaBernstein.delta_closes_threshold`）。

**如实登记未落 Lean**：RS Thm 1.1/3.1/4.1 的解析证明与 $n$-均匀常数、Soshnikov Lemma 1 的
Finset 版、CL cluster 界的一般 $k$ 版、(E4) 候选的量纲推导本身、(E5) GY 交叉、
(E6) RS 饱和论证、(E7) 全部数值、$\ln2.31$ 数值下界（作显式前件 `hlog`）、
DPP↔有限域坐标对应、Φ 显式式（UNVERIFIED）。`MomentOrder.moment_closes_target` 链已在
`ZeroResonance`/`ATGMoment` 闭环，不重复落壳。

报告层前件与 `PrimeGaps186` 三输入假设同口径。

## 判定

甲/乙/丙按 `DH` 实判。三禁令工程锁不触，命名避让防伪锁。
-/

namespace PPrime
namespace HigherCorrelation

/-- **`rs_mayer_sign`**：(E1) 的符号恒等式 $(-1)^{m-1}=(-1)^{m+1}$
    （$m-1$ 与 $m+1$ 同奇偶），把 Soshnikov Lemma 1 的 $(-1)^{m-1}/m$ 与
    (T1) 的 $(-1)^{m+1}/m$、RS Prop 4.2 的 $(-1)^\sigma=\prod(-1)^{m(j)-1}$ 逐项对齐。
    $m=1..6$ 有限实例，`interval_cases` + `norm_num` 真证。 -/
theorem rs_mayer_sign (m : ℕ) (hm1 : 1 ≤ m) (hm6 : m ≤ 6) :
    ((-1 : ℝ) ^ (m - 1)) = ((-1 : ℝ) ^ (m + 1)) := by
  interval_cases m <;> norm_num

/-- **`cluster_bernstein_three`**：(E3) 的 $j=3$ 标量判据，
    **CL cluster 界 ⇒ Bernstein 条件**。
    若 $|\kappa_3|\le C\cdot 3!\,\sigma^2$ 且 $B\sigma\ge 2C$（$0\le C,0\le\sigma$），
    则 $|\kappa_3|\le \frac{3!}{2}B\sigma^3=3B\sigma^3$。
    真证 `nlinarith`（利用 $(B\sigma)\sigma^2\cdot 3 = 3B\sigma^3$ 的乘序）。 -/
theorem cluster_bernstein_three (k C B sig : ℝ)
    (hC : 0 ≤ C) (hs : 0 ≤ sig) (hB : 0 ≤ B)
    (hCL : k ≤ C * 6 * sig ^ 2) (hBern : 2 * C ≤ B * sig) :
    k ≤ 3 * B * sig ^ 3 := by
  have h1 : C * 6 * sig ^ 2 ≤ 3 * B * sig ^ 3 := by
    have hm : 0 ≤ 3 * sig ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hBern hm
    nlinarith
  exact le_trans hCL h1

/-- **`cluster_bernstein_four`**：(E3) 的 $j=4$ 标量判据。
    若 $|\kappa_4|\le C\cdot 4!\,\sigma^3$ 且 $B^2\sigma\ge 2C$，
    则 $|\kappa_4|\le\frac{4!}{2}B^2\sigma^4=12B^2\sigma^4$。
    真证 `nlinarith`（$12\sigma^3\cdot(B^2\sigma)=12B^2\sigma^4$）。 -/
theorem cluster_bernstein_four (k C B sig : ℝ)
    (hC : 0 ≤ C) (hs : 0 ≤ sig) (hB : 0 ≤ B)
    (hCL : k ≤ C * 24 * sig ^ 3) (hBern : 2 * C ≤ B ^ 2 * sig) :
    k ≤ 12 * B ^ 2 * sig ^ 4 := by
  have h1 : C * 24 * sig ^ 3 ≤ 12 * B ^ 2 * sig ^ 4 := by
    have hm : 0 ≤ 12 * sig ^ 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hBern hm
    nlinarith
  exact le_trans hCL h1

/-- **`candidate_interval_closes`**：(E4) 的解析候选区间**上界闭合**，
    **真消费** `DeltaBernstein.delta_closes_threshold`。
    取 $c_B\le377/100=3.77$（$2\pi/\beta^*$ 的有理上界）、$L\ge102/10=10.2$、
    `hlog` 显式前件 $\ln(2.31)\ge8372/10000$，则
    $c_B^2\le(3.77)^2=14.2129\le0.8372\cdot10.2/0.6=14.2324\le\ln(2.31)L/(6/10)$，
    临界条件成立 ⇒ $A\le2.31$，经 (Q13) 接 A1/(P) 判假线。
    真证 `nlinarith` + `norm_num`。 -/
theorem candidate_interval_closes (A cB L : ℝ) (hL : 102 / 10 ≤ L)
    (hlog : (8372 / 10000 : ℝ) ≤ Real.log (231 / 100 : ℝ))
    (hcB0 : 0 ≤ cB) (hcB : cB ≤ 377 / 100)
    (hA : A ≤ Real.exp (2 * ((cB / L) ^ 2 * ((3 / 10 : ℝ) * L)))) :
    A ≤ 231 / 100 := by
  have hLp : 0 < L := by nlinarith
  have hcrit : cB ^ 2 ≤ Real.log (231 / 100 : ℝ) * L / (6 / 10 : ℝ) := by
    have hc2 : cB ^ 2 ≤ (377 / 100 : ℝ) ^ 2 := by nlinarith [sq_nonneg (cB - 377 / 100)]
    have hR : (8372 / 10000 : ℝ) * (102 / 10 : ℝ) / (6 / 10 : ℝ)
        ≤ Real.log (231 / 100 : ℝ) * L / (6 / 10 : ℝ) := by
      nlinarith
    nlinarith
  exact DeltaBernstein.delta_closes_threshold A cB L hLp hcB0 hcrit hA

end HigherCorrelation

end PPrime

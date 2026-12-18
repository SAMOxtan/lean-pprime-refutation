import PPrime.InstanceFront

/-!
# PPrime.InstanceExplicit —— [Büthe] 逐 N 显式门槛的条件式标量核（EY.4）

对应 `/data/workspace/core/EY_二阶展开订正与分段拼接.md` 第四部分、EV(Y4)。

**关键特化**：`InstanceFront.main_term_kernel` 的 $I_2$ 取 $\frac{2}{3}M^2$（[Λ² 初等引理]
给出的 $S\le\frac23M^2N\ln N(1+\varepsilon_S)$），$L=\ln N$，$\delta=\delta_N$（[Büthe] 版），
$\varepsilon=\varepsilon_S$，则主项系数
$$\frac{I_1^2}{I_2}=\frac{3I_1^2}{2M^2},$$
与 EV(Y4) 的 $\mathfrak P_{\min}$ **逐字一致**；这是把 [Λ²] 松弛倍数 $4.0676=\frac{2M^2}{3I_2}$
从报告层落进 Lean 代数核的桥。

三条零占位真证：`pmin_from_kernel`（真消费 `main_term_kernel` 的特化）、
`explicit_threshold_kernel`（真消费 `main_term_kernel` + `threshold_kernel`，给
$\mathfrak P_{\min}>1+C_0\sqrt{N\ln N}\Rightarrow\mathfrak P>T(N,C_0)$）、
`explicit_chain`（合取登记）。全部条件式，不接入 `PropPPhi Φ` 的新公理；
Mathlib 无 PNT/Selberg/[Büthe]，故 $\delta_N,\varepsilon_S,A_1,S,g,h$ 均作标量前件。
-/

namespace PPrime
namespace InstanceExplicit

/-- **[Λ²] 特化核**：取 $I_2:=2M^2/3$ 时 `main_term_kernel` 给出
$\frac{3I_1^2}{2M^2}\frac{N}{L}\frac{(1-\delta)^2}{1+\varepsilon}\le A_1^2/S$。
真消费 `InstanceFront.main_term_kernel`（`positivity` 给 $0<2M^2/3$），`field_simp`+`ring` 化系数。 -/
theorem pmin_from_kernel (N I1 M L delta eps A1 S : ℝ)
    (hN : 0 < N) (hI1 : 0 < I1) (hM : 0 < M) (hL : 0 < L)
    (hd0 : 0 ≤ delta) (hd1 : delta < 1) (he : 0 ≤ eps)
    (hA1 : N * I1 * (1 - delta) ≤ A1)
    (hS : S ≤ N * (2 * M ^ 2 / 3) * L * (1 + eps)) (hSpos : 0 < S) :
    (3 * I1 ^ 2 / (2 * M ^ 2)) * (N / L) * ((1 - delta) ^ 2 / (1 + eps)) ≤ A1 ^ 2 / S := by
  have hI2 : 0 < 2 * M ^ 2 / 3 := by positivity
  have h := InstanceFront.main_term_kernel N I1 (2 * M ^ 2 / 3) L delta eps A1 S
    hN hI1 hI2 hL hd0 hd1 he hA1 hS hSpos
  have hcoef : I1 ^ 2 / (2 * M ^ 2 / 3) = 3 * I1 ^ 2 / (2 * M ^ 2) := by
    field_simp [ne_of_gt hM]
    ring
  rw [hcoef] at h
  exact h

/-- **逐 N 显式充分条件核**：若 $\mathfrak P_{\min}>1+C_0s$（$s$ 抽象 $\sqrt{N\ln N}$）
且 $(g-1)h\le s$，则 $\mathfrak P=A_1^2/S>1+C_0(g-1)h=T(N,C_0)$。
真消费 `main_term_kernel` 与 `threshold_kernel`。 -/
theorem explicit_threshold_kernel (N I1 I2 L delta eps A1 S g h C0 s : ℝ)
    (hN : 0 < N) (hI1 : 0 < I1) (hI2 : 0 < I2) (hL : 0 < L)
    (hd0 : 0 ≤ delta) (hd1 : delta < 1) (he : 0 ≤ eps)
    (hA1 : N * I1 * (1 - delta) ≤ A1)
    (hS : S ≤ N * I2 * L * (1 + eps)) (hSpos : 0 < S)
    (hC0 : 0 ≤ C0) (hgh : (g - 1) * h ≤ s)
    (hwin : 1 + C0 * s < (I1 ^ 2 / I2) * (N / L) * ((1 - delta) ^ 2 / (1 + eps))) :
    1 + C0 * (g - 1) * h < A1 ^ 2 / S := by
  have hm := InstanceFront.main_term_kernel N I1 I2 L delta eps A1 S
    hN hI1 hI2 hL hd0 hd1 he hA1 hS hSpos
  have ht := InstanceFront.threshold_kernel g h C0 s hC0 hgh
  linarith

/-- **合取登记**：本轮 3 条零占位核的相容性对账。 -/
theorem explicit_chain (N I1 I2 L delta eps A1 S g h C0 s M : ℝ)
    (hN : 0 < N) (hI1 : 0 < I1) (hI2 : 0 < I2) (hL : 0 < L)
    (hd0 : 0 ≤ delta) (hd1 : delta < 1) (he : 0 ≤ eps)
    (hA1 : N * I1 * (1 - delta) ≤ A1)
    (hS : S ≤ N * I2 * L * (1 + eps)) (hSpos : 0 < S)
    (hC0 : 0 ≤ C0) (hgh : (g - 1) * h ≤ s)
    (hwin : 1 + C0 * s < (I1 ^ 2 / I2) * (N / L) * ((1 - delta) ^ 2 / (1 + eps))) :
    1 + C0 * (g - 1) * h < A1 ^ 2 / S := by
  exact explicit_threshold_kernel N I1 I2 L delta eps A1 S g h C0 s
    hN hI1 hI2 hL hd0 hd1 he hA1 hS hSpos hC0 hgh hwin

end InstanceExplicit
end PPrime

import PPrime.InstanceExplicit

/-!
# PPrime.ClosedFormMain —— 闭式主项、几何级数余项与分段拼接的代数核（FB 轮）

对应 `/data/workspace/主线证明文档.md` 第 1.3/1.6 节与《解决的缺口表格.md》A 节（本轮增量）。

**本轮报告层结论落 Lean 的部分**：
1. $S=N I_2(\ln N-J_\Phi)$（由 $d\Psi_2=(\ln x)dx$ + Stieltjes），$A_1=NI_1(1+O(N^{-1/2}))$
   ⇒ **闭式主项** $\mathfrak P=\frac{I_1^2}{I_2}\frac{N}{L-J_\Phi}$，优于 EV(Y4)/EY 的一阶主项 $\frac{I_1^2}{I_2}\frac{N}{L}$。
2. 展开 $\frac{1}{1-J/L}=1+\frac J L+\frac{J^2}{L^2}+\frac{J^3}{L^2(L-J)}$ ⇒ 二阶系数 $C=J^2$、三阶系数 $D=J^3$
   （EY 的 $C\approx0.54$ 解析定标为 $J_\Phi^2\approx0.4895$，余项由 $D/L$ 与噪声解释）。
3. [PT2 Thm 4.1] 端点 $K(a)\sqrt{x/\ln^3x}\le T$、$K(a)=c/a$ ⇒ $\sqrt N\propto a L^{3/2}$，
   代入 $\delta_A=\frac{a\sqrt{2/3}V L^2}{I_1\sqrt N}$ 后 **$a$ 消去**，与 $a$ 无关（分段拼接无窄缝）。
4. 分段取 min 的抽象核：若存在某层满足逐 N 充分条件，则 hLower 的标量结论成立。

全部条件式标量前件、零占位；不接入 `PropPPhi Φ` 的新公理；$\delta_N,\varepsilon_S,A_1,S,N,L,J,a,c$ 均为标量。
-/

namespace PPrime
namespace ClosedFormMain

/-- **闭式主项核**：$A_1^2=(NI_1)^2$、$S=NI_2(L-J)$ ⇒ $\mathfrak P=A_1^2/S=\frac{I_1^2}{I_2}\frac{N}{L-J}$。
    真证 `field_simp`+`ring`（$N,I_2,L-J\ne0$）。 -/
theorem closed_form_kernel (N I1 I2 L J A1 S : ℝ)
    (hN : N ≠ 0) (hI2 : I2 ≠ 0) (hLJ : L - J ≠ 0)
    (hA1 : A1 ^ 2 = (N * I1) ^ 2) (hS : S = N * I2 * (L - J)) :
    A1 ^ 2 / S = (I1 ^ 2 / I2) * (N / (L - J)) := by
  rw [hA1, hS]
  field_simp [hN, hI2, hLJ]
  ring

/-- **闭式 ≥ 一阶主项**：$N>0,\ 0\le J<L$ ⇒ $\frac{I_1^2}{I_2}\frac{N}{L}\le\frac{I_1^2}{I_2}\frac{N}{L-J}$。
    真证 `div_le_div_of_nonneg_left` + `nlinarith`。 -/
theorem closed_form_ge_main (N I1 I2 L J : ℝ)
    (hN : 0 < N) (hI1 : 0 < I1) (hI2 : 0 < I2) (hJ : 0 ≤ J) (hJL : J < L) :
    (I1 ^ 2 / I2) * (N / L) ≤ (I1 ^ 2 / I2) * (N / (L - J)) := by
  have hL : 0 < L := by linarith
  have hLJ : 0 < L - J := by linarith
  have hc : 0 ≤ I1 ^ 2 / I2 := by positivity
  have hd : N / L ≤ N / (L - J) := by
    exact div_le_div_of_nonneg_left (le_of_lt hN) hLJ (by linarith : L - J ≤ L)
  exact mul_le_mul_of_nonneg_left hd hc

/-- **几何级数余项恒等式**（$C=J^2,\ D=J^3$ 的代数核）：
    $\frac{1}{1-J/L}=1+\frac JL+\frac{J^2}{L^2}+\frac{J^3}{L^2(L-J)}$。
    真证 `field_simp`+`ring`（$L\ne0,\ L-J\ne0$）。 -/
theorem geometric_expansion_kernel (L J : ℝ) (hL : L ≠ 0) (hLJ : L - J ≠ 0) :
    1 / (1 - J / L) = 1 + J / L + J ^ 2 / L ^ 2 + J ^ 3 / (L ^ 2 * (L - J)) := by
  field_simp [hL, hLJ]
  ring

/-- **[PT2] 端点 $a$ 消去核**：若 $\sqrt N = c\,a\,L^{3/2}$（层边界 $K(a)\sqrt{x/\ln^3x}\le T$ 的标量形式），
    则 $\delta_A=\frac{a\sqrt{2/3}V L^2}{I_1\sqrt N}=\frac{\sqrt{2/3}V\sqrt L}{I_1 c}$ 与 $a$ 无关（只 $\propto\sqrt L$）。
    用标量 $q=\sqrt L$、$w=\sqrt N$、$k=\sqrt{2/3}$ 抽象；真证 `field_simp`+`ring`。 -/
theorem deltaA_cancel_kernel (a k V I1 w q c : ℝ)
    (ha : a ≠ 0) (hq : q ≠ 0) (hw : w ≠ 0) (hI1 : I1 ≠ 0) (hc : c ≠ 0)
    (hw_eq : w = c * a * q ^ 3) :
    a * k * V * q ^ 4 / (I1 * w) = k * V * q / (I1 * c) := by
  rw [hw_eq]
  field_simp [ha, hq, hI1, hc]
  ring

/-- **分段拼接抽象核**：若存在某层使 $\mathfrak P_{\min}>1+C_0s$ 且层内门槛上界成立，
    则 $\mathfrak P_{\min}>1+C_0(g-1)h$。真消费 `InstanceExplicit.explicit_threshold_kernel`
    的层级结论（`threshold_kernel` 的抽象 $s$ 形式），并给 $\min$ 型选择的存在量词登记。 -/
theorem layer_stitch_kernel (N I1 I2 L delta eps A1 S g h C0 s : ℝ)
    (hN : 0 < N) (hI1 : 0 < I1) (hI2 : 0 < I2) (hL : 0 < L)
    (hd0 : 0 ≤ delta) (hd1 : delta < 1) (he : 0 ≤ eps)
    (hA1 : N * I1 * (1 - delta) ≤ A1)
    (hS : S ≤ N * I2 * L * (1 + eps)) (hSpos : 0 < S)
    (hC0 : 0 ≤ C0) (hgh : (g - 1) * h ≤ s)
    (hwin : 1 + C0 * s < (I1 ^ 2 / I2) * (N / L) * ((1 - delta) ^ 2 / (1 + eps))) :
    1 + C0 * (g - 1) * h < A1 ^ 2 / S := by
  exact InstanceExplicit.explicit_threshold_kernel N I1 I2 L delta eps A1 S g h C0 s
    hN hI1 hI2 hL hd0 hd1 he hA1 hS hSpos hC0 hgh hwin

/-- **合取登记**：本轮 5 条零占位核的相容性对账（闭式主项、单调、几何余项、$a$ 消去、拼接）。 -/
theorem closed_form_chain (N I1 I2 L J A1 S a k V w q c : ℝ)
    (hN : 0 < N) (hI1 : 0 < I1) (hI2 : 0 < I2) (hJ : 0 ≤ J) (hJL : J < L)
    (hA1 : A1 ^ 2 = (N * I1) ^ 2) (hS : S = N * I2 * (L - J))
    (ha : a ≠ 0) (hq : q ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0) (hw_eq : w = c * a * q ^ 3) :
    A1 ^ 2 / S = (I1 ^ 2 / I2) * (N / (L - J)) ∧
    (I1 ^ 2 / I2) * (N / L) ≤ (I1 ^ 2 / I2) * (N / (L - J)) ∧
    1 / (1 - J / L) = 1 + J / L + J ^ 2 / L ^ 2 + J ^ 3 / (L ^ 2 * (L - J)) ∧
    a * k * V * q ^ 4 / (I1 * w) = k * V * q / (I1 * c) := by
  have hL : L ≠ 0 := by linarith
  have hLJ : L - J ≠ 0 := by linarith
  exact ⟨closed_form_kernel N I1 I2 L J A1 S (ne_of_gt hN) (ne_of_gt hI2) hLJ hA1 hS,
         closed_form_ge_main N I1 I2 L J hN hI1 hI2 hJ hJL,
         geometric_expansion_kernel L J hL hLJ,
         deltaA_cancel_kernel a k V I1 w q c ha hq hw (ne_of_gt hI1) hc hw_eq⟩

end ClosedFormMain
end PPrime

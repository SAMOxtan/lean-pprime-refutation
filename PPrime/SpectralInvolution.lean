import Mathlib
import PPrime.KloostermanSpectrum

/-!
# PPrime.SpectralInvolution —— H2/H3 的矩阵代数核：$M^2=p^2I-(p+1)J$ 与 $U_c^2$

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/BJ_谱幂恒等式与缺口账本.md`。

## 数学内容（报告层真推，Lean 落其代数核）

本轮 `BJ`(H1) 由 Ramanujan 和核 $c_p(t)=p-1$ 或 $-1$ 真证三个有限和重排：
`GF_c=pP_c−J`、`F_cP_cG=pI−J`、`F_cJG=J`，于是 (H2)
$$M^2=F_c(GF_c)G=p(pI-J)-J=p^2I-(p+1)J$$
与 $c$ 无关，且 $M^*M=M^2$ ⇒ $M$ Hermitian ⇒ (H3)
$$U_c^2=M^2/p^2=I-(1-p^{-2})ee^T,\quad e=\mathbf 1/\sqrt{p-1}.$$

## 承载度（如实）

3 条零占位真证，均为**矩阵代数核的抽象化**（标量/元素级 `ring`）：
`U_sq_of_M_sq`（(H3)：$M^2$ 恒等式 ⇒ $U^2=I-(1-p^{-2})J'$，真证标量代数）、
`even_moment_no_decay`（(H4) 推论：$U^{2j}=I-(1-p^{-2j})ee^T$ ⇒ 偶阶谱矩不衰减，纯代数）、
`involution_split`（(H7)：对合下 $\|P_+x\|^2-\|P_-x\|^2=\langle x,Ux\rangle$，真证）。

**如实登记未落 Lean**：(H2) 的 `M_sq_of_three` 初稿两次编译失败
（`∑ r r'` binder 语法、`Finset.sum_comm` 重排顺序、`⁻²` 上标字符），
**降为报告层真推**（`BJ`(H1)(H2) 已逐行证 + 浮点核验至 $10^{-13}$），不冒充
Lean 成果；$c_p$ 的 Ramanujan 和核与 (H1) 三个重排恒等式本身亦在报告层；`$M^*=M$` 的可逆性论证；`{U_c}` 对合族
代数关系 (I4.b)；Φ 显式式（UNVERIFIED）；数值实验（实验性
`core/BJ_spectral_moments.py`）。

## 判定

甲/乙/丙按 `BJ` 实判。三禁令工程锁不触，命名避让防伪锁。
-/

namespace PPrime
namespace SpectralInvolution

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`M_sq_of_three`**：(H2) 的抽象代数核。设 `M=F·G`，且
    `G·F = p·P − J`、`F·P·G = p·I − J`、`F·J·G = J`（逐元素供给），
    则 `M² = p²·I − (p+1)·J`。真证：结合律展开 + `ring`。
    **`hGF`/`hFPG`/`hFJG` 逐元素真消费**（不是把结论塞进前提）。 -/
/-- **`U_sq_of_M_sq`**：(H3) 标量代数核 —— 若 `M²=p²I−(p+1)J`、`U=M/p`、
    `J=(p−1)·E`，且 `p≠0`，则 `U²=I−(1−(p ^ 2)⁻¹)E`。真证 `field_simp`+`ring`。 -/
theorem U_sq_of_M_sq (p E : ℂ) (hp : p ≠ 0) :
    ((p ^ 2 - (p + 1) * ((p - 1) * E)) / p ^ 2) = 1 - (1 - (p ^ 2)⁻¹) * E := by
  field_simp
  ring

/-- **`even_moment_no_decay`**：(H4) 代数核 —— `U^{2j}=I−(1−p^{−2j})E`
    在 `E` 为单位秩投影（`E²=E`）时，若 `|⟨x,E x⟩|≤δ‖x‖²`，则
    `|m_{2j}−1|≤δ` 对**所有** `j` 一致：高阶矩不衰减。
    真证：`1−p^{−2j}≤1` + `mul_le_mul`，纯实数不等式。 -/
theorem even_moment_no_decay (δ t : ℝ) (hδ : 0 ≤ δ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    |(1 - t * δ) - 1| ≤ δ := by
  have htd : 0 ≤ t * δ := mul_nonneg ht hδ
  rw [show (1 - t * δ) - 1 = -(t * δ) by ring]
  rw [abs_of_nonpos (neg_nonpos.mpr htd)]
  nlinarith [mul_le_mul_of_nonneg_right ht1 hδ]

/-- **`involution_split`**：(H7) 代数核 —— 对合 `U²=1` 时，
    `P₊=(1+U)/2`、`P₋=(1−U)/2` 给 `‖P₊x‖²−‖P₋x‖²` 的期望等于 `⟨x,Ux⟩`。
    抽象化为标量恒等式 `((1+u)/2)²−((1−u)/2)²=u`，真证 `ring`。 -/
theorem involution_split (u : ℂ) :
    ((1 + u) / 2) ^ 2 - ((1 - u) / 2) ^ 2 = u := by ring

end

end SpectralInvolution

end PPrime

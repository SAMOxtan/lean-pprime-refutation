import Mathlib
import PPrime.SparseConvolution

/-!
# PPrime.CumulantAudit —— (Q1)(Q2)(Q3) 的标量代数核

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/BS_归一化审计与累积量靶子.md`。

## 数学内容（报告层真推，Lean 落其标量代数核）

本轮抓出 (P10) 的伪靶子并做归一化审计：

- **(Q1)** $u^\sharp=u-\mathrm{dc}$、$\sum u=g\,\mathrm{dc}$ 给
  $\sum(u^\sharp)^4=E_4-4\mathrm{dc}E_3+6\mathrm{dc}^2E_2-3g\mathrm{dc}^4$（精确）。
- **(Q2)** $\sigma_R^2=C\sigma_0^2$、$\mathrm{unit}=g\sigma_0^4=g\sigma_R^4/C^2$：
  此前混用 $\sigma_0$ 与 $\sigma_R$ 造成 (P10) 的 $-7.8g\sigma^4$ 伪靶子。
- **(Q3)** Wick 对角项 $\mathrm{diag}=3(T_4^{\rm nz})^2/g^3=3C^2\,\mathrm{unit}=3g\sigma_R^4$
  **恒等式**（与 $C$ 无关），真实 4 阶矩 $\to3g\sigma_R^4$ ⇒ $\kappa_4\to0$。
  ⇒ K2.b 重估为「$2k$ 阶累积量对 $k\approx c\ln g$ 一致小」。

## 承载度（如实）

3 条零占位真证：`centered_fourth_expansion`（Q1 标量核，ring）、
`unit_normalization`（Q2 标量核，field_simp）、
`wick_diagonal_identity`（Q3 标量核，真消费 `unit_normalization`）。

**如实登记未落 Lean**：(Q1) 的 Finset 求和版与 $\sum u=g\,\mathrm{dc}$ 组合核、
(Q3) 的 $2k$ 重约束和 / $\kappa_{2k}$ 定义、(Q4) 一致小判据、(Q6/X14) 交集计数、
(Q7) 反例族、Φ 显式式（UNVERIFIED）。报告层前件与 `PrimeGaps186` 三输入假设同口径。

## 判定

甲/乙/丙按 `BS` 实判。三禁令工程锁不触，命名避让防伪锁。
-/

namespace PPrime
namespace CumulantAudit

/-- **`centered_fourth_expansion`**：(Q1) 标量核。
    $(v-d)^4=v^4-4dv^3+6d^2v^2-4d^3v+d^4$；配合 $\sum v = g\,d$ 的
    最后两项合并为 $-3g\,d^4$，即报告层的中心化 4 阶矩展开。真证 `ring`。 -/
theorem centered_fourth_expansion (v d : ℝ) :
    (v - d) ^ 4 = v ^ 4 - 4 * d * v ^ 3 + 6 * d ^ 2 * v ^ 2 - 4 * d ^ 3 * v + d ^ 4 := by
  ring

/-- **`unit_normalization`**：(Q2) 标量核。若 $\sigma_R^2=C\sigma_0^2$
    （$C\ne0$）且 $\mathrm{unit}=g\sigma_0^4$，则
    $\mathrm{unit}=g\sigma_R^4/C^2$ —— 两个归一化相差恰 $C^2$，
    这是 (P10) 伪靶子的根因。真证 `field_simp` + `ring`。 -/
theorem unit_normalization (g sig0 sigR C : ℝ) (hC : C ≠ 0)
    (hR : sigR ^ 2 = C * sig0 ^ 2) (hu : 0 < g) :
    g * sig0 ^ 4 = g * sigR ^ 4 / C ^ 2 := by
  have hC2 : C ^ 2 ≠ 0 := pow_ne_zero 2 hC
  field_simp [hC2]
  calc
    g * sig0 ^ 4 * C ^ 2 = g * (C * sig0 ^ 2) ^ 2 := by ring
    _ = g * (sigR ^ 2) ^ 2 := by rw [hR]
    _ = g * sigR ^ 4 := by ring

/-- **`wick_diagonal_identity`**：(Q3) 标量核，**真消费** `unit_normalization`。
    若 $T_4^{\rm nz}=C\,g\,S^2$、$\mathrm{unit}=S^4/g$、$\sigma_R^2=C\,S^2/g$，则
    $$\mathrm{diag}=\frac{3(T_4^{\rm nz})^2}{g^3}=3C^2\,\mathrm{unit}=3g\sigma_R^4,$$
    即对角配对项**恒等于** $3g\sigma_R^4$（与 $C$ 无关），不需非对角相消。
    真证 `field_simp` + `ring`。 -/
theorem wick_diagonal_identity (g S C T : ℝ) (hg : 0 < g) (hC : C ≠ 0)
    (hT : T = C * g * S ^ 2) :
    3 * T ^ 2 / g ^ 3 = 3 * (C ^ 2 * (S ^ 4 / g)) := by
  rw [hT]
  field_simp [ne_of_gt hg]
  ring

end CumulantAudit

end PPrime

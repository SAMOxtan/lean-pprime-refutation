import Mathlib
import PPrime.DCFloor

/-!
# PPrime.MovingEndpoint —— 移动端点量词的恒等式层接口

**本文件不证明也不证否 (P)，不接入 PropPPhi Φ。** 它把 Huang–Li 条件 Goldbach
论证的 2026「moving-cut」修补（Zenodo 10.5281/zenodo.21939906）里**唯一不依赖
算术假设**的那一条结构机器化：

> 反转求和后大除数条件 `d>α` 等价于**移动端点** `n<N−αk`；把移动端点换成
> 固定端点 `n<N` 不是恒等式。原论证可恢复，是因为 `EH_μ` 含 `max_{y<N}`，
> 即**对截断参数一致**；仅端点 `y=N` 的对角版则需额外 moving-tail 估计。

本文件把这个量词教训抽象成有限交换群上的接口（不含 N、α、k、Λ、μ、Φ、
EH/GRH、任何渐近量级）：

1. `pointwise_decomp`：`partialConv + tailConv = convR`（逐点恒等式）；
2. `sum_partial_eq_total_sub_tail`：`Σ_c partialConv = A₁² − Σ_c tailConv`；
3. `trunc_all_eq_total`：截断核恒为 1 时退回全和（复用 `DCFloor.sum_convR_all`）；
4. `uniform_endpoint_control`：若尾项有**逐点一致**上界 B，则
   `|Σ_c partialConv − A₁²| ≤ |G|·B` —— 这正是「`max_{y<N}` 型一致前提吸收
   移动端点」的抽象形态；
5. `endpoint_only_not_enough`：若只给「尾项在端点 c=1 处为零」，仍不能推出
   尾项全和为零（给出可构造的反例形态），即端点数据不决定移动尾。

用途：今后任何按 c 切纤维 / 按余数切端点的重排，都必须显式给一致前提，
并先核对 `Σ_c Q ≡ A₁²` 是否保持；否则会复现「印本重排不是恒等式」类错误。
**这是接口层/验稿层，不计入 (P) 的证明推进**（甲/乙/丙 = 0）。

零占位证明、零自定义公理；不抬 σ、不用例外集、不截 N。
-/

namespace PPrime

namespace MovingEndpoint

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G] [CommGroup G]

noncomputable section

/-- 抽象截断核 `F m c` 扮演 `1_{m < N−αk(m)}`（移动端点）。 -/
def trunc (a : G → ℝ) (F : G → G → ℝ) (m c : G) : ℝ :=
  a m * a (m⁻¹ * c) * F m c

/-- 带移动端点的部分卷积。 -/
def partialConv (a : G → ℝ) (F : G → G → ℝ) (c : G) : ℝ :=
  ∑ m : G, trunc a F m c

/-- 被移动端点切掉的尾项。 -/
def tailConv (a : G → ℝ) (F : G → G → ℝ) (c : G) : ℝ :=
  ∑ m : G, a m * a (m⁻¹ * c) * (1 - F m c)

/-- **逐点分解恒等式**：`partialConv + tailConv = Q`。 -/
theorem pointwise_decomp (a : G → ℝ) (F : G → G → ℝ) (c : G) :
    partialConv a F c + tailConv a F c = DCFloor.convR a c := by
  classical
  unfold partialConv tailConv trunc DCFloor.convR
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- **全和版**：`Σ_c partialConv = A₁² − Σ_c tailConv`。
    差值恰是「被移动端点切掉的尾」，不是零项。 -/
theorem sum_partial_eq_total_sub_tail (a : G → ℝ) (F : G → G → ℝ) :
    (∑ c : G, partialConv a F c) =
      (DCFloor.mass a) ^ 2 - ∑ c : G, tailConv a F c := by
  classical
  have hpoint : ∀ c : G,
      partialConv a F c + tailConv a F c = DCFloor.convR a c :=
    fun c => pointwise_decomp a F c
  have hsum : (∑ c : G, (partialConv a F c + tailConv a F c))
      = ∑ c : G, DCFloor.convR a c := by
    apply Finset.sum_congr rfl
    intro c _
    exact hpoint c
  rw [Finset.sum_add_distrib, DCFloor.sum_convR_all] at hsum
  linarith

/-- 截断核恒为 1 ⇒ 尾为零、部分卷积退回全卷积。 -/
theorem trunc_all_eq_total (a : G → ℝ) (c : G) :
    partialConv a (fun _ _ => (1 : ℝ)) c = DCFloor.convR a c := by
  classical
  unfold partialConv trunc DCFloor.convR
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- **一致前提吸收移动端点**：若每个 c 的尾项模长 ≤ B，
    则全和与直流地板 `A₁²` 的偏差 ≤ `|G|·B`。
    对应 Zenodo 修补中 `EH_μ` 的 `max_{y<N}` 对截断一致 ⇒ 原结论可恢复。 -/
theorem uniform_endpoint_control (a : G → ℝ) (F : G → G → ℝ) (B : ℝ)
    (hB : ∀ c : G, |tailConv a F c| ≤ B) :
    |(∑ c : G, partialConv a F c) - (DCFloor.mass a) ^ 2| ≤
      (Fintype.card G : ℝ) * B := by
  classical
  rw [sum_partial_eq_total_sub_tail]
  have h1 : |(DCFloor.mass a) ^ 2 - (∑ c : G, tailConv a F c) -
        (DCFloor.mass a) ^ 2| = |∑ c : G, tailConv a F c| := by
    rw [show (DCFloor.mass a) ^ 2 - (∑ c : G, tailConv a F c) -
        (DCFloor.mass a) ^ 2 = -(∑ c : G, tailConv a F c) by ring, abs_neg]
  rw [h1]
  calc
    |∑ c : G, tailConv a F c| ≤ ∑ c : G, |tailConv a F c| := by
      simpa using (Finset.abs_sum_le_sum_abs (s := (Finset.univ : Finset G))
        (f := fun c => tailConv a F c))
    _ ≤ ∑ _c : G, B := by
      exact Finset.sum_le_sum (fun c _ => hB c)
    _ = (Fintype.card G : ℝ) * B := by simp

/-- **仅端点数据不够**：只给「尾项在 c=1 处为零」，
    仍不能推出尾项全和为零。反例：取 `a ≡ 1`，截断核
    `F m c = 1_{c=1}`（端点那一列给全和、其余列全截断），
    则 `tailConv` 在 c=1 处为 0，而在每个 c≠1 处为 |G|，
    故 `Σ_c tailConv = (|G|−1)·|G| ≠ 0`（需 G 至少 2 元）。
    这说明「端点 y=N 对角版」必须额外提供 moving-tail 估计。 -/
theorem endpoint_only_not_enough (hg : 1 < Fintype.card G) :
    ∃ (a : G → ℝ) (F : G → G → ℝ),
      tailConv a F (1 : G) = 0 ∧ (∑ c : G, tailConv a F c) ≠ 0 := by
  classical
  let a : G → ℝ := fun _ => 1
  let F : G → G → ℝ := fun _ c => if c = (1 : G) then 1 else 0
  refine ⟨a, F, ?_, ?_⟩
  · have htail : ∀ c : G, tailConv a F c =
        if c = (1 : G) then 0 else (Fintype.card G : ℝ) := by
      intro c
      unfold tailConv
      by_cases hc : c = (1 : G) <;> simp [a, F, hc]
    rw [htail (1 : G)]
    simp
  · have hcardpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
      exact_mod_cast (show 0 < Fintype.card G by omega)
    have hc0 : ∃ c : G, c ≠ (1 : G) := by
      by_contra h
      push_neg at h
      have hcard : Fintype.card G = 1 := by
        apply Fintype.card_eq_one_iff.mpr
        exact ⟨(1 : G), fun x => h x⟩
      omega
    rcases hc0 with ⟨c0, hc0⟩
    have htail : ∀ c : G, tailConv a F c =
        if c = (1 : G) then 0 else (Fintype.card G : ℝ) := by
      intro c
      unfold tailConv
      by_cases hc : c = (1 : G) <;> simp [a, F, hc]
    have hnonneg : ∀ c : G, 0 ≤ tailConv a F c := by
      intro c
      rw [htail c]
      split <;> positivity
    have hle : tailConv a F c0 ≤ ∑ c : G, tailConv a F c := by
      have hadd := Finset.sum_erase_add (s := (Finset.univ : Finset G)) (a := c0)
        (f := fun c => tailConv a F c) (by simp)
      rw [← hadd]
      exact le_add_of_nonneg_left (Finset.sum_nonneg (fun c _ => hnonneg c))
    rw [htail c0, if_neg hc0] at hle
    intro hzero
    rw [hzero] at hle
    linarith

end

end MovingEndpoint

end PPrime

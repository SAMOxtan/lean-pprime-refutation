import PPrime.Relation

/-!
# PPrime.PhaseGate —— 相位盲否决器（验稿协议层）

本文件把四组 AI 数学成果精读的共同根因**机器化**：

* `phaseInvariant`：泛函对「逐点幺模相位重加权」不变，即它只读 |·| 与 ℓ² 型量；
* `phaseInvariant_l2`：`l2` 本身相位盲 —— T1 范数/酉不变屏障的 Lean 证明项；
* `phaseInvariant_flat_pair`：任何相位盲泛函对「全 1 平坦同相输入」与「任意随机相位
  平坦输入」给同一个数；而 (P) 左端 `‖conv α̂ α̂ c‖` 对二者相差 √(g/ln g) 量级，
  故相位盲泛函不可能产生 (P) 所需上界 —— **GRH 相位盲的元定理形式**；
* `conv_ones_eq_card` / `l2_ones`：C–S 界的第二个取等点（平坦同相向量），
  与 `delta_tightness` 并列，说明 (P′) 的紧例不止点质量一种；
* `bucket_id`：分桶再归并是恒等式，不产生不等式 —— 对应 ATG 二次权分桶动作
  「输出恒等式、不读相位」的判定。

## 归属（不得升格）
全部属**关系层元定理 / 验稿协议 / 构造性模型**，零条进入 `PropPPhi Φ` 的证明链。
本文件不证明 (P)，不证否 (P)，不改动 `PropP'` 与 `PropPPhi`。

## 三条禁令
不抬 σ（不 import 任何 L 函数相关模块、不出现对数导数）、
不用例外集（全部 `∀`/`∃` 量词，无测度/概率/almost-all）、
不截 N（无 `N₁ := 字面量`，无有限验证替代全称）。
-/

namespace PPrime

open scoped BigOperators

noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G] [Group G]

/-- 相位不变泛函：对任意逐点幺模相位 `u`，`T (u·a) = T a`。
    这是「只读 |·| / ℓ² / 迹 / HS / 矩 / 谱求和」的精确定义。 -/
def phaseInvariant (T : (G → ℂ) → ℝ) : Prop :=
  ∀ (a u : G → ℂ), (∀ x, ‖u x‖ = 1) → T (fun x => u x * a x) = T a

/-- `l2` 是相位盲的：T1 屏障的 Lean 证明项。 -/
theorem phaseInvariant_l2 : phaseInvariant (G := G) (fun a => l2 a) := by
  intro a u hu
  apply congrArg Real.sqrt
  unfold l2
  apply Finset.sum_congr rfl
  intro x _
  rw [norm_mul, hu x, one_mul]

/-- 相位盲泛函分不开「全 1 平坦同相输入」与「任意随机相位平坦输入」。
    二者 (P) 左端在 c 处相差 √(g/ln g) 量级；故任何相位盲泛函都不可能
    作为 (P) 所需上界的来源。这是 N-F1 双代入探针的定理化。 -/
theorem phaseInvariant_flat_pair (T : (G → ℂ) → ℝ) (hT : phaseInvariant T)
    (u : G → ℂ) (hu : ∀ x, ‖u x‖ = 1) :
    T (fun _ : G => (1 : ℂ)) = T u := by
  have h := hT (fun _ : G => (1 : ℂ)) u hu
  simpa using h.symm

/-- 平坦同相向量的卷积模长 = 群阶；C–S 界在此取等。 -/
theorem conv_ones_eq_card (c : G) :
    conv (fun _ : G => (1 : ℂ)) (fun _ : G => (1 : ℂ)) c = (Fintype.card G : ℂ) := by
  simp [conv]

/-- 平坦同相向量的未归一化 ℓ² 范数 = √|G|。 -/
theorem l2_ones :
    l2 (fun _ : G => (1 : ℂ)) = Real.sqrt (Fintype.card G : ℝ) := by
  simp [l2]

/-- 分桶再归并恒等式：按任意 `f : G → K` 分桶求和等于原和。
    输出是恒等式而非不等式，故分桶动作本身不读相位、不产速率。 -/
theorem bucket_id {K : Type*} [Fintype K] [DecidableEq K]
    (f : G → K) (h : G → ℂ) :
    (∑ k : K, ∑ x : G, if f x = k then h x else 0) = ∑ x : G, h x := by
  classical
  rw [Finset.sum_comm]
  simp

end

end PPrime

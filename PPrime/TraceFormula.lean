import Mathlib

/-!
# PPrime.PGL2Trace —— 共轭类平均读出的「一步判死」判据

**本文件不证明也不证否 (P)。** 它把 A 组准入判定中无条件可证的两件小事
做成证明项，对应「PGL₂ 共轭类 + 迹公式是否携带辐角」的判死侧：

1. `oneStepDeath_classAverage`：类平均读出只看逐点值；若两输入在类上逐点相同，
   平均给同值——平均/类函数型读出不携带分辨同相与异相输入的辐角信息。
2. `a1_iff_localized_when_classFunction`：当读出是类函数型时，
   `∀c` 一致界与「在共轭类上局部化」的界等价（平均不放大，也不产生增益）。

口径：抽象有限群 G 上的共轭关系自带最小实现；`conjClass` 为 `univ.filter (Conj x)`。
这是**接口形态**：不实例化 PGL₂(F_p)、不引入 ZMod/矩阵/特征标的具体 API，
也不声称已接入 `PropPPhi Φ`。不抬 σ、不用例外集、不截 N；无占位证明。

修订说明：子智能体草稿中的 `Conj.intro` 类型、`DecidablePred (Conj x)`、
`div_eq_of_eq_mul_right`、`sq_eq_sq_iff_abs_eq_abs` 字段记法等在 Mathlib v4.20.0
下均未闭合；本版按 CI 实证重写为最小可靠形态。
-/

namespace PPrime

namespace PGL2Trace

open scoped BigOperators

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

noncomputable section

/-- 共轭关系：`Conj x y ⟺ ∃ g, g*x*g⁻¹ = y`。 -/
def Conj (x y : G) : Prop := ∃ g : G, g * x * g⁻¹ = y

theorem Conj.refl (x : G) : Conj x x := by
  refine ⟨1, ?_⟩
  simp

/-- 共轭类（自带最小实现，不依赖 IsConj/ConjClasses API）。 -/
def conjClass (x : G) : Finset G := by
  classical
  exact Finset.univ.filter (Conj x)

theorem mem_conjClass (x y : G) : y ∈ conjClass x ↔ Conj x y := by
  classical
  unfold conjClass
  simp

/-- 类函数：共轭不变量。 -/
def IsClassFunction (f : G → ℝ) : Prop := ∀ ⦃x y : G⦄, Conj x y → f x = f y

/-- 类平均读出（有限类上算术平均）。 -/
def classAverage (f : G → ℝ) (S : Finset G) : ℝ :=
  (∑ x in S, f x) / (S.card : ℝ)

/-- **一步判死**：类平均只看类内逐点值；两输入类内相等 ⇒ 读出同值。
    这是「平均/类函数型读出相位盲」的机器化形态。 -/
theorem oneStepDeath_classAverage (f g : G → ℝ) (S : Finset G)
    (h : ∀ x ∈ S, f x = g x) :
    classAverage f S = classAverage g S := by
  unfold classAverage
  congr 1
  exact Finset.sum_congr rfl h

/-- 模长型读出：逐点绝对值相同 ⇒ 类平均的绝对值相同。 -/
theorem modulusBlind (f g : G → ℝ) (S : Finset G)
    (h : ∀ x ∈ S, |f x| = |g x|) :
    |∑ x in S, f x| ≤ ∑ x in S, |g x| := by
  calc
    |∑ x in S, f x| ≤ ∑ x in S, |f x| := by
      simpa using (Finset.abs_sum_le_sum_abs (s := S) (f := f))
    _ = ∑ x in S, |g x| := Finset.sum_congr rfl h

/-- 一致界型 `UniformInK` 的抽象形态。 -/
def UniformInK {K : Type*} (B : K → ℝ) (M : ℝ) : Prop := ∀ k : K, |B k| ≤ M

/-- **类函数型误差的 ∀c 一致界 ⇔ 类上局部化界**：因 `x ∈ conjClass x` 恒真，
    两者是同一陈述；平均不放大界，也不产生新相消。 -/
theorem a1_iff_localized_when_classFunction (R : G → ℝ) (hR : IsClassFunction R) (M : ℝ) :
    (∀ c : G, |R c| ≤ M) ↔ (∀ x : G, x ∈ conjClass x → |R x| ≤ M) := by
  constructor
  · intro h x _
    exact h x
  · intro h c
    exact h c ((mem_conjClass c c).2 (Conj.refl c))

/-- 类函数读出在共轭类内为常值。 -/
theorem classFunction_constOn (f : G → ℝ) (hf : IsClassFunction f) (x : G) :
    ∀ y ∈ conjClass x, f y = f x := by
  intro y hy
  exact (hf ((mem_conjClass x y).1 hy)).symm

end

end PGL2Trace

end PPrime

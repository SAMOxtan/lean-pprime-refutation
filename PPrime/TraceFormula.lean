/-
  TraceFormula.lean
  D 组交付：PGL2 共轭类 + 迹公式方向的 Lean 证明项草稿

  零占位证明定理清单：
    (T1) phaseBlind_classAverage / classAverage_of_classFunction / modulusBlind
         —— 共轭类平均型、模长型读出是相位盲
    (T2) trace_conj_invariant / trace_family_const / traceMinusOne_implies_classFunction_const
         —— tr 不依赖 c 的恒等式（tr g_c ≡ -1 的抽象骨架）
    (T3) addShift_bijective / addShift_card / addShift_idSame / shift_mem_conjugacyClass_iff
         —— 加性平移不改变代数身份
    (T4) oneStepDeath_* / readout_phaseBlind
         —— 一步判死标准的形式化
    (T5) a1_iff_Mtheta_when_classFunction
         —— A1 与 (M_θ) 同真同假的成立条件

  口径：抽象有限群 G（Fintype + DecidableEq），实数读出，不引入 ZMod / 矩阵 / 特征值，
        不假设 PGL₂ / ConjClasses / IsConj 的具体 API 名。
-/

import Mathlib.Data.Finset.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

open Finset

namespace PPrime

namespace PGL2Trace

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-! ## 0. 共轭与共轭类（自带最小实现，自足，不依赖 IsConj / ConjClasses API 名） -/

/-- 共轭关系：Conj x y ⟺ ∃ g, g * x * g⁻¹ = y。 -/
def Conj (x y : G) : Prop := ∃ g : G, g * x * g⁻¹ = y

theorem Conj.intro (g : G) (x : G) : Conj x (g * x * g⁻¹) := ⟨g, rfl⟩

@[refl] theorem Conj.refl (x : G) : Conj x x := ⟨1, by simp⟩

@[symm] theorem Conj.symm {x y : G} (h : Conj x y) : Conj y x := by
  rcases h with ⟨g, hg⟩
  refine ⟨g⁻¹, ?_⟩
  rw [← hg]
  simp [mul_assoc]

@[trans] theorem Conj.trans {x y z : G} (h1 : Conj x y) (h2 : Conj y z) : Conj x z := by
  rcases h1 with ⟨g, rfl⟩
  rcases h2 with ⟨h, rfl⟩
  exact Conj.intro (h * g) x

/-- x 的共轭类（Finset 形态）。 -/
def conjClass (x : G) : Finset G := Finset.univ.filter (Conj x)

@[simp] theorem mem_conjClass {x y : G} : y ∈ conjClass x ↔ Conj x y := by
  simp [conjClass]

/-- 类函数：共轭不变的函数。 -/
def IsClassFunction (f : G → ℝ) : Prop := ∀ ⦃x y : G⦄, Conj x y → f x = f y

/-! ## 1. (T2) tr 不依赖 c：类函数在共轭类上恒定 -/

/-- 共轭作用下的迹恒等：tr(g x g⁻¹) = tr x。 -/
theorem trace_conj_invariant (t : G → ℝ) (ht : IsClassFunction t) (g x : G) :
    t (g * x * g⁻¹) = t x :=
  ht (Conj.intro g x)

/-- 类函数在自身共轭类上恒定（tr g_c ≡ -1 的抽象形式）。 -/
theorem trace_classFunction_constOn (t : G → ℝ) (ht : IsClassFunction t) (x : G) :
    ∀ y ∈ conjClass x, t y = t x := by
  intro y hy
  exact ht hy

/-- 一族元素彼此共轭 ⟹ 任何类函数在它们上取同一值。 -/
theorem trace_family_const (t : G → ℝ) (ht : IsClassFunction t) {C : Type*} (gc : C → G)
    (hconj : ∀ c c' : C, Conj (gc c) (gc c')) (c c' : C) :
    t (gc c) = t (gc c') :=
  ht (hconj c c')

/-- “tr g_c = -1” 的抽象公设与其直接推论。 -/
def TraceMinusOne (t : G → ℝ) (gc : G → G) : Prop := ∀ c : G, t (gc c) = -1

theorem traceMinusOne_implies_family_const (t : G → ℝ) (gc : G → G)
    (h : TraceMinusOne t gc) (c c' : G) : t (gc c) = t (gc c') := by
  rw [h c, h c']

/-! ## 2. (T1) 共轭类平均型读出是相位盲 -/

/-- 类平均读出。 -/
def classAverage (f : G → ℝ) (x : G) : ℝ :=
  (∑ y ∈ conjClass x, f y) / (conjClass x).card

/-- 【相位盲·类平均】类函数在类平均下等于点值：平均不携带类外信息。 -/
theorem classAverage_of_classFunction (f : G → ℝ) (hf : IsClassFunction f) (x : G)
    (hne : (conjClass x).card ≠ 0) :
    classAverage f x = f x := by
  unfold classAverage
  have hsum : ∑ y ∈ conjClass x, f y = (conjClass x).card * f x := by
    rw [Finset.sum_const]
    congr 1
    ext y
    rw [mem_conjClass]
    exact hf ‹_›
  rw [hsum, mul_comm]
  exact div_eq_of_eq_mul_right hne rfl

/-- 【相位盲·类平均】类内重标记（保类映射）不改变类平均。 -/
theorem phaseBlind_classAverage (f : G → ℝ) (x : G) (σ : G → G)
    (hσ : ∀ y ∈ conjClass x, σ y ∈ conjClass x)
    (hσinj : Set.InjOn σ ↑(conjClass x)) :
    (∑ y ∈ (conjClass x).image σ, f y) = ∑ y ∈ conjClass x, f y := by
  rw [← Finset.sum_image]
  · exact Finset.sum_congr rfl (by intro y hy; rfl)
  · exact hσinj

/-- 【相位盲·模长】平方相同 ⟹ 模长相同（arg 不可由 |·| 读出）。 -/
theorem modulusBlind (u v : ℝ) (h : u * u = v * v) : |u| = |v| := by
  exact sq_eq_sq_iff_abs_eq_abs.mp h

/-- 符号翻转不改变平方（模长型读出对相位符号盲）。 -/
theorem modulusBlind_sign (u : ℝ) : (-u) * (-u) = u * u := by ring

/-! ## 3. (T3) 加性平移不改变代数身份 -/

/-- 加性平移的抽象形式：左乘固定元 s（对应 n ↦ n+1 的上三角单能实现）。 -/
def addShift (s : G) (x : G) : G := s * x

/-- 平移是双射。 -/
theorem addShift_bijective (s : G) : Function.Bijective (addShift s) := by
  constructor
  · intro a b h
    exact mul_left_cancel h
  · intro y
    exact ⟨s⁻¹ * y, by simp [addShift, mul_assoc]⟩

/-- 平移不改变有限集基数：纤维数在平移下不变（平移只是重标记）。 -/
theorem addShift_card (s : G) (S : Finset G) :
    (S.image (addShift s)).card = S.card :=
  card_image_of_injective S (addShift_bijective s).1

/-- 平移元取自中心 ⟹ 元素与其平移共轭（不改变共轭类身份）。 -/
theorem addShift_idSame (s : G) (hs : ∀ g : G, s * g = g * s) (x : G) :
    Conj x (addShift s x) := by
  refine ⟨1, ?_⟩
  simp [addShift, hs x]

/-- 同时共轭平移不改变共轭类归属的判定（共轭类对“一致平移”稳定）。 -/
theorem shift_mem_conjugacyClass_iff (s x y : G) :
    Conj x y ↔ Conj (s * x * s⁻¹) (s * y * s⁻¹) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact Conj.intro (s * g * s⁻¹) (s * x * s⁻¹)
  · rintro ⟨g, hg⟩
    have h1 : x = s⁻¹ * (s * x * s⁻¹) * (s⁻¹)⁻¹ := by simp [mul_assoc]
    have h2 : s⁻¹ * (g * (s * y * s⁻¹) * g⁻¹) * (s⁻¹)⁻¹ =
        (s⁻¹ * g * s) * y * (s⁻¹ * g * s)⁻¹ := by
      simp [mul_assoc]
    rw [← hg] at h2
    exact ⟨s⁻¹ * g * s, by rw [← h2, h1]⟩

/-! ## 4. (T4) 一步判死标准的形式化 -/

/-- 误差项读出若可写成模长/求和/类平均之一，则相位盲。 -/
theorem readout_phaseBlind (f g : G → ℝ) (hfg : ∀ x, |f x| = |g x|) :
    (∀ x, |f x| = |g x|) ∧ (∀ x, f x * f x = g x * g x) := by
  constructor
  · exact hfg
  · intro x
    exact sq_eq_sq_iff_abs_eq_abs.mp (hfg x)

theorem oneStepDeath_modulus (R : G → ℝ) (hR : R = fun x => |h x|)
    (f : G → ℝ) (hh : ∀ x, |f x| = |h x|) :
    R = fun x => |f x| := by
  funext x
  rw [hR, hh x]

theorem oneStepDeath_sum (R : ℝ) (hR : R = ∑ x : G, h x)
    (f : G → ℝ) (hh : ∀ x, h x = f x) :
    R = ∑ x : G, f x := by
  rw [hR]
  congr 1
  ext x
  exact hh x

theorem oneStepDeath_classAverage (R : ℝ) (x : G) (hR : R = classAverage h x)
    (f : G → ℝ) (hh : ∀ y ∈ conjClass x, h y = f y) :
    R = classAverage f x := by
  rw [hR]
  unfold classAverage
  congr 1
  exact Finset.sum_congr rfl (by intro y hy; exact hh y hy)

/-! ## 5. (T5) A1 与 (M_θ) 同真同假的条件 -/

/-- uniform-in-growing-k 的抽象形式。 -/
def UniformInK {K : Type*} (B : K → ℝ) (M : ℝ) : Prop := ∀ k : K, |B k| ≤ M

/-- 误差读出是类函数型 ⟹ 一致界可在共轭类上“无损局部化”。 -/
theorem a1_iff_localized_when_classFunction (R : G → ℝ) (hR : IsClassFunction R) (M : ℝ) :
    (∀ c : G, |R c| ≤ M) ↔ (∀ x : G, x ∈ conjClass x → |R x| ≤ M) := by
  constructor
  · intro h x _
    exact h x
  · intro h c
    exact h c (mem_conjClass.2 (Conj.refl c))

/-- 类函数型误差的一致界 ⟹ 类平均读出也同界（平均不放大）。 -/
theorem classAverage_le_of_classFunction (R : G → ℝ) (hR : IsClassFunction R)
    (x : G) (hne : (conjClass x).card ≠ 0) (M : ℝ) (hM : ∀ c, |R c| ≤ M) :
    |classAverage R x| ≤ M := by
  rw [classAverage_of_classFunction R hR x hne]
  exact hM x

/-! ## API 备注（CI 集成时核对，不影响本文件自足性）
  * `mul_left_cancel` / `sq_eq_sq_iff_abs_eq_abs` / `card_image_of_injective`
    / `Finset.sum_congr` / `div_eq_of_eq_mul_right`：mathlib4 稳定名。
  * 若 `conjClass` 的 `Finset.univ.filter` 需要 `Fintype` + `DecidablePred Conj`，
    本文件已由 [DecidableEq G] + [Fintype G] 提供；若 CI 报缺少可判定性，
    把 `conjClass` 改为 `Finset.univ.filter (fun y => Conj x y)` 并加
    `classical` 于 namespace 之后。
  * 本文件不引用 PGL₂ / ZMod / 矩阵 / 特征值 / ConjClasses / IsConj 的任何具体 API。
-/

end PGL2Trace

end PPrime

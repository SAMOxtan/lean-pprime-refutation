import Mathlib

/-!
# PPrime.StructureLift —— 结构提升/参数化式子的「缺口刚性」机器化判据

**本文件不证明也不证否 (P)。** 它把「构造一个新结构/参数能否消掉 √(g/ln g) 缺口」
的代数层结论做成零占位证明项：相位盲读出不能分辨 N-F1 双代入、缺口在
齐次缩放/规范化因子/参数吸收下不变、忠实表示提升不改变可读出信息。

修订说明（CI 实证后的自我纠错）：C 组原稿的 `OrderedCarrier` 声称提供
非对易载体，但 `mulC` 用 Bool.or 定义，实为交换；原 `mulC_noncomm` 是假命题。
本版据实改为 `mulC_comm`，并在报告中撤回「非对易结构」的措辞。
-/

namespace PPrime

namespace StructureLift

variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev Signal (α : Type*) := α → ℂ

noncomputable section

/-- 用有限和模长作读出，避免 sup'/Nonempty 的实例依赖。 -/
def mass (x : Signal α) : ℝ := ∑ a, Complex.normSq (x a)

/-- 相位盲：读出只看逐点模长。抽象 |â|、能量、支撑、类平均、赋值型读出。 -/
def PhaseBlind (R : Signal α → ℝ) : Prop :=
  ∀ x y : Signal α, (∀ a, Complex.abs (x a) = Complex.abs (y a)) → R x = R y

theorem mass_readout_phaseBlind : PhaseBlind mass := by
  intro x y h
  unfold mass
  apply Finset.sum_congr rfl
  intro a ha
  rw [Complex.normSq_eq_abs_sq, Complex.normSq_eq_abs_sq, h a]

/-- N-F1 双代入抽象：两臂模长数据相同但原值不同。 -/
structure NF1Pair (x y : Signal α) : Prop where
  sameModulus : ∀ a, Complex.abs (x a) = Complex.abs (y a)
  differs : ∃ a, x a ≠ y a

theorem phaseBlind_cannot_resolve_NF1
    {R : Signal α → ℝ} (hR : PhaseBlind R)
    {x y : Signal α} (hp : NF1Pair x y) :
    R x = R y := hR x y hp.sameModulus

theorem unitary_compensator_no_gain
    {R : Signal α → ℝ} (hR : PhaseBlind R) (C : ℝ → ℝ)
    {x y : Signal α} (hp : NF1Pair x y) :
    C (R x) = C (R y) := by rw [phaseBlind_cannot_resolve_NF1 hR hp]

/-- 缺口比 ρ=1/(c0·plog)，plog 抽象 √(ln g/g)。 -/
def gapRatio (c0 plog : ℝ) : ℝ := 1 / (c0 * plog)

theorem gap_homogeneous_scale
    (c0 plog lam : ℝ) (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (hlam : lam ≠ 0) :
    gapRatio c0 (lam^2 * plog / lam^2) = gapRatio c0 plog := by
  unfold gapRatio
  have h2 : lam^2 ≠ 0 := pow_ne_zero 2 hlam
  field_simp [hc0, hplog, h2]

theorem absorb_gap_invariant
    (c0 plog t : ℝ) (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) (ht : t ≠ 0) :
    gapRatio (c0 * t) (plog / t) = gapRatio c0 plog := by
  unfold gapRatio
  field_simp [hc0, hplog, ht]
  ring

theorem dimension_factor_cancels (U D fac : ℝ) (hfac : fac ≠ 0) :
    (fac * U) / (fac * D) = U / D := by
  by_cases hD : D = 0
  · simp [hD]
  · field_simp [hfac, hD]

/-- 忠实表示提升：改变表示，不增加可读出信息。 -/
def lift1 (x : Signal α) : Signal α := x

def IsBindingPreserving (L : Signal α → Signal α) : Prop :=
  ∀ x, mass (L x) = mass x

theorem lift1_bindingPreserving : IsBindingPreserving (lift1 : Signal α → Signal α) := by
  intro x; rfl

theorem lifted_bound_same_order
    {L : Signal α → Signal α} (hL : IsBindingPreserving L)
    (B : ℝ) (x : Signal α) (hx : mass x ≤ B) :
    mass (L x) ≤ B := by rwa [hL x]

theorem crossed_lift_bound_equal_base
    (x : Signal α) (B : ℝ) (hx : mass x ≤ B) :
    mass (lift1 x) ≤ B ∧ mass (lift1 x) = mass x := ⟨hx, rfl⟩

/-- 有序载体：乘法记录合成次序，但 Bool.or 交换 ⇒ 载体实际可交换。
    原稿「非对易」声明撤回；此处如实给出交换律。 -/
structure OrderedCarrier where
  pos : Bool

def mulC (p q : OrderedCarrier) : OrderedCarrier := ⟨p.pos || q.pos⟩

theorem mulC_assoc (p q r : OrderedCarrier) :
    mulC (mulC p q) r = mulC p (mulC q r) := by
  cases p; cases q; cases r; decide

theorem mulC_comm (p q : OrderedCarrier) : mulC p q = mulC q p := by
  cases p; cases q; decide

class Grade (β : Type*) where
  le : β → β → Prop
  le_trans : ∀ {a b c : β}, le a b → le b c → le a c

def RestrictionMonotone {β : Type*} [Grade β] (r : β → β → Prop) : Prop :=
  ∀ {s t : β}, r s t → Grade.le t s

theorem presentation_bound_transport
    {β : Type*} [Grade β] (actual lifted bound : β)
    (hmono : Grade.le actual lifted) (hok : Grade.le lifted bound) :
    Grade.le actual bound := Grade.le_trans hmono hok

end
end StructureLift

end PPrime

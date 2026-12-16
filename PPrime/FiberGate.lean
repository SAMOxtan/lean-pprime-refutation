import Mathlib

/-!
# PPrime.FiberGate —— 本轮六组深研中真正无条件成立的恒等式层/验稿层

**本文件不证明也不证否 (P)。** 它把本轮六组推导中，不依赖 Φ 具体形式、
不依赖任何未证算术输入、且可机器核验的四件小事做成零占位证明项：

1. **纤维化重排恒等式**（R5 的 `B = Σ_u B_u` 抽象形态）：
   有限和按任意纤维函数 `f : ι → κ` 分解，`sum_fiberPart`。
2. **残差即其余纤维**（R4 的 `Δ(k,u) = B(k) − B_u(k) = Σ_{u'≠u} B_{u'}`）：
   `residual_eq_other_fibers`。这条是本轮最重要的一条：它把 R3 期待的
   「真实乘积相位被反演相位替换、误差可控」判为**定义层的重排**，验收 A 已坐实。
3. **三角不等式不送相消**（R3 的 `M₀ ≤ [G:H] M₁` 抽象形态）：
   `sum_le_card_mul_bound` —— 从分桶 sup 恢复全局 sup 至多乘桶数，无额外衰减。
4. **二次多项式根数 ≤ 2**（R4 的 `R(u)∈{0,1,2}` 在整环/素数模下的代数核）：
   `quad_roots_le_two`，用 `Polynomial.card_roots'`。合数模 `ZMod N` 非整环，
   故本条只在整环上陈述，文件头标明口径。

不抬 σ、不用例外集、不截 N；不含浮点、不含算术输入、不含自定义公理。
-/

namespace PPrime

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- 按纤维 `f i = k` 分桶的部分和。 -/
def fiberPart (f : ι → κ) (w : ι → ℝ) (k : κ) : ℝ :=
  ∑ i in Finset.univ.filter (fun i => f i = k), w i

lemma fiberPart_eq_sum_ite (f : ι → κ) (w : ι → ℝ) (k : κ) :
    fiberPart f w k = ∑ i, if f i = k then w i else 0 := by
  unfold fiberPart
  simpa using (Finset.sum_filter (s := (Finset.univ : Finset ι))
    (p := fun i => f i = k) (f := w))

/-- **纤维化重排恒等式**：各桶之和等于原和，无代价。 -/
theorem sum_fiberPart (f : ι → κ) (w : ι → ℝ) :
    (∑ k, fiberPart f w k) = ∑ i, w i := by
  simp_rw [fiberPart_eq_sum_ite]
  rw [Fintype.sum_prod_type]
  simp

/-- **残差恰是其余纤维之和**：`Δ = 全和 − 单桶 = Σ_{u'≠u} 桶`。 -/
theorem residual_eq_other_fibers (f : ι → κ) (w : ι → ℝ) (k0 : κ) :
    (∑ i, w i) - fiberPart f w k0 =
      ∑ k in Finset.univ.erase k0, fiberPart f w k := by
  have h := Finset.sum_erase_add (s := (Finset.univ : Finset κ))
    (f := fiberPart f w) (a := k0) (Finset.mem_univ k0)
  linarith [sum_fiberPart f w]

/-- 分桶绝对值之和被逐桶绝对值控制（无跨桶相消信息）。 -/
lemma abs_sum_fiber_le_sum_abs (f : ι → κ) (w : ι → ℝ) :
    |∑ k, fiberPart f w k| ≤ ∑ k, |fiberPart f w k| := by
  simpa using (Finset.abs_sum_le_sum_abs (s := (Finset.univ : Finset κ))
    (f := fun k => fiberPart f w k))

/-- **三角不等式不送相消**：若每桶 ≤ B，则全局至多乘桶数，无从获得 √ln g/g。 -/
theorem sum_le_card_mul_bound (F : κ → ℝ) (B : ℝ) (hB : ∀ k, |F k| ≤ B) :
    |∑ k, F k| ≤ (Fintype.card κ : ℝ) * B := by
  calc
    |∑ k, F k| ≤ ∑ k, |F k| := by
      simpa using (Finset.abs_sum_le_sum_abs (s := (Finset.univ : Finset κ)) (f := F))
    _ ≤ ∑ _k : κ, B := Finset.sum_le_sum (fun k _ => hB k)
    _ = (Fintype.card κ : ℝ) * B := by simp [nsmul_eq_mul]

/-- **二次多项式在整环上根数 ≤ 2**（素数模下反演方程 `n²−un−1=0` 的代数核）。
    合数模 `ZMod N` 非整环，本条不覆盖合数模。 -/
theorem quad_roots_le_two {R : Type*} [CommRing R] [IsDomain R]
    (p : Polynomial R) (hp : p.natDegree ≤ 2) : p.roots.card ≤ 2 := by
  calc
    p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ 2 := hp

end

end PPrime

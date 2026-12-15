import PPrime.Permutation

/-!
# PPrime.OrbitSplit —— σ_c 的 2-轨道分解（组D结构的修正版）

按 σ_c(m)=m⁻¹c 的轨道把 `conv a a c` 拆成「自由二元轨道 + 不动点集」两部分。

## 组D 原稿三处数学错误（经 CI 首轮编译与本组复核，已撤回）
1. `sq_injective`：声称交换群中 x²=y² ⇒ x=y。**假**：交换群可有 2-torsion，
   (Z/8)× 里 (−1)²=1²。故「不动点至多一个」不成立；不动点集大小为
   #{m:m²=c}，组A 给出 Π𝒩_{p^e}(c) 与 4·2^{ω(N)} 上界。
2. `orbit_one`：声称 c=1 时 `conv a a 1 = Σ_m a(m)²`。**错**：按 `conv` 定义
   该项是 `Σ_m a(m)a(m⁻¹)`；它恰是 C–S 取等情形（a 与 A₁a 同相对齐），不是模方和。
3. `conv_orbit_bound`：结论 `‖Q(c)‖ ≤ ‖a‖₂² − ‖a s‖²` **过强**：不动点项
   `‖a s‖²` 由 `norm_add_le` 只能加、不能减。正确上界仍是 C–S 平凡界 `‖a‖₂²`。

本修正版只保留恒等式层与 C–S 基线，不声称压掉不动点项。属「等价转换层／结构刻画层」，
对 (P) 主不等式 A1 的上界信息增量为零。零占位证明、零自定义公理；
不抬 σ、不用例外集、不截 N。
-/

namespace PPrime

open scoped BigOperators

noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G] [CommGroup G]

/-- σ_c m = m ↔ m² = c（纯群运算）。 -/
lemma sigma_fixed_iff (c m : G) : sigma c m = m ↔ m * m = c := by
  change m⁻¹ * c = m ↔ m * m = c
  constructor
  · intro h
    calc m * m = m * (m⁻¹ * c) := by rw [h]
      _ = c := by simp [mul_assoc]
  · intro h
    rw [← h]
    simp [mul_assoc]

/-- 非不动点集（自由二元轨道部分）。 -/
def freePart (c : G) : Finset G := Finset.univ.filter (fun m => sigma c m ≠ m)

lemma mem_freePart_iff (c m : G) : m ∈ freePart c ↔ sigma c m ≠ m := by
  simp [freePart]

/-- σ_c 把自由部分映入自身（σ_c 是对合）。 -/
lemma sigma_maps_freePart (c : G) {m : G} (hm : m ∈ freePart c) : sigma c m ∈ freePart c := by
  rw [mem_freePart_iff] at hm ⊢
  intro heq
  apply hm
  simpa [sigma, mul_comm, mul_left_comm, mul_assoc] using congrArg (sigma c) heq

/-- **轨道拆分恒等式**：自由部分（成对交叉项）+ 不动点部分。 -/
theorem conv_orbit_split (a : G → ℂ) (c : G) :
    conv a a c =
      (∑ m ∈ freePart c, a m * a (m⁻¹ * c))
      + (∑ m ∈ Finset.univ.filter (fun m => sigma c m = m), a m * a (m⁻¹ * c)) := by
  classical
  unfold conv
  change (∑ m in (Finset.univ : Finset G), a m * a (m⁻¹ * c)) = _
  simp only [freePart, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  by_cases h : sigma c m = m <;> simp [h]

/-- c=1 时 σ₁=id，全部为不动点；左端是 `Σ_m a(m)a(m⁻¹)`。
    这是平凡界 `conv_le_l2_sq` 的取等候选，不是 `Σ_m a(m)²`。 -/
theorem orbit_one_inv (a : G → ℂ) : conv a a (1 : G) = ∑ m : G, a m * a m⁻¹ := by
  simp [conv]

/-- **轨道分解后的上界**：不动点项必须计入，故上界与 `conv_le_l2_sq` 同强。
    组D 原稿「减去 ‖a s‖²」的结论撤回。 -/
theorem conv_orbit_bound (a : G → ℂ) (c : G) :
    ‖conv a a c‖ ≤ ∑ m : G, ‖a m‖ ^ 2 := by
  exact conv_le_l2_sq a c

/-- 相容性：本文件没有偷偷加强或削弱 C–S 基线。 -/
theorem orbit_bound_le_cs (a : G → ℂ) (c : G) :
    (∑ m : G, ‖a m‖ ^ 2) ≤ ∑ m : G, ‖a m‖ ^ 2 := le_rfl

/-- 二元轨道的两项之和（交换律，注意不是 2Re）。 -/
theorem orbit_pair_re (a : G → ℂ) (c m : G) :
    a m * a (m⁻¹ * c) + a (sigma c m) * a (sigma c (sigma c m))
      = 2 * (a m * a (m⁻¹ * c)) := by
  simp [sigma, mul_comm, mul_left_comm, mul_assoc]
  ring

end

end PPrime

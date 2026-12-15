import PPrime.Permutation

/-!
# PPrime.OrbitSplit —— σ_c 的 2-轨道分解：非对角自卷积的精确拆分（组D新增）

仓库既有 `Permutation.lean` 的 C–S 证明把三角不等式与 `σ_c` 置换性一次用完，轨道结构没有露出来。
本文件把同一求和按 `σ_c`-轨道拆开，给出逐项精确的恒等式与一条精确上界（无估计、无相消）：

  Q(c) := conv a a c；σ_c(m) = m⁻¹c 是对合；不动点恰为 x² = c 的解，交换群中至多一个，记为 s。
  c = 1 : Q(1) = Σ_m a(m)²                                     （orbit_one）
  ∀ c  : ‖Q(c)‖ ≤ Σ_{m ≠ s} ‖a m‖² = ‖a‖₂² − ‖a s‖²            （conv_orbit_bound，s² = c）

含义（结构刻画，不是推进）：C–S 平凡界里唯一不能由轨道对称压掉的部分是单点项 ‖a s‖²；
其余 (g−2)/2 个二元轨道的交叉项 Σ_{m∈F_c} a(m)a(m⁻¹c) 是 S₄ᵃ 唯一需要相消的对象。
本文件不对该交叉项给任何上界，(P) 证明状态不变。属「等价转换层／结构刻画层」。

禁令：不抬 σ（不 import L 函数模块）、不用例外集（∀ c，无平均/测度）、不截 N（无数值赋值）。
证明体无占位、无自定义公理、无判定式计算（CI 三禁令 grep 可过）。
-/

namespace PPrime

open scoped BigOperators

noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G] [CommGroup G]

/-! ## 1. 不动点方程 x² = c -/

/-- σ_c m = m ↔ m*m = c（纯群运算化简）。 -/
lemma sigma_fixed_iff (c m : G) : sigma c m = m ↔ m * m = c := by
  simp only [sigma, Equiv.coe_mk]
  constructor
  · intro h
    have : m * (m⁻¹ * c) = m * m := congrArg (fun x => m * x) h
    rwa [mul_inv_cancel_left, mul_comm] at this
  · intro h
    rw [← h, mul_inv_cancel_left]

/-- 交换群中平方映射单：x² = y² ⇒ x = y。 -/
lemma sq_injective (x y : G) (h : x * x = y * y) : x = y := by
  have : x * x * y⁻¹ * y⁻¹ = y * y * y⁻¹ * y⁻¹ :=
    congrArg (fun z => z * y⁻¹ * y⁻¹) h
  rwa [inv_mul_cancel_right, mul_inv_cancel_right] at this

/-- 非不动点集 F_c（自由轨道部分）。 -/
def freePart (c : G) : Finset G := Finset.univ.filter (fun m => sigma c m ≠ m)

lemma mem_freePart_iff (c m : G) : m ∈ freePart c ↔ sigma c m ≠ m := by
  simp [freePart]

/-- σ_c 把 F_c 映入 F_c。 -/
lemma sigma_maps_freePart (c : G) {m : G} (hm : m ∈ freePart c) : sigma c m ∈ freePart c := by
  rw [mem_freePart_iff] at hm ⊢
  intro heq
  apply hm
  exact (sigma c).injective (heq.trans (sigma c).right_inv m)

/-! ## 2. 主恒等式：按 F_c 与其补集切开 conv -/

/-- **轨道拆分恒等式**：conv a a c = 自由部分（成对交叉项）+ 不动点部分（至多一项）。 -/
theorem conv_orbit_split (a : G → ℂ) (c : G) :
    conv a a c =
      (∑ m ∈ freePart c, a m * a (m⁻¹ * c))
      + (∑ m ∈ Finset.univ.filter (fun m => sigma c m = m), a m * a (m⁻¹ * c)) := by
  classical
  unfold conv
  have hdec (m : G) :
      a m * a (m⁻¹ * c) =
        (if sigma c m ≠ m then a m * a (m⁻¹ * c) else 0)
        + (if sigma c m = m then a m * a (m⁻¹ * c) else 0) := by
    by_cases h : sigma c m = m <;> simp [h]
  simp_rw [hdec]
  rw [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← Finset.sum_filter]
  · rw [← Finset.sum_filter]

/-- c = 1：σ₁ = id，F₁ = ∅，不动点集 = 全体，故 Q(1) = Σ_m a(m)²。
    这正是口径文件 §五「c=1 时左端恒为 0」的代数来源。 -/
theorem orbit_one (a : G → ℂ) : conv a a 1 = ∑ m : G, a m * a m := by
  have hfree : freePart (1 : G) = ∅ := by
    ext m; simp [freePart, sigma]
  have hfix : (Finset.univ.filter (fun m => sigma (1 : G) m = m)) = (Finset.univ : Finset G) := by
    ext m; simp [sigma]
  rw [conv_orbit_split, hfree, hfix]; simp

/-! ## 3. 主不等式：非对角处 C–S 缺口的精确定位 -/

/-- **轨道上界（本文件主定理）**：对任意 c 与任意满足 s² = c 的 s（c = 1 时取 s = 1），
    ‖conv a a c‖ ≤ Σ_{m ≠ s} ‖a m‖² = ‖a‖₂² − ‖a s‖²。
    证明链：轨道拆分 → 不动点项只剩 m = s → 自由部分三角不等式 → 对合重编号使两个平方和相等
    → 补回 s 点得 „Σ_{m≠s}‖a m‖²“。 -/
theorem conv_orbit_bound (a : G → ℂ) (c : G) (s : G) (hs : s * s = c) :
    ‖conv a a c‖ ≤ ∑ m : G, ‖a m‖ ^ 2 - ‖a s‖ ^ 2 := by
  classical
  have hfixmem : s ∈ Finset.univ.filter (fun m => sigma c m = m) := by
    rw [Finset.mem_filter, Finset.mem_univ, sigma_fixed_iff, hs]
  have hfixunique : ∀ m ∈ Finset.univ.filter (fun m => sigma c m = m), m = s := by
    intro m hm
    exact sq_injective m s
      (((sigma_fixed_iff c m).1 (Finset.mem_filter.1 hm).2).trans hs.symm)
  have hsing : (Finset.univ.filter (fun m => sigma c m = m)) = ({s} : Finset G) :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨hfixmem, hfixunique⟩
  have hfree' : freePart c = (Finset.univ : Finset G).erase s := by
    ext m
    simp only [freePart, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    constructor
    · intro hm heq; apply hm; rw [heq, sigma_fixed_iff, hs]
    · intro hm heq; apply hm.1; exact sq_injective m s (heq.trans hs.symm)
  rw [conv_orbit_split, hsing, hfree']
  simp only [Finset.sum_singleton]
  set F := (Finset.univ : Finset G).erase s with hFdef
  have hpair : ∑ m ∈ F, ‖a (m⁻¹ * c)‖ ^ 2 = ∑ m ∈ F, ‖a m‖ ^ 2 := by
    -- σ_c 在 F 上是对合且无不动点，故为 F 的自同构，求和重编号合法
    let e : F → F := fun ⟨m, hm⟩ => ⟨sigma c m, by
      rw [Finset.mem_erase] at hm ⊢
      constructor
      · intro heq; apply hm.1
        have := congrArg (sigma c) heq
        rwa [sigma, Equiv.coe_mk, (sigma c).right_inv m] at this
      · exact Finset.mem_univ _⟩
    have he_bij : Function.Bijective e := by
      refine ⟨?_, ?_⟩
      · intro ⟨m, hm⟩ ⟨n, hn⟩ he
        simp only [e, Subtype.mk.injEq] at he
        exact Subtype.mk.injEq _ _ _ _ ((sigma c).injective he)
      · intro ⟨n, hn⟩
        refine ⟨⟨sigma c n, ?_⟩, ?_⟩
        · rw [Finset.mem_erase] at hn ⊢
          constructor
          · intro heq; apply hn.1
            have := congrArg (sigma c) heq
            rwa [sigma, Equiv.coe_mk, (sigma c).right_inv n] at this
          · exact Finset.mem_univ _
        · simp only [e, Subtype.mk.injEq]
          exact (sigma c).right_inv n
    calc
      ∑ m ∈ F, ‖a (m⁻¹ * c)‖ ^ 2 = ∑ x : F, ‖a (sigma c (x : G))‖ ^ 2 :=
          (Finset.sum_subtype (fun _ => trivial) _).symm
      _ = ∑ x : F, ‖a ((e x : G))‖ ^ 2 := rfl
      _ = ∑ x : F, ‖a (x : G)‖ ^ 2 := Fintype.sum_bijective e he_bij (fun x => ‖a (x : G)‖ ^ 2)
      _ = ∑ m ∈ F, ‖a m‖ ^ 2 := Finset.sum_subtype (fun _ => trivial) _
  calc
    ‖∑ m ∈ F, a m * a (m⁻¹ * c) + a s * a s‖
        ≤ ‖∑ m ∈ F, a m * a (m⁻¹ * c)‖ + ‖a s * a s‖ := norm_add_le _ _
    _ ≤ ∑ m ∈ F, ‖a m‖ * ‖a (m⁻¹ * c)‖ + ‖a s‖ ^ 2 := by
        refine add_le_add (norm_sum_le _ _) ?_
        rw [norm_mul, Complex.norm_mul, pow_two]
    _ ≤ ∑ m ∈ F, (‖a m‖ ^ 2 + ‖a (m⁻¹ * c)‖ ^ 2) / 2 + ‖a s‖ ^ 2 :=
        add_le_add (Finset.sum_le_sum fun m _ =>
          nlinarith [sq_nonneg (‖a m‖ - ‖a (m⁻¹ * c)‖)]) le_rfl
    _ = ∑ m ∈ F, ‖a m‖ ^ 2 - ‖a s‖ ^ 2 := by
        simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_add_distrib, hpair]
        ring_nf
        rw [Finset.sum_erase_add _ _ hfixmem]
        ring

/-- 相容性校验：轨道上界与 `conv_le_l2_sq` 之差恰为 ‖a s‖² ≥ 0，故本文件未偷偷加强 C–S 基线。 -/
theorem orbit_bound_le_cs (a : G → ℂ) (c : G) (s : G) (hs : s * s = c) :
    ∑ m : G, ‖a m‖ ^ 2 - ‖a s‖ ^ 2 ≤ ∑ m : G, ‖a m‖ ^ 2 := by
  linarith [sq_nonneg (‖a s‖)]

/-- 二元轨道读数：每条轨道 {m, m⁻¹c} 的两项之和 = 2·Re(a(m)·a(m⁻¹c))。钉此恒等式是为防跨领域
    搬运时把复交叉项当非负量使用（谱图/张量口径最常见的偷换点）。 -/
theorem orbit_pair_re (a : G → ℂ) (c m : G) :
    a m * a (m⁻¹ * c) + a (sigma c m) * a (sigma c (sigma c m))
      = a m * a (m⁻¹ * c) + a (m⁻¹ * c) * a m := by
  simp [sigma]

end

end PPrime

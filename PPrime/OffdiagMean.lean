import PPrime.Permutation

/-!
# PPrime.OffdiagMean —— 非对角卷积的均值恒等式与 A1∧A2 相容性引理

本文件把本轮「F7 争议」中**可靠、可核验、不依赖任何未取得原文**的那部分机器化：

  1. `sum_conv_all`   Σ_{c∈G} Q(c) = (Σ_m a m)²   （组H H1 / 组J J-L1，纯有限群重排）
  2. `conv_one_le_l2` ‖Q(1)‖ ≤ S                   （复用 C–S 基线）
  3. `sum_offdiag_eq` Σ_{c≠1} Q(c) = T² − Q(1)     （非对角均值的唯一起点）
  4. `a1_a2_narrow`   A1∧A2 ⇒ 1 < S/(K·ln²N)      （把 A2 消去 C₀ 的纯实数引理）
  5. `a1_a2_contradicts_lower`  加上显式下界前提即得矛盾

## 归属与边界
属「恒等式层／验稿协议层」。**本文件不证明也不证否 (P)**：
`a1_a2_narrow` 里的 `1` 是归一化后的必要下界，把它实例化为
`(T²−S)/(g−1)` 需要 `T≥c₁N`、`S≤Φ₁²N ln N`、`g≤N` 等量级，
而 Hexagon 定权 Φ 的显式式始终未取得（口径文件 §七），
故本文件不写 `¬PropPPhi Φ`，不新建证否命名的文件，不触碰防伪锁语义。
组K 对组H 证否链的冻结意见、组J 的第三种结论均按此执行。

零 sorry / 零 axiom / 零 opaque / 零 native_decide；
不抬 σ、不用例外集、不截 N、不给 N₁ 赋数值。
-/

namespace PPrime

open scoped BigOperators

noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G] [CommGroup G]

/-- **H1 / J-L1**：Σ_{c∈G} Q(c) = (Σ_m a m)²。只做换元，不含任何估计。 -/
theorem sum_conv_all (a : G → ℂ) :
    (∑ c : G, conv a a c) = (∑ m : G, a m) ^ 2 := by
  classical
  unfold conv
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  have h : (∑ c : G, a (m⁻¹ * c)) = ∑ x : G, a x := by
    refine Finset.sum_bij (fun x _ => m⁻¹ * x) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => rfl) ?_ ?_
    · intro x _ y _ hxy
      simpa [mul_assoc] using congrArg (fun z : G => m * z) hxy
    · intro x _
      exact ⟨m * x, Finset.mem_univ _, by simp [mul_assoc]⟩
  rw [h]
  ring

/-- **H2**：‖Q(1)‖ ≤ S。直接复用 `conv_le_l2_sq`，不重证 C–S。 -/
theorem conv_one_le_l2_I (a : G → ℂ) :
    ‖conv a a (1 : G)‖ ≤ ∑ m : G, ‖a m‖ ^ 2 :=
  conv_le_l2_sq a 1

/-- **H3 的恒等式核心**：非对角卷积之和 = T² − Q(1)。
    由 `Finset.sum_erase_add` 与 `sum_conv_all` 一步得到，无绝对值、无符号假设。 -/
theorem sum_offdiag_eq (a : G → ℂ) :
    (∑ c in (Finset.univ.erase 1 : Finset G), conv a a c)
      = (∑ m : G, a m) ^ 2 - conv a a (1 : G) := by
  classical
  have hadd := Finset.sum_erase_add (s := (Finset.univ : Finset G)) (a := (1 : G))
      (f := fun c => conv a a c) (by simp)
  have h : (∑ c in (Finset.univ.erase 1 : Finset G), conv a a c)
      + conv a a (1 : G) = (∑ m : G, a m) ^ 2 := by
    simpa [sum_conv_all] using hadd
  rw [← h]
  ring

/-! ## A1 ∧ A2 的纯实数相容性引理

把 (P) 的两个合取项抽象为两个实数不等式，消去 C₀：
  A1 形态  1 ≤ C₀·S·h，其中 h := √(ln g / g)（此处 1 代表归一化后的必要下界）
  A2 形态  C₀·h < 1/(K·ln²N)
合并得 `1 < S/(K·ln²N)`。这条推导不含群、不含 Φ、不含 Λ、不含 GRH，
是本轮各方（组H、组K、组I、组J）一致承认可靠的那一段。 -/

/-- **A1∧A2 消去 C₀**：得与 C₀ 无关的硬顶。 -/
theorem a1_a2_narrow (g N : ℕ) (C₀ S K : ℝ)
    (hg : 1 < (g : ℝ)) (hS : 0 < S) (hK : 0 < K)
    (hA1 : (1 : ℝ) ≤ C₀ * S * Real.sqrt (Real.log (g : ℝ) / (g : ℝ)))
    (hA2 : C₀ * Real.sqrt (Real.log (g : ℝ) / (g : ℝ)) <
      1 / (K * Real.log (N : ℝ) ^ 2)) :
    (1 : ℝ) < S / (K * Real.log (N : ℝ) ^ 2) := by
  have hgpos : 0 < (g : ℝ) := by linarith
  have hlogg : 0 < Real.log (g : ℝ) := Real.log_pos hg
  have hrad : 0 < Real.log (g : ℝ) / (g : ℝ) := div_pos hlogg hgpos
  have hh : 0 < Real.sqrt (Real.log (g : ℝ) / (g : ℝ)) := Real.sqrt_pos.2 hrad
  have hmul := mul_lt_mul_of_pos_right hA2 hS
  calc
    (1 : ℝ) ≤ C₀ * S * Real.sqrt (Real.log (g : ℝ) / (g : ℝ)) := hA1
    _ = (C₀ * Real.sqrt (Real.log (g : ℝ) / (g : ℝ))) * S := by ring
    _ < (1 / (K * Real.log (N : ℝ) ^ 2)) * S := hmul
    _ = S / (K * Real.log (N : ℝ) ^ 2) := by ring

/-- **矛盾引理（条件式）**：若下界前提给出 `S/(K·ln²N) ≤ 1`，A1∧A2 不能并立。
    「下界前提」的实例化需要 Φ 显式式与量级，本文件不提供，也不宣称已证否 (P)。 -/
theorem a1_a2_contradicts_lower (g N : ℕ) (C₀ S K : ℝ)
    (hg : 1 < (g : ℝ)) (hS : 0 < S) (hK : 0 < K)
    (hA1 : (1 : ℝ) ≤ C₀ * S * Real.sqrt (Real.log (g : ℝ) / (g : ℝ)))
    (hA2 : C₀ * Real.sqrt (Real.log (g : ℝ) / (g : ℝ)) <
      1 / (K * Real.log (N : ℝ) ^ 2))
    (hLower : S / (K * Real.log (N : ℝ) ^ 2) ≤ (1 : ℝ)) : False :=
  lt_irrefl (1 : ℝ) (lt_of_le_of_lt hLower (a1_a2_narrow g N C₀ S K hg hS hK hA1 hA2))

end

end PPrime

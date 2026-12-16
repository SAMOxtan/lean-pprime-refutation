import Mathlib
import PPrime.DCFloor

/-!
# PPrime.CoreAttack —— 直流剥离后的 ℓ² 能量恒等式

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

组Z 三条正面攻 A1 的构造型候选全部断行，唯一可零占位落库的是这条恒等式：
```
D₄ := Σ_c Q(c)² − A₁⁴/g  =  Σ_c (Q♯ c)² ,   Q♯(c)=convR(centered a)c
```
即「中心化 = 减直流」在 ℓ² 能量上精确成立。证明只用
`DCFloor.centered_conv_eq`、`DCFloor.sum_convR_all`、有限和重排与 `field_simp`/`ring`。

**必须撤回**：组Z 报告 §6.1 的 `D4_eq_energy_mul` 声称 `D₄ = S²(1/𝓟 − 1/g)`，
且 §3 称其为「非平凡恒等式」并据此得 `√D₄≈S/√g`。**该式不成立**：
`D₄≥0` 而 `𝓟≫g` 时右端为负；`Σ_c Q(c)²` 由 `Σ_χ|â(χ)|⁴` 决定（Parseval），
不由 `S`、`A₁` 决定。正确的是「ℓ² 平均已到 `S/√g`」只在**谱平坦**假设下成立，
不是恒等式。本文件只落正确的 `D4_eq`，并附一条正确的**平均值下界**。

**判定**：恒等式层 / 必要条件层，不缩 `√(g/ln g)` 缺口；它把
「ℓ²→ℓ∞ 还差 `√ln g`」钉成机器可核验的边界，而不是给出 sup 界。
甲/乙/丙 = 0/0/0。三禁令零命中，命名避让防伪锁。
-/

namespace PPrime
namespace CoreAttack

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G] [CommGroup G]

noncomputable section

/-- 四阶能量减去直流项。 -/
def D4 (a : G → ℝ) : ℝ :=
  (∑ c : G, (DCFloor.convR a c) ^ 2) -
    (DCFloor.mass a) ^ 4 / (Fintype.card G : ℝ)

/-- 中心化自卷积。 -/
def convSharp (a : G → ℝ) (c : G) : ℝ :=
  DCFloor.convR (DCFloor.centered a) c

/-- **恒等式**：`D₄ = Σ_c (Q♯ c)²`。
    展开 `(Q c − A₁²/g)²` 求和，用 `Σ_c Q(c)=A₁²` 与 `card·μ² = A₁⁴/g` 收口。 -/
theorem D4_eq (a : G → ℝ) (hg0 : (Fintype.card G : ℝ) ≠ 0) :
    D4 a = ∑ c : G, (convSharp a c) ^ 2 := by
  classical
  let μ : ℝ := (DCFloor.mass a) ^ 2 / (Fintype.card G : ℝ)
  have hexpand : ∀ c : G, (DCFloor.convR a c - μ) ^ 2 =
      (DCFloor.convR a c) ^ 2 - (2 * μ) * DCFloor.convR a c + μ ^ 2 := by
    intro c
    ring
  unfold D4 convSharp
  simp_rw [DCFloor.centered_conv_eq a hg0]
  change (∑ c : G, (DCFloor.convR a c) ^ 2) -
      (DCFloor.mass a) ^ 4 / (Fintype.card G : ℝ) =
    ∑ c : G, (DCFloor.convR a c - μ) ^ 2
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [← Finset.mul_sum]
  rw [DCFloor.sum_convR_all]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  dsimp [μ]
  field_simp [hg0]
  ring

/-- **ℓ²→ℓ∞ 的平均值下界**：存在 c 使 `(Q♯ c)² ≥ (Σ_d (Q♯ d)²)/g`。
    零占位；它说明「ℓ² 能量小」最多只给 `√ln g` 级极值损失的下界，
    不能给出 `√(ln g/g)` 速率的上界——这正是断行所在的正确形态。 -/
theorem exists_linf_sq_ge_mean (a : G → ℝ) (hg : 1 < Fintype.card G)
    (hg0 : (Fintype.card G : ℝ) ≠ 0) :
    ∃ c : G, (∑ d : G, (convSharp a d) ^ 2) / (Fintype.card G : ℝ) ≤ (convSharp a c) ^ 2 := by
  classical
  let K : ℝ := (∑ d : G, (convSharp a d) ^ 2) / (Fintype.card G : ℝ)
  by_contra hbad
  push_neg at hbad
  have hlt : ∀ c : G, (convSharp a c) ^ 2 < K := hbad
  haveI : Nonempty G := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card G)
  have hsum_lt : (∑ c : G, (convSharp a c) ^ 2) < ∑ _c : G, K := by
    apply Finset.sum_lt_sum (fun c _ => le_of_lt (hlt c))
    rcases (Finset.univ_nonempty : (Finset.univ : Finset G).Nonempty) with ⟨x, hx⟩
    exact ⟨x, hx, hlt x⟩
  have hKsum : (∑ _c : G, K) = (Fintype.card G : ℝ) * K := by simp
  rw [hKsum] at hsum_lt
  dsimp [K] at hsum_lt
  have hpos : 0 < (Fintype.card G : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card G)
  field_simp [ne_of_gt hpos] at hsum_lt
  linarith

end

end CoreAttack

end PPrime

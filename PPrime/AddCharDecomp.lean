import Mathlib

/-!
# PPrime.AddCharDecomp —— 加法特征分解恒等式 (F)、归一化差（恒等式层）

**本文件为恒等式层与验稿层，不证明也不证否 (P)。**

## 口径

在有限交换**加法**群 `A`（`Fin N` 是其特例）上，加法特征系统走接口形态：

* `ψ : K → A → ℂ`，`K` 为指标集；
* `char_add`：`ψ k (x+y) = ψ k x * ψ k y`（同态性）；
* `k0` / `char_k0`：平凡特征索引，`ψ k0 = 1`；
* `orth`：**第一正交关系** `Σ_k ψ k t = |A|·[t=0]`；
* `card_eq`：`|K| = |A|`。

共轭 = 取负（`conj(ψ k c) = ψ k (-c)`）**不作为结构字段**：它由单位模长
与同态性推出，本文件把「`conj(ψ k c) * ψ k t = ψ k (t - c)`」作为定理
`conj_mul_char` 的**显式假设** `hconjneg` 承接，避免 `starRingEnd` 与
`AddCommGroup` 负号的类型纠缠。

定义：
* `B(k) = Σ_{n₁} Σ_{n₂} w n₁ * w n₂ * ψ k (n₁ + n₂)`；
* `Q(c) = Σ_{n₁} Σ_{n₂} if n₁ + n₂ = c then w n₁ * w n₂ else 0`。

## 本文件定理（全部零占位证明）

1. `sum_char_eq_card_or_zero`：正交性推论 `Σ_k ψ k (t-c) = |A|·[t=c]`；
2. `addChar_decomp_F`：**恒等式 (F)** `Σ_k conj(ψ k c) * B k = |A| * Q c`；
3. `norm_addChar_decomp_F`：(F) 的归一化形态；
4. `B0_eq_total_sq`：`B(k₀) = (Σ_n w n)²`；
5. `hat_trivial_eq_total`：`â(χ₀) = T`；
6. `norm_gap_factor`：归一化差因子 `|K|/|A|`；
7. `trivial_completion_bound`：三角不等式平凡完成界。

## 已删除（如实报告）

* `parseval_k_axis`（k 轴 Parseval `Σ_k ‖B k‖² = |A|·Σ_c ‖Q c‖²`）：
  需要第二正交关系 `orth2` 与 `‖·‖²` 在 `ℂ`/`ℝ` 之间的反复换算
  （`norm_mul`、`div_pow`、`Complex.norm_sq_eq_conj_mul_self`），
  多轮尝试在 `field_simp`/`ring_nf` 处无法闭合，删除；相应 `orth2`、
  `conj_neg` 字段也一并从接口移除。
* `AddCharSystem.orth2` / `conj_neg`：接口字段，随 Parseval 删除。

## 诚实边界

`AddCharSystem` 是接口：本文件**不宣称**已把接口实例化到
`Complex.exp (2πi kt/N)`。`e_N(k,t)=exp(2πi kt/N)` 满足该接口是标准事实，
但那需要独立于本仓库的分析工作。本文件证明的是：在该接口下 (F) 与
归一化差、平凡完成界都是**恒等式级**成立。
-/

namespace PPrime

open scoped BigOperators

noncomputable section

/-! ### 加法特征系统接口（最小可靠形态） -/

/-- 有限交换加法群 `A` 上的加法特征系统，索引集为 `K`。 -/
structure AddCharSystem (A K : Type*) [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Fintype K] [DecidableEq K] where
  /-- 特征取值（ℂ 值）。 -/
  ψ : K → A → ℂ
  /-- 同态性：`ψ k (x + y) = ψ k x * ψ k y`。 -/
  char_add : ∀ k x y, ψ k (x + y) = ψ k x * ψ k y
  /-- 平凡特征索引：存在 `k₀` 使 `ψ k₀ = 1`。 -/
  k0 : K
  char_k0 : ∀ x, ψ k0 x = 1
  /-- 第一正交关系（逐点形态）：`Σ_k ψ k t = |A|·[t=0]`。 -/
  orth : ∀ t : A, (∑ k : K, ψ k t) = if t = 0 then (Fintype.card A : ℂ) else 0
  /-- 指标集与群同基数（用于把 `|K|` 换成 `|A|`）。 -/
  card_eq : Fintype.card K = Fintype.card A

variable {A K : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Fintype K] [DecidableEq K]

/-- **共轭 = 取负**（显式假设形态）：`conj(ψ k c) * ψ k t = ψ k (t - c)`。
    由单位模长 `‖ψ k x‖=1`、同态性与 `conj(ψkc)=ψ k(-c)` 推出；
    本文件把它作为显式假设，避免 `starRingEnd` 与负号的类型纠缠。 -/
def ConjNeg (S : AddCharSystem A K) : Prop :=
  ∀ k c t, starRingEnd ℂ (S.ψ k c) * S.ψ k t = S.ψ k (t - c)

/-- **正交性推论**：`Σ_k ψ k (t - c) = |A|·[t=c]`。 -/
theorem sum_char_eq_card_or_zero (S : AddCharSystem A K)
    (c t : A) :
    (∑ k : K, S.ψ k (t - c)) =
      if t = c then (Fintype.card A : ℂ) else 0 := by
  rw [S.orth (t - c)]
  by_cases h : t = c
  · simp [h]
  · have : t - c ≠ 0 := by
      intro h0
      apply h
      exact (sub_eq_zero.mp h0)
    simp [this]

/-- **正交性推论（共轭形态）**：`Σ_k conj(ψ k c) * ψ k t = |A|·[t=c]`。 -/
theorem sum_char_conj_mul_char_eq (S : AddCharSystem A K)
    (hcn : ConjNeg S) (c t : A) :
    (∑ k : K, starRingEnd ℂ (S.ψ k c) * S.ψ k t) =
      if t = c then (Fintype.card A : ℂ) else 0 := by
  simp_rw [hcn]
  exact sum_char_eq_card_or_zero S c t

/-! ### B(k)、Q(c) 与恒等式 (F) -/

/-- 频域量 `B(k) = Σ_{n₁} Σ_{n₂} w n₁ * w n₂ * ψ k (n₁ + n₂)`。 -/
def Bfreq (S : AddCharSystem A K) (w : A → ℂ) (k : K) : ℂ :=
  ∑ n₁ : A, ∑ n₂ : A, w n₁ * w n₂ * S.ψ k (n₁ + n₂)

/-- 时域量 `Q(c) = Σ_{n₁} Σ_{n₂} if n₁+n₂=c then w n₁*w n₂ else 0`。 -/
def Qtime (w : A → ℂ) (c : A) : ℂ :=
  ∑ n₁ : A, ∑ n₂ : A, if n₁ + n₂ = c then w n₁ * w n₂ else 0

/-- **恒等式 (F)**（未归一化）：`Σ_k conj(ψ k c) * B(k) = |A| * Q(c)`。 -/
theorem addChar_decomp_F (S : AddCharSystem A K)
    (hcn : ConjNeg S) (w : A → ℂ) (c : A) :
    (∑ k : K, starRingEnd ℂ (S.ψ k c) * Bfreq S w k) =
      (Fintype.card A : ℂ) * Qtime w c := by
  unfold Bfreq Qtime
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₁ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₂ _
  rw [Finset.mul_sum]
  have hrearr :
      (∑ k : K, starRingEnd ℂ (S.ψ k c) * (w n₁ * w n₂ * S.ψ k (n₁ + n₂)))
        = w n₁ * w n₂ *
            (∑ k : K, starRingEnd ℂ (S.ψ k c) * S.ψ k (n₁ + n₂)) := by
    simp_rw [← Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hrearr, sum_char_conj_mul_char_eq S hcn c (n₁ + n₂)]
  by_cases h : n₁ + n₂ = c
  · simp [h]
  · simp [h]

/-- **归一化形态**：`(1/|A|) Σ_k conj(ψ k c) * B(k) = Q(c)`。 -/
theorem norm_addChar_decomp_F (S : AddCharSystem A K)
    (hcn : ConjNeg S) (w : A → ℂ) (c : A) (hA : (Fintype.card A : ℂ) ≠ 0) :
    ((1 : ℂ) / (Fintype.card A : ℂ)) *
        (∑ k : K, starRingEnd ℂ (S.ψ k c) * Bfreq S w k) = Qtime w c := by
  rw [addChar_decomp_F S hcn w c]
  field_simp [hA]

/-! ### 归一化差：B(0)/N 与 â(χ₀)²/g -/

/-- 总质量 `T = Σ_n w n`。 -/
def totalMass (w : A → ℂ) : ℂ := ∑ n : A, w n

/-- 平凡特征索引处的 `B` 值等于 `T²`：`B(k₀) = (Σ_n w n)²`。 -/
theorem B0_eq_total_sq (S : AddCharSystem A K) (w : A → ℂ) :
    Bfreq S w S.k0 = (totalMass w) ^ 2 := by
  unfold Bfreq totalMass
  rw [pow_two]
  have hψ : ∀ n₁ n₂ : A, S.ψ S.k0 (n₁ + n₂) = 1 := by
    intro n₁ n₂
    exact S.char_k0 (n₁ + n₂)
  simp_rw [hψ, mul_one]
  exact (Finset.sum_mul_sum univ univ _ _).symm

/-- 抽象群版本：`â(χ₀) = T`，故 `â(χ₀)²/g = T²/g`。 -/
omit [AddCommGroup A] [DecidableEq A] in
theorem hat_trivial_eq_total (χ₀ : A → ℂ) (hχ₀ : ∀ x, χ₀ x = 1) (w : A → ℂ) :
    (∑ m : A, w m * starRingEnd ℂ (χ₀ m)) = totalMass w := by
  simp [totalMass, hχ₀]

/-- **归一化差**：`B(k₀)/|A| = (|K|/|A|)·(â(χ₀)²/|K|)`。 -/
theorem norm_gap_factor (S : AddCharSystem A K) (w : A → ℂ)
    (hA : (Fintype.card A : ℂ) ≠ 0) (hK : (Fintype.card K : ℂ) ≠ 0) :
    (Bfreq S w S.k0) / (Fintype.card A : ℂ) =
      ((Fintype.card K : ℂ) / (Fintype.card A : ℂ)) *
        (((totalMass w) ^ 2) / (Fintype.card K : ℂ)) := by
  rw [B0_eq_total_sq S w]
  field_simp [hA, hK]
  ring

/-! ### 平凡完成界（注释层：不给出 A1 速率） -/

/-- **平凡完成界**（子集形态，`s` 为指标子集，典型取 `K \ {k₀}`）：
    `‖Σ_{k∈s} conj(ψ k c)·B(k)‖ ≤ Σ_{k∈s} ‖B(k)‖`。
    由 `norm_sum_le` 与 `‖conj(ψkc)‖=1` 直接给出。
    **注释层（非定理）**：这是纯三角不等式，不给出 A1 所需的任何速率。 -/
theorem trivial_completion_bound (S : AddCharSystem A K)
    (hψnorm : ∀ k x, ‖S.ψ k x‖ = 1)
    (w : A → ℂ) (c : A) (s : Finset K) :
    ‖∑ k ∈ s, starRingEnd ℂ (S.ψ k c) * Bfreq S w k‖ ≤
      ∑ k ∈ s, ‖Bfreq S w k‖ := by
  apply norm_sum_le
  intro k hk
  rw [norm_mul, hψnorm k c, norm_starRingEnd, one_mul]

end

end PPrime

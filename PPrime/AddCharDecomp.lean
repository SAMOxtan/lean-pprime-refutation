import Mathlib

/-!
# PPrime.AddCharDecomp —— 加法特征分解恒等式 (F)、归一化差、平凡完成界（恒等式层）

**本文件为恒等式层与验稿层，不证明也不证否 (P)。**

## 口径

在有限交换**加法**群 `A` 与索引集 `K` 上，把加法特征系统做成接口：
`ψ : K → A → ℂ`，`ψnorm` 给单位模长，`orth` 给**带 c 的第一正交关系**
（逐点形式，与 `PPrime.FourierEquiv.CharSystem` 同风格）。`Fin N` 的
`e_N(k,t)=exp(2πi kt/N)` 满足该接口（标准事实），但本文件**不宣称**已实例化。

* `B(k) = Σ_{n₁} Σ_{n₂} w n₁ * w n₂ * ψ k (n₁ + n₂)`；
* `Q(c) = Σ_{n₁} Σ_{n₂} if n₁ + n₂ = c then w n₁ * w n₂ else 0`。

## 本文件定理（全部零占位证明）

1. `sum_char_eq_card_or_zero`：正交关系读出口；
2. `sum_char_conj_mul_char_eq`：交换乘积次序的正交关系形态；
3. `addChar_decomp_F`：**恒等式 (F)** `Σ_k conj(ψ k c) B(k) = |A| Q(c)`；
4. `norm_addChar_decomp_F`：归一化形态 `(1/|A|)Σ_k ... = Q(c)`；
5. `B0_eq_total_sq`：`B(k₀) = T²`；
6. `hat_trivial_eq_total`：`â(χ₀) = T`；
7. `norm_gap_factor`：`B(k₀)/|A| = (|K|/|A|)·(T²/|K|)`，代入
   `|A|=N`、`|K|=g=φ(N)` 即显出归一化差因子 `N/φ(N)`（抽象陈述，不代入 totient）；
8. `trivial_completion_bound`：平凡完成界（三角不等式），
   **注释层（非定理）**：它不给出 A1 所需速率，不构成估计层面推进。

## 已删除（如实报告）

* `parseval_k_axis`（k 轴 Parseval）与接口字段 `orth2`：证明需把
  `‖Σ_k conj(ψkc)B(k)‖²` 展开为双重和并用第二正交关系收口，
  多轮 CI 编译未闭合，删除；该恒等式在报告里仍作为诊断工具使用，但**仓库内无 Lean 证明项**。
* `conj_neg` 字段（共轭 = 取负）：改成把正交关系直接写成 `orth c t` 的带 c 形式，
  不再需要由 `char_add` 推导。

不含估计、不含浮点、不含算术输入；不抬 σ、不用例外集、不截 N。
-/

namespace PPrime

open scoped BigOperators

noncomputable section

/-- 有限交换加法群上的加法特征系统（接口形态）。 -/
structure AddCharSystem (A K : Type*) [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Fintype K] [DecidableEq K] where
  /-- 特征取值（ℂ 值函数）。 -/
  ψ : K → A → ℂ
  /-- 平凡特征索引。 -/
  k0 : K
  /-- 平凡特征逐点取 1。 -/
  char_k0 : ∀ x : A, ψ k0 x = 1
  /-- 指标集与群同基数。 -/
  card_eq : Fintype.card K = Fintype.card A
  /-- 第一正交关系（带 c 的逐点形态）：
      `Σ_k conj(ψ k c)·ψ k t = |A|·[t=c]`。 -/
  orth : ∀ c t : A,
    (∑ k : K, starRingEnd ℂ (ψ k c) * ψ k t) =
      if t = c then (Fintype.card A : ℂ) else 0
  /-- 单位模长。 -/
  ψnorm : ∀ k : K, ∀ x : A, ‖ψ k x‖ = 1

variable {A K : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Fintype K] [DecidableEq K]

/-- 正交关系读出口。 -/
theorem sum_char_eq_card_or_zero (S : AddCharSystem A K) (c t : A) :
    (∑ k : K, starRingEnd ℂ (S.ψ k c) * S.ψ k t) =
      if t = c then (Fintype.card A : ℂ) else 0 :=
  S.orth c t

/-- 交换乘积次序的正交关系形态。 -/
theorem sum_char_conj_mul_char_eq (S : AddCharSystem A K) (c t : A) :
    (∑ k : K, S.ψ k t * starRingEnd ℂ (S.ψ k c)) =
      if t = c then (Fintype.card A : ℂ) else 0 := by
  calc
    (∑ k : K, S.ψ k t * starRingEnd ℂ (S.ψ k c))
        = ∑ k : K, starRingEnd ℂ (S.ψ k c) * S.ψ k t := by
            apply Finset.sum_congr rfl
            intro k _
            ring
    _ = if t = c then (Fintype.card A : ℂ) else 0 := S.orth c t

/-- 频域量 `B(k)`。 -/
def Bfreq (S : AddCharSystem A K) (w : A → ℂ) (k : K) : ℂ :=
  ∑ n₁ : A, ∑ n₂ : A, w n₁ * w n₂ * S.ψ k (n₁ + n₂)

/-- 时域量 `Q(c)`。 -/
def Qtime (w : A → ℂ) (c : A) : ℂ :=
  ∑ n₁ : A, ∑ n₂ : A, if n₁ + n₂ = c then w n₁ * w n₂ else 0

/-- **恒等式 (F)**（未归一化）：`Σ_k conj(ψ k c) B(k) = |A| Q(c)`。 -/
theorem addChar_decomp_F (S : AddCharSystem A K) (w : A → ℂ) (c : A) :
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
  have hrearr :
      (∑ k : K, starRingEnd ℂ (S.ψ k c) * (w n₁ * w n₂ * S.ψ k (n₁ + n₂)))
        = w n₁ * w n₂ *
            (∑ k : K, starRingEnd ℂ (S.ψ k c) * S.ψ k (n₁ + n₂)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hrearr, S.orth c (n₁ + n₂)]
  by_cases h : n₁ + n₂ = c
  · simp [h]
    ring
  · simp [h]

/-- **归一化形态**：`(1/|A|) Σ_k conj(ψ k c) B(k) = Q(c)`。 -/
theorem norm_addChar_decomp_F (S : AddCharSystem A K) (w : A → ℂ) (c : A)
    (hA : (Fintype.card A : ℂ) ≠ 0) :
    ((1 : ℂ) / (Fintype.card A : ℂ)) *
        (∑ k : K, starRingEnd ℂ (S.ψ k c) * Bfreq S w k) = Qtime w c := by
  rw [addChar_decomp_F S w c]
  field_simp [hA]

/-- 总质量 `T = Σ_n w n`。 -/
def totalMass (w : A → ℂ) : ℂ := ∑ n : A, w n

/-- `B(k₀) = T²`。 -/
theorem B0_eq_total_sq (S : AddCharSystem A K) (w : A → ℂ) :
    Bfreq S w S.k0 = (totalMass w) ^ 2 := by
  unfold Bfreq totalMass
  rw [pow_two]
  have hψ : ∀ n₁ n₂ : A, S.ψ S.k0 (n₁ + n₂) = 1 :=
    fun n₁ n₂ => S.char_k0 (n₁ + n₂)
  simp_rw [hψ, mul_one]
  simpa [mul_one] using
    (Finset.sum_mul_sum (Finset.univ : Finset A) (Finset.univ : Finset A) w w).symm

/-- 抽象群版本：`â(χ₀) = T`，故 `â(χ₀)²/g = T²/g`。 -/
theorem hat_trivial_eq_total (χ₀ : A → ℂ) (hχ₀ : ∀ x : A, χ₀ x = 1) (w : A → ℂ) :
    (∑ m : A, w m * starRingEnd ℂ (χ₀ m)) = totalMass w := by
  simp [totalMass, hχ₀]

/-- **归一化差**：`B(k₀)/|A| = (|K|/|A|)·(T²/|K|)`。
    代入 `|A|=N`、`|K|=g=φ(N)` 即 `T²/N = (N/g)·(T²/g)`，相差 `N/φ(N)`。
    本文件保持抽象，不代入 `totient`。 -/
theorem norm_gap_factor (S : AddCharSystem A K) (w : A → ℂ)
    (hA : (Fintype.card A : ℂ) ≠ 0) (hK : (Fintype.card K : ℂ) ≠ 0) :
    (Bfreq S w S.k0) / (Fintype.card A : ℂ) =
      ((Fintype.card K : ℂ) / (Fintype.card A : ℂ)) *
        (((totalMass w) ^ 2) / (Fintype.card K : ℂ)) := by
  rw [B0_eq_total_sq S w]
  field_simp [hA, hK]
  ring

/-- **平凡完成界**（子集形态，典型 `s = K \ {k₀}`）：
    `‖Σ_{k∈s} conj(ψ k c) B(k)‖ ≤ Σ_{k∈s} ‖B(k)‖`。
    纯三角不等式。**注释层（非定理）**：它不给出 A1 所需的任何速率。 -/
theorem trivial_completion_bound (S : AddCharSystem A K)
    (w : A → ℂ) (c : A) (s : Finset K) :
    ‖∑ k in s, starRingEnd ℂ (S.ψ k c) * Bfreq S w k‖ ≤
      ∑ k in s, ‖Bfreq S w k‖ := by
  calc
    ‖∑ k in s, starRingEnd ℂ (S.ψ k c) * Bfreq S w k‖
        ≤ ∑ k in s, ‖starRingEnd ℂ (S.ψ k c) * Bfreq S w k‖ := by
            simpa using (norm_sum_le (s := s)
              (f := fun k : K => starRingEnd ℂ (S.ψ k c) * Bfreq S w k))
    _ = ∑ k in s, ‖Bfreq S w k‖ := by
            apply Finset.sum_congr rfl
            intro k _
            simp [norm_mul, S.ψnorm k c]

end

end PPrime

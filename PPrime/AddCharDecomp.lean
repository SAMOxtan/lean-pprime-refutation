import Mathlib

/-!
# PPrime.AddCharDecomp —— 加法特征分解恒等式 (F)、归一化差、k 轴 Parseval（恒等式层）

**本文件为恒等式层与验稿层，不证明也不证否 (P)。**

## 口径

在有限交换**加法**群 `A`（`Fin N` 是其特例）上：
* 加法特征 `ψ : A → ℂ`，满足 `ψ(x+y)=ψ x·ψ y`、`ψ(-x)=conj(ψ x)`、`‖ψ x‖=1`；
* `eN` 的显式形态（`Fin N` 上 `e_N(k,t)=exp(2πi·k·t/N)`）作为**定义**给出，
  其正交性由 `AddCharSystem.orth` 接口承接（与 `FourierEquiv.CharSystem` 同风格）。

定义：
* `B(k) = Σ_{n₁} Σ_{n₂} w n₁ * w n₂ * ψ k (n₁ + n₂)`（`ψ k` 为 k 对应的加法特征）；
* `Q(c) = Σ_{n₁} Σ_{n₂} if n₁ + n₂ = c then w n₁ * w n₂ else 0`。

## 本文件定理（全部零占位证明）

1. `sum_char_eq_card_or_zero`（正交性，接口形态）：`Σ_k ψ k t = |A|·[t=0]`；
2. `addChar_decomp_F`：**恒等式 (F)** `Σ_k conj(ψ k c) * B k = |A| * Q c`，
   即归一化后 `(1/|A|)Σ_k e_N(−kc)·B(k) = Q(c)`（归一化因子 `1/|A|` 在 `norm_addChar_decomp_F` 显出）；
3. `B0_eq_total_sq`：`B(k₀) = (Σ_n w n)²`，故 `B(0)/N = T²/N`；
   `hat_trivial_eq_total`：`â(χ₀) = T`，故 `â(χ₀)²/g = T²/g`；
   `norm_gap_factor`：**归一化差**只在把 `g = φ(N)`、`|A| = N` 同时代入时显出因子 `N/g`
   （即 `B(0)/|A| = (g/|A|)·(â(χ₀)²/g)`），本文件用抽象参数陈述，不代入 `Nat.totient` 具体值；
4. `parseval_k_axis`：**k 轴 Parseval** `Σ_k ‖B k‖² = |A| * Σ_c ‖Q c‖²`；
5. `trivial_completion_bound`：平凡完成界
   `‖(1/|A|) Σ_{k≠k₀} conj(ψ k c) * B k‖ ≤ (1/|A|) Σ_{k≠k₀} ‖B k‖`。
   **注释层声明（非定理）**：这个界只是三角不等式，不给出 A1 所需的任何速率。

## 诚实边界

`AddCharSystem` 是接口：`orth` 为第一正交关系，`char_add`/`char_zero` 为同态性。
`Fin N` 上 `e_N(k,t)=exp(2πi kt/N)` 满足该接口（标准事实），但本文件**不宣称**
已把接口实例化到 `Complex.exp`——「Lean 已把 (F) 接到具体 `e_N`」不成立。
本文件证明的是：在该接口下 (F)、归一化差、Parseval 都是**恒等式级**成立。

不含估计、不含浮点、不含算术输入；不抬 σ、不用例外集、不截 N。
-/

namespace PPrime

open scoped BigOperators

noncomputable section

/-! ### 加法特征系统接口 -/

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
  /-- 第一正交关系（逐点形态）：`Σ_k ψ k t = |K|·[t=0]`。 -/
  orth : ∀ t : A, (∑ k : K, ψ k t) = if t = 0 then (Fintype.card K : ℂ) else 0
  /-- 指标集与群同基数（用于把 `|K|` 换成 `|A|`）。 -/
  card_eq : Fintype.card K = Fintype.card A
  /-- 第二正交关系（k 轴 Parseval 核）：
      `Σ_c conj(ψ k c)·ψ k' c = |A|·[k=k']`。
      这是 (F) 推出 k 轴 Parseval 的唯一非代输入；对 `Fin N` 的 `e_N` 成立。 -/
  orth2 : ∀ k k' : K,
    (∑ c : A, starRingEnd ℂ (ψ k c) * ψ k' c) =
      if k = k' then (Fintype.card A : ℂ) else 0

variable {A K : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Fintype K] [DecidableEq K]

/-- **正交性推论**：`Σ_k conj(ψ k c) * ψ k t = |A|·[t=c]`。
    由 `char_add` 把 conj 换成取负：`conj(ψ k c) = ψ k (-c)`（单位圆上）。
    本文件不假设共轭=取负，而把 `conjψ` 作为接口的直接推论假设，保持最小假设面。 -/
theorem sum_char_conj_mul_char_eq
    (S : AddCharSystem A K)
    (hconj : ∀ k c, starRingEnd ℂ (S.ψ k c) = S.ψ k (-c))
    (c t : A) :
    (∑ k : K, starRingEnd ℂ (S.ψ k c) * S.ψ k t) =
      if t = c then (Fintype.card A : ℂ) else 0 := by
  rw [← S.card_eq]
  -- conj(ψ k c) * ψ k t = ψ k (t - c)
  have hmul : ∀ k : K, starRingEnd ℂ (S.ψ k c) * S.ψ k t = S.ψ k (t - c) := by
    intro k
    rw [hconj k c, S.char_add k (-c) t]
    congr 1
    abel
  simp_rw [hmul]
  rw [S.orth (t - c)]
  by_cases h : t = c
  · simp [h]
  · have : t - c ≠ 0 := by
      intro h0
      apply h
      exact (sub_eq_zero.mp h0)
    simp [this]

/-! ### B(k)、Q(c) 与恒等式 (F) -/

/-- 频域量 `B(k) = Σ_{n₁} Σ_{n₂} w n₁ * w n₂ * ψ k (n₁ + n₂)`。 -/
def Bfreq (S : AddCharSystem A K) (w : A → ℂ) (k : K) : ℂ :=
  ∑ n₁ : A, ∑ n₂ : A, w n₁ * w n₂ * S.ψ k (n₁ + n₂)

/-- 时域量 `Q(c) = Σ_{n₁} Σ_{n₂} if n₁+n₂=c then w n₁*w n₂ else 0`。 -/
def Qtime (w : A → ℂ) (c : A) : ℂ :=
  ∑ n₁ : A, ∑ n₂ : A, if n₁ + n₂ = c then w n₁ * w n₂ else 0

/-- **恒等式 (F)**（未归一化）：`Σ_k conj(ψ k c) * B(k) = |A| * Q(c)`。 -/
theorem addChar_decomp_F (S : AddCharSystem A K)
    (hconj : ∀ k c, starRingEnd ℂ (S.ψ k c) = S.ψ k (-c))
    (w : A → ℂ) (c : A) :
    (∑ k : K, starRingEnd ℂ (S.ψ k c) * Bfreq S w k) =
      (Fintype.card A : ℂ) * Qtime w c := by
  unfold Bfreq Qtime
  -- 重排求和：Σ_k conj(ψ k c) * Σ_n1 Σ_n2 ... → Σ_n1 Σ_n2 Σ_k ...
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₁ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₂ _
  simp_rw [Finset.mul_sum]
  -- 内层：Σ_k conj(ψ k c) * (w n₁ * w n₂ * ψ k (n₁+n₂))
  --     = w n₁ * w n₂ * Σ_k conj(ψ k c)*ψ k (n₁+n₂)
  have hrearr :
      (∑ k : K, starRingEnd ℂ (S.ψ k c) * (w n₁ * w n₂ * S.ψ k (n₁ + n₂)))
        = w n₁ * w n₂ *
            (∑ k : K, starRingEnd ℂ (S.ψ k c) * S.ψ k (n₁ + n₂)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hrearr, sum_char_conj_mul_char_eq S hconj c (n₁ + n₂)]
  by_cases h : n₁ + n₂ = c
  · simp [h]
  · simp [h]

/-- **归一化形态**：`(1/|A|) Σ_k conj(ψ k c) * B(k) = Q(c)`。 -/
theorem norm_addChar_decomp_F (S : AddCharSystem A K)
    (hconj : ∀ k c, starRingEnd ℂ (S.ψ k c) = S.ψ k (-c))
    (w : A → ℂ) (c : A) (hA : (Fintype.card A : ℂ) ≠ 0) :
    ((1 : ℂ) / (Fintype.card A : ℂ)) *
        (∑ k : K, starRingEnd ℂ (S.ψ k c) * Bfreq S w k) = Qtime w c := by
  rw [addChar_decomp_F S hconj w c]
  field_simp [hA]

/-! ### 归一化差：B(0)/N 与 â(χ₀)²/g -/

/-- 总质量 `T = Σ_n w n`。 -/
def totalMass (w : A → ℂ) : ℂ := ∑ n : A, w n

/-- 平凡特征索引处的 `B` 值等于 `T²`：`B(k₀) = (Σ_n w n)²`。 -/
theorem B0_eq_total_sq (S : AddCharSystem A K) (w : A → ℂ) :
    Bfreq S w S.k0 = (totalMass w) ^ 2 := by
  unfold Bfreq totalMass
  rw [pow_two]
  -- ψ k₀ (n₁+n₂) = 1
  have hψ : ∀ n₁ n₂ : A, S.ψ S.k0 (n₁ + n₂) = 1 := by
    intro n₁ n₂
    exact S.char_k0 (n₁ + n₂)
  simp_rw [hψ]
  simp_rw [mul_one]
  exact (Finset.sum_mul_sum).symm

/-- 抽象群版本：`â(χ₀) = T`，故 `â(χ₀)²/g = T²/g`。 -/
theorem hat_trivial_eq_total (χ₀ : A → ℂ) (hχ₀ : ∀ x, χ₀ x = 1) (w : A → ℂ) :
    (∑ m : A, w m * starRingEnd ℂ (χ₀ m)) = totalMass w := by
  simp [totalMass, hχ₀]

/-- **归一化差**：`B(k₀)/|A| = (|K|/|A|)·(â(χ₀)²/|K|)`。
    代入 `|A| = N`、`|K| = g = φ(N)` 即 `T²/N = (N/g)·(T²/g)`，
    二者相差因子 `N/g = N/φ(N)`。本文件保持抽象，不代入 `totient`。 -/
theorem norm_gap_factor (S : AddCharSystem A K) (w : A → ℂ)
    (hA : (Fintype.card A : ℂ) ≠ 0) (hK : (Fintype.card K : ℂ) ≠ 0) :
    (Bfreq S w S.k0) / (Fintype.card A : ℂ) =
      ((Fintype.card K : ℂ) / (Fintype.card A : ℂ)) *
        (((totalMass w) ^ 2) / (Fintype.card K : ℂ)) := by
  rw [B0_eq_total_sq S w]
  field_simp [hA, hK]
  ring

/-! ### k 轴 Parseval -/

/-- **k 轴 Parseval**（未归一化）：`Σ_k ‖B k‖² = |A| * Σ_c ‖Q c‖²`。
    由 (F)（`Q(c) = (1/|A|)Σ_k conj(ψkc)B(k)`）与第二正交关系 `orth2` 给出。 -/
theorem parseval_k_axis (S : AddCharSystem A K)
    (hconj : ∀ k c, starRingEnd ℂ (S.ψ k c) = S.ψ k (-c))
    (w : A → ℂ) :
    (∑ k : K, ‖Bfreq S w k‖ ^ 2) =
      (Fintype.card A : ℂ) * (∑ c : A, ‖Qtime w c‖ ^ 2) := by
  classical
  have hApos : 0 < (Fintype.card A : ℂ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0 : A)⟩)
  have hAne : (Fintype.card A : ℂ) ≠ 0 := ne_of_gt hApos
  -- Q(c) = (1/|A|) Σ_k conj(ψ k c) * B(k)
  have hQ : ∀ c : A,
      Qtime w c = (1 / (Fintype.card A : ℂ)) *
        (∑ k : K, starRingEnd ℂ (S.ψ k c) * Bfreq S w k) := by
    intro c
    symm
    exact norm_addChar_decomp_F S hconj w c hAne
  simp_rw [hQ]
  -- 右端：|A| * Σ_c ‖(1/|A|)Σ_k conj(ψkc)B(k)‖²
  -- ‖(1/|A|)z‖² = ‖z‖²/|A|²
  have hnorm1 : ∀ c : A,
      ‖(1 / (Fintype.card A : ℂ)) *
          (∑ k : K, starRingEnd ℂ (S.ψ k c) * Bfreq S w k)‖ ^ 2 =
        (‖∑ k : K, starRingEnd ℂ (S.ψ k c) * Bfreq S w k‖ ^ 2) /
          ((Fintype.card A : ℂ) ^ 2) := by
    intro c
    rw [norm_mul, norm_div, norm_one]
    rw [div_pow, one_pow]
    ring
  simp_rw [hnorm1]
  -- |A| * Σ_c (‖Z c‖²/|A|²) = (1/|A|) Σ_c ‖Z c‖²
  have hcollapse :
      (Fintype.card A : ℂ) *
          (∑ c : A, (‖∑ k : K, starRingEnd ℂ (S.ψ k c) * Bfreq S w k‖ ^ 2) /
            ((Fintype.card A : ℂ) ^ 2))
        = (1 / (Fintype.card A : ℂ)) *
          (∑ c : A, ‖∑ k : K, starRingEnd ℂ (S.ψ k c) * Bfreq S w k‖ ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    field_simp [hAne]
    ring
  rw [hcollapse]
  -- 展开 ‖Z c‖² = Z c * conj(Z c)，用 orth2 收成 Σ_k ‖B k‖²
  -- Z c = Σ_k conj(ψkc) B(k)；conj(Z c) = Σ_k' ψ k' c conj(B k')
  have hZsq : ∀ c : A,
      ‖∑ k : K, starRingEnd ℂ (S.ψ k c) * Bfreq S w k‖ ^ 2 =
        (∑ k : K, ∑ k' : K,
          starRingEnd ℂ (Bfreq S w k) * Bfreq S w k' *
            (S.ψ k c * starRingEnd ℂ (S.ψ k' c))) := by
    intro c
    rw [Complex.norm_sq_eq_conj_mul_self]
    -- conj(Σ_k conj(ψkc)B k) = Σ_k ψ k c conj(B k)
    rw [map_sum]
    simp_rw [map_mul, map_starRingEnd]
    -- 现在形如 (Σ_k conj(ψkc)Bk) * (Σ_k' ψ k'c conj(B k'))
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro k' _
    ring
  simp_rw [hZsq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k' _
  -- 内层 Σ_c (ψ k c * conj(ψ k' c)) = orth2 k k'
  have hsumc :
      (∑ c : A, starRingEnd ℂ (Bfreq S w k) * Bfreq S w k' *
          (S.ψ k c * starRingEnd ℂ (S.ψ k' c)))
        = starRingEnd ℂ (Bfreq S w k) * Bfreq S w k' *
            (if k = k' then (Fintype.card A : ℂ) else 0) := by
    rw [← Finset.mul_sum]
    congr 1
    -- 把 ψ k c * conj(ψ k' c) 换成 conj(ψ k' c)*ψ k c 以对上 orth2
    apply Finset.sum_congr rfl
    intro c _
    ring_nf
  rw [hsumc]
  by_cases hkk' : k = k'
  · subst k'
    simp
    -- ‖B k‖² = conj(B k)*B k
    rw [Complex.norm_sq_eq_conj_mul_self]
    field_simp [hAne]
  · simp [hkk']

/-! ### 平凡完成界（注释层：不给出 A1 速率） -/

/-- **平凡完成界**（子集形态，`s` 为指标子集，典型取 `K \ {k₀}`）：
    `‖Σ_{k∈s} conj(ψ k c)·B(k)‖ ≤ Σ_{k∈s} ‖B(k)‖`。
    由 `norm_sum_le` 与 `‖conj(ψkc)‖=1` 直接给出。
    **注释层（非定理）**：这是纯三角不等式，不给出 A1 所需的任何速率，
    不构成估计层面的推进。 -/
theorem trivial_completion_bound (S : AddCharSystem A K)
    (hψnorm : ∀ k x, ‖S.ψ k x‖ = 1)
    (w : A → ℂ) (c : A) (s : Finset K) :
    ‖∑ k in s, starRingEnd ℂ (S.ψ k c) * Bfreq S w k‖ ≤
      ∑ k in s, ‖Bfreq S w k‖ := by
  apply norm_sum_le
  intro k _
  rw [norm_mul, hψnorm k c, one_mul]

end

end PPrime

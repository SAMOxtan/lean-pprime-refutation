import Mathlib
import PPrime.Permutation

/-!
# PPrime.DCFloor —— 直流地板：总质量守恒、非对角平均值下界与中心化恒等式

**本文件不证明也不证否 (P)，不接入 PropPPhi Φ。** 它把「直流地板」论证中
无条件可机器核验的部分做成证明项，并**修正一处关键错误**：
`Q(1) = S` 一般不成立，正确形态是 `|Q(1)| ≤ S`（等号需 `a ∘ inv = a`）；
仓库 `OffdiagMean.conv_one_le_l2_I` 早已是这一正确形态。

本文件定理（全部零占位证明）：
1. `sum_convR_all`    Σ_c Q(c) = A₁²（与 `OffdiagMean.sum_conv_all` 的 ℝ 版对应）；
2. `convR_one_le_energy`  |Q(1)| ≤ S（C–S + 取逆双射）；
3. `exists_offdiag_ge_mean`  ∃ c≠1, (A₁²−S)/(g−1) ≤ |Q c|（平均值论证，不需非负性）；
4. `necessary_of_uniform_bound` / `necessary_of_a1_shape`  (P) 第一子句蕴含的尖锐必要条件；
5. `dc_term_eq_mean`  A₁²/g = (Σ_c Q c)/g（直流项恰是 Q 的 c-平均）；
6. `centered_conv_eq` / `centered_sum_eq_zero`  中心化恒等式
   `(a−μ1)∗(a−μ1) = a∗a − (A₁²/g)·1`，μ=A₁/g，且中心化后全和为零。

**强度边界**：本文件是抽象有限交换群上的恒等式/守恒律/必要条件层。
不含 A₁≍N、S≍N ln N、g≍N 的渐近量级，不含 Φ 的任何性质（Φ 显式式
UNVERIFIED），不含 PNT/Chebyshev 输入，不含「实例形态证否」的结论，
也不含任何随机模型或 ℓ∞/RMS 的启发式。把这些渐近前提实例化以得到
`∀ 充分大 N` 的否定，属正文推导层，需要尚未取得的算术输入。

不抬 σ、不用例外集、不截 N；零自定义公理。
-/

namespace PPrime

namespace DCFloor

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G] [CommGroup G]

noncomputable section

/-- ℝ 值权上的自卷积 `Q(c)=Σ_m a m · a(m⁻¹c)`。 -/
def convR (a : G → ℝ) (c : G) : ℝ := ∑ m : G, a m * a (m⁻¹ * c)

/-- 总质量 `A₁ = Σ_m a m`（ℓ¹ 量）。 -/
def mass (a : G → ℝ) : ℝ := ∑ m : G, a m

/-- 能量 `S = Σ_m (a m)²`（ℓ² 量）。 -/
def energy (a : G → ℝ) : ℝ := ∑ m : G, (a m) ^ 2

/-- 换元 `m ↦ m⁻¹c` 是双射（复用 `PPrime.sigma`）。 -/
theorem sum_shift (a : G → ℝ) (c : G) :
    (∑ m : G, a (m⁻¹ * c)) = mass a := by
  classical
  simpa [PPrime.sigma, mass] using (Equiv.sum_comp (PPrime.sigma c) a)

/-- **(1) 总质量守恒**：Σ_c Q(c) = A₁²。只做换元，不含任何估计。 -/
theorem sum_convR_all (a : G → ℝ) :
    (∑ c : G, convR a c) = (mass a) ^ 2 := by
  classical
  unfold convR
  rw [← Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have h : ∀ m : G, (∑ c : G, a (m⁻¹ * c)) = mass a := by
    intro m
    let e : G ≃ G :=
      { toFun := fun x => m⁻¹ * x
        invFun := fun x => m * x
        left_inv := by intro x; simp [mul_assoc]
        right_inv := by intro x; simp [mul_assoc] }
    simpa [e, mass] using (Equiv.sum_comp e a)
  simp_rw [h]
  rw [← Finset.sum_mul]
  simp [mass, pow_two]

/-- **(2) 正确形态**：`|Q(1)| ≤ S`。
    `Q(1)=Σ_m a m · a(m⁻¹)`，一般**不等于** `S`；上界由 C–S 与取逆双射给出。 -/
theorem convR_one_le_energy (a : G → ℝ) : |convR a (1 : G)| ≤ energy a := by
  classical
  unfold convR energy
  have hinv : (∑ m : G, (a (m⁻¹)) ^ 2) = ∑ m : G, (a m) ^ 2 := by
    let e : G ≃ G :=
      { toFun := fun x => x⁻¹
        invFun := fun x => x⁻¹
        left_inv := by intro x; simp
        right_inv := by intro x; simp }
    simpa [e] using (Equiv.sum_comp e (fun m : G => (a m) ^ 2))
  calc
    |∑ m : G, a m * a (m⁻¹ * (1 : G))| ≤
        ∑ m : G, |a m * a (m⁻¹ * (1 : G))| := by
          simpa using (Finset.abs_sum_le_sum_abs (s := (Finset.univ : Finset G))
            (f := fun m => a m * a (m⁻¹ * (1 : G))))
    _ = ∑ m : G, |a m| * |a (m⁻¹)| := by
          apply Finset.sum_congr rfl
          intro m _
          simp [abs_mul]
    _ ≤ ∑ m : G, ((a m) ^ 2 + (a (m⁻¹)) ^ 2) / 2 := by
          apply Finset.sum_le_sum
          intro m _
          nlinarith [sq_nonneg (|a m| - |a (m⁻¹)|),
            sq_abs (a m), sq_abs (a (m⁻¹))]
    _ = energy a := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, hinv]
          simp [energy]

/-- 非对角和恒等式：`Σ_{c≠1} Q(c) = A₁² − Q(1)`。 -/
theorem sum_offdiag_eq (a : G → ℝ) :
    (∑ c in (Finset.univ.erase (1 : G) : Finset G), convR a c)
      = (mass a) ^ 2 - convR a (1 : G) := by
  classical
  have hadd := Finset.sum_erase_add (s := (Finset.univ : Finset G)) (a := (1 : G))
    (f := fun c => convR a c) (by simp)
  rw [sum_convR_all] at hadd
  linarith

/-- **(3) 平均值下界（直流地板）**：不需 `a` 非负、不需 `A₁² > S` 作前提，
    结论对任意实权成立（若右端为负则自动成立）。
    `g = |G|`，需 `g > 1`。 -/
theorem exists_offdiag_ge_mean (a : G → ℝ) (hg : 1 < Fintype.card G) :
    ∃ c : G, c ≠ (1 : G) ∧
      (((mass a) ^ 2 - energy a) / ((Fintype.card G : ℝ) - 1)) ≤ |convR a c| := by
  classical
  let s : Finset G := Finset.univ.erase (1 : G)
  have hscard_nat : s.card = Fintype.card G - 1 := by simp [s]
  have hspos_nat : 0 < s.card := by omega
  have hcard : (s.card : ℝ) = (Fintype.card G : ℝ) - 1 := by
    have hnat : Fintype.card G = s.card + 1 := by omega
    have hreal : (Fintype.card G : ℝ) = (s.card : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hg1 : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := by
    have hreal : (1 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast hg
    linarith
  have hsum : (∑ c in s, convR a c) = (mass a) ^ 2 - convR a (1 : G) := by
    simpa [s] using sum_offdiag_eq a
  have hsum_ge : (mass a) ^ 2 - energy a ≤ ∑ c in s, convR a c := by
    have h1 : convR a (1 : G) ≤ energy a :=
      le_trans (le_abs_self _) (convR_one_le_energy a)
    linarith
  let K : ℝ := ((mass a) ^ 2 - energy a) / ((Fintype.card G : ℝ) - 1)
  by_contra hbad
  push_neg at hbad
  have hlt : ∀ c ∈ s, convR a c < K := by
    intro c hc
    have hcne : c ≠ (1 : G) := by simpa [s] using hc
    exact lt_of_le_of_lt (le_abs_self (convR a c)) (hbad c hcne)
  have hsne : s.Nonempty := Finset.card_pos.mp hspos_nat
  have hsum_lt : (∑ c in s, convR a c) < ∑ c in s, K := by
    apply Finset.sum_lt_sum (fun c hc => le_of_lt (hlt c hc))
    rcases hsne with ⟨x, hx⟩
    exact ⟨x, hx, hlt x hx⟩
  have hKsum : (∑ c in s, K) = (mass a) ^ 2 - energy a := by
    rw [show (∑ _c in s, K) = (s.card : ℝ) * K by simp, hcard]
    dsimp [K]
    field_simp [ne_of_gt hg1]
  rw [hKsum] at hsum_lt
  linarith

/-- **(P) 第一子句的尖锐必要条件（抽象预算 B 版）**：
    若 `∀c≠1, |Q c| ≤ B`，则 `A₁² ≤ S + (g−1)·B`。 -/
theorem necessary_of_uniform_bound (a : G → ℝ) (B : ℝ) (hg : 1 < Fintype.card G)
    (hB : ∀ c : G, c ≠ (1 : G) → |convR a c| ≤ B) :
    (mass a) ^ 2 ≤ energy a + ((Fintype.card G : ℝ) - 1) * B := by
  classical
  let s : Finset G := Finset.univ.erase (1 : G)
  have hscard_nat : s.card = Fintype.card G - 1 := by simp [s]
  have hcard : (s.card : ℝ) = (Fintype.card G : ℝ) - 1 := by
    have hnat : Fintype.card G = s.card + 1 := by omega
    have hreal : (Fintype.card G : ℝ) = (s.card : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hsum : (∑ c in s, convR a c) = (mass a) ^ 2 - convR a (1 : G) := by
    simpa [s] using sum_offdiag_eq a
  have hle : (∑ c in s, convR a c) ≤ ∑ c in s, B := by
    apply Finset.sum_le_sum
    intro c hc
    have hcne : c ≠ (1 : G) := by simpa [s] using hc
    exact le_trans (le_abs_self _) (hB c hcne)
  have hsumB : (∑ _c in s, B) = ((Fintype.card G : ℝ) - 1) * B := by
    rw [show (∑ _c in s, B) = (s.card : ℝ) * B by simp, hcard]
  have h1 : convR a (1 : G) ≤ energy a :=
    le_trans (le_abs_self _) (convR_one_le_energy a)
  rw [hsumB] at hle
  linarith

/-- **代入 A1 形状的预算** `B = C₀·S·h` 后的必要条件
    `A₁² ≤ S·(1 + (g−1)·C₀·h)`。纯代数重排。 -/
theorem necessary_of_a1_shape (a : G → ℝ) (C0 h : ℝ) (hg : 1 < Fintype.card G)
    (hA1 : ∀ c : G, c ≠ (1 : G) → |convR a c| ≤ C0 * energy a * h) :
    (mass a) ^ 2 ≤ energy a * (1 + ((Fintype.card G : ℝ) - 1) * C0 * h) := by
  have H := necessary_of_uniform_bound a (C0 * energy a * h) hg hA1
  calc
    (mass a) ^ 2 ≤ energy a + ((Fintype.card G : ℝ) - 1) * (C0 * energy a * h) := H
    _ = energy a * (1 + ((Fintype.card G : ℝ) - 1) * C0 * h) := by ring

/-- **显式前提型矛盾引理**：(P) 第一子句 + 「地板超预算」的显式前提 ⇒ False。
    与 `OffdiagMean.a1_a2_contradicts_lower` 同构：把实例化所需的量级留成**显式前提**，
    本文件不提供该前提的证明（需 Φ 显式式与 `alphaHat` 的算术输入，UNVERIFIED）。
    这是「补算术输入」这一下一步的机器化接口，不是实例形态的否定定理。 -/
theorem dcFloor_contradicts_lower (a : G → ℝ) (C0 h : ℝ) (hg : 1 < Fintype.card G)
    (hA1 : ∀ c : G, c ≠ (1 : G) → |convR a c| ≤ C0 * energy a * h)
    (hLower : energy a * (1 + ((Fintype.card G : ℝ) - 1) * C0 * h) < (mass a) ^ 2) :
    False := by
  have H := necessary_of_a1_shape a C0 h hg hA1
  linarith

/-- **可机器检验的必要条件（平方根形态）**：(P) 第一子句 ⟹
    `|A₁| ≤ √(S·(1+(g−1)·C₀·h))`，即权在 G 上近似正交于平凡特征。
    需右侧非负作显式前提；不含任何渐近量级。 -/
theorem abs_mass_le_sqrt_necessary (a : G → ℝ) (C0 h : ℝ) (hg : 1 < Fintype.card G)
    (hA1 : ∀ c : G, c ≠ (1 : G) → |convR a c| ≤ C0 * energy a * h)
    (hnonneg : 0 ≤ energy a * (1 + ((Fintype.card G : ℝ) - 1) * C0 * h)) :
    |mass a| ≤ Real.sqrt (energy a * (1 + ((Fintype.card G : ℝ) - 1) * C0 * h)) := by
  let R : ℝ := energy a * (1 + ((Fintype.card G : ℝ) - 1) * C0 * h)
  have H : (mass a) ^ 2 ≤ R := by
    dsimp [R]
    exact necessary_of_a1_shape a C0 h hg hA1
  have hR : 0 ≤ R := by simpa [R] using hnonneg
  have hsq : |mass a| ^ 2 ≤ R := by rwa [sq_abs]
  have hsqrt_sq : (Real.sqrt R) ^ 2 = R := Real.sq_sqrt hR
  have hsqrt_nonneg : 0 ≤ Real.sqrt R := Real.sqrt_nonneg R
  have habs_nonneg : 0 ≤ |mass a| := abs_nonneg _
  nlinarith

/-- **直流项恰是 Q 的 c-平均**：`A₁²/g = (Σ_c Q c)/g`。
    这把「W²/g」与「A₁²/g」连起来；无需任何算术输入。 -/
theorem dc_term_eq_mean (a : G → ℝ) :
    (mass a) ^ 2 / (Fintype.card G : ℝ) =
      (∑ c : G, convR a c) / (Fintype.card G : ℝ) := by
  rw [sum_convR_all]

/-- 中心化权 `ã = a − (A₁/g)·1`（等价于抹掉平凡特征项）。 -/
def centered (a : G → ℝ) : G → ℝ :=
  fun m => a m - mass a / (Fintype.card G : ℝ)

/-- 中心化后总质量为零。 -/
theorem centered_mass_eq_zero (a : G → ℝ) (hg0 : (Fintype.card G : ℝ) ≠ 0) :
    mass (centered a) = 0 := by
  unfold mass centered
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hg0]
  rw [show mass a = ∑ x : G, a x by rfl]
  ring

/-- **中心化恒等式**：`ã ∗ ã = a ∗ a − (A₁²/g)·1`。
    逐点成立，故修复命题 = 在 G 上把权中心化。 -/
theorem centered_conv_eq (a : G → ℝ) (hg0 : (Fintype.card G : ℝ) ≠ 0) (c : G) :
    convR (centered a) c = convR a c - (mass a) ^ 2 / (Fintype.card G : ℝ) := by
  classical
  let μ : ℝ := mass a / (Fintype.card G : ℝ)
  have hexpand : ∀ m : G, (a m - μ) * (a (m⁻¹ * c) - μ)
      = a m * a (m⁻¹ * c) - μ * a m - μ * a (m⁻¹ * c) + μ * μ := by
    intro m
    ring
  change (∑ m : G, (a m - μ) * (a (m⁻¹ * c) - μ)) =
    convR a c - (mass a) ^ 2 / (Fintype.card G : ℝ)
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp_rw [← Finset.mul_sum]
  rw [sum_shift a c]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold convR
  dsimp [μ]
  simp [mass, pow_two]
  field_simp [hg0]

/-- 中心化后的全和为零（涨落部分无直流分量）。 -/
theorem centered_sum_eq_zero (a : G → ℝ) (hg0 : (Fintype.card G : ℝ) ≠ 0) :
    (∑ c : G, convR (centered a) c) = 0 := by
  rw [sum_convR_all, centered_mass_eq_zero a hg0]
  norm_num

end

end DCFloor

end PPrime

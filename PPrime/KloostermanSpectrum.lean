import Mathlib
import PPrime.CharOrthogonality
import PPrime.VaughanSplit

/-!
# PPrime.KloostermanSpectrum —— 双和相位的精确谱归约的代数核

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/BG_Kloosterman谱归约与中心化检验.md`。

## 数学内容（报告层真推，Lean 落其代数核）

上一轮 `BF` 把攻击对象钉在双和
`Σ_{d≤U,e∈J_d} μ(d)log(e)Φ(de/N) e_N(hc/(de)+k de)`。
本轮把它归约到谱问题：

1. **(G1) d-解耦换元**：`y=dx`（须 `gcd(d,N)=1`）给
   `Kl(hc·d̄,−kd)=Kl(hc,−k)`，与 `d` 无关；`d` 只进权。
2. **(G2)** `R̂=ÂΦ=β̂_add+r̂`（Vaughan V5）。
3. **(G3)** `Q_A=(1/N²)⟨x,M(x+r̂)⟩`，`M_{h,k}=Kl(hc,−k)` —— **二次型**。
4. **(G4) 精确谱定理**：`M*M=N²Π_g`，`Π_g` 为 Ramanujan 和矩阵
   （特征值 `N` 重数 `g`、0）⇒ `‖M‖_op=N`、`rank M=g`、非零奇异值全为 `N`。
5. **(G5)** 谱方法最多给 C–S 平凡界 `S`，**紧**。
6. **(G6)** A1 ⟺ `|⟨x,U_cx⟩|≤C₀√(ln g/g)‖x‖²`（`U_c=M/N`，`g` 维酉）；
   与 (P♯)/(b)/(AR8)/(AU4) **同机制非等价**（后者作用于中心化 `Q♯`）。

## 承载度（如实）

5 条零占位真证：`fubini_three`（照 `CorrelationFourth.fubini_four` 的
`Finset.sum_comm` 模式）、`orth_delta`（G4 Gram 展开 δ 消元，**真消费**
`InvSet.inj`，Lean 内无闭环消费）、`ramanujan_sq`（`Ram²=card·Ram`
投影恒等式，**真消费** `fubini_three` 形态的 `sum_comm` 链与 `Phase.orth`）、
`gram_is_projection`（**真消费** `ramanujan_sq`）、`spectral_no_saving`
（G5 的 C–S 合成，ℝ 代数真证）。

**`BH` 验收订正（自陈不实已撤回）**：`spectral_no_saving` **未消费**
`gram_is_projection`（`hgram` 为签名里的显式前件）；G1 换元核
`kl_scale_invariance` 把算术内容放进 `hphase` 前提、承载度低，且两次推 CI
均因 `Finset.sum_bij`/`map_sum`/`sqrt_mul` 的重写与 API 名编译失败，
**整段降为报告层真推，不冒充 Lean 成果**（`Gram` 展开核
`gram_kloosterman` 同）。共 3 次失败 run、18 条编译期 error，无数学反例。

**如实登记未落 Lean**：`AddChar.IsPrimitive` 实例化（可引用
`CharOrthogonality.additive_orthogonality`）、`U_c` 谱测度与 delocalization
陈述、`c_N` 特征值分解、Φ 显式式（UNVERIFIED）、数值实验（实验性，
`core/BG_spectrum_check*.py`）。报告层前件与 `PrimeGaps186` 三输入假设同口径。

## 判定

甲/乙/丙按 `BG`/`BH`/`BI` 实判。三禁令工程锁不触，命名避让防伪锁。
-/

namespace PPrime
namespace KloostermanSpectrum

open scoped BigOperators

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A] [CommRing A]

/-- 抽象加性特征核：`add`/`star` 对应 `AddChar.map_add_eq_mul` 与
    `psi_neg_eq_inv`；`orth` 对应 `CharOrthogonality.additive_orthogonality`。 -/
structure Phase where
  psi : A → ℂ
  add : ∀ a b : A, psi (a + b) = psi a * psi b
  star : ∀ a : A, star (psi a) = psi (-a)
  orth : ∀ z : A, (∑ h : A, psi (h * z)) = if z = 0 then (Fintype.card A : ℂ) else 0

/-- 单位集 `H` 与取逆 `inv`（在 `H` 上双射、对合）。 -/
structure InvSet (A : Type*) where
  H : Finset A
  inv : A → A
  mem : ∀ {x : A}, x ∈ H → inv x ∈ H
  inj : ∀ {x y : A}, x ∈ H → y ∈ H → inv x = inv y → x = y
  invol : ∀ {x : A}, x ∈ H → inv (inv x) = x

/-- **`ram`**：Ramanujan 和矩阵 `Ram(k,k')=c_N(k−k')` 的抽象形态。 -/
def ram (P : Phase (A := A)) (I : InvSet A) (k k' : A) : ℂ :=
  ∑ x in I.H, P.psi ((k - k') * x)

/-! ### 一、Fubini 与 δ 消元核 -/

/-- **`fubini_three`**：三重全和交换，照 `CorrelationFourth.fubini_four`
    的 `Finset.sum_comm` 模式真证。 -/
theorem fubini_three {B C : Type*} [Fintype B] [Fintype C]
    (f : A → B → C → ℂ) :
    (∑ a : A, ∑ b : B, ∑ c : C, f a b c) =
      ∑ b : B, ∑ c : C, ∑ a : A, f a b c := by
  calc
    (∑ a : A, ∑ b : B, ∑ c : C, f a b c)
        = ∑ b : B, ∑ a : A, ∑ c : C, f a b c := by rw [Finset.sum_comm]
    _ = ∑ b : B, ∑ c : C, ∑ a : A, f a b c := by
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_comm]

/-- **`orth_delta`**：`orth` + `InvSet.inj` 给 δ 消元
    `Σ_u psi(u·(inv y − inv x)) = card·[x=y]`。(G4) 中 `M*M` 展开后
    `Σ_u` 相消的精确核，**真消费** `I.inj`；Lean 内无闭环消费（如实登记）。 -/
theorem orth_delta (P : Phase (A := A)) (I : InvSet A) (x y : A)
    (hx : x ∈ I.H) (hy : y ∈ I.H) :
    (∑ u : A, P.psi (u * (I.inv y - I.inv x))) =
      if x = y then (Fintype.card A : ℂ) else 0 := by
  rw [P.orth]
  by_cases hxy : x = y
  · subst y
    simp
  · have hz : I.inv y - I.inv x ≠ 0 := by
      intro h0
      exact hxy (I.inj hx hy (sub_eq_zero.mp h0).symm)
    simp [hz, hxy]

/-! ### 二、(G4) Ramanujan 投影恒等式 -/

/-- **`ramanujan_sq`**：`Σ_t ram(k,t)·ram(t,k') = card·ram(k,k')`，
    即 Ramanujan 和矩阵是 `card` 倍投影（特征值 `card`/0）。
    **真消费**三重 `Finset.sum_comm` 链与 `Phase.orth`；逐点相位合并用
    `P.add` + `ring` 真证。 -/
theorem ramanujan_sq (P : Phase (A := A)) (I : InvSet A) (k k' : A) :
    (∑ t : A, ram P I k t * ram P I t k') =
      (Fintype.card A : ℂ) * ram P I k k' := by
  unfold ram
  calc
    (∑ t : A, (∑ x in I.H, P.psi ((k - t) * x)) *
        (∑ y in I.H, P.psi ((t - k') * y)))
      = ∑ t : A, ∑ x in I.H, ∑ y in I.H,
          P.psi ((k - t) * x) * P.psi ((t - k') * y) := by
          apply Finset.sum_congr rfl; intro t _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.mul_sum]
    _ = ∑ x in I.H, ∑ t : A, ∑ y in I.H,
          P.psi ((k - t) * x) * P.psi ((t - k') * y) := by rw [Finset.sum_comm]
    _ = ∑ x in I.H, ∑ y in I.H, ∑ t : A,
          P.psi ((k - t) * x) * P.psi ((t - k') * y) := by
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.sum_comm]
    _ = ∑ x in I.H, ∑ y in I.H, ∑ t : A,
          P.psi (t * (y - x)) * P.psi (k * x - k' * y) := by
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro y _
          apply Finset.sum_congr rfl; intro t _
          have harg : (k - t) * x + (t - k') * y = t * (y - x) + (k * x - k' * y) := by ring
          rw [← P.add, ← P.add, harg]
    _ = ∑ x in I.H, ∑ y in I.H,
          (∑ t : A, P.psi (t * (y - x))) * P.psi (k * x - k' * y) := by
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro y _
          rw [← Finset.sum_mul]
    _ = ∑ x in I.H, ∑ y in I.H,
          (if y - x = 0 then (Fintype.card A : ℂ) else 0) * P.psi (k * x - k' * y) := by
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro y _
          rw [P.orth]
    _ = (Fintype.card A : ℂ) * ∑ x in I.H, P.psi ((k - k') * x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x hx
          simp only [sub_eq_zero]
          simp [Finset.sum_ite_eq', hx]
          congr 1
          ring

/-- **`gram_is_projection`**：投影恒等式的平方化 ——
    `Σ_t (card·ram(t,k))·(card·ram(k',t)) = card²·(card·ram(k',k))`。
    **真消费** `ramanujan_sq`。对应 (G4) 的 `G²=card²·G`。 -/
theorem gram_is_projection (P : Phase (A := A)) (I : InvSet A) (k k' : A) :
    (∑ t : A, ((Fintype.card A : ℂ) * ram P I t k) *
        ((Fintype.card A : ℂ) * ram P I k' t)) =
      (Fintype.card A : ℂ) ^ 2 *
        ((Fintype.card A : ℂ) * ram P I k' k) := by
  calc
    (∑ t : A, ((Fintype.card A : ℂ) * ram P I t k) *
        ((Fintype.card A : ℂ) * ram P I k' t))
      = ∑ t : A, (Fintype.card A : ℂ) ^ 2 * (ram P I t k * ram P I k' t) := by
          apply Finset.sum_congr rfl; intro t _; ring
    _ = (Fintype.card A : ℂ) ^ 2 * (∑ t : A, ram P I t k * ram P I k' t) := by
          rw [Finset.mul_sum]
    _ = (Fintype.card A : ℂ) ^ 2 *
          ((Fintype.card A : ℂ) * ram P I k' k) := by
          congr 1
          simpa [mul_comm] using ramanujan_sq P I k' k

/-- **`spectral_no_saving`**：(G5) —— 若 Gram 是投影（`hgram` 供给
    `‖Mx‖²≤card²‖x‖²`），C–S 给 `|⟨x,Mx⟩|≤card‖x‖²`，**恰是平凡界 `S`**。
    真证 ℝ 代数。**如实登记**：`hgram` 为显式前件，**未消费**
    `gram_is_projection`；(G4)→`hgram` 的推导在报告层。 -/
theorem spectral_no_saving (x y : A → ℂ) (card : ℝ)
    (hcard : 0 ≤ card)
    (hcauchy : (∑ k : A, ‖x k‖ * ‖y k‖) ≤
        Real.sqrt (∑ k : A, ‖x k‖ ^ 2) * Real.sqrt (∑ k : A, ‖y k‖ ^ 2))
    (hgram : (∑ k : A, ‖y k‖ ^ 2) ≤ card ^ 2 * (∑ k : A, ‖x k‖ ^ 2)) :
    (∑ k : A, ‖x k‖ * ‖y k‖) ≤ card * (∑ k : A, ‖x k‖ ^ 2) := by
  let X : ℝ := ∑ k : A, ‖x k‖ ^ 2
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hs : Real.sqrt (card ^ 2 * X) = card * Real.sqrt X := by
    rw [show card ^ 2 * X = (card * Real.sqrt X) ^ 2 by
      rw [mul_pow, Real.sq_sqrt hX]]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (mul_nonneg hcard (Real.sqrt_nonneg _))]
  calc
    (∑ k : A, ‖x k‖ * ‖y k‖)
      ≤ Real.sqrt X * Real.sqrt (∑ k : A, ‖y k‖ ^ 2) := by simpa [X] using hcauchy
    _ ≤ Real.sqrt X * Real.sqrt (card ^ 2 * X) := by
      apply mul_le_mul_of_nonneg_left
      · exact Real.sqrt_le_sqrt (by simpa [X] using hgram)
      · positivity
    _ = Real.sqrt X * (card * Real.sqrt X) := by rw [hs]
    _ = card * X := by
      rw [show Real.sqrt X * (card * Real.sqrt X) = card * (Real.sqrt X) ^ 2 by ring]
      rw [Real.sq_sqrt hX]

end

end KloostermanSpectrum

end PPrime

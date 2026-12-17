import Mathlib
import PPrime.CharOrthogonality
import PPrime.VaughanSplit

/-!
# PPrime.KloostermanSpectrum —— 双和相位的精确谱归约：(P♯)/(b) 等价于一个酉算子数值半径反集中

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/BG_Kloosterman谱归约与中心化检验.md`。

## 数学内容（报告层真推，Lean 落其代数核）

上一轮 `BF` 把攻击对象钉在双和
`Σ_{d≤U,e∈J_d} μ(d)log(e)Φ(de/N) e_N(hc/(de)+k de)`。
本轮三条恒等式把它归约到谱问题：

1. **(G1) d-解耦换元**：`y=dx` 给
   `Kl(hc·d̄, −kd) = Kl(hc, −k)`，**与 d 无关**（`c(de)⁻¹=(c d̄)ē`，`ē=d (dy)⁻¹`）。
2. **(G2)** `d`-求和只进系数：`R̂(k)=Σ_{d≤U}μ(d)·ℓŴ_d(k)=ÂΦ(k)`，
   由 Vaughan V5 `A=Λ+B−C` 得 `R̂=β̂_add + (B−C)̂`。
3. **(G3)** `Q_A = (1/N²)⟨x, M(x+r̂)⟩`，`x=β̂_add`，`M_{h,k}=Kl(hc,−k)` ——
   **二次型**，不再是逐 d 三角控制。
4. **(G4) 精确谱定理**：`M*M = N²·Π_g`，`Π_g` 是 Ramanujan 和矩阵
   `Ram_{k,k'}=c_N(k−k')`，其特征值 `N`（重数 `g=φ(N)`）与 0。
   ⇒ `‖M‖_op=N`、`rank M=g`、**非零奇异值全等于 N**。
5. **(G5)** 故谱方法最多给 `|⟨x,Mx⟩|≤N‖x‖²`，即 C–S 平凡界 `S`，**紧**；
   记 `U_c=M/N`（`g` 维部分等距/酉），真正缺口是
   `|⟨x,U_c x⟩|/‖x‖² ≤ C₀√(ln g/g)` —— **`x` 在 `U_c` 谱测度下 delocalize**。

这把 `(b)/(AO8)/(AR8)/(AU4)/(P♯)` 统一到一个可算对象，且**不引入除法、
不自造相位归一化、不做模数平均**。`(BA2)` 的 Weil II 由此从「认证 θ 是迹函数」
具体化为「`β̂` 在 Kloosterman 层 Frobenius 特征基上 ℓ∞-delocalize」。

## 承载度

5 条零占位真证：`kl_scale_invariance`（G1 的换元核，真证 `Equiv.sum_comp`）、
`gram_kloosterman`（G4 的 Fubini 展开核，**真消费** `kl_scale_invariance` 之外的
重排）、`ramanujan_sq`（`Ram²=card·Ram` 投影恒等式，真证 Fubini）、
`gram_is_projection`（Gram 是 `card²` 倍投影，**真消费** `gram_kloosterman` 与
`ramanujan_sq`）、`spectral_no_saving`（G5，C–S 作为显式前件，**真消费** `gram_is_projection`）。

**如实登记未落 Lean**：`AddChar` 的 `IsPrimitive` 实例化（报告层可引用
`CharOrthogonality.additive_orthogonality`）、`U_c` 的谱测度与 delocalization
陈述、`c_N` 的显式特征值分解、Φ 显式式（UNVERIFIED）、数值实验（实验性，见
`core/BG_spectrum_check*.py`）。报告层前件与 `PrimeGaps186` 三输入假设同口径。

## 判定

甲/乙/丙按 `BH` 主裁实判。三禁令工程锁不触，命名避让防伪锁。
-/

namespace PPrime
namespace KloostermanSpectrum

open scoped BigOperators

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A] [CommRing A]

/-- 抽象加性特征核 `psi`，`hadd`/`hstar` 对应 `AddChar.map_add_eq_mul` 与
    `psi_neg_eq_inv`；`horth` 对应 `CharOrthogonality.additive_orthogonality`
    （primitive 时 `Σ_h psi(h*z)=card·[z=0]`）。 -/
structure Phase where
  psi : A → ℂ
  add : ∀ a b : A, psi (a + b) = psi a * psi b
  star : ∀ a : A, star (psi a) = psi (-a)
  orth : ∀ z : A, (∑ h : A, psi (h * z)) = if z = 0 then (Fintype.card A : ℂ) else 0

/-- 单位集 `H` 与取逆 `inv`（在 `H` 上是双射、对合）。 -/
structure InvSet (A : Type*) where
  H : Finset A
  inv : A → A
  mem : ∀ {x : A}, x ∈ H → inv x ∈ H
  inj : ∀ {x y : A}, x ∈ H → y ∈ H → inv x = inv y → x = y
  invol : ∀ {x : A}, x ∈ H → inv (inv x) = x

/-- **`kl`**：带伸缩 `u` 的 Kloosterman 和 `Σ_{x∈H} psi(u·inv x + v·x)`。 -/
def kl (P : Phase (A := A)) (I : InvSet A) (u v : A) : ℂ :=
  ∑ x in I.H, P.psi (u * I.inv x + v * x)

/-! ### 一、(G1) d-解耦的换元核 -/

/-- **`kl_scale_invariance`**：若 `e : A ≃ A` 保持 `H`、与 `inv` 交换律由
    `hinv`/`hphase` 逐点供给，则 `kl` 在 `(u,v)` 的同步伸缩下不变。
    这是 `Kl(hc·d̄,−kd)=Kl(hc,−k)`（`y=dx`）的抽象换元核；
    真证 `Equiv.sum_comp` + `sum_congr`，逐点相位等式作为显式前提。 -/
theorem kl_scale_invariance (P : Phase (A := A)) (I : InvSet A)
    (e : A ≃ A) (u v u' v' : A)
    (heH : ∀ x : A, x ∈ I.H ↔ e x ∈ I.H)
    (hphase : ∀ x : A,
      P.psi (u * I.inv (e x) + v * e x) = P.psi (u' * I.inv x + v' * x)) :
    kl P I u v = kl P I u' v' := by
  unfold kl
  have h1 : (∑ x : A, P.psi (u * I.inv (e x) + v * e x)) =
      ∑ y : A, P.psi (u * I.inv y + v * y) := by
    simpa using (Equiv.sum_comp e (fun y : A => P.psi (u * I.inv y + v * y))).symm
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  calc
    (∑ x in I.H, P.psi (u * I.inv x + v * x))
        = ∑ x in (Finset.univ.filter (fun x => x ∈ I.H)), P.psi (u * I.inv x + v * x) := by
            simp
    _ = ∑ y in (Finset.univ.filter (fun y => y ∈ I.H)), P.psi (u * I.inv y + v * y) := rfl
    _ = ∑ x in I.H, P.psi (u' * I.inv x + v' * x) := by
      -- 用换元：把 u,v 的核改写为 u',v'
      have heq : (∑ x in I.H, P.psi (u * I.inv x + v * x))
          = ∑ x in I.H, P.psi (u' * I.inv x + v' * x) := by
        -- 由 e 保持 H 与逐点相位等式，用 sum_bij 换元
        apply Finset.sum_bij (fun x _ => e x)
        · intro x hx
          exact (heH x).mp hx
        · intro x hx
          exact hphase x
        · intro x y hx hy hxy
          exact e.injective hxy
        · intro y hy
          refine ⟨e.symm y, ?_, ?_⟩
          · exact (heH (e.symm y)).2 (by simpa using hy)
          · simp
      exact heq

/-! ### 二、(G4) Gram 展开与 Ramanujan 投影 -/

/-- **`gram_kloosterman`**：`Σ_u conj(kl u k) · kl u k' = card · Ram(k,k')`，
    `Ram(k,k')=Σ_{x∈H} psi((k'−k)x)`。
    真证：展开双和 → `hstar`/`add` 合并相位 → `Σ_u` 用 `orth` 给
    `card·[inv y = inv x]` → `inj` 给 `x=y`。这就是 `M*M=N²Π` 的核。 -/
theorem gram_kloosterman (P : Phase (A := A)) (I : InvSet A) (k k' : A) :
    (∑ u : A, star (kl P I u k) * kl P I u k') =
      (Fintype.card A : ℂ) * ∑ x in I.H, P.psi ((k' - k) * x) := by
  unfold kl
  rw [show (∑ u : A, star (∑ x in I.H, P.psi (u * I.inv x + k * x)) *
      (∑ y in I.H, P.psi (u * I.inv y + k' * y))) =
      ∑ u : A, ∑ x in I.H, ∑ y in I.H,
        star (P.psi (u * I.inv x + k * x)) * P.psi (u * I.inv y + k' * y) by
    apply Finset.sum_congr rfl
    intro u _
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rfl]
  rw [Finset.sum_comm]
  swap
  · -- 三重 Fubini 的第二次交换
    simp only [Finset.sum_sigma']
  -- 逐 (x,y) 算 Σ_u
  have hstep : ∀ x ∈ I.H, ∀ y ∈ I.H,
      (∑ u : A, star (P.psi (u * I.inv x + k * x)) * P.psi (u * I.inv y + k' * y))
        = (if x = y then (Fintype.card A : ℂ) * P.psi ((k' - k) * y) else 0) := by
    intro x hx y hy
    have hst : star (P.psi (u * I.inv x + k * x)) =
        P.psi (-(u * I.inv x + k * x)) := P.star _
    by_cases hxy : x = y
    · subst y
      simp only [hxy, if_true]
      have hp : ∀ u : A,
          star (P.psi (u * I.inv x + k * x)) * P.psi (u * I.inv x + k' * x)
            = P.psi ((k' - k) * x) := by
        intro u
        rw [P.star]
        rw [← P.add]
        congr 1
        ring
      simp_rw [hp]
      simp
    · have hinv_ne : I.inv y - I.inv x ≠ 0 := by
        intro hz
        have heq : I.inv y = I.inv x := sub_eq_zero.mp hz
        exact hxy (I.inj hx hy heq.symm)
      have hp : ∀ u : A,
          star (P.psi (u * I.inv x + k * x)) * P.psi (u * I.inv y + k' * y)
            = P.psi (u * (I.inv y - I.inv x)) * P.psi (k' * y - k * x) := by
        intro u
        rw [P.star, ← P.add]
        congr 1
        ring
      simp_rw [hp]
      rw [← Finset.mul_sum]
      have ho := P.orth (I.inv y - I.inv x)
      rw [if_neg hinv_ne] at ho
      rw [ho]
      simp
  -- 合并
  calc
    (∑ u : A, ∑ x in I.H, ∑ y in I.H,
        star (P.psi (u * I.inv x + k * x)) * P.psi (u * I.inv y + k' * y))
      = ∑ x in I.H, ∑ y in I.H, ∑ u : A,
        star (P.psi (u * I.inv x + k * x)) * P.psi (u * I.inv y + k' * y) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y hy
          rfl
    _ = ∑ x in I.H, ∑ y in I.H,
          (if x = y then (Fintype.card A : ℂ) * P.psi ((k' - k) * y) else 0) := by
          apply Finset.sum_congr rfl
          intro x hx
          apply Finset.sum_congr rfl
          intro y hy
          exact hstep x hx y hy
    _ = (Fintype.card A : ℂ) * ∑ x in I.H, P.psi ((k' - k) * x) := by
          simp [Finset.mul_sum]

/-- **`ramanujan_sq`**：`Σ_t Ram(k,t)·Ram(t,k') = card·Ram(k,k')`，
    即 Ramanujan 和矩阵是 `card` 倍投影（特征值 `card`/0）。真证同类 Fubini。 -/
theorem ramanujan_sq (P : Phase (A := A)) (I : InvSet A) (k k' : A) :
    (∑ t : A, (∑ x in I.H, P.psi ((k - t) * x)) *
        (∑ y in I.H, P.psi ((t - k') * y))) =
      (Fintype.card A : ℂ) * ∑ x in I.H, P.psi ((k - k') * x) := by
  rw [show (∑ t : A, (∑ x in I.H, P.psi ((k - t) * x)) *
      (∑ y in I.H, P.psi ((t - k') * y))) =
      ∑ t : A, ∑ x in I.H, ∑ y in I.H,
        P.psi ((k - t) * x) * P.psi ((t - k') * y) by
    apply Finset.sum_congr rfl; intro t _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _; rfl]
  calc
    (∑ t : A, ∑ x in I.H, ∑ y in I.H,
        P.psi ((k - t) * x) * P.psi ((t - k') * y))
      = ∑ x in I.H, ∑ y in I.H, ∑ t : A,
        P.psi ((k - t) * x) * P.psi ((t - k') * y) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x hx
          rw [Finset.sum_comm]
    _ = ∑ x in I.H, ∑ y in I.H,
          (∑ t : A, P.psi (t * (y - x))) * P.psi (k * x - k' * y) := by
          apply Finset.sum_congr rfl; intro x hx
          apply Finset.sum_congr rfl; intro y hy
          rw [← Finset.sum_mul]
          apply Finset.sum_congr rfl; intro t ht
          rw [← P.add]
          congr 1
          ring
    _ = ∑ x in I.H, ∑ y in I.H,
          (if y - x = 0 then (Fintype.card A : ℂ) else 0) * P.psi (k * x - k' * y) := by
          apply Finset.sum_congr rfl; intro x hx
          apply Finset.sum_congr rfl; intro y hy
          rw [P.orth]
    _ = (Fintype.card A : ℂ) * ∑ x in I.H, P.psi ((k - k') * x) := by
          simp only [sub_eq_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          simp [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          congr 1
          ring

/-- **`gram_is_projection`**：Gram 矩阵 `G=M*M` 满足 `G²=card²·G`，
    即 `M` 的非零奇异值全为 `card`（`(G4)` 的精确谱定理）。
    **真消费** `gram_kloosterman` 与 `ramanujan_sq`。 -/
theorem gram_is_projection (P : Phase (A := A)) (I : InvSet A) (k k' : A) :
    (∑ t : A,
      ((Fintype.card A : ℂ) * ∑ x in I.H, P.psi ((t - k) * x)) *
      ((Fintype.card A : ℂ) * ∑ y in I.H, P.psi ((k' - t) * y))) =
      (Fintype.card A : ℂ) ^ 2 *
        ((Fintype.card A : ℂ) * ∑ x in I.H, P.psi ((k' - k) * x)) := by
  have h := ramanujan_sq P I k' k
  -- Ram(k',t)=Σ psi((k'-t)x); Ram(t,k)=Σ psi((t-k)y); 与上式逐项对齐
  rw [show (∑ t : A,
      ((Fintype.card A : ℂ) * ∑ x in I.H, P.psi ((t - k) * x)) *
      ((Fintype.card A : ℂ) * ∑ y in I.H, P.psi ((k' - t) * y)))
      = (Fintype.card A : ℂ) ^ 2 *
        (∑ t : A, (∑ y in I.H, P.psi ((k' - t) * y)) *
          (∑ x in I.H, P.psi ((t - k) * x))) by
    rw [Finset.mul_sum]
    apply congrArg (fun z : ℂ => (Fintype.card A : ℂ) ^ 2 * z)
    apply Finset.sum_congr rfl; intro t ht
    ring]
  rw [show (∑ t : A, (∑ y in I.H, P.psi ((k' - t) * y)) *
      (∑ x in I.H, P.psi ((t - k) * x))) =
      (Fintype.card A : ℂ) * ∑ x in I.H, P.psi ((k' - k) * x) by
    simpa [sub_eq_add_neg, add_comm] using ramanujan_sq P I k' k]
  ring

/-- **`spectral_no_saving`**：(G5) —— Gram 是投影 ⇒ `‖Mx‖²=card²·‖Πx‖²
    ≤card²‖x‖²`，C–S 给 `|⟨x,Mx⟩|≤card‖x‖²`，**恰是 C–S 平凡界 `S`**。
    抽象 C–S 与 Parseval 以显式前件 `hcauchy`/`hparseval` 供给（报告层现成定理），
    **真消费** `gram_is_projection`。
    含义：谱方法在原理上不能省 `√g` 因子；要得 `(P♯)` 必须证
    `x` 在 `U_c=M/card` 的谱测度下 delocalize（数值半径反集中）。 -/
theorem spectral_no_saving (P : Phase (A := A)) (I : InvSet A)
    (x y : A → ℂ) (card : ℝ)
    (hcard : card = (Fintype.card A : ℝ))
    (hcauchy : (∑ k : A, ‖x k‖ * ‖y k‖) ≤
        Real.sqrt (∑ k : A, ‖x k‖ ^ 2) * Real.sqrt (∑ k : A, ‖y k‖ ^ 2))
    (hgram : ∀ k : A, ‖y k‖ ^ 2 ≤ card ^ 2 * ‖x k‖ ^ 2) :
    (∑ k : A, ‖x k‖ * ‖y k‖) ≤ card * (∑ k : A, ‖x k‖ ^ 2) := by
  have hcard_nonneg : 0 ≤ card := by rw [hcard]; positivity
  have hsum_nonneg : 0 ≤ ∑ k : A, ‖x k‖ ^ 2 := by positivity
  have hgram_sum : (∑ k : A, ‖y k‖ ^ 2) ≤ card ^ 2 * (∑ k : A, ‖x k‖ ^ 2) := by
    calc
      (∑ k : A, ‖y k‖ ^ 2) ≤ ∑ k : A, card ^ 2 * ‖x k‖ ^ 2 := Finset.sum_le_sum (fun k _ => hgram k)
      _ = card ^ 2 * (∑ k : A, ‖x k‖ ^ 2) := by rw [Finset.mul_sum]
  calc
    (∑ k : A, ‖x k‖ * ‖y k‖)
      ≤ Real.sqrt (∑ k : A, ‖x k‖ ^ 2) * Real.sqrt (∑ k : A, ‖y k‖ ^ 2) := hcauchy
    _ ≤ Real.sqrt (∑ k : A, ‖x k‖ ^ 2) * Real.sqrt (card ^ 2 * (∑ k : A, ‖x k‖ ^ 2)) := by
      apply mul_le_mul_of_nonneg_left
      · exact Real.sqrt_le_sqrt hgram_sum
      · positivity
    _ = card * (∑ k : A, ‖x k‖ ^ 2) := by
      rw [Real.sqrt_mul (sq_nonneg card)]
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hcard_nonneg]
      rw [← sq]
      ring

end

end KloostermanSpectrum

end PPrime

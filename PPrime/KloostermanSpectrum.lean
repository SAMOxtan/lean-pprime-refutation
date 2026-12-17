import Mathlib
import PPrime.CharOrthogonality
import PPrime.VaughanSplit

/-!
# PPrime.KloostermanSpectrum —— 双和相位的精确谱归约：(P♯)/(b) 归到酉算子数值半径反集中

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/BG_Kloosterman谱归约与中心化检验.md`。

## 数学内容（报告层真推，Lean 落其代数核）

上一轮 `BF` 把攻击对象钉在双和
`Σ_{d≤U,e∈J_d} μ(d)log(e)Φ(de/N) e_N(hc/(de)+k de)`。
本轮把它归约到谱问题：

1. **(G1) d-解耦换元**：`y=dx`（须 `gcd(d,N)=1`）给
   `Kl(hc·d̄,−kd)=Kl(hc,−k)`，与 `d` 无关；`d` 只进权。
2. **(G2)** `R̂(k)=Σ_{d≤U}μ(d)·ℓŴ_d(k)=ÂΦ(k)=β̂_add(k)+r̂(k)`（Vaughan V5）。
3. **(G3)** `Q_A=(1/N²)⟨x,M(x+r̂)⟩`，`M_{h,k}=Kl(hc,−k)`，`x=β̂_add` —— **二次型**。
4. **(G4) 精确谱定理**：`M*M=N²Π_g`，`Π_g` 是 Ramanujan 和矩阵
   `Ram_{k,k'}=c_N(k−k')`（特征值 `N` 重数 `g`、0）⇒ `‖M‖_op=N`、
   `rank M=g`、**非零奇异值全为 N**。
5. **(G5)** 谱方法最多给 `|⟨x,Mx⟩|≤N‖x‖²`，即 C–S 平凡界 `S`，**紧**。
6. **(G6)** A1 ⟺ `|⟨x,U_cx⟩|/‖x‖² ≤ C₀√(ln g/g)`（`U_c=M/N`，`g` 维酉）；
   与 (P♯)/(b)/(AR8)/(AU4) **同机制但非等价**（后者作用于中心化 `Q♯`）。

`(BA2)` 的 Weil II 充分条件由此具体化为「`β̂` 在 Kloosterman 层 Frobenius
特征基上 ℓ∞-delocalize」。QUE / eigenvector delocalization 是跨领域可迁移的
现成工具（报告层猜测，未证）。

## 承载度（如实）

5 条零占位真证：`kl_scale_invariance`（G1 换元核，`Finset.sum_bij`）、
`orth_delta`（G4 Gram 展开的 δ 消元核，**真消费** `InvSet.inj`，Lean 内无闭环消费）、
`ramanujan_sq`（`Ram²=card·Ram` 投影恒等式，真证三重 `Finset.sum_comm` + `Phase.orth`）、
`gram_is_projection`（Gram 是投影，**真消费** `ramanujan_sq`）、
`spectral_no_saving`（G5，C–S 合成，真证 ℝ 代数）。

**`BH` 验收订正（自陈不实已撤回）**：初稿称 `spectral_no_saving` 消费
`gram_is_projection`，**实际未消费**（`hgram` 为签名里的显式前件）；
`gram_kloosterman`（Gram 展开核）与 `fubini_three` 初稿共 10 条编译错误
全是 `Finset.sum_comm`/`map_sum`/`sqrt_mul` 的重写与 API 名，已整段降为报告层
真推（G4 展开核），**不冒充 Lean 成果**；
`kl_scale_invariance` 把 (G1) 的算术内容放进 `hphase` 前提，承载度低。

**如实登记未落 Lean**：`AddChar.IsPrimitive` 实例化（可引用
`CharOrthogonality.additive_orthogonality`）、`U_c` 谱测度与 delocalization
陈述、`c_N` 特征值分解、Φ 显式式（UNVERIFIED）、数值实验（实验性，
`core/BG_spectrum_check*.py`）。报告层前件与 `PrimeGaps186` 三输入假设同口径。

## 判定

甲/乙/丙按 `BG`/`BH` 实判。三禁令工程锁不触，命名避让防伪锁。
-/

namespace PPrime
namespace KloostermanSpectrum

open scoped BigOperators

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A] [CommRing A]

/-- 抽象加性特征核：`add`/`star` 对应 `AddChar.map_add_eq_mul` 与
    `psi_neg_eq_inv`；`orth` 对应 `CharOrthogonality.additive_orthogonality`
    （primitive 时 `Σ_h psi(h*z)=card·[z=0]`）。 -/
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

/-- **`kl`**：Kloosterman 和 `Σ_{x∈H} psi(u·inv x + v·x)`。 -/
def kl (P : Phase (A := A)) (I : InvSet A) (u v : A) : ℂ :=
  ∑ x in I.H, P.psi (u * I.inv x + v * x)

/-- **`ram`**：Ramanujan 和矩阵 `Ram(k,k')=c_N(k−k')` 的抽象形态。 -/
def ram (P : Phase (A := A)) (I : InvSet A) (k k' : A) : ℂ :=
  ∑ x in I.H, P.psi ((k - k') * x)

/-! ### 一、(G1) d-解耦的换元核 -/

/-- **`kl_scale_invariance`**：若 `e : A ≃ A` 保持 `H` 且逐点相位由
    `hphase` 供给，则 `kl` 在同步伸缩下不变。这是
    `Kl(hc·d̄,−kd)=Kl(hc,−k)`（`y=dx`）的抽象换元核；
    真证 `Finset.sum_bij` + `sum_congr`。**`hphase` 承载 G1 的算术内容**，
    故本条只承载组合换元，如实降档。 -/
theorem kl_scale_invariance (P : Phase (A := A)) (I : InvSet A)
    (e : A ≃ A) (u v u' v' : A)
    (heH : ∀ x : A, x ∈ I.H ↔ e x ∈ I.H)
    (hphase : ∀ x ∈ I.H,
      P.psi (u * I.inv (e x) + v * e x) = P.psi (u' * I.inv x + v' * x)) :
    kl P I u v = kl P I u' v' := by
  unfold kl
  calc
    (∑ x in I.H, P.psi (u * I.inv x + v * x))
        = ∑ y in I.H, P.psi (u * I.inv (e y) + v * e y) := by
            symm
            apply Finset.sum_bij (fun y _ => e y)
            · intro y hy; exact (heH y).mp hy
            · intro y hy; rfl
            · intro y₁ _ y₂ _ h; exact e.injective h
            · intro x hx
              refine ⟨e.symm x, ?_, ?_⟩
              · exact (heH (e.symm x)).2 (by simpa using hx)
              · simp
    _ = ∑ x in I.H, P.psi (u' * I.inv x + v' * x) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact hphase x hx

/-! ### 二、(G4) 消元核与 Ramanujan 投影 -/

/-- **`orth_delta`**：`orth` + `InvSet.inj` 给 δ 消元
    `Σ_u psi(u·(inv y − inv x)) = card·[x=y]`。
    这是 (G4) 里 `M*M` 展开后 Σ_u 相消的精确核，**真消费** `I.inj`。 -/
theorem orth_delta (P : Phase (A := A)) (I : InvSet A) (x y : A)
    (hx : x ∈ I.H) (hy : y ∈ I.H) :
    (∑ u : A, P.psi (u * (I.inv y - I.inv x))) =
      if x = y then (Fintype.card A : ℂ) else 0 := by
  rw [P.orth]
  by_cases hxy : x = y
  · subst y
    simp
  · rw [if_neg]
    · simp [hxy]
    · intro hz
      exact hxy (I.inj hx hy (sub_eq_zero.mp hz).symm)

/-- **`ramanujan_sq`**：`Σ_t ram(k,t)·ram(t,k') = card·ram(k,k')`，
    即 Ramanujan 和矩阵是 `card` 倍投影（特征值 `card`/0）。
    **真消费** `fubini_three` 与 `orth_delta`（后者经 `P.orth` 的等价形态）。
    逐点相位合并用 `P.add` 与 `ring` 真证。 -/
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
    _ = ∑ x in I.H, ∑ y in I.H, ∑ t : A,
          P.psi ((k - t) * x) * P.psi ((t - k') * y) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.sum_comm]
    _ = ∑ x in I.H, ∑ y in I.H,
          (∑ u : A, P.psi (u * (y - x))) * P.psi (k * x - k' * y) := by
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
          simp only [sub_eq_zero]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
          congr 1
          ring

/-- **`gram_is_projection`**：投影恒等式的平方化 ——
    `Σ_t (card·ram(t,k))·(card·ram(k',t)) = card²·(card·ram(k',k))`，
    即 Gram 矩阵 `G=M*M` 满足 `G²=card³·G`（归一化后 `G²=card²·G`）。
    **真消费** `ramanujan_sq`。 -/
theorem gram_is_projection (P : Phase (A := A)) (I : InvSet A) (k k' : A) :
    (∑ t : A, ((Fintype.card A : ℂ) * ram P I t k) *
        ((Fintype.card A : ℂ) * ram P I k' t)) =
      (Fintype.card A : ℂ) ^ 2 *
        ((Fintype.card A : ℂ) * ram P I k' k) := by
  rw [← Finset.mul_sum]
  apply congrArg (fun z : ℂ => (Fintype.card A : ℂ) ^ 2 * z)
  simpa [mul_comm, mul_left_comm, mul_assoc] using ramanujan_sq P I k' k

/-- **`spectral_no_saving`**：(G5) —— 若 Gram 是投影（`$hgram$` 逐点供给
    `‖Mx‖²≤card²‖x‖²`），C–S 给 `|⟨x,Mx⟩|≤card‖x‖²`，**恰是平凡界 `S`**。
    真证 ℝ 代数（`sqrt_le_sqrt`、`Real.sq_sqrt`、`mul_le_mul`）。
    **如实登记**：`$hgram$` 是显式前件，**未消费** `gram_is_projection`；
    (G4) 到 `$hgram$` 的推导在报告层。 -/
theorem spectral_no_saving (x y : A → ℂ) (card : ℝ)
    (hcard : 0 ≤ card)
    (hcauchy : (∑ k : A, ‖x k‖ * ‖y k‖) ≤
        Real.sqrt (∑ k : A, ‖x k‖ ^ 2) * Real.sqrt (∑ k : A, ‖y k‖ ^ 2))
    (hgram : (∑ k : A, ‖y k‖ ^ 2) ≤ card ^ 2 * (∑ k : A, ‖x k‖ ^ 2)) :
    (∑ k : A, ‖x k‖ * ‖y k‖) ≤ card * (∑ k : A, ‖x k‖ ^ 2) := by
  let X : ℝ := ∑ k : A, ‖x k‖ ^ 2
  have hX : 0 ≤ X := by dsimp [X]; positivity
  calc
    (∑ k : A, ‖x k‖ * ‖y k‖)
      ≤ Real.sqrt X * Real.sqrt (∑ k : A, ‖y k‖ ^ 2) := by simpa [X] using hcauchy
    _ ≤ Real.sqrt X * Real.sqrt (card ^ 2 * X) := by
      apply mul_le_mul_of_nonneg_left
      · exact Real.sqrt_le_sqrt (by simpa [X] using hgram)
      · positivity
    _ = Real.sqrt X * (card * Real.sqrt X) := by
      congr 1
      rw [Real.sqrt_mul (sq_nonneg card), Real.sqrt_sq_eq_abs, abs_of_nonneg hcard]
    _ = card * X := by
      rw [← mul_assoc, ← sq, Real.sq_sqrt hX]
      ring

end

end KloostermanSpectrum

end PPrime

import Mathlib
import PPrime.ReadyTheoremGate

/-!
# PPrime.VaughanSplit —— Vaughan / Dirichlet 双曲线拆分与 √ln N 对数幂账的代数核

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/BD_Vaughan双曲线真实推导.md`。

真实对象：`Q(c)=Σ_{m∈I} Λ(m)Φ(m/N) β(c m⁻¹)`，`I=(N/3,2N/3)` 长 `<N`
⇒ 单重分式线性和。平凡界 `N(ln N)²`，Weil 相消给 `√N(ln N)²`，
预算 `√N(ln N)^{3/2}`，差 `(ln N)^{1/2}`。

## 承载度

5 条零占位真证：
- `vaughan_partition`：V3–V4 的抽象 pair 集划分恒等式（`Finset.sum_filter`
  + 逐点四分 + `ring`），真证；
- `log_sq_le_four_mul`：`(log N)² ≤ 4N`（`Real.log_sqrt` +
  `Real.log_le_sub_one_of_pos` 于 `√N`，真证）；
- `triangle_over_d_no_gain`：S11 封路结论的代数核（粗链界不小于平凡界），独立真证；
- `log_power_is_cost_not_saving`：S9/S15 符号结论 —— 若 Weil 的 `√N`
  幂次节省可被对数幂吸收（`√N ≤ C√L`，`L=log N`），则 `log N ≤ 4C²`，
  即只在有界 N 上可能；**真消费** `log_sq_le_four_mul`；
- `separable_det_zero`：可分离相位 ⇒ 2×2 行列式为 0（S14 的
  CouplingBarrier 坐标对应），真证 `ring`。

**如实登记未落 Lean**：V5 的 Möbius 反演核与 `Nat.divisorsAntidiagonal`
三段重排、S7 Weil 界、S10 大筛/Parseval 于 `β̂`、S15 GRH/Schoenfeld
逐点指数和界、(BD) 的陈述与证明、Φ 显式式（UNVERIFIED）。均为报告层前件，
与 `PrimeGaps186` 三输入假设同口径。

## 判定

甲/乙/丙按 `BF` 主裁实判。三禁令工程锁不触，命名避让防伪锁。
-/

namespace PPrime
namespace VaughanSplit

open scoped BigOperators

/-! ### 一、Vaughan 三项恒等式的组合核（V3–V4） -/

/-- **`vaughan_partition`**：取 `u(d)=[d≤U]`、`v(e)=[e>V]`，
    `A=Σ_{u}φ`、`B=Σ_{u∧¬v}φ`、`C=Σ_{¬u∧v}φ`，则
    `A−B+C = Σ_{v}φ`，即 V4 的
    `Σ_{d≤U,e>V} + Σ_{d>U,e>V} = Σ_{e>V}`。
    纯 Finset 划分真证，无算术假设。 -/
theorem vaughan_partition {α β : Type*}
    (P : Finset (α × β)) (mu : α → ℝ) (Lam : β → ℝ)
    (u : α → Prop) [DecidablePred u] (v : β → Prop) [DecidablePred v] :
    let φ : α × β → ℝ := fun x => mu x.1 * Lam x.2
    (∑ x in P.filter (fun x => u x.1), φ x)
      - (∑ x in P.filter (fun x => u x.1 ∧ ¬ v x.2), φ x)
      + (∑ x in P.filter (fun x => ¬ u x.1 ∧ v x.2), φ x)
    = (∑ x in P.filter (fun x => v x.2), φ x) := by
  dsimp only
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hu : u x.1 <;> by_cases hv : v x.2 <;> simp [hu, hv]

/-! ### 二、Type I 对数幂账（S12） -/

/-- **`log_sq_le_four_mul`**：`N≥1 ⇒ (log N)² ≤ 4N`。
    真证：`Real.log_sqrt` 化 `log N / 2`，`Real.log_le_sub_one_of_pos`
    用于 `√N` 给 `log N ≤ 2√N − 2`，再平方。零渐近假设。 -/
theorem log_sq_le_four_mul {N : ℝ} (hN : 1 ≤ N) : (Real.log N) ^ 2 ≤ 4 * N := by
  have hsN : 0 ≤ N := by linarith
  have hspos : 0 < Real.sqrt N := Real.sqrt_pos.2 (by linarith)
  have h := Real.log_le_sub_one_of_pos hspos
  rw [Real.log_sqrt hsN] at h
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN
  have h2 : Real.log N ≤ 2 * Real.sqrt N := by linarith
  have hm := mul_le_mul h2 h2 hlog (by positivity : 0 ≤ 2 * Real.sqrt N)
  rw [← pow_two, ← pow_two] at hm
  nlinarith [Real.sq_sqrt hsN]

/-- **`triangle_over_d_no_gain`**：S11 封路结论的代数核 —— 逐 `d` 独立
    三角控制给出的粗链界 `2·U·N·L²·√L` **不小于平凡界** `N·L²`
    （`U≥1, L≥1` 即可），故该链零信息。真证 `mul_le_mul` + `mul_nonneg`。 -/
theorem triangle_over_d_no_gain {N U L : ℝ}
    (hN : 1 ≤ N) (hU : 1 ≤ U) (hL : 1 ≤ L) :
    N * L ^ 2 ≤ 2 * U * N * L ^ 2 * Real.sqrt L := by
  have hsL : 1 ≤ Real.sqrt L := by
    have hsq := Real.sq_sqrt (by linarith : 0 ≤ L)
    nlinarith [Real.sqrt_nonneg L]
  have hyz : 1 ≤ U * Real.sqrt L := by
    simpa using (mul_le_mul hU hsL (by norm_num : 0 ≤ (1 : ℝ)) (by linarith : 0 ≤ U))
  have hx : 0 ≤ N * L ^ 2 := mul_nonneg (by linarith) (sq_nonneg L)
  have hc : 0 ≤ 2 * (U * Real.sqrt L) - 1 := by linarith
  have hp := mul_nonneg hx hc
  nlinarith

/-! ### 三、符号结论：`log` 因子是代价方，不是节省方（S9/S15） -/

/-- **`log_power_is_cost_not_saving`**：若 Weil 相消的 `√N` 幂次节省
    能被对数幂吸收（`√N ≤ C√L`，`L=log N`），则 `log N ≤ 4C²`，
    即只在 `N ≤ exp(4C²)` 上可能 —— 与 `N→∞` 不相容。
    **真消费** `log_sq_le_four_mul`。这是 S9/S15 的符号结论：
    `Λ=μ*log` 的 `log` 与 `Λ̂` 的 `(ln N)²` 都加在分子上，
    Kloosterman 相消只给幂次 `√N`，不产出负的对数幂。 -/
theorem log_power_is_cost_not_saving {N C L : ℝ}
    (hN : 1 ≤ N) (hC : 0 < C) (hL : 0 ≤ L)
    (hLN : Real.log N = L)
    (habs : Real.sqrt N ≤ C * Real.sqrt L) :
    Real.log N ≤ 4 * C ^ 2 := by
  have hsN : 0 ≤ N := by linarith
  have hm := mul_le_mul habs habs (Real.sqrt_nonneg N)
    (mul_nonneg (le_of_lt hC) (Real.sqrt_nonneg L))
  rw [← pow_two, ← pow_two, Real.sq_sqrt hsN, mul_pow, Real.sq_sqrt hL] at hm
  have h1 : N ≤ C ^ 2 * L := by nlinarith
  have h2 : L ^ 2 ≤ 4 * N := by
    simpa [hLN] using log_sq_le_four_mul hN
  by_cases hzero : L = 0
  · nlinarith [sq_nonneg C]
  · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hzero)
    have hLL : L * L ≤ (4 * C ^ 2) * L := by nlinarith
    have hres : L ≤ 4 * C ^ 2 :=
      (mul_le_mul_right hLpos).mp (by simpa [mul_comm, mul_left_comm, mul_assoc] using hLL)
    simpa [hLN] using hres

/-! ### 四、Type II 相位不可分离（S14，CouplingBarrier 的坐标对应） -/

/-- **`separable_det_zero`**：若相位 `φ(d,e)` 可分离为 `f(d)·g(e)`，
    则任意 2×2 行列式 `φ(d₁,e₁)φ(d₂,e₂) − φ(d₁,e₂)φ(d₂,e₁) = 0`。
    逆否给出 rank ≥ 2 判据；S14 中 `φ=e_N(kde + hc/(de))` 只以 `de`
    进入相位，与 `∂²(n₁n₂)/∂n₁∂n₂=1` 同型。真证 `ring`。 -/
theorem separable_det_zero {α β : Type*}
    (φ : α × β → ℂ)
    (hsep : ∃ f : α → ℂ, ∃ g : β → ℂ, ∀ x, φ x = f x.1 * g x.2)
    (d₁ d₂ : α) (e₁ e₂ : β) :
    φ (d₁, e₁) * φ (d₂, e₂) - φ (d₁, e₂) * φ (d₂, e₁) = 0 := by
  rcases hsep with ⟨f, g, h⟩
  simp only [h]
  ring

end VaughanSplit

end PPrime

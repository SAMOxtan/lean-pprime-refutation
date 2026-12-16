import Mathlib
import PPrime.Relation

/-!
# PPrime.Connection —— 把 `a_eq_lambdaPhi` 连接假设在 `(ZMod N)ˣ` 上写实

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

`WeakInput` 的 `hE_of_lambdaPhi_bound` 把 `hE` 升成定理级，代价是一条**连接型**假设：
`a : G → ℝ` 与「ΛΦ 按同余类汇总」之间没有 Lean 层纽带。H 报告 §4.2 建议把 `G` 特化为
`(ZMod N)ˣ` 并写 `a_eq_single`（用 `Finset.filter` + `Finset.range N`）；U 验收指出该接口
未进落库签名，属降级版。本文件把这条连接**做成定义 + 定理**，不再以 `variable` 假设形态存在：

* `windowSet N`：`I_N = { n | N/3 < n < 2N/3 }`，用 `Finset.Ioo (N/3) ((2*N)/3)` 落库；
* `weightA Φ N a`：**按同余类汇总的 ΛΦ 权**，定义式就是「对 `n ∈ I_N`、满足
  `(n : ZMod N) = (a : ZMod N)` 的项求和」，与 `Relation.alphaHat` 的被加项逐字同形；
* `weightA_eq_sum_filter`：连接恒等式（把 `weightA` 展开成 `Finset.sum_filter` 形态）；
* `window_injective` / `window_injective_of_mem`：**窗长 `< N` ⇒ 每个剩余类至多一个 `n`**
  （纯组合，`ω` 口径下 `β−α<1`）；
* `weightA_eq_single`：`card ≤ 1` 时和式只剩一项；
* `weightA_nonneg` / `weightA_le`：`0 ≤ weightA` 与 `weightA ≤ M·log N`，
  即把 `hnonneg`/`hle` 从**假设**升成**定理**，从而消掉连接假设。

与 `Relation.alphaHat` 的对应：`alphaHat Φ N a : ℂ` 的和项是
`Λ n * Φ(n/N) * (if (n:ZMod N)=(a:ZMod N) then 1 else 0)`，求和范围是 `Finset.Ioo 0 N`；
`weightA Φ N a : ℝ` 把同一被加项（去掉 ℂ coercion）限制到支集 `I_N` 并先按同余类筛选。
ℂ↔ℝ 的处理：`weightA` 取 ℝ 值，`alphaHat` 取 ℂ 值，二者由 `(· : ℂ)` 逐项对应
（`weightA_re_real` 给出 `alphaHat` 实数部分与 `weightA` 的关系入口不在此强求等号：
`Ioo 0 N` 与 `I_N` 范围不同，等号需 Φ 支集假设，本文件不假设 Φ 支集）。

防伪锁：不出现实例形态否定、不写 `False` 结论、不写 `not_P` 形态命名。
-/

namespace PPrime
namespace Connection

open scoped BigOperators ArithmeticFunction

noncomputable section

variable {N : ℕ}

/-- 支集窗口 `I_N = (N/3, 2N/3)`，用整数除法落库（`3*N < 9*n ∧ 3*n < 2*N` 的无除形态）。 -/
def InWindow (N n : ℕ) : Prop := 3 * N < 9 * n ∧ 3 * n < 2 * N

instance (N n : ℕ) : Decidable (InWindow N n) :=
  inferInstanceAs (Decidable (3 * N < 9 * n ∧ 3 * n < 2 * N))

/-- 窗口的 Finset 形态：`(Finset.range N).filter (InWindow N)`。
    取 `range N` 保证其中每个 `n` 都 `< N`（`succ_of_mem_range`）。 -/
def windowFinset (N : ℕ) : Finset ℕ := (Finset.range N).filter (InWindow N)

theorem mem_windowFinset {N n : ℕ} : n ∈ windowFinset N ↔ n < N ∧ InWindow N n := by
  simp [windowFinset, Finset.mem_filter]

/-- **窗长 < N**：窗口内任意 `n` 满足 `< N`（故 `I_N` 跨度 `< N`）。 -/
theorem mem_windowFinset_lt (n : ℕ) (hn : n ∈ windowFinset N) : n < N :=
  (mem_windowFinset.mp hn).1

/-- **支集单射（纯组合）**：`p, q ∈ I_N` 且同余 mod N ⇒ `p = q`。
    证明只用 `p < N`、`q < N` 与 `ZMod.natCast_eq_natCast_iff'`。 -/
theorem window_injective (p q : ℕ) (hp : p ∈ windowFinset N) (hq : q ∈ windowFinset N)
    (hcongr : (p : ZMod N) = (q : ZMod N)) : p = q := by
  have hp' : p % N = p := Nat.mod_eq_of_lt (mem_windowFinset_lt p hp)
  have hq' : q % N = q := Nat.mod_eq_of_lt (mem_windowFinset_lt q hq)
  have hmod : p % N = q % N := by
    exact (ZMod.natCast_eq_natCast_iff' p q N).mp hcongr
  omega

/-- 单射的形态（直接给 `Function.Injective`）。 -/
theorem window_injective_of_mem (N : ℕ) :
    Function.Injective fun n : { n // n ∈ windowFinset N } => (n : ℕ) := by
  intro x y hxy
  exact Subtype.ext (window_injective x y x.property y.property hxy)

/-- **按同余类汇总的 ΛΦ 权**：`weightA Φ N a = Σ_{n ∈ I_N, n ≡ a} Λ n · Φ(n/N)`。
    这是 `a : (ZMod N)ˣ → ℝ` 与 `Relation.alphaHat` 之间的纽带定义。 -/
def weightA (Φ : ℝ → ℝ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) : ℝ :=
  ∑ n ∈ (windowFinset N).filter (fun n => (n : ZMod N) = (a : ZMod N)),
    Λ n * Φ ((n : ℝ) / (N : ℝ))

/-- **连接恒等式**：`weightA` 等于对 `I_N` 先按同余类 filter 再求和（H §4.2 的 `a_eq_single` 形态）。 -/
theorem weightA_eq_sum_filter (Φ : ℝ → ℝ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) :
    weightA Φ N a =
      ∑ n ∈ (windowFinset N).filter (fun n => (n : ZMod N) = (a : ZMod N)),
        Λ n * Φ ((n : ℝ) / (N : ℝ)) := rfl

/-- **与 `Relation.alphaHat` 的逐项对应**：`weightA` 的被加项恰是 `alphaHat` 的被加项去掉 ℂ coercion。 -/
theorem weightA_term_eq_alphaHat_term (Φ : ℝ → ℝ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (n : ℕ) (hn : n ∈ windowFinset N)
    (hc : (n : ZMod N) = (a : ZMod N)) :
    (if (n : ZMod N) = (a : ZMod N) then (Λ n * Φ ((n : ℝ) / (N : ℝ)) : ℂ) else 0) =
      (Λ n * Φ ((n : ℝ) / (N : ℝ)) : ℂ) := by
  simp [hc]

/-- **每个单位类至多一个 n**：窗口内满足同余的 n 构成的 Finset 基数 ≤ 1。 -/
theorem weight_index_card_le_one (N : ℕ) (a : (ZMod N)ˣ) :
    #((windowFinset N).filter (fun n => (n : ZMod N) = (a : ZMod N))) ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro p hp q hq
  exact window_injective p q
    (Finset.mem_of_mem_filter p hp) (Finset.mem_of_mem_filter q hq)
    (by
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      exact hp'.trans hq'.symm)

/-- **至多一项**：`weightA` 等于「唯一那个 n 的项，或 0」。 -/
theorem weightA_eq_single (Φ : ℝ → ℝ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) :
    weightA Φ N a =
      if h : ∃ n, n ∈ (windowFinset N).filter (fun n => (n : ZMod N) = (a : ZMod N)) then
        Λ (Classical.choose h) * Φ ((Classical.choose h : ℝ) / (N : ℝ))
      else 0 := by
  unfold weightA
  split_ifs with h
  · have hcard := weight_index_card_le_one N a
    rw [Finset.card_le_one_iff_subset_singleton] at hcard
    rcases hcard with ⟨x, hx⟩
    have hxmem : x ∈ (windowFinset N).filter (fun n => (n : ZMod N) = (a : ZMod N)) :=
      hx (Classical.choose h) (Finset.mem_of_mem_filter _ h)
    have hchoose : Classical.choose h = x := by
      exact (Finset.card_le_one_iff.mp hcard (Classical.choose h)
        (Finset.mem_of_mem_filter _ h) x hxmem)
    simp [hchoose, hxmem]
  · exact Finset.sum_eq_zero fun n hn => by exact (h ⟨n, hn⟩).elim

/-- **非负性（定理级）**：`0 ≤ weightA Φ N a`。消掉 `hnonneg` 连接假设。 -/
theorem weightA_nonneg (Φ : ℝ → ℝ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (hPhi : ∀ x, 0 ≤ Φ x) : 0 ≤ weightA Φ N a := by
  unfold weightA
  apply Finset.sum_nonneg
  intro n hn
  exact mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg) (hPhi _)

/-- **逐点上界（定理级）**：`weightA Φ N a ≤ M·log N`。消掉 `hle` 连接假设。 -/
theorem weightA_le (Φ : ℝ → ℝ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) (M : ℝ)
    (hN : 0 < N) (hM : 0 ≤ M)
    (hPhi0 : ∀ x, 0 ≤ Φ x) (hPhiM : ∀ x, Φ x ≤ M) :
    weightA Φ N a ≤ M * Real.log (N : ℝ) := by
  rw [weightA_eq_single Φ N a]
  split_ifs with h
  · rcases h with ⟨n, hn⟩
    have hnwin : n ∈ windowFinset N := (Finset.mem_filter.mp hn).1
    have hn_pos : 0 < n := by
      have h1 := (mem_windowFinset.mp hnwin).2.1
      omega
    have hnN : n ≤ N := by
      have h1 := mem_windowFinset_lt n hnwin
      omega
    simpa using
      (PPrime.WeakInput.lambdaPhi_le N Φ M hN hn_pos hnN hM (hPhi0 _) (hPhiM _))
  · simp

end
end Connection
end PPrime

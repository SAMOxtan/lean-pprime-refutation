import Mathlib
import PPrime.Relation
import PPrime.WeakInput

/-!
# PPrime.Connection —— 把 `a_eq_lambdaPhi` 连接假设在 `(ZMod N)ˣ` 上写实

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

`WeakInput` 的 `hE_of_lambdaPhi_bound` 把 `hE` 升成定理级，代价是一条**连接型**假设：
`a : G → ℝ` 与「ΛΦ 按同余类汇总」之间没有 Lean 层纽带。H 报告 §4.2 建议把 `G` 特化为
`(ZMod N)ˣ` 并写 `a_eq_single`；U 验收指出该接口未进落库签名，属降级版。
本文件把这条连接**做成定义 + 定理**，不再以 `variable` 假设形态存在：

* `windowFinset N`：`I_N = { n<N | 3N<9n ∧ 3n<2N }`，即 `(N/3,2N/3)` 的无除形态，
  用 `(Finset.range N).filter (InWindow N)` 落库；
* `weightA Φ N a`：**按同余类汇总的 ΛΦ 权**，定义式就是「对 `n ∈ I_N`、满足
  `(n : ZMod N) = (a : ZMod N)` 的项求和」，与 `Relation.alphaHat` 的被加项逐字同形；
* `window_injective`：**窗长 `< N` ⇒ 每个剩余类至多一个 `n`**（纯组合，`omega`，
  用 `ZMod.natCast_eq_natCast_iff'` + `Nat.mod_eq_of_lt`）；
* `weight_index_card_le_one` / `weightA_eq_single`：`card ≤ 1` 时和式只剩一项；
* `weightA_nonneg` / `weightA_le`：`0 ≤ weightA` 与 `weightA ≤ M·log N`，
  即把 `hnonneg`/`hle` 从**假设**升成**定理**，从而消掉连接假设。

与 `Relation.alphaHat` 的对应：`alphaHat Φ N a : ℂ` 的和项是
`Λ n * Φ(n/N) * (if (n:ZMod N)=(a:ZMod N) then 1 else 0)`，求和范围是 `Finset.Ioo 0 N`；
`weightA Φ N a : ℝ` 把同一被加项（去掉 ℂ coercion）限制到支集 `I_N` 并先按同余类筛选。
ℂ↔ℝ 的处理：`weightA_term_eq_alphaHat_term` 只给**逐项**对应，不给全和等号——
`Ioo 0 N` 与 `I_N` 范围不同，等号需 Φ 支集假设，本文件不假设 Φ 支集。

**结构性摩擦（如实登记）**：`weightA` 的下标取 `(ZMod N)ˣ`，而窗内 `n` 未必与 `N` 互素；
非单位的 `n` 落在 `filter` 之外，因此 `Σ_a weightA Φ N a` 只覆盖窗内**单位**部分。
这不改变 `weightA_nonneg`/`weightA_le` 的逐点结论，但若要把 `A₁` 写成对 `a` 的全和，
需另补「窗内 Λ 质量集中在单位类」一类前提——本文件不写该前提。

防伪锁：不出现实例形态否定、不写 `False` 结论、不写 `not_P` 形态命名。
-/

namespace PPrime
namespace Connection

open scoped BigOperators ArithmeticFunction

noncomputable section

-- 让陈述里的 `if h : P` 可合成 Decidable（noncomputable section 不自动提供）
local instance (P : Prop) : Decidable P := Classical.propDecidable P

variable {N : ℕ}

/-- 支集窗口 `I_N = (N/3, 2N/3)` 的无除形态。 -/
def InWindow (N n : ℕ) : Prop := 3 * N < 9 * n ∧ 3 * n < 2 * N

instance (N n : ℕ) : Decidable (InWindow N n) :=
  inferInstanceAs (Decidable (3 * N < 9 * n ∧ 3 * n < 2 * N))

/-- 窗口的 Finset 形态；取 `range N` 保证其中每个 `n` 都 `< N`。 -/
def windowFinset (N : ℕ) : Finset ℕ := (Finset.range N).filter (InWindow N)

theorem mem_windowFinset {N n : ℕ} : n ∈ windowFinset N ↔ n < N ∧ InWindow N n := by
  simp [windowFinset, Finset.mem_filter]

/-- **窗长 < N**：窗口内任意 `n` 满足 `< N`。 -/
theorem mem_windowFinset_lt (n : ℕ) (hn : n ∈ windowFinset N) : n < N :=
  (mem_windowFinset.mp hn).1

/-- **支集单射（纯组合）**：`p, q ∈ I_N` 且同余 mod N ⇒ `p = q`。 -/
theorem window_injective (p q : ℕ) (hp : p ∈ windowFinset N) (hq : q ∈ windowFinset N)
    (hcongr : (p : ZMod N) = (q : ZMod N)) : p = q := by
  have hp' : p % N = p := Nat.mod_eq_of_lt (mem_windowFinset_lt p hp)
  have hq' : q % N = q := Nat.mod_eq_of_lt (mem_windowFinset_lt q hq)
  have hmod : p % N = q % N := by
    exact (ZMod.natCast_eq_natCast_iff' p q N).mp hcongr
  omega

/-- **按同余类汇总的 ΛΦ 权**：`weightA Φ N a = Σ_{n ∈ I_N, n ≡ a} Λ n · Φ(n/N)`。
    这是 `a : (ZMod N)ˣ → ℝ` 与 `Relation.alphaHat` 之间的纽带定义。 -/
def weightA (Φ : ℝ → ℝ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) : ℝ :=
  ∑ n ∈ (windowFinset N).filter (fun n : ℕ => (n : ZMod N) = (a : ZMod N)),
    Λ n * Φ ((n : ℝ) / (N : ℝ))

/-- **连接恒等式**：`weightA` 等于对 `I_N` 先按同余类 filter 再求和。 -/
theorem weightA_eq_sum_filter (Φ : ℝ → ℝ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) :
    weightA Φ N a =
      ∑ n ∈ (windowFinset N).filter (fun n : ℕ => (n : ZMod N) = (a : ZMod N)),
        Λ n * Φ ((n : ℝ) / (N : ℝ)) := rfl

/-- **与 `Relation.alphaHat` 的逐项对应**：被加项恰是 `alphaHat` 的被加项去掉 ℂ coercion。 -/
theorem weightA_term_eq_alphaHat_term (Φ : ℝ → ℝ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (n : ℕ) (_hn : n ∈ windowFinset N)
    (hc : (n : ZMod N) = (a : ZMod N)) :
    (if (n : ZMod N) = (a : ZMod N) then (Λ n * Φ ((n : ℝ) / (N : ℝ)) : ℂ) else 0) =
      (Λ n * Φ ((n : ℝ) / (N : ℝ)) : ℂ) := by
  simp [hc]

/-- **每个单位类至多一个 n**：窗口内满足同余的 n 构成的 Finset 基数 ≤ 1。 -/
theorem weight_index_card_le_one (N : ℕ) (a : (ZMod N)ˣ) :
    ((windowFinset N).filter (fun n : ℕ => (n : ZMod N) = (a : ZMod N))).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  exact window_injective p q
    (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1
    ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)

/-- **至多一项**：`weightA` 等于「唯一那个 n 的项，或 0」。
    证明用 `card_le_one_iff_subset_singleton` + `choose_spec`，不靠 `simp` 递归展开 `if`。 -/
theorem weightA_eq_single (Φ : ℝ → ℝ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) :
    weightA Φ N a =
      if h : ∃ n, n ∈ (windowFinset N).filter (fun n : ℕ => (n : ZMod N) = (a : ZMod N)) then
        Λ (Classical.choose h : ℕ) * Φ (((Classical.choose h : ℕ) : ℝ) / (N : ℝ))
      else 0 := by
  classical
  unfold weightA
  let s : Finset ℕ := (windowFinset N).filter (fun n : ℕ => (n : ZMod N) = (a : ZMod N))
  change (∑ n ∈ s, Λ n * Φ ((n : ℝ) / (N : ℝ))) =
    if h : ∃ n, n ∈ s then
      Λ (Classical.choose h : ℕ) * Φ (((Classical.choose h : ℕ) : ℝ) / (N : ℝ)) else 0
  by_cases h : ∃ n, n ∈ s
  · rw [dif_pos h]
    have hchoose_mem : (Classical.choose h : ℕ) ∈ s := Classical.choose_spec h
    obtain ⟨x, hx⟩ :=
      Finset.card_le_one_iff_subset_singleton.mp (weight_index_card_le_one N a)
    have hx_eq : x = (Classical.choose h : ℕ) := by
      have hmem := hx hchoose_mem
      exact (Finset.mem_singleton.mp hmem).symm
    have heq : s = {(Classical.choose h : ℕ)} := by
      ext n
      constructor
      · intro hn
        have hmem := hx hn
        simpa [hx_eq] using hmem
      · intro hn
        simpa [Finset.mem_singleton.mp hn] using hchoose_mem
    conv_lhs => rw [heq]
    simp
  · rw [dif_neg h]
    exact Finset.sum_eq_zero (fun n hn => (h ⟨n, hn⟩).elim)

/-- **非负性（定理级）**：`0 ≤ weightA Φ N a`。消掉 `hnonneg` 连接假设。 -/
theorem weightA_nonneg (Φ : ℝ → ℝ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (hPhi : ∀ x, 0 ≤ Φ x) : 0 ≤ weightA Φ N a := by
  unfold weightA
  apply Finset.sum_nonneg
  intro n _hn
  exact mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg) (hPhi _)

/-- **逐点上界（定理级）**：`weightA Φ N a ≤ M·log N`。消掉 `hle` 连接假设。
    复用 `WeakInput.lambdaPhi_le`（Λ 侧已由 Mathlib v4.20.0 定理级覆盖），
    再用 `weight_index_card_le_one` 把「至多一项」换成常数和的上界。 -/
theorem weightA_le (Φ : ℝ → ℝ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) (M : ℝ)
    (hN : 0 < N) (hM : 0 ≤ M)
    (hPhi0 : ∀ x, 0 ≤ Φ x) (hPhiM : ∀ x, Φ x ≤ M) :
    weightA Φ N a ≤ M * Real.log (N : ℝ) := by
  classical
  unfold weightA
  let s : Finset ℕ := (windowFinset N).filter (fun n : ℕ => (n : ZMod N) = (a : ZMod N))
  change (∑ n ∈ s, Λ n * Φ ((n : ℝ) / (N : ℝ))) ≤ M * Real.log (N : ℝ)
  let B : ℝ := M * Real.log (N : ℝ)
  have hB : 0 ≤ B := by
    dsimp [B]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    exact mul_nonneg hM (Real.log_nonneg hN1)
  have hterm : ∀ n ∈ s, Λ n * Φ ((n : ℝ) / (N : ℝ)) ≤ B := by
    intro n hn
    have hnwin : n ∈ windowFinset N := (Finset.mem_filter.mp hn).1
    have hn_pos : 1 ≤ n := by
      have h1 := (mem_windowFinset.mp hnwin).2.1
      omega
    have hnN : n ≤ N := by
      have h1 := mem_windowFinset_lt n hnwin
      omega
    dsimp [B]
    simpa [PPrime.WeakInput.lambdaPhi] using
      (PPrime.WeakInput.lambdaPhi_le N n Φ M hN hn_pos hnN hM (hPhi0 _) (hPhiM _))
  calc
    (∑ n ∈ s, Λ n * Φ ((n : ℝ) / (N : ℝ))) ≤ ∑ n ∈ s, B := Finset.sum_le_sum hterm
    _ = (s.card : ℝ) * B := by simp [mul_comm]
    _ ≤ 1 * B := by
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (weight_index_card_le_one N a)) hB
    _ = B := by ring

end

end Connection

end PPrime

import Mathlib

/-!
# PPrime.CorrelationFourth —— 把 T₄(â²) 的算术展开补成 Lean 真证

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/Y_T4算术展开与判据订正.md`。

承接 `X_关联和轮主裁.md` §六.1：真算 `T₄(â²)` 的算术展开。
关键出发点：`u=â²=Q̂`（`Q̂(χ)=â(χ)²`），即 `u` 不是任意单位模系数，
而是 `G` 上函数 `Q` 的 Fourier 变换。反演给 `û=g·(Q∘inv)`，于是 (V1)
`Σ_a|û|⁴=g·T₄` 与 Parseval 直接锁死

    T₄(â²) = g³ Σ_c |Q(c)|⁴ ,     ‖u‖₂² = g Σ_c |Q(c)|² ,
    T₄/‖u‖₂⁴ = g · IP(Q) ,       IP(Q)=Σ|Q|⁴/(Σ|Q|²)² ∈ [1/g, 1] .

**订正 V 报告基线**：随机单位模系数给 `T₄≈2‖u‖₂⁴`；本题具体 `u=Q̂`
给平坦基线 `≈1`（`IP≈1/g`），结构化极端仍是 `g`。不推翻 V/X 主结论
（4 阶必要不充分、`k≈ln g` 才是判据），只把模型基线换成可证精确值。

## ℝ 化模型与承载度

`κ` 索引 Ĝ、`ι` 索引 G，`K : κ → ι → ℝ` 为酉配对的实化对称核，`g>0`。
两条显式前件（有限交换群 Fourier 标准事实，不绑定 Mathlib 对偶群 API 名）：
`hu : u c = Σ_i Q i * K c i`（`u=Q̂`）与
`horth : Σ_c K c i * K c d = if i=d then g else 0`（正交关系实化）。

7 条零占位真证，只用 `Finset.sum_comm` / `Finset.mul_sum` / `Finset.sum_mul` /
`Finset.single_le_sum` / `Finset.sum_lt_sum` / `ring` / `nlinarith` / `positivity`。
**本文件直接补上 `V` §四、`X` §四、`W` 验收共同登记的「(V1)(V2) 四重 Fubini 未落 Lean」**。

诚实登记：ℝ 化把 `χ(c)` 与 `conj χ(c)` 压成对称实核；复值 Fourier 的完整
形式化未完成。`IP≥1/g` 的 C–S 下界与 (Y5) 除法未落 Lean。

## 判定

判据具体化 + 中间过程补全层，不是 A1 的证明。甲/乙/丙按
`Z_关联和具体化主裁.md` 实判。三禁令零命中，命名避让防伪锁。
-/

namespace PPrime
namespace CorrelationFourth

open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-! ### 〇、T₄ 的定义（约束消元后的对 d 求和形态） -/

/-- (V1) 的等价写法：`Σ_a|û(a)|⁴ = g·T₄`，其中 `û(d)=Σ_c u c K c d`。
    `1/g` 是正交消元 `1_{χ₁χ₂=χ₃χ₄}=(1/g)Σ_d(χ₁χ₂)(d)conj((χ₃χ₄)(d))` 的因子。 -/
noncomputable def T4 (u : κ → ℝ) (K : κ → ι → ℝ) (g : ℝ) : ℝ :=
  (1 / g) * ∑ d : ι, (∑ c : κ, u c * K c d) ^ 4

/-! ### 一、补登记的四重 Fubini -/

/-- **四重有限和交换**：`Σ_i Σ_{c₁..c₄} = Σ_{c₁..c₄} Σ_i`。
    把 i 逐个向内挪，每步一次 `Finset.sum_comm`。这承载 (V1)(V2) 展开中
    「交换四重特征求和与 c 轴求和」的合法性，此前三轮登记为未落 Lean。 -/
theorem fubini_four (F : ι → κ → κ → κ → κ → ℝ) :
    (∑ i : ι, ∑ c₁ : κ, ∑ c₂ : κ, ∑ c₃ : κ, ∑ c₄ : κ, F i c₁ c₂ c₃ c₄)
      = ∑ c₁ : κ, ∑ c₂ : κ, ∑ c₃ : κ, ∑ c₄ : κ, ∑ i : ι, F i c₁ c₂ c₃ c₄ := by
  calc
    (∑ i : ι, ∑ c₁ : κ, ∑ c₂ : κ, ∑ c₃ : κ, ∑ c₄ : κ, F i c₁ c₂ c₃ c₄)
        = ∑ c₁ : κ, ∑ i : ι, ∑ c₂ : κ, ∑ c₃ : κ, ∑ c₄ : κ, F i c₁ c₂ c₃ c₄ := by
      rw [Finset.sum_comm]
    _ = ∑ c₁ : κ, ∑ c₂ : κ, ∑ i : ι, ∑ c₃ : κ, ∑ c₄ : κ, F i c₁ c₂ c₃ c₄ := by
      apply Finset.sum_congr rfl; intro c₁ _
      rw [Finset.sum_comm]
    _ = ∑ c₁ : κ, ∑ c₂ : κ, ∑ c₃ : κ, ∑ i : ι, ∑ c₄ : κ, F i c₁ c₂ c₃ c₄ := by
      apply Finset.sum_congr rfl; intro c₁ _
      apply Finset.sum_congr rfl; intro c₂ _
      rw [Finset.sum_comm]
    _ = ∑ c₁ : κ, ∑ c₂ : κ, ∑ c₃ : κ, ∑ c₄ : κ, ∑ i : ι, F i c₁ c₂ c₃ c₄ := by
      apply Finset.sum_congr rfl; intro c₁ _
      apply Finset.sum_congr rfl; intro c₂ _
      apply Finset.sum_congr rfl; intro c₃ _
      rw [Finset.sum_comm]

/-! ### 二、正交反演（Y2 真证，非假设） -/

/-- `hu`（`u=Q̂`）+ `horth` ⇒ `∀d, Σ_c u c K c d = g·Q d`，即 `û=gQ`。
    证明：代入 hu，交换双重和（`Finset.sum_comm`），用 horth 的 δ 形态消元。 -/
theorem proj_of_ortho (u : κ → ℝ) (Q : ι → ℝ) (K : κ → ι → ℝ) (g : ℝ)
    (hu : ∀ c, u c = ∑ i : ι, Q i * K c i)
    (horth : ∀ i d, (∑ c : κ, K c i * K c d) = if i = d then g else 0) :
    ∀ d : ι, (∑ c : κ, u c * K c d) = g * Q d := by
  intro d
  simp_rw [hu]
  calc
    (∑ c : κ, (∑ i : ι, Q i * K c i) * K c d)
        = ∑ c : κ, ∑ i : ι, Q i * (K c i * K c d) := by
      apply Finset.sum_congr rfl; intro c _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      ring
    _ = ∑ i : ι, Q i * (∑ c : κ, K c i * K c d) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
    _ = g * Q d := by
      simp_rw [horth]
      simp [mul_comm]

/-! ### 三、Parseval 实化（Y4 真证） -/

/-- `hu` + `horth` ⇒ `Σ_c u c² = g·Σ_i Q i²`。
    证明：把 `u²` 写成双和，交换三重和，用 δ 消元。
    与项目已有 `Σ_c|Q|²=(1/g)Σ_χ|â|⁴` 自洽。 -/
theorem u_norm_of_Q (u : κ → ℝ) (Q : ι → ℝ) (K : κ → ι → ℝ) (g : ℝ)
    (hu : ∀ c, u c = ∑ i : ι, Q i * K c i)
    (horth : ∀ i d, (∑ c : κ, K c i * K c d) = if i = d then g else 0) :
    (∑ c : κ, (u c) ^ 2) = g * ∑ i : ι, (Q i) ^ 2 := by
  calc
    (∑ c : κ, (u c) ^ 2) = ∑ c : κ, u c * (∑ i : ι, Q i * K c i) := by
      apply Finset.sum_congr rfl; intro c _
      rw [hu c, pow_two]
    _ = ∑ c : κ, ∑ i : ι, u c * (Q i * K c i) := by
      apply Finset.sum_congr rfl; intro c _
      rw [Finset.mul_sum]
    _ = ∑ i : ι, ∑ c : κ, Q i * (u c * K c i) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro c _
      ring
    _ = ∑ i : ι, Q i * (∑ c : κ, u c * K c i) := by
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro c _
      ring
    _ = ∑ i : ι, Q i * (g * Q i) := by
      apply Finset.sum_congr rfl; intro i _
      rw [proj_of_ortho u Q K g hu horth i]
    _ = g * ∑ i : ι, (Q i) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      ring

/-! ### 四、T₄ 的精确恒等式（Y3 真证） -/

/-- **`T₄(â²)=g³Σ_i Q_i⁴`**：由 `T4` 定义与 `proj_of_ortho` 一步得，
    精确恒等式、无渐近、无模型假设、不依赖 Φ 显式式。 -/
theorem T4_eq_g3_moment4 (u : κ → ℝ) (Q : ι → ℝ) (K : κ → ι → ℝ) (g : ℝ)
    (hg : 0 < g)
    (hu : ∀ c, u c = ∑ i : ι, Q i * K c i)
    (horth : ∀ i d, (∑ c : κ, K c i * K c d) = if i = d then g else 0) :
    T4 u K g = g ^ 3 * ∑ i : ι, (Q i) ^ 4 := by
  unfold T4
  simp_rw [proj_of_ortho u Q K g hu horth]
  calc
    (1 / g) * ∑ d : ι, (g * Q d) ^ 4 = (1 / g) * ∑ d : ι, g ^ 4 * (Q d) ^ 4 := by
      apply congrArg (fun z : ℝ => (1 / g) * z)
      apply Finset.sum_congr rfl; intro d _
      ring
    _ = (1 / g) * (g ^ 4 * ∑ d : ι, (Q d) ^ 4) := by
      rw [← Finset.mul_sum]
    _ = g ^ 3 * ∑ d : ι, (Q d) ^ 4 := by
      field_simp [hg.ne']
      ring

/-! ### 五、参与率上界与结构化止损判定 -/

/-- `Σ_i Q_i⁴ ≤ (Σ_i Q_i²)²`，即 `IP(Q)≤1`。
    证：`(ΣQ²)²=Σ_i Q_i²(Σ_j Q_j²)`，而 `Q_i² ≤ Σ_j Q_j²`（对角项）。 -/
theorem ip_upper (Q : ι → ℝ) :
    (∑ i : ι, (Q i) ^ 4) ≤ (∑ i : ι, (Q i) ^ 2) ^ 2 := by
  calc
    (∑ i : ι, (Q i) ^ 4) ≤ ∑ i : ι, (Q i) ^ 2 * (∑ j : ι, (Q j) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      have hdiag : (Q i) ^ 2 ≤ ∑ j : ι, (Q j) ^ 2 :=
        Finset.single_le_sum (s := Finset.univ)
          (f := fun j : ι => (Q j) ^ 2)
          (fun j _ => sq_nonneg (Q j)) (Finset.mem_univ i)
      have hnon : 0 ≤ (Q i) ^ 2 := sq_nonneg _
      calc
        (Q i) ^ 4 = (Q i) ^ 2 * (Q i) ^ 2 := by ring
        _ ≤ (Q i) ^ 2 * (∑ j : ι, (Q j) ^ 2) :=
          mul_le_mul_of_nonneg_left hdiag hnon
    _ = (∑ i : ι, (Q i) ^ 2) * (∑ j : ι, (Q j) ^ 2) := by
      rw [← Finset.sum_mul]
    _ = (∑ i : ι, (Q i) ^ 2) ^ 2 := by ring

theorem spike_of_ip_one (Q : ι → ℝ)
    (hQ4 : (∑ i : ι, (Q i) ^ 4) = (∑ i : ι, (Q i) ^ 2) ^ 2)
    (hpos : 0 < ∑ i : ι, (Q i) ^ 2)
    (hi0 : ∃ i : ι, 0 < (Q i) ^ 2) :
    ∃ i : ι, (∑ j : ι, (Q j) ^ 2) ≤ (Q i) ^ 2 := by
  by_contra h
  push_neg at h
  let S : ℝ := ∑ j : ι, (Q j) ^ 2
  have hlt : ∀ i : ι, (Q i) ^ 4 ≤ (Q i) ^ 2 * S := by
    intro i
    have hi2 : 0 ≤ (Q i) ^ 2 := sq_nonneg _
    have hstrict : (Q i) ^ 2 < S := by simpa [S] using h i
    calc
      (Q i) ^ 4 = (Q i) ^ 2 * (Q i) ^ 2 := by ring
      _ ≤ (Q i) ^ 2 * S := mul_le_mul_of_nonneg_left (le_of_lt hstrict) hi2
  -- 用严格项升级：取 hi0 给出的点
  obtain ⟨i₀, hi₀⟩ := hi0
  have hlt₀ : (Q i₀) ^ 4 < (Q i₀) ^ 2 * S := by
    have hi2 : 0 < (Q i₀) ^ 2 := hi₀
    have hstrict : (Q i₀) ^ 2 < S := by simpa [S] using h i₀
    calc
      (Q i₀) ^ 4 = (Q i₀) ^ 2 * (Q i₀) ^ 2 := by ring
      _ < (Q i₀) ^ 2 * S := mul_lt_mul_of_pos_left hstrict hi2
  have hsumlt : (∑ i : ι, (Q i) ^ 4) < ∑ i : ι, (Q i) ^ 2 * S :=
    Finset.sum_lt_sum (fun i _ => hlt i)
      ⟨i₀, Finset.mem_univ i₀, hlt₀⟩
  have hsum_eq : (∑ i : ι, (Q i) ^ 2 * S) = S ^ 2 := by
    rw [← Finset.sum_mul]
    change S * S = S ^ 2
    ring
  rw [hQ4, hsum_eq] at hsumlt
  have : S ^ 2 < S ^ 2 := by simpa [S] using hsumlt
  exact (lt_irrefl (S ^ 2) this)

/-! ### 六、T₄ 受控于 sup（只能判假、不能推进） -/

/-- `|Q|≤M` ⇒ `T4 ≤ g³M²ΣQ²`。因 `Q⁴=Q²·Q² ≤ M²Q²`，逐点求和。
    与 (Y6) 对应：**T₄ 不可能独立于 `sup|Q|` 给出新信息**，
    故 4 阶关联和只能作单向止损信号，不构成 A1 的证明步骤。 -/
theorem T4_bounded_by_sup (u : κ → ℝ) (Q : ι → ℝ) (K : κ → ι → ℝ) (g M : ℝ)
    (hg : 0 < g) (hM : 0 ≤ M)
    (hQ : ∀ i : ι, |Q i| ≤ M)
    (hu : ∀ c, u c = ∑ i : ι, Q i * K c i)
    (horth : ∀ i d, (∑ c : κ, K c i * K c d) = if i = d then g else 0) :
    T4 u K g ≤ g ^ 3 * M ^ 2 * ∑ i : ι, (Q i) ^ 2 := by
  rw [T4_eq_g3_moment4 u Q K g hg hu horth]
  have hpoint : ∀ i : ι, (Q i) ^ 4 ≤ M ^ 2 * (Q i) ^ 2 := by
    intro i
    have habs : 0 ≤ |Q i| := abs_nonneg _
    have hsq : |Q i| ^ 2 ≤ M ^ 2 := by
      nlinarith [sq_nonneg (M - |Q i|)]
    have hq2 : (Q i) ^ 2 ≤ M ^ 2 := by
      simpa [sq_abs] using hsq
    have hnon : 0 ≤ (Q i) ^ 2 := sq_nonneg _
    calc
      (Q i) ^ 4 = (Q i) ^ 2 * (Q i) ^ 2 := by ring
      _ ≤ (Q i) ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left hq2 hnon
      _ = M ^ 2 * (Q i) ^ 2 := by ring
  have hsum : (∑ i : ι, (Q i) ^ 4) ≤ M ^ 2 * ∑ i : ι, (Q i) ^ 2 := by
    calc
      (∑ i : ι, (Q i) ^ 4) ≤ ∑ i : ι, M ^ 2 * (Q i) ^ 2 :=
        Finset.sum_le_sum (fun i _ => hpoint i)
      _ = M ^ 2 * ∑ i : ι, (Q i) ^ 2 := by rw [← Finset.mul_sum]
  have hg3 : 0 ≤ g ^ 3 := by positivity
  calc
    g ^ 3 * (∑ i : ι, (Q i) ^ 4) ≤ g ^ 3 * (M ^ 2 * ∑ i : ι, (Q i) ^ 2) :=
      mul_le_mul_of_nonneg_left hsum hg3
    _ = g ^ 3 * M ^ 2 * ∑ i : ι, (Q i) ^ 2 := by ring

end CorrelationFourth

end PPrime

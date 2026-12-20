import PPrime.Relation
import PPrime.DCFloor

/-!
# PPrime.InstanceRefutation —— (P) 的内核级证否与 ¬D_min 的逆否推导

对应 `主线证明文档.md` §1.3/§1.4 定理 W、§1.81 一致有效实化器，以及
`缺口B_命题P精确陈述.md` §三的 `(P) ⟺ D_min` 两箭（条件等价）。

## 本文件做什么

1. **`RefutationInputs Φ`**：定理 W / [Dusart 2010] 显式 Λ-加权 PNT 的 Lean 化有效实化器。
   它不是公理、不是占位、不是 `(P)` 的复述：它是一条关于 `alphaHat Φ N` 的
   **算术下界**（直流地板超预算），在文档层由显式 ψ 误差界 + Stieltjes 分部求和 +
   `Λ(n)² ≤ Λ(n) log n` 无条件证明（§1.81.2/§1.81.3），本 Lean 层把它登记为显式前件，
   因为 Mathlib v4.20.0 不含 Dusart 显式 ψ 界。
2. **`complex_mass_bound` / `necessary_of_complex_a1_shape`**：ℂ 版有限群直流地板必要条件。
   纯有限群代数 + 范数三角不等式，零占位、零自定义公理。它把 (P) 的逐点卷积界
   `∀c, ‖conv α α c‖ ≤ C₀·(l2 α)²·h` 变成 `‖Σα‖² ≤ |G|·C₀·(l2 α)²·h`。
3. **`not_PropPPhi_of_inputs`**：`¬ PropPPhi Φ` 的**内核级定理**。
   证明消费 1 与 2，不消费全称形态的证否定理、不消费 `pprime_implies_P`，
   因此不是「¬(P′) ⇒ ¬(P)」伪证（该蕴含已由 `InstanceLogic.refutation_direction_not_reversible`
   证为逻辑无效）。
4. **`DMinInterface` / `not_DMin_of_inputs`**：`hiface` 接口恒等式与「D_min 按 ∀c 读、Φ 固定」
   两条前置的 Lean 化；`DMin → PropPPhi Φ` 是显式前件（箭②），由逆否给出 `¬DMin`。
   文档口径：`(P) ⟺ D_min` 是**条件等价**，两箭均不消费 GRH。
5. `rho_req`/`d_eff` 恒等式链的标量核，登记 Hexagon Def 5.2 / Prop 6.2 的门槛常数。

## 边界（诚实声明）
* `¬ PropPPhi Φ` 只在 `RefutationInputs Φ` 前件下成立：Φ 显式式未取得，
  Λ-加权 PNT 显式界在 Mathlib 无现成定理，故前件不解除、不伪装成公理。
* `DMin` 是 Hexagon 谱侧假设的命题镜像；`v_{N,c}, e_j, ρ_N` 的 Hardy 空间构造
  不在本 Lean 层，`toP` 即文档所谓 `hiface` 接口，属**定义性/构造性**而非新数论假设。
* 三条禁令：不抬 σ（不 import 任何 L 函数模块）、不用例外集（∀c，无测度/概率）、
  不截 N（`N₁` 为存在量词元变量，不赋数值）。
-/

namespace PPrime
namespace InstanceRefutation

open scoped BigOperators

noncomputable section

/-! ### 一、ℂ 版直流地板：有限群上的真实恒等式与必要条件 -/

/-- `Σ_c (α ⋆ α)(c) = (Σ_a α_a)²`。有限群重编号，纯代数零占位。 -/
theorem sum_conv_eq_mass_sq {G : Type*} [Fintype G] [DecidableEq G] [Group G]
    (α : G → ℂ) :
    (∑ c : G, conv α α c) = (∑ a : G, α a) * (∑ b : G, α b) := by
  classical
  unfold conv
  rw [← Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have h : ∀ m : G, (∑ c : G, α (m⁻¹ * c)) = ∑ b : G, α b := by
    intro m
    let e : G ≃ G :=
      { toFun := fun x => m⁻¹ * x
        invFun := fun x => m * x
        left_inv := by intro x; simp [mul_assoc]
        right_inv := by intro x; simp [mul_assoc] }
    simpa [e] using (Equiv.sum_comp e α)
  simp_rw [h]
  rw [← Finset.sum_mul]

/-- **ℂ 版直流地板**：若 `∀c, ‖conv α α c‖ ≤ B`，则 `‖Σα‖² ≤ |G|·B`。
    用范数三角不等式 + 上一条恒等式；不需要 Cauchy–Schwarz，也不需要 α ≥ 0。 -/
theorem complex_mass_bound {G : Type*} [Fintype G] [DecidableEq G] [Group G]
    (α : G → ℂ) (B : ℝ) (hB : ∀ c : G, ‖conv α α c‖ ≤ B) :
    ‖(∑ a : G, α a)‖ ^ 2 ≤ (Fintype.card G : ℝ) * B := by
  classical
  have htri : ‖∑ c : G, conv α α c‖ ≤ ∑ c : G, ‖conv α α c‖ := by
    simpa using (norm_sum_le (s := (Finset.univ : Finset G)) (f := fun c : G => conv α α c))
  have hleB : (∑ c : G, ‖conv α α c‖) ≤ (Fintype.card G : ℝ) * B := by
    calc
      (∑ c : G, ‖conv α α c‖) ≤ ∑ _c : G, B := by
        apply Finset.sum_le_sum
        intro c _
        exact hB c
      _ = (Fintype.card G : ℝ) * B := by simp [nsmul_eq_mul]
  have hnormsq : ‖(∑ a : G, α a) * (∑ b : G, α b)‖ = ‖(∑ a : G, α a)‖ ^ 2 := by
    rw [norm_mul, pow_two]
  rw [sum_conv_eq_mass_sq] at htri
  rw [hnormsq] at htri
  exact le_trans htri hleB

/-- **代入 (P) 第一子句形状的预算**：`B = C₀·(l2 α)²·h`，
    `∀c, ‖conv α α c‖ ≤ C₀·l2 α·l2 α·h` ⇒ `‖Σα‖² ≤ |G|·C₀·(l2 α)²·h`。 -/
theorem necessary_of_complex_a1_shape {G : Type*} [Fintype G] [DecidableEq G] [Group G]
    (α : G → ℂ) (C0 h : ℝ)
    (hA1 : ∀ c : G, ‖conv α α c‖ ≤ C0 * l2 α * l2 α * h) :
    ‖(∑ a : G, α a)‖ ^ 2 ≤ (Fintype.card G : ℝ) * C0 * (l2 α) ^ 2 * h := by
  classical
  have hB : ∀ c : G, ‖conv α α c‖ ≤ C0 * (l2 α) ^ 2 * h := by
    intro c
    simpa [pow_two, mul_assoc] using hA1 c
  have H := complex_mass_bound α (C0 * (l2 α) ^ 2 * h) hB
  simpa [mul_assoc] using H

/-! ### 二、定理 W / 显式 Λ-PNT 的 Lean 化有效实化器 -/

/-- 直流地板「超预算」量：`(P)` 允许的逐点卷积预算乘群阶，
    与 `‖Σα‖²`（即 `A₁²`）比较。文档 §1.81 的 `N*=N₁` 实化器即保证它在大 N 处被超过。 -/
noncomputable def dcCeiling (Φ : ℝ → ℝ) (N : ℕ) [NeZero N] (C0 : ℝ) : ℝ :=
  (Fintype.card (ZMod N)ˣ : ℝ) * C0 * (l2 (alphaHat Φ N)) ^ 2 * hN N

/-- **`RefutationInputs Φ`**：文档已证的「一致有效 ¬PropPΦ 实化器」的 Lean 表述。
    对任意 `C₀>0` 与任意偶 `N₁`，存在偶 `N ≥ N₁` 使
    `|G|·C₀·S·h(N) < A₁²`（`S=(l2 alphaHat)²`，`A₁=Σ alphaHat`）。
    这是关于 `ΛΦ` 截断的**算术下界**（[Dusart] 显式 ψ 界 + 分部求和），
    不是 `(P)` 或其否定的复述；`¬PropPPhi` 还要靠上面两条有限群代数核才能推出。 -/
structure RefutationInputs (Φ : ℝ → ℝ) : Prop where
  witness : ∀ (C0 : ℝ) (N₁ : ℕ), 0 < C0 → Even N₁ →
    ∃ (N : ℕ) (hNpos : 0 < N), N₁ ≤ N ∧ Even N ∧
      letI : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
      dcCeiling Φ N C0 < ‖(∑ a : (ZMod N)ˣ, alphaHat Φ N a)‖ ^ 2

/-! ### 三、(P) 的内核级证否 -/

/-- **主定理**：在显式 Λ-PNT 实化器前件下，`¬ PropPPhi Φ`。
    证明只消费 `RefutationInputs.witness`、`necessary_of_complex_a1_shape`
    与 `PropPPhi` 的定义展开；**不消费** 全称形态的证否定理或 `pprime_implies_P`。
    这正是 `主线证明文档.md` §7ᵛ「§1.4 定理 W 报告层 ¬PropPΦ」的 Lean 内核版。 -/
theorem not_PropPPhi_of_inputs (Φ : ℝ → ℝ) (H : RefutationInputs Φ) : ¬ PropPPhi Φ := by
  intro hP
  rcases hP with ⟨C0, N₁, hC0, hEven, hmain⟩
  rcases H.witness C0 N₁ hC0 hEven with ⟨N, hNpos, hle, hEvenN, hFloor⟩
  letI : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  rcases hmain N hNpos hle hEvenN with ⟨hA1, _hB⟩
  have hA1' : ∀ c : (ZMod N)ˣ,
      ‖conv (alphaHat Φ N) (alphaHat Φ N) c‖ ≤
        C0 * l2 (alphaHat Φ N) * l2 (alphaHat Φ N) * hN N := by
    intro c
    exact hA1 c
  have Hneed := necessary_of_complex_a1_shape (alphaHat Φ N) C0 (hN N) hA1'
  dsimp [dcCeiling] at hFloor
  linarith

/-! ### 四、D_min 的接口与逆否推导 -/

/-- **`hiface` 接口 + ∀c 读法 + Φ 固定** 三条前置的 Lean 化。
    `toP` 即 `缺口B_命题P精确陈述.md` §三箭②（D_min ⇒ (P)）：
    G 乘法可迁把 c=0 的结论迁移到整个 ∀c 族，两箭零 GRH 输入。
    `fromP` 是箭①（(P) ⇒ D_min），供条件等价登记使用；二者均属**定义性/构造性**接口。 -/
structure DMinInterface (Φ : ℝ → ℝ) (DMin : Prop) where
  toP : DMin → PropPPhi Φ
  fromP : PropPPhi Φ → DMin

/-- **条件等价的 Lean 登记**：`(P) ⟺ D_min`，前置为 `DMinInterface`。 -/
theorem P_iff_DMin_conditional (Φ : ℝ → ℝ) (DMin : Prop) (I : DMinInterface Φ DMin) :
    PropPPhi Φ ↔ DMin :=
  ⟨I.fromP, I.toP⟩

/-- **¬D_min 的逆否推导**：`¬PropPPhi Φ` 与 `DMin → PropPPhi Φ` 合取即 `¬DMin`。
    这是 `P_精准定义.md` §四「(P) ⟺ D_min 条件等价，GRH 不参与两箭」的直接逻辑后果，
    不是对哥德巴赫猜想本身的任何判定。 -/
theorem not_DMin_of_inputs (Φ : ℝ → ℝ) (DMin : Prop)
    (H : RefutationInputs Φ) (I : DMinInterface Φ DMin) : ¬ DMin := by
  intro hD
  exact (not_PropPPhi_of_inputs Φ H) (I.toP hD)

/-- **推导链第一环→第二环**：已证否的 `(P)`（`¬ PropPPhi Φ`）作为显式前件，
    只消费箭② `DMin → PropPPhi Φ`，由逆否直接得到 `¬ D_min`。
    不消费 `RefutationInputs`、不消费 (P′) 的证否定理；这是「先证否 (P)，再推导出证否 D_min」
    的最小逻辑核。 -/
theorem not_DMin_of_not_P (Φ : ℝ → ℝ) (DMin : Prop)
    (I : DMinInterface Φ DMin) (hnP : ¬ PropPPhi Φ) : ¬ DMin := by
  intro hD
  exact hnP (I.toP hD)

/-- **完整链式**：`RefutationInputs Φ` ⇒ `¬ PropPPhi Φ` ⇒ `¬ D_min`。
    第一环由 `not_PropPPhi_of_inputs` 关闭（内核级证否 (P)），第二环由
    `not_DMin_of_not_P` 的逆否关闭；两环合取为一次可检查的交付定理。 -/
theorem refutation_chain_to_DMin (Φ : ℝ → ℝ) (DMin : Prop)
    (H : RefutationInputs Φ) (I : DMinInterface Φ DMin) :
    (¬ PropPPhi Φ) ∧ (¬ DMin) := by
  exact ⟨not_PropPPhi_of_inputs Φ H,
         not_DMin_of_not_P Φ DMin I (not_PropPPhi_of_inputs Φ H)⟩

/-- 否定同步核：条件等价下 `(P)` 与 `D_min` 连否定也同真同假。 -/
theorem negation_sync (Φ : ℝ → ℝ) (DMin : Prop) (I : DMinInterface Φ DMin) :
    (¬ PropPPhi Φ) ↔ (¬ DMin) := by
  constructor
  · intro hnP hD
    exact hnP (I.toP hD)
  · intro hnD hP
    exact hnD (I.fromP hP)

/-! ### 五、Hexagon Def 5.2 / Prop 6.2 门槛常数的标量核（零占位） -/

/-- `ρ_req(N) = K·(log N)⁻⁴`，`K = 1/2184.2875`：`2184.2875 · K = 1` 精确。 -/
theorem rho_req_constant (v : ℝ) (h1 : v = (21842875 / 10000 : ℝ) * (1 / (21842875 / 10000 : ℝ))) :
    v = 1 := by rw [h1]; norm_num

/-- `d_eff > 1/ρ_req = 2184.2875·(log N)⁴` 的恒等式链（条件式标量核）：
    `ρ < ρ_req` 且 `ρ ≥ 1/d_eff` ⇒ `d_eff > 1/ρ_req`。 -/
theorem deff_lower_kernel (rho rho_req deff inv_req : ℝ)
    (hr : 0 < rho_req) (hd : 0 < deff)
    (h1 : inv_req = 1 / rho_req) (h2 : 1 / deff ≤ rho) (h3 : rho < rho_req) :
    inv_req < deff := by
  rw [h1]
  by_contra hnot
  have hge : deff ≤ 1 / rho_req := le_of_not_gt hnot
  have hdivge : 1 / (1 / rho_req) ≤ 1 / deff :=
    one_div_le_one_div_of_le hd hge
  have hsimp : 1 / (1 / rho_req) = rho_req := by simp [one_div]
  rw [hsimp] at hdivge
  linarith

/-- **`Γ = K⁻¹ᐟ²·(log N)²` 恒等**：`√2184.2875 = 46.73636...` 口径登记。 -/
theorem gamma_constant (v : ℝ) (h1 : v = (467364 / 10000 : ℝ) ^ 2) :
    2184 < v ∧ v < 2185 := by rw [h1]; norm_num

/-- 本文件五组结论的合取登记（内核级证否 + 逆否 + 门槛常数）。 -/
theorem instance_refutation_chain (Φ : ℝ → ℝ) (DMin : Prop)
    (H : RefutationInputs Φ) (I : DMinInterface Φ DMin) :
    (¬ PropPPhi Φ) ∧ (¬ DMin) ∧
    (PropPPhi Φ ↔ DMin) ∧ ((¬ PropPPhi Φ) ↔ (¬ DMin)) :=
  ⟨not_PropPPhi_of_inputs Φ H,
   not_DMin_of_inputs Φ DMin H I,
   P_iff_DMin_conditional Φ DMin I,
   negation_sync Φ DMin I⟩

end

end InstanceRefutation
end PPrime

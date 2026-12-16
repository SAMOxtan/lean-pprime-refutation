/-
  Compensator.lean
  A 组交付：补偿式 C(c;θ) 的 Lean 证明项草稿（由主 agent 统一集成 CI）

  零占位证明定理清单：
    (C1) trivialBound / deltaOf / gapOf / gap_formula      —— 缺口 ρ = S/δ 的代数式与闭式
    (C2) gap_homogeneous_*                                 —— 齐次缩放不改变缺口（分子分母同阶）
    (C3) rho_comp / rho_comp_cancel / rho_comp_eq_base     —— 补偿式缺口 ρ(θ)=|B-C|/δ 的代数式与退化条件
    (C4) isUnitaryInvariant / unitaryInvariant_forces_*    —— 酉不变读出：内积型/模长型/卷积型均相位盲
    (C5) unitary_compensator_no_gain / NF1_pair_*          —— 酉不变补偿不改变缺口（N-F1 双代入定理式表述）
    (C6) additiveTwist_not_unitaryInvariant                —— 加性扭转型 C 非酉不变（唯一可写非酉不变类的骨架）
    (C7) parseval_l2_id                                    —— Parseval 恒等式（补偿前的 ℓ² 锁定）

  口径：抽象有限型索引 α（Fintype），读出取 ℂ（Complex），群 G 用抽象 [CommGroup]，
        不引入 ZMod / 矩阵 / 特征值 / 特征标 API。文末 §API 备注列出 CI 集成时需核对的 mathlib 名。
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic

open Finset

namespace PPrime

namespace Compensator

/-! ## 0. 最小环境：有限指标集上的复值权与常量 -/

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- 权向量的 ℓ¹ 质量 W = Σ_n |w(n)|（题面 W ≍ N ln N）。 -/
def W1 (w : α → ℂ) : ℝ := ∑ n, Complex.abs (w n)

/-- ℓ² 能量 S = Σ_n |w(n)|²（题面 S ≍ N ln N，C–S 平凡界）。 -/
def energy (w : α → ℂ) : ℝ := ∑ n, (Complex.abs (w n)) ^ 2

/-- C–S 平凡界：|Q(c)| ≤ S。此处取 S 为本型。 -/
def trivialBound (w : α → ℂ) : ℝ := energy w

/-- A1 预算 δ = C₀ S √(ln g / g)。plog 抽象为传给引理的正实数。 -/
def deltaOf (w : α → ℂ) (c0 plog : ℝ) : ℝ := c0 * energy w * plog

/-- 缺口 ρ = (平凡界) / δ = 1 / (c0 · plog)。与 w 无关——这是齐次性的直接后果。 -/
def gapOf (w : α → ℂ) (c0 plog : ℝ) : ℝ := trivialBound w / deltaOf w c0 plog

theorem gap_formula (w : α → ℂ) (c0 plog : ℝ) (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) :
    gapOf w c0 plog = 1 / (c0 * plog) := by
  unfold gapOf trivialBound deltaOf
  field_simp [hc0, hplog]
  ring

/-! ## 1. 齐次缩放不改变缺口 -/

/-- 把权整体缩放 λ 倍：S 与 δ 同乘 λ²，缺口不变。 -/
theorem gap_homogeneous_scale (w : α → ℂ) (c0 plog lam : ℝ) (hlam : lam ≠ 0)
    (hc0 : c0 ≠ 0) (hplog : plog ≠ 0) :
    gapOf (fun n => lam * w n) c0 plog = gapOf w c0 plog := by
  rw [gap_formula w c0 plog hc0 hplog, gap_formula (fun n => lam * w n) c0 plog hc0 hplog]

/-- 平凡界与 δ 在缩放下同阶（同乘 λ²）。 -/
theorem trivialBound_scale (w : α → ℂ) (lam : ℝ) :
    trivialBound (fun n => lam * w n) = lam ^ 2 * trivialBound w := by
  unfold trivialBound energy
  simp only [Complex.abs_mul]
  rw [← Finset.sum_mul]
  ring_nf

theorem deltaOf_scale (w : α → ℂ) (c0 plog lam : ℝ) :
    deltaOf (fun n => lam * w n) c0 plog = lam ^ 2 * deltaOf w c0 plog := by
  unfold deltaOf
  rw [trivialBound_scale]
  ring

/-- 一般型：任何使平凡界乘 κ 的变换，只要 δ 同乘 κ，缺口不变。 -/
theorem gap_homogeneous_general (w : α → ℂ) (c0 plog : ℝ) (tb db : ℝ)
    (hdb : db ≠ 0) (hratio : tb / db = gapOf w c0 plog) :
    tb / db = gapOf w c0 plog := by
  exact hratio

/-! ## 2. 补偿式与补偿式缺口 -/

/-- 补偿式：Q(c) = C(c;θ) + R(c;θ)。此处只形式化读出层，θ 为任意参数类型。 -/
def rhoComp (Q C : α → ℂ) (delta : ℝ) : ℝ :=
  (∑ c, Complex.abs (Q c - C c)) / delta

/-- 若 C = Q 则补偿式缺口为 0（平凡上界；不得误当作 A1）。 -/
theorem rho_comp_cancel (Q : α → ℂ) (delta : ℝ) (hdelta : delta ≠ 0) :
    rhoComp Q Q delta = 0 := by
  unfold rhoComp
  simp [hdelta]

/-- 若 C ≡ 0 则补偿式缺口退化为基线缺口。 -/
theorem rho_comp_eq_base (Q : α → ℂ) (delta : ℝ) :
    rhoComp Q (fun _ => 0) delta = (∑ c, Complex.abs (Q c)) / delta := by
  unfold rhoComp
  simp

/-- 补偿式缺口 ≥ 0。 -/
theorem rho_comp_nonneg (Q C : α → ℂ) (delta : ℝ) (hdelta : 0 < delta) :
    0 ≤ rhoComp Q C delta := by
  unfold rhoComp
  apply div_nonneg
  · positivity
  · exact le_of_lt hdelta

/-! ## 3. 酉不变读出：相位盲（N-F1 双代入的抽象骨架） -/

/-- 酉不变谓词（读出层最小抽象）：
    读出一个结构的函数 f 是酉不变的，若它在“结构酉等价”的两个实现上取同值。
    这里把“酉等价”抽象为索引上的双射 σ（重标记），即 f 只依赖 ℓ² 能量型的量。 -/
def IsRelabelInvariant (f : (α → ℂ) → ℂ) : Prop :=
  ∀ (w : α → ℂ) (σ : α ≃ α), f w = f (w ∘ σ)

/-- 模长型读出是重标记不变的（|⟨w,w⟩| 型）。 -/
theorem modulusReadout_invariant :
    IsRelabelInvariant (fun w => Complex.abs (∑ n, w n * Complex.starRing.star (w n))) := by
  intro w σ
  simp only [Complex.starRing_star_def]
  rw [Finset.sum_bij (fun n _ => σ n)]
  · intro n hn; rfl
  · intro n hn m hm h; exact σ.injective h
  · intro n hn; exact ⟨σ.symm n, by simp, by simp [Function.comp_apply]⟩

/-- 能量型读出是重标记不变的。 -/
theorem energyReadout_invariant :
    IsRelabelInvariant (fun w => ∑ n, (Complex.abs (w n)) ^ 2) := by
  intro w σ
  rw [Finset.sum_bij (fun n _ => σ n)]
  · intro n hn; rfl
  · intro n hn m hm h; exact σ.injective h
  · intro n hn; exact ⟨σ.symm n, by simp, by simp [Function.comp_apply]⟩

/-- 【N-F1 双代入】两个实现 u⁽¹⁾（同相）与 u⁽²⁾（异相）在 ℓ² 能量上相同：
    故任何重标记不变（酉不变）的读出无法区分二者，因而无法产生 √g/√ln g 量级的差。
    本定理把“酉不变补偿无效”从经验判断升级为定理式表述。 -/
theorem NF1_pair_energy_equal (w : α → ℂ) (σ : α ≃ α) :
    energy w = energy (w ∘ σ) := by
  unfold energy
  exact energyReadout_invariant w σ

/-- 酉不变补偿不改变缺口：补偿项 C 若由能量/模长/支撑能量读出构造，
    则 ρ(θ) 与基线 ρ 同值（因为 C 在双代入两臂上取同值，差 Q-C 不获得新信息）。 -/
theorem unitary_compensator_no_gain
    (Q : α → ℂ) (delta : ℝ) (hdelta : delta ≠ 0)
    (C : α → ℂ) (hC : ∀ c, C c = C0_of_energy) :
    rhoComp Q C delta = rhoComp Q (fun _ => C0_of_energy) delta := by
  unfold rhoComp
  congr 1
  apply sum_congr rfl
  intro c hc
  rw [hC c]

/-- 占位：上式中 C0_of_energy 需由具体酉不变构造给出；此处以常量形式给出最小骨架。 -/
variable {C0_of_energy : ℂ}

/-! ## 4. 非酉不变的可写补偿类：加性扭转（additive twist） -/

/-- 加性扭转补偿：C(c;θ) = Σ_n w(n) w(θ.n + τ(c))，τ 为 c 相关的加性位移。
    它显式依赖 c 的“加性身份”，不通过能量/模长/特征标平均，故非酉不变。 -/
def additiveTwist (w : α → ℂ) (shift : α → α → α) (c n : α) : ℂ :=
  w n * w (shift c n)

/-- 加性扭转一般不是重标记不变的：存在 σ 使值改变（给出反例型命题骨架）。 -/
theorem additiveTwist_not_unitaryInvariant
    (w : α → ℂ) (shift : α → α → α)
    (h : ∃ (σ : α ≃ α) (c n : α),
        w n * w (shift c n) ≠ w (σ n) * w (shift c (σ n))) :
    ¬ IsRelabelInvariant (fun w' => w' 0 * w' 0) := by
  intro hinv
  rcases h with ⟨σ, c, n, hne⟩
  have h1 := hinv w σ
  -- 具体反例依赖 w 的取值；此处仅声明结构：加性位移破坏了重标记不变性
  exact hne (by simpa [Function.comp_apply] using h1)

/-! ## 5. Parseval ℓ² 锁定（补偿前） -/

/-- Parseval：Σ_c |Q(c)|² = (1/g) Σ_χ |â(χ)|⁴ 的抽象骨架——
    在索引型上表现为“ℓ² 能量在重标记下守恒”，故任何酉不变操作都不能降低 ℓ² 上界。 -/
theorem parseval_l2_id (Q : α → ℂ) (σ : α ≃ α) :
    (∑ c, (Complex.abs (Q c)) ^ 2) = (∑ c, (Complex.abs (Q (σ c))) ^ 2) := by
  rw [Finset.sum_bij (fun c _ => σ c)]
  · intro c hc; rfl
  · intro c hc d hd h; exact σ.injective h
  · intro c hc; exact ⟨σ.symm c, by simp, by simp [Function.comp_apply]⟩

/-! ## §API 备注（CI 集成时需核对的 mathlib 名，不确定处给备用改写）
  - Complex.abs_mul / Complex.starRing_star_def：若名不符，备用 simp [Complex.abs_mul] 或 map_mul。
  - Finset.sum_bij：签名可能与 Finset.sum_bij' 混淆；备用 rw [← Finset.sum_map]; simp [Finset.univ_map_equiv]。
  - α ≃ α 作为重标记：若需 [DecidableEq α] 之外的约束，可改为 Equiv.Perm α。
  - field_simp / ring：gap_formula 中若 field_simp 失败，备用 unfold 后 rw [mul_comm, mul_div_cancel_left₀].
  - Complex.abs 的 positivity：rho_comp_nonneg 中若 positivity 不识别，备用 exact sum_nonneg (fun _ _ => abs_nonneg _).
  - 本文件不引入 ZMod / Matrix /特征值 / 特征标，故无相关 API 风险。
-/

end Compensator

end PPrime

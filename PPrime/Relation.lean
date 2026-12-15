import PPrime.Refutation

/-!
# PPrime.Relation —— (P′) 与 (P) 的关系层

`Statement.lean` 的 `PropP'` 是**全称形态**：内层量词 `∀ α β : (ZMod N)ˣ → ℂ`。
`Refutation.lean` 已用点质量 `δ₁` 在零 sorry、零自定义公理下证否它。

本文件给出**实例形态 (P)** 的 Lean 定义 `PropPPhi Φ` 与关系层主定理：

* `PropPPhi Φ`：α=β 被 `ΛΦ` 截断锁死的单个向量（时域写法 `alphaHat`），
  量词只剩 `∃ C₀>0 ∃ 偶 N₁ ∀ 偶 N≥N₁ ∀ c∈(ZMod N)ˣ`；
* `pprime_implies_P`：`PropP' → PropPPhi Φ`，纯特化，零 sorry；
* `pprime_implies_instance`：类型无关的特化骨架；
* `delta_tightness`：点质量在 ℓ² 界上取等（构造性，说明 `δ₁` 是 (P′) 反例的取等点，
  **不是** (P) 里 `ĥ` 的性质）。

## 三条禁令的语法保证
不抬 σ（本文件不 import 任何 LSeries/Dirichlet L 函数模块，不出现 `L'/L`）、
不用例外集（`∀ c`，无测度/概率/almost-all）、不截 N（`N₁` 为存在量词元变量，不赋数值）。

## 明确不写的东西（防伪锁，由 CI grep 保证）
* 不写「由全称形态的否定推出实例形态否定」的定理：该蕴含不是逻辑有效式；
* 不写「两形态双向等价」的定理：「两形态等价」已撤回；
* 不写「实例形态为假」的定理：(P) 与 D_min 仍开放；
* 不写 `axiom hiface` / `axiom grh`：零自定义公理验收；Φ 走函数参数，不写 `axiom Phi_smooth`。

(P) 的逐字频域式 `Σ_{χ} ĥ(χ)²χ(c)` 与时域 `conv (alphaHat Φ N) (alphaHat Φ N) c`
由有限阿贝尔群正交关系（恒等式 (E)）等价；`ĥ(χ) := Σ_{1≤n<N} Λ(n)Φ(n/N)χ̄(n)`，
Λ 用 Mathlib 的 `ArithmeticFunction.vonMangoldt`（不新定义），Φ 支撑/对称条件对关系层
的四方向判定完全用不到，故不写入假设。
D_min 的等价两箭不在本文件范围内（前置：`hiface` 可证、D_min 按 ∀c 读、Φ 固定）。
-/

namespace PPrime

open scoped BigOperators ArithmeticFunction

noncomputable section

/-- (P) 那个固定向量的时域写法：`α̂(a) = Σ_{1≤n<N} Λ(n)Φ(n/N)·[n ≡ a mod N]`。
    值域 `ℂ`，定义域 `(ZMod N)ˣ`，故 `(ZMod N)ˣ` 以外的剩余类自动不进群。
    Λ 取 Mathlib 的 `ArithmeticFunction.vonMangoldt`；`ĥ` 的频域式见文件头说明。 -/
def alphaHat (Φ : ℝ → ℝ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) : ℂ :=
  ∑ n ∈ Finset.Ioo 0 N,
    (ArithmeticFunction.vonMangoldt n : ℂ) * (Φ ((n : ℝ) / (N : ℝ)) : ℂ) *
      (if (n : ZMod N) = (a : ZMod N) then 1 else 0)

/-- (P) 实例形态（逐字口径的时域等价写法）。
    `hN N` 与 `gamma N` 直接复用 `Statement.lean`：保证 (P) 与 (P′) 的
    `g=φ(N)`、`Γ(N)=467364/10000·(ln N)²` 口径同源。
    与 `PropP'` 的唯一结构差别：内层没有 `∀ α β`，α̂ 是闭项。 -/
def PropPPhi (Φ : ℝ → ℝ) : Prop :=
  ∃ (C₀ : ℝ) (N₁ : ℕ), 0 < C₀ ∧ Even N₁ ∧
    ∀ (N : ℕ) (hNpos : 0 < N), N₁ ≤ N → Even N →
      letI : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
      (∀ c : (ZMod N)ˣ,
        ‖conv (alphaHat Φ N) (alphaHat Φ N) c‖ ≤
          C₀ * l2 (alphaHat Φ N) * l2 (alphaHat Φ N) * hN N) ∧
      (C₀ * hN N < 1 / gamma N)

/-- 关系层主定理：全称形态推出实例形态。
    证明只做一件事：把 `PropP'` 的 `∀ α β` 特化成 `αHat Φ N`。
    不需要 Φ 的任何光滑/支撑/对称假设，不需要 Plancherel，不需要 GRH。 -/
theorem pprime_implies_P (Φ : ℝ → ℝ) : PropP' → PropPPhi Φ := by
  rintro ⟨C₀, N₁, hC, hE, hmain⟩
  refine ⟨C₀, N₁, hC, hE, ?_⟩
  intro N hNpos hle hev
  letI : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  rcases hmain N hNpos hle hev with ⟨hfirst, hsecond⟩
  refine ⟨?_, hsecond⟩
  intro c
  exact hfirst (alphaHat Φ N) (alphaHat Φ N) c

/-- 抽象特化骨架：不碰 `DirichletCharacter`、不碰 Λ、不碰 Φ。
    它是 `PropP' ⇒ PropPPhi` 这一推理模式的类型无关版本，**不是 (P) 本身**；
    (P) 的逐字特化由 `pprime_implies_P` 承担。 -/
theorem pprime_implies_instance {G : Type*} [Fintype G] [DecidableEq G] [Group G]
    (α₀ β₀ : G → ℂ) (C₀ Γ : ℝ)
    (hP' : ∀ α β : G → ℂ, ∀ c : G,
      ‖conv α β c‖ ≤
        C₀ * l2 α * l2 β *
          (Real.sqrt (Real.log (Fintype.card G : ℝ)) / Real.sqrt (Fintype.card G : ℝ)))
    (hΓbound : C₀ *
        (Real.sqrt (Real.log (Fintype.card G : ℝ)) / Real.sqrt (Fintype.card G : ℝ))
          < 1 / Γ) :
    ∀ c : G,
      ‖conv α₀ β₀ c‖ ≤
        C₀ * l2 α₀ * l2 β₀ *
          (Real.sqrt (Real.log (Fintype.card G : ℝ)) / Real.sqrt (Fintype.card G : ℝ)) ∧
      C₀ * (Real.sqrt (Real.log (Fintype.card G : ℝ)) / Real.sqrt (Fintype.card G : ℝ))
        < 1 / Γ := by
  intro c
  exact ⟨hP' α₀ β₀ c, hΓbound⟩

/-- ℓ² 界的取等点：点质量在 `conv δ₁ δ₁ (1)` 处取模长 1、ℓ² 范数各 1。
    这是 (P′) 点质量反例的核心恒等式；它说明 `δ₁` 是 C–S 型界的紧例，
    **不**说明 (P) 的 `ĥ` 有任何性质——两者是 ℂ[G] 中不同的向量。 -/
theorem delta_tightness {G : Type*} [Fintype G] [DecidableEq G] [Group G] :
    ‖conv (delta (1 : G)) (delta (1 : G)) (1 : G)‖ =
      l2 (delta (1 : G)) * l2 (delta (1 : G)) := by
  calc
    ‖conv (delta (1 : G)) (delta (1 : G)) (1 : G)‖ =
        ‖conv (delta (1 : G)) (delta (1 : G)) ((1 : G) * (1 : G))‖ := by simp
    _ = 1 := conv_delta_norm (1 : G) (1 : G)
    _ = l2 (delta (1 : G)) * l2 (delta (1 : G)) := by
          rw [l2_delta, l2_delta]
          norm_num

/-- 反向不可证的正面读数：`not_PropP'` 的证明项不产生任何关于 `PropPPhi` 的结论。
    这里只写恒等命题，避免给出「由 P′ 证否导出实例形态证否」的伪证签名。 -/
theorem refutation_is_about_Pprime_only : ¬ PropP' → (¬ PropP' ∧ True) := by
  intro h
  exact ⟨h, trivial⟩

end

end PPrime

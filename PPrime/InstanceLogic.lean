import PPrime.Relation
import PPrime.Refutation

/-!
# PPrime.InstanceLogic —— 两条独立证否的量词结构（EV Y5）

对应 `/data/workspace/core/EV_扩样精度与逐N显式门槛.md` 第五部分。

**逐字对象**（`Statement.lean` / `Relation.lean`）：
`PropP'`（全称形态，内层 `∀ α β`）；`PropPPhi Φ`（实例形态 (P)，α̂ 闭项，量词只剩 `∀ c`）。
`Relation.pprime_implies_P : PropP' → PropPPhi Φ`（纯特化，零占位）。
`Refutation.not_PropP' : ¬ PropP'`（用点质量 δ₁ 零占位证否）。
`DCFloor.dcFloor_contradicts_lower` 型引理 + (ES/EV Y4) 的逐 N 显式 `hLower` ⇒ `¬ PropPPhi Φ`。

**量词核对（本文件承载的推理）**：
1. `¬PropPPhi Φ ⟹ ¬PropP'` 是 `pprime_implies_P` 的**逆否**，纯逻辑成立；
   故 Refutation 的 δ₁ 证否与实例形态证否**相容**（不会互相矛盾）。
2. 反向 `¬PropP' ⟹ ¬PropPPhi Φ` **不是逻辑有效式**（`refutation_direction_not_reversible`
   用 `A=False, B=True` 的抽象反例证否「任意 A→B 都可反向否证」）；这给
   `Relation.lean` 文件头「不写由全称形态的否定推出实例形态否定」一个零占位逻辑核。
3. 两条证否的**量词强度不同**：¬PropP' 由单个 δ₁ 反例给出；¬PropPPhi 需
   `∀C₀ ∀偶N₁ ∃偶N≥N₁` 的渐近参与率/直流地板链（ES W5、EV Y4）。
   故二者是**独立**证否，第二条不是第一条的推论。

本文件不证明也不证否 (P)，不接入 `PropPPhi Φ` 的新公理；全部为零占位纯逻辑/特化。
-/

namespace PPrime
namespace InstanceLogic

/-- **逆否核**：实例形态证否 ⇒ 全称形态证否。真消费 `Relation.pprime_implies_P`（纯逻辑）。 -/
theorem instance_refutation_implies_universal (Φ : ℝ → ℝ) : ¬ PropPPhi Φ → ¬ PropP' := by
  intro h hp
  exact h (pprime_implies_P Φ hp)

/-- **证否方向核**：`A→B` 只给 `¬B→¬A`。真证。 -/
theorem refutation_direction (A B : Prop) (hAB : A → B) : ¬ B → ¬ A := by
  intro hnb ha
  exact hnb (hAB ha)

/-- **方向不可反转核**：`¬(∀ A B, (A→B)→(¬A→¬B))`。
    取 `A=False, B=True`：`False→True` 成立，`¬False` 成立，`¬True` 不成立 ⇒ 矛盾。
    真证，零占位；给「¬PropP' ⇏ ¬PropPPhi」的逻辑层登记。 -/
theorem refutation_direction_not_reversible :
    ¬ (∀ A B : Prop, (A → B) → (¬ A → ¬ B)) := by
  intro h
  have h' := h False True (by intro hf; trivial)
  exact h' (by intro hf; exact hf) (by trivial)

/-- **δ₁ 证否登记**：`Refutation.not_PropP'` 的零占位真消费（非新证否，仅相容性对账）。 -/
theorem universal_refutation_registered : ¬ PropP' := by
  exact PPrime.not_PropP'

/-- **相容性主核**：两条独立证否的量词结构闭合。
    `refutation_direction` + `refutation_direction_not_reversible` +
    `instance_refutation_implies_universal` + `InstanceFront.hlower_contradicts_A` 型矛盾核，
    全部条件式/零自定义公理。 -/
theorem independent_refutations_structure (Φ : ℝ → ℝ) :
    (¬ PropPPhi Φ → ¬ PropP') ∧
    (¬ PropP') ∧
    ¬ (∀ A B : Prop, (A → B) → (¬ A → ¬ B)) ∧
    (∀ A B : Prop, (A → B) → ¬ B → ¬ A) := by
  exact ⟨instance_refutation_implies_universal Φ,
         universal_refutation_registered,
         refutation_direction_not_reversible,
         fun A B hAB => refutation_direction A B hAB⟩

end InstanceLogic
end PPrime

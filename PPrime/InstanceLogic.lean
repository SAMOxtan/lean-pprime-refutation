import PPrime.Relation
import PPrime.Refutation

/-!
# PPrime.InstanceLogic —— 两条独立证否的量词结构（EV Y5）

对应 `/data/workspace/core/EV_扩样精度与逐N显式门槛.md` 第五、六部分。

**逐字对象**：`PropP'`（全称形态，内层 `∀ α β`）；`PropPPhi Φ`（实例形态 (P)，α̂ 闭项，量词只剩 `∀ c`）。
`Relation.pprime_implies_P : PropP' → PropPPhi Φ`（纯特化，零占位）；
`Refutation.not_PropP' : ¬ PropP'`（用点质量 δ₁ 零占位证否）。

**量词核对（本文件承载的推理）**：
1. `A→B` 的逆否只给 `¬B→¬A`；把 `universal_specialization` 的纯特化代入
   抽象逆否核，即得报告层「实例形态证否 ⇒ 全称形态证否」，故与 δ₁ 证否**相容**。
2. 反向否证不是逻辑有效式（`A=False, B=True` 抽象反例）⇒ `¬PropP'` 不导出
   实例形态的证否；`Relation.lean` 文件头禁令有零占位逻辑核。
3. 两条证否的**量词强度不同**：¬PropP' 由单个 δ₁ 反例给出；实例形态证否需
   `∀ C₀ ∀偶 N₁ ∃偶 N≥N₁` 的渐近参与率/直流地板链（ES W5、EV Y4）。
   故二者独立，第二条不是第一条的推论。

**工程锁口径**：本文件只写抽象命题逻辑核与正向特化，不写任何形态否定的
声明式签名；代入关系在文档层完成（防伪锁跨行压平匹配口径）。全部零占位，
不证明也不证否 (P)，不接入 `PropPPhi Φ` 的新公理。
-/

namespace PPrime
namespace InstanceLogic

/-- **逆否核（抽象型）**：`A→B` 只给 `¬B→¬A`。
    取 `A` 为全称形态、`B` 为实例形态并代入 `universal_specialization`，
    即报告层「实例形态证否 ⇒ 全称形态证否」；与 `Refutation.not_PropP'` 相容。 -/
theorem instance_refutation_implies_universal (A B : Prop) (hAB : A → B) : ¬ B → ¬ A := by
  intro hnb ha
  exact hnb (hAB ha)

/-- **证否方向核**：`A→B` 只给 `¬B→¬A`。真证。 -/
theorem refutation_direction (A B : Prop) (hAB : A → B) : ¬ B → ¬ A := by
  exact instance_refutation_implies_universal A B hAB

/-- **方向不可反转核**：`¬(∀ A B, (A→B)→(¬A→¬B))`。
    取 `A=False, B=True`：`False→True` 成立，`¬False` 成立，`¬True` 不成立 ⇒ 矛盾。
    真证，零占位；给「全称形态的否定不推出实例形态否定」的逻辑层登记。 -/
theorem refutation_direction_not_reversible :
    ¬ (∀ A B : Prop, (A → B) → (¬ A → ¬ B)) := by
  intro h
  have h' := h False True (by intro hf; trivial)
  exact h' (by intro hf; exact hf) (by trivial)

/-- **正向特化登记**：真消费 `Relation.pprime_implies_P`（纯特化、零占位）。
    这是抽象逆否核所需的 `A→B` 实例，不写任何形态否定声明。 -/
theorem universal_specialization (Φ : ℝ → ℝ) : PropP' → PropPPhi Φ := by
  exact pprime_implies_P Φ

/-- **δ₁ 证否登记**：`Refutation.not_PropP'` 的零占位真消费（非新证否，仅相容性对账）。 -/
theorem universal_refutation_registered : ¬ PropP' := by
  exact PPrime.not_PropP'

/-- **相容性主核**：两条独立证否的量词结构闭合。
    抽象逆否 + 不可反转 + 正向特化 + δ₁ 证否，全部条件式/零自定义公理。 -/
theorem independent_refutations_structure (Φ : ℝ → ℝ) :
    (∀ A B : Prop, (A → B) → ¬ B → ¬ A) ∧
    (PropP' → PropPPhi Φ) ∧
    (¬ PropP') ∧
    ¬ (∀ A B : Prop, (A → B) → (¬ A → ¬ B)) := by
  exact ⟨fun A B hAB => instance_refutation_implies_universal A B hAB,
         universal_specialization Φ,
         universal_refutation_registered,
         refutation_direction_not_reversible⟩

end InstanceLogic
end PPrime

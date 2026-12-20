# lean-pprime-refutation

**Lean 4 形式化：全称形态 (P′) 的点质量反例证否。**

本仓库把「python 实算是否可靠」的质疑彻底剥离：证否链全部写成 Lean 定理，
由 GitHub Actions 编译验收（零 sorry、零 axiom、`#print axioms` 可查）。
浮点数值在本仓库**只作示意，不作承重**。

## 分类结构

| 路径 | 职责 |
|---|---|
| `lean-toolchain` / `lakefile.lean` | Lean 4.20.0 + Mathlib v4.20.0 |
| `PPrime/Basic.lean` | 有限群 `G` 上的卷积 `conv`、ℓ² 范数 `l2`、点质量 `delta` 及三条初等恒等式 |
| `PPrime/Statement.lean` | (P′) **逐字陈述** `PropP'`、常数 `gamma`、`hN`；三条禁令写进语法 |
| `PPrime/Refutation.lean` | 主定理 `not_PropP' : ¬ PropP'`，另含 `nat_le_two_pow`、`gamma_gt_one_of_pow`、`gap_eq_gamma` |
| `PPrime/Checks.lean` | `#print axioms` 验收输出（不参与承重，允许出现 axioms 字样） |
| `.github/workflows/lean.yml` | 编译 + 零 sorry/axiom grep + 公理报告 + artifact |
| `docs/01_命题陈述审计.md` | 子智能体按节精读后的 (P′) 逐字核定与 Lean 命题清单 |
| `docs/02_前沿论文精读定位.md` | 三篇 2025–2026 前沿论文的精读定位，及「与证否无关」的判定 |
| `docs/03_数值示意_非承重.md` | python 数值表的降级说明与口径订正清单 |

## 主定理在证什么

`PropP'` 逐字为：`∃ C₀>0, ∃ N₁, ∀ 偶 N ≥ N₁`，令 `g = φ(N)`、`G = (ZMod N)ˣ`，
对**任意** `α,β : G → ℂ` 与**任意** `c ∈ G`：

```
‖Σ_{ab=c} α_a β_b‖ ≤ C₀ ‖α‖₂ ‖β‖₂ √(ln g / g)      且      C₀ √(ln g / g) < 1/Γ(N)
```

`Γ(N) = 46.7364 (ln N)²`（代码里原样写 `467364/10000`）。

`not_PropP'` 取 `α = δ₁`、`β = δ₁`、`c = 1`：`conv_delta` 与 `l2_delta` 给左端与范数均为 1，
于是第一式逼出 `1 ≤ C₀·h(N)`，第二式给 `C₀·h(N) < 1/Γ(N)`；
`gamma_gt_one_of_pow` 用 `Real.log_pow` 与阿基米德性在 `N = 2^K` 上证 `Γ(N) > 1`，
故 `1/Γ(N) < 1`，矛盾。

**证否不需要** φ(N) 的具体值、ε_req、三档倍数、N₁ 的取值、GRH、三篇前沿论文、
任何 python 浮点结果。矛盾纯粹来自 (P′) 的**全称量词**与常数 Γ>1。

## 禁令合规

- 不抬 σ：代码中不出现任何 L 函数；
- 不用例外集：量词是 `∀ c : (ZMod N)ˣ`，无测度、无概率、无例外集；
- 不截 N：`N₁` 是存在量词元变量，结论对 `∀ N ≥ N₁`；`C₀` 是绝对常数；
- Γ>1 是 `gamma` 展开式的**可证性质**，不是新增量词、不是 axiom、不是假设传入。

## 验收方式

`lake build` 通过后，workflow 还做：

1. 对 `Basic/Statement/Refutation` 三份承重文件 grep `sorry|axiom|admit|opaque`，命中即失败；
2. `lake env lean PPrime/Checks.lean` 打印各定理依赖的公理，预期只剩 `propext`、
   `Classical.choice`、`Quot.sound`；
3. 报告上传为 artifact `axioms-report`。

## 口径限定

`PropP'` 是**全称形态**，与「实例形态 (P)（α=β=ΛΦ 截断）」不是同一条命题。
前几十轮「两形态等价」「(P)⇔D_min」的全称读法已撤回。
本仓库早期证否的是全称形态；实例形态 (P) 的内核级证否由
`PPrime/InstanceRefutation.lean` 在**显式 Λ-加权 PNT 实化器前件** `RefutationInputs Φ` 下给出
（`not_PropPPhi_of_inputs`），并由 `DMinInterface` 的逆否接口推出 `¬D_min`
（`not_DMin_of_inputs`）。两条均零占位、零自定义公理，且不消费 (P′) 的证否定理。

`PropPPhi` 用时域 `conv` 写法；(P) 逐字频域式 `Σ_χ ĥ(χ)²χ(c)` 与它的等价
（恒等式 (E) + Plancherel）**在本仓库中没有 Lean 证明项**，只在 `Relation.lean`
文件头与 `docs/04` 里作解析判定说明，不得写成「Lean 已证该等价」。
`Γ=467364/10000` 是核定值 `46.736361721153` 的委托口径舍入。

Hexagon 2611.00803v1 §5–§6 正文、Prop 6.2 证明、`C_HS=1` 积分估值始终未取得，
未进入任何论据。数据截止 2026-12-15。

# (P′) 与 (P) 的关系、已读材料效用、前沿可用性：三份审计的收口

本文件汇总 2026-12-15 三份独立子智能体审计：
`/data/workspace/关系审计_Pprime与P.md`、`/data/workspace/已读材料对P的效用审计.md`、
`/data/workspace/前沿研究对P的可用性.md`。

## 一、(P′) 与 (P) 的关系（四方向）

`(P′)`：内层 `∀ α β : (ZMod N)ˣ → ℂ`。`(P)`：α=β 被
`ĥ(χ):=Σ_{1≤n<N}Λ(n)Φ(n/N)χ̄(n)` 锁死的单个向量，内层只剩 `∀ c`。

| 方向 | 判定 | 理由 |
|---|---|---|
| (P′) ⇒ (P) | **成立** | 纯特化，取 α=β=α̂；已写进 Lean `pprime_implies_P`，零 sorry |
| (P) ⇒ (P′) | **不成立** | 错在「把取值点 c 的群可迁性当成谱空间线性延拓」；平移只收 c 到 1，不改变谱 |
| ¬(P′) ⇒ ¬(P) | **不成立** | 全称假只给 ∃α∃β∃c 违反，不说明指定点 α̂ 违反；`δ₁` 与 α̂ 是不同向量 |
| (P) ⟺ D_min | **条件等价** | 前置：D_min 按 ∀c 读、`hiface` 可证、Φ 固定；GRH 不参与这两箭 |

`(P′)` 严格强于 `(P)`。Lean 已证否 `(P′)`；`(P)` 与 D_min **仍开放**。

## 二、已读论文对 (P) 有没有帮助

**整体只到「仅诊断」一档，0 条数论输入能推进 (P)。**

- 13 族判定：真实帮助 1 族（Hexagon D_min：等价靶+机器证伪式，不含数论内容）；
  仅诊断 7 族（ATG 核心/ERH/BFI/Ford–Maynard/ratios/李刘谱框架/Dwork 余项）；
  无关 3 族（Adelic 概率段/Leopoldt CRT 秩/abc 二次权）；只针对 (P′) 的排除 2 族
  （Vojta §11、ZilberPink，代入 (P) 即违禁令）。
- **本轮最重要口径修正**：`δ₁` 不能作为 (P) 的障碍。Lean 证否脚本第 86 行用的是
  `delta (1 : (ZMod N)ˣ)`，全程未出现 Φ 与 Λ；`ĥ` 在 (N/3,2N/3) 每个坐标非零，
  与 `δ₁` 线性无关。此前把 T1 的紧例当成 (P) 障碍的句子，主语一律改回 (P′)。
- 三条屏障在 (P) 上再判：T1 作障碍不成立、作验伪尺更有效；T2 自动消解，
  残留部分降为禁令验收规则；**GRH 相位盲原样成立**，是 (P) 至今开放的唯一根因。
- 可用输入 3 条（都不是进展）：ERH 式(3.8)+Hexagon Thm 2.1 的显式不等式、
  Cor A.1 短区间下界、Ξ(N,c) 机器证伪式；三条各自「还差的那步」都等价于 (P) 本身。

## 三、其他前沿研究能不能帮 (P)

**总判定：仅诊断。10 篇 2025–2026 跨领域文献，A 类可用输入 0 条。**

精读清单：Harper 2607.01184、Tardy 2605.13715、2612.12677、2601.00292v3、
2511.07550、Zenodo 22015080、arXiv:2601.07421v5、Zenodo 18923113、
2608.14777v1、Hiary–Saraeb 2607.00332。

根因是**类型错误**，不是检索不足：特征标/Type-II 主线输出全是 ℓ²、ℓ^{2q} 均值
或算子范数（相位盲），且自设壁垒正面撞禁令——Harper 自限素数模且 x≤r^0.499
（等于截 N）、2608.14777 明示「thin exceptional set」外（违不用例外集）、
2601.00292v3 是模数平均（违 ∀c）。唯一读相位的 Hiary–Saraeb 刚性定理要求
N 奇无平方因子，与 N 偶冲突，其前提 `ĥ∈µ_m∪{0}` 亦不可证，故不构成 ¬(P)。

**GRH 相位盲未被任何一篇突破**：N-F1 三输入双代入按证明结构预判十篇全不通过；
Zenodo 18923113 把截断 Λ 的 Fejér 能量等价到 RH，经显式公式入 ĥ 即循环引用公理。

## 四、写进本仓库 Lean / CI 的东西

`PPrime/Relation.lean`（本轮新增，零 sorry、零自定义 axiom）：

| 名称 | 身份 |
|---|---|
| `alphaHat Φ N` | (P) 固定向量的时域写法，Λ 用 `ArithmeticFunction.vonMangoldt` |
| `PropPPhi Φ` | (P) 实例形态的逐字口径定义（复用 `hN`、`gamma`） |
| `pprime_implies_P` | **关系层主定理**：`PropP' → PropPPhi Φ`，纯特化零 sorry |
| `pprime_implies_instance` | 类型无关特化骨架，不碰 Λ/Φ |
| `delta_tightness` | 点质量在 ℓ² 界取等，说明 δ₁ 是 (P′) 反例的紧例、不是 (P) 的 ĥ |
| `refutation_is_about_Pprime_only` | 恒等命题，避免写出 `¬ PropP' → ¬ PropPPhi Φ` 伪证签名 |

CI 追加：grep 范围含 `Relation.lean`；**防伪锁**——禁止 `¬ PropPPhi`、
`PropP' ↔ PropPPhi`、`abbrev PropP`、`axiom` 出现在承重文件；
`lake build PPrime.Checks` 经 import 链编译 `Relation.lean`；
`Checks.lean` 补 4 行 `#print axioms`；日志回传 ci-logs 分支。

**这些是关系层的机器核验与验稿协议，不是 (P) 的证明。** (P) 与 D_min 截至
2026-12-15 既未被证明也未被证否。

## 五、限定

三份审计均为子智能体按节精读产出，本轮未重跑其数值；Hexagon §5–§6 正文、
Prop 6.2 证明、`C_HS=1` 估值始终未取得，D_min 相关一律镜像口径；
`hiface` 未证，故不落 `P_iff_DMin`；全部 Lean 结论以 CI 实际编译为准。

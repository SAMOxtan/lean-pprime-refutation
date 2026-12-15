import PPrime.GroupU
import PPrime.Permutation
import PPrime.ATGDec14

/-!
# PPrime.EquivBridge —— A4\* 跨领域等价转换的公共骨架（可编译证明项）

本轮把 A4\* 往四个数学领域做等价重述（见 `/data/workspace/eqv/V1_乘法门亏量.md`、
`V2_反射核CM型.md`、`V3_nullprofiles.md`、`V4_Bose校准.md`），四份报告共用一条结构骨架：

* A4\* 的交叉项 `Σ_{τ∈𝒯_c} e*(τ)a(σ_cτ)` 在「`𝒯_c⁻¹` 仍为 2-轨道代表集」这一
  代表集不变性（组A 定理 T2(i)）下，恒等于 `(1−λ)·X(c)`（组A 定理 T3）；
* 「谱侧 / 二次型侧」命题就是把这个恒等式改写成 `X(c)` 的上界；
* 全群换元不送回 `Q(c)`，只送到**反射形式** `Σ_m a(m)a(mc)`（组U 报告 §3.1 的
  `estar_scale` 假命题正源于把这两者混淆）。

本文件给出这条骨架的零 sorry 证明项：
`crossTerm_eq_three_term`、`crossTerm_eq_spec`、`a4star_iff_spec`（`⟺` 双向），
以及 `full_change_of_var_eq_reflForm`、`Xr_univ_eq_Qr`、
`reflFormC_phase`、`conv_phase`（两条二次相位配对律，把 V2 的 CM 型断点
精确化为「配对是 `m↦mc` 还是 `m↦m⁻¹c`」）。

## 归属（不得升格）
全部属**等价转换层 / 恒等式层 / 封路项**，零条进入 `PropPPhi Φ` 的证明链。
`a4star_iff_spec` 是等价重述，按本对话甲乙丙三标准**不计证明推进**：
A1 最好已知界仍是 C–S 平凡界 `S`，缺口 `√(g/ln g)` 一分未缩。
本文件不证明 (P)，不证否 (P)，不改动 `PropP'` 与 `PropPPhi`。

## 明确不写的东西
不收组U 已撤回的 `estar_scale`（声称 `Σ_m e*(m)a(m⁻¹c)=(1−λ)Q(c)` 全群成立，
由 N=15 反例证伪）；不写 `∀c` 化归到 `c=1`（T2″ 已否）；
不写「两形态等价」或 `¬PropPPhi` 型签名（CI 防伪锁）。

## 三条禁令
不抬 σ（不 import 任何 L 函数相关模块、不出现对数导数）、
不用例外集（全部 `∀`/`∃` 量词，无测度/概率/almost-all）、
不截 N（无 `N₁ := 字面量`，无有限验证替代全称）。
-/

namespace PPrime

open scoped BigOperators

noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G] [CommGroup G]

/-- 交叉项在任意代表集 `T` 上的时域写法（实值版，与 `GroupU.Q` 同口径）。 -/
def Xr (a : G → ℝ) (c : G) (T : Finset G) : ℝ :=
  ∑ τ in T, a τ * a (τ⁻¹ * c)

/-- 换元 `τ ↦ τ⁻¹` 后的第二型交叉项。 -/
def XrInv (a : G → ℝ) (c : G) (T : Finset G) : ℝ :=
  ∑ τ in T, a (τ⁻¹) * a (τ⁻¹ * c)

/-- A4\* 的振荡分量 `e*(τ)=a(τ)−lam·a(τ⁻¹)` 与 `a(σ_cτ)` 的配对和，
    `lam` 在 (P) 口径取 `Q(1)/S`。 -/
def crossTerm (a : G → ℝ) (lam : ℝ) (c : G) (T : Finset G) : ℝ :=
  ∑ τ in T, (a τ - lam * a (τ⁻¹)) * a (τ⁻¹ * c)

/-- 反射形式：全群换元 `m ↦ m⁻¹` 之后得到的配对（`m ↦ m*c`）。 -/
def reflForm (a : G → ℝ) (c : G) : ℝ :=
  ∑ m : G, a m * a (m * c)

/-- 三项展开：纯分配律，不调用任何换元。 -/
theorem crossTerm_eq_three_term (a : G → ℝ) (lam : ℝ) (c : G) (T : Finset G) :
    crossTerm a lam c T = Xr a c T - lam * XrInv a c T := by
  unfold crossTerm Xr XrInv
  rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro τ _
  ring

/-- 代表集不变性 `XrInv = Xr`（组A 定理 T2(i)：`𝒯_c⁻¹` 仍是 2-轨道代表集）下，
    交叉项 = `(1−lam)·Xr`，即组A 定理 T3 的 `(1−λ)X(c)=Σe*a`。 -/
theorem crossTerm_eq_spec (a : G → ℝ) (lam : ℝ) (c : G) (T : Finset G)
    (h : XrInv a c T = Xr a c T) :
    crossTerm a lam c T = (1 - lam) * Xr a c T := by
  rw [crossTerm_eq_three_term, h]
  ring

/-- **等价转换层的 `⟺` 证明项**：A4\* 的交叉项界与「谱侧/二次型侧」的
    `X(c)` 界双向等价（`1−lam>0`，`δ` 为任意实数上界参数）。
    这是四份等价命题报告的公共骨架，量词与常数未作任何放松。 -/
theorem a4star_iff_spec (a : G → ℝ) (lam : ℝ) (c : G) (T : Finset G)
    (h : XrInv a c T = Xr a c T) (hpos : 0 < 1 - lam) (δ : ℝ) :
    |crossTerm a lam c T| ≤ δ ↔ |Xr a c T| ≤ δ / (1 - lam) := by
  rw [crossTerm_eq_spec a lam c T h, abs_mul, abs_of_pos hpos]
  constructor
  · intro hle
    rw [le_div_iff₀ hpos]
    simpa [mul_comm] using hle
  · intro hle
    rw [le_div_iff₀ hpos] at hle
    simpa [mul_comm] using hle

/-- 全群换元只送到 `reflForm`（`m↦mc`），**不是** `Q(c)`（`m↦m⁻¹c`）。
    组U 的 `estar_scale` 假命题正是把这两者混淆；本条给出可编译的正确形态。 -/
theorem full_change_of_var_eq_reflForm (a : G → ℝ) (c : G) :
    (∑ m : G, a (m⁻¹) * a (m⁻¹ * c)) = reflForm a c := by
  simpa [reflForm] using (GroupU.sum_inv_mul a c)

/-- `T = univ` 时 `Xr` 就是 `Q(c)`；与上式合读即「全群换元把 `XrInv` 送到
    `reflForm`，而 A4\* 的交叉项只在 `𝒯_c` 上」的精确出处。 -/
theorem Xr_univ_eq_Qr (a : G → ℝ) (c : G) :
    Xr a c (Finset.univ : Finset G) = GroupU.Q a c := by
  simp [Xr, GroupU.Q]

/-- 复值反射形式的二次相位律：读的是 `u(m)·u(m*c)`。 -/
def reflFormC (a : G → ℂ) (c : G) : ℂ :=
  ∑ m : G, a m * a (m * c)

theorem reflFormC_phase (a u : G → ℂ) (c : G) :
    reflFormC (fun m => u m * a m) c =
      ∑ m : G, (u m * u (m * c)) * (a m * a (m * c)) := by
  unfold reflFormC
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- 复值 `conv` 的二次相位律：读的是 `u(m)·u(m⁻¹*c)`。
    与上条合读，把 V2 报告的 CM 型断点精确化为「二次相位配对类型不同」：
    CM 型选嵌入能消掉的是 `m↦mc` 型反射核，覆盖不了 `σ_c:m↦m⁻¹c` 的逐点相消。 -/
theorem conv_phase (a u : G → ℂ) (c : G) :
    (∑ m : G, (u m * a m) * (u (m⁻¹ * c) * a (m⁻¹ * c))) =
      ∑ m : G, (u m * u (m⁻¹ * c)) * (a m * a (m⁻¹ * c)) := by
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- 输出层泛函若只依赖最小重标赋值 β 与逐点模长之和，则分不开
    「全 1 同相输入」与「任意幺模相位输入」（复用 `ATGDec14` 的元定理）。
    四份报告里 V1 的 Theorem 13.7、V2 的 Theorem 5.1、V3 的 trace profile、
    V4 的 profile 定理都落在这类输出上。 -/
theorem bridge_cannot_separate (T : (G → ℂ) → ℝ) (k : G → ℝ)
    (hT : ∀ a b : G → ℂ, beta (G := G) k a = beta k b →
      (∑ i : G, ‖a i‖) = (∑ i : G, ‖b i‖) → T a = T b)
    (u : G → ℂ) (hu : ∀ x : G, ‖u x‖ = 1) :
    T (fun _ : G => (1 : ℂ)) = T u :=
  atg_cannot_separate T k hT u hu

end

end PPrime

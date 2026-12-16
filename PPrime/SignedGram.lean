import Mathlib

/-!
# PPrime.SignedGram —— 带符号 Gram 交叉项：A4\* 交叉项 / (P♯) signed cancellation 的有限维接口

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

外部资料 `hexagon:2612.02034v1`（四阶矩与谱 delocalization）给出无条件恒等式
`J_PP + J_DD − 2Re J_PD = ‖O_N(s)/(1+s)‖²_{H_N}`，其抽象核是极化恒等式
`‖u−v‖² = ‖u‖² + ‖v‖² − 2Re⟨u,v⟩`：交叉项 `−2Re⟨u,v⟩` 携带**相对相位**，
且第一次被装进一个非负范数载体。`hexagon:2611.00966v1` 则把剩余困难定位为
过渡窗 `bN²<XY<N^{6 log log N}` 上的 signed cancellations，并给出
「absolute-value kernel bounds provably diverge」的外部封路证据。
`hexagon:2611.00803v1` 的参与率缺口
`ρ ≳ d_eff^{-1/2}` 对所需 `ρ ≍ d_eff^{-1}`，把同一代价写成
eigenfunction anti-concentration (Type-II) 不等式。

本文件落三件接口：
1. 极化恒等式与「正性只给模长型上界」——**精确断行**的机器化：
   `2·pd u v ≤ pp u + pp v`，右端全为模长型，被 `PhaseGate.phaseInvariant` 吞掉；
2. 交叉项相位敏感性：`pp` 在 `twistI` 下不变而 `pd` 改变，
   Fin 1 上给出同模长、异相位的可证见证（N-F1 双代入的 Gram 坐标版）；
3. `orbitCross`（A4\* 的 `X(c)` 有限维形态）的符号翻转与参与率缺口 `participation_gap`。

## 判定

恒等式层 / 必要条件层 / 封路层；不缩 `√(g/ln g)` 缺口，甲/乙/丙 = 0/0/0，
(P)/A1/A4* 既未被证明也未被证否。三禁令零命中，命名避让防伪锁。
-/

namespace PPrime
namespace SignedGram

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- 模长型能量（对应 `J_PP` / `J_DD` 的有限维核）。 -/
def ppTerm (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

/-- 带符号交叉项（对应 `Re J_PD` 的有限维核）。 -/
def pdTerm (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

/-- 余项非负范数（对应 `‖O_N/(1+s)‖²` 的有限维核）。 -/
def rrTerm (z w : ℂ) : ℝ := (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2

def pp (u : ι → ℂ) : ℝ := ∑ i, ppTerm (u i)
def pd (u v : ι → ℂ) : ℝ := ∑ i, pdTerm (u i) (v i)
def rr (u v : ι → ℂ) : ℝ := ∑ i, rrTerm (u i) (v i)

/-- 相位 π/2 扭转：构造式给出，绕开复数乘法 API。 -/
def twistI (v : ι → ℂ) : ι → ℂ := fun i => ⟨-(v i).im, (v i).re⟩

/-- **极化恒等式**：`J_PP + J_DD − 2Re J_PD = ‖O_N/(1+s)‖²` 的抽象核，
    无条件成立（只用有限和与实代数，不含任何零点或谱假设）。 -/
theorem gram_identity (u v : ι → ℂ) :
    rr u v = pp u + pp v - 2 * pd u v := by
  simp only [rr, pp, pd]
  rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp [rrTerm, ppTerm, pdTerm]
  ring

/-- `twistI` 是保模长的（酉不变侧）。 -/
theorem pp_twistI (v : ι → ℂ) : pp (twistI v) = pp v := by
  unfold pp
  apply Finset.sum_congr rfl
  intro i hi
  simp [ppTerm, twistI]
  ring

/-- `twistI` 改变交叉项：相位进入读出的那一行。 -/
theorem pd_twistI (u v : ι → ℂ) :
    pd u (twistI v) = ∑ i, ((u i).im * (v i).re - (u i).re * (v i).im) := by
  unfold pd
  apply Finset.sum_congr rfl
  intro i hi
  simp [pdTerm, twistI]
  ring

/-- **精确断行（J1 判定的机器化）**：正性 `‖u−v‖² ≥ 0` 只给
    `2·pd u v ≤ pp u + pp v`，右端全是模长型，不读相对相位。
    与 `SparkGate.single_side_no_gain` 的 1.000 倍收益同判。 -/
theorem positivity_modulus_bound (u v : ι → ℂ) :
    2 * pd u v ≤ pp u + pp v := by
  have hnn : 0 ≤ rr u v := by
    unfold rr
    apply Finset.sum_nonneg
    intro i hi
    unfold rrTerm
    positivity
  have h := gram_identity u v
  linarith

/-- **相位敏感性见证**：同模长、异相位 ⇒ 交叉项不同。
    N-F1 双代入在 Gram 坐标下的有限维形态。 -/
theorem crossTerm_phase_sensitive :
    ∃ (u v : Fin 1 → ℂ),
      pp u = 1 ∧ pp v = 1 ∧ pp (twistI v) = 1 ∧
      pd u v ≠ pd u (twistI v) := by
  refine ⟨(fun _ => 1), (fun _ => 1), ?_⟩
  norm_num [pp, ppTerm, pd, pdTerm, twistI]

/-- A4\* 交叉项 `X(c)` 的有限维形态（实权）。 -/
def orbitCross (n : ℕ) (e b : Fin n → ℝ) : ℝ := ∑ i, e i * b i

def sqNorm (n : ℕ) (e : Fin n → ℝ) : ℝ := ∑ i, (e i) ^ 2

/-- 实权交叉项正是 Gram 交叉项（虚部为零的退化）。 -/
theorem orbitCross_eq_pd (n : ℕ) (e b : Fin n → ℝ) :
    pd (fun i => (e i : ℂ)) (fun i => (b i : ℂ)) = orbitCross n e b := by
  simp [pd, pdTerm, orbitCross]

/-- 符号翻转改变交叉项，不改变模长型能量。 -/
theorem orbitCross_neg (n : ℕ) (e b : Fin n → ℝ) :
    orbitCross n e (fun i => - b i) = - orbitCross n e b := by
  simp [orbitCross]

theorem sqNorm_neg (n : ℕ) (b : Fin n → ℝ) :
    sqNorm n (fun i => - b i) = sqNorm n b := by
  simp [sqNorm]

/-- **A4\* 相位敏感性见证**：交叉项携带相对符号，模长型能量不变。 -/
theorem orbitCross_phase_sensitive :
    ∃ (n : ℕ) (e b : Fin n → ℝ),
      orbitCross n e b ≠ 0 ∧
      orbitCross n e (fun i => - b i) ≠ orbitCross n e b ∧
      sqNorm n (fun i => - b i) = sqNorm n b := by
  refine ⟨1, (fun _ => 1), (fun _ => 1), ?_⟩
  norm_num [orbitCross, sqNorm]

/-- **参与率缺口的有限维核**（`hexagon:2611.00803v1`）：
    平凡下界 `1/s ≤ ρ` 与所需上界 `ρ < K/s²` 同时成立 ⇒ `s < K`。
    这里 `s = √d_eff`，`1/s` 即 `d_eff^{-1/2}`，`K/s²` 即 `K·d_eff^{-1}`；
    缺口 `s` 就是 Type-II 反集中不等式的代价。 -/
theorem participation_gap (s K rho : ℝ) (hs : 0 < s)
    (hlo : 1 / s ≤ rho) (hhi : rho < K / s ^ 2) : s < K := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have h1 : 1 / s ≤ K / s ^ 2 := le_trans hlo (le_of_lt hhi)
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hs2)
  have h3 : (1 / s) * s ^ 2 = s := by
    field_simp [hs.ne']
    ring
  have h4 : (K / s ^ 2) * s ^ 2 = K := by
    field_simp [ne_of_gt hs2]
  rw [h3, h4] at h2
  exact h2

end

end SignedGram

end PPrime

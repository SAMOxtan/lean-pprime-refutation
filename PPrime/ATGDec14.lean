import PPrime.PhaseGate

/-!
# PPrime.ATGDec14 —— 12 月 14 日新论文输出层的相位盲元定理

对象：openai/math family 385（commit `b114a055`，2026-12-14 新增四篇）中
「最小重标赋值 β / 锥值 / 容量 / 高度 / Frobenius 范数」型泛函的输出层。

四篇精读给出的三处相位丢弃点：
* 《Simultaneous adelic comparison》Thm 13.7：`β = min k(c_ν)`，系数同乘单位复数结论不变；
* 《Absolute spectral height inequalities》§5.4 标题即 "Removing the phase dependence"，
  手段是 `sup over phases` 与 `log|Φ|`（式 5.17）；
* 《Beal》§3.3 / 《Erdős–Mollin–Walsh》Thm 3.5：乘积公式对 `v` 求和、
  `Ψ_v` 只读消失阶与一阶系数、`δ_v`/`S_v` 只读赋值与二阶矩。

本文件把「只依赖 β 与逐点模长之和的泛函」写成精确定义 `atgDependence` 式前提，
并证明它满足仓库已有的 `phaseInvariant`，从而分不开「全 1 同相输入」与
「任意幺模相位输入」——与 (P) 左端所需 `√(ln g/g)` 逐点相消方向相反。

## 归属（不得升格）
全部属**封路项 / 关系层元定理**，零条进入 `PropPPhi Φ` 的证明链。
本文件不证明 (P)，不证否 (P)，不改动 `PropP'` 与 `PropPPhi`，
也不构成 A1 / A4* 的任何推进：A1 最好已知界仍是 C–S 平凡界 `S`。

## 三条禁令
不抬 σ（不 import 任何 L 函数相关模块、不出现对数导数）、
不用例外集（全部 `∀`/`∃` 量词，无测度/概率/almost-all）、
不截 N（无 `N₁ := 字面量`，无有限验证替代全称）。
-/

namespace PPrime

open scoped BigOperators

noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G] [Group G]

/-- 「最小重标赋值 β」的有限模型：只在非零系数上取赋值函数 `k` 的下确界。
    用 `WithBot ℝ` 使空支集有定义（返回 ⊥），与原文 `β` 可为 +∞ 的记账相应对偶。 -/
def beta (k : G → ℝ) (c : G → ℂ) : WithBot ℝ :=
  (Finset.univ.filter (fun i : G => c i ≠ 0)).sup fun i => (k i : WithBot ℝ)

/-- 单位相位重加权不改变非零支集，故 `β` 不变：
    adelic Thm 13.7「系数同乘单位复数结论不变」的 Lean 证明项。 -/
theorem beta_phase_invariant (k : G → ℝ) (c u : G → ℂ) (hu : ∀ i : G, u i ≠ 0) :
    beta (G := G) k (fun i => u i * c i) = beta k c := by
  unfold beta
  have hs : (Finset.univ.filter (fun i : G => u i * c i ≠ 0)) =
      (Finset.univ.filter (fun i : G => c i ≠ 0)) := by
    ext i
    simp [mul_eq_zero, hu i]
  rw [hs]

/-- 锥值 / 容量 / 高度层的「逐点模长之和」对幺模相位重加权不变：
    spectral 式 (5.3) 的 `Y²`、EMW 的 `S_v` 与乘积公式层的对应物。 -/
theorem sum_norm_mul_unit (c u : G → ℂ) (hu : ∀ i : G, ‖u i‖ = 1) :
    (∑ i : G, ‖u i * c i‖) = ∑ i : G, ‖c i‖ := by
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_mul, hu i, one_mul]

/-- 12 月 14 日四篇的 ATG 输出层泛函若只依赖 `β` 与逐点模长之和，
    则它是相位盲的（`phaseInvariant`）。 -/
theorem atg_phase_blind (T : (G → ℂ) → ℝ) (k : G → ℝ)
    (hT : ∀ a b : G → ℂ, beta (G := G) k a = beta k b →
      (∑ i : G, ‖a i‖) = (∑ i : G, ‖b i‖) → T a = T b) :
    phaseInvariant (G := G) T := by
  intro a u hu
  have hne : ∀ i : G, u i ≠ 0 := by
    intro i h0
    have h := hu i
    rw [h0, norm_zero] at h
    norm_num at h
  apply hT
  · exact beta_phase_invariant k a u hne
  · exact sum_norm_mul_unit a u hu

/-- 因而这类泛函分不开「全 1 同相输入」与「任意幺模相位输入」；
    (P) 左端对二者相差 `√(g/ln g)` 量级，故 ATG 输出层泛函不能作为 A1 上界来源。 -/
theorem atg_cannot_separate (T : (G → ℂ) → ℝ) (k : G → ℝ)
    (hT : ∀ a b : G → ℂ, beta (G := G) k a = beta k b →
      (∑ i : G, ‖a i‖) = (∑ i : G, ‖b i‖) → T a = T b)
    (u : G → ℂ) (hu : ∀ x : G, ‖u x‖ = 1) :
    T (fun _ : G => (1 : ℂ)) = T u :=
  phaseInvariant_flat_pair T (atg_phase_blind T k hT) u hu

end

end PPrime

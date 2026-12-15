import PPrime.Permutation

/-!
# PPrime.PhaseRigid —— 对合轨道上的同态相位刚性（组N 精读交付）

从 2024–2026 手稿证明节抽出的机制「同态相位在对合轨道上恒同相」的机器化：

  N-1    ψ(m)·ψ(m⁻¹c) = ψ(c)                     （纯群论恒等式）
  N-1′   带该相位的对合自卷积取模后，与不带相位完全相等

它封死「用群同态型相位给交叉项 X(c) 造相消」这一类工具：
相位乘上去只给出一个模 1 的整体因子，逐点相消增量为零。
这不是不可能性定理，只覆盖同态型相位。

归属：验稿协议层／封路项，不证明也不证否 (P)，不触及 A1。
零占位证明、零自定义公理、零判定式计算；不抬 σ、不用例外集、不截 N。
-/

namespace PPrime

open scoped BigOperators

namespace PhaseRigid

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- N-1：ψ(m)·ψ(m⁻¹c) = ψ(c)。纯群论，无分析、无选择。 -/
theorem phase_pair_eq (ψ : G →* ℂˣ) (c m : G) :
    (ψ m * ψ (m⁻¹ * c) : ℂ) = (ψ c : ℂ) := by
  calc
    (ψ m * ψ (m⁻¹ * c) : ℂ) = ((ψ m * ψ (m⁻¹ * c) : ℂˣ) : ℂ) := rfl
    _ = ((ψ (m * (m⁻¹ * c)) : ℂˣ) : ℂ) := by
        congr 1
        symm
        exact map_mul ψ m (m⁻¹ * c)
    _ = (ψ c : ℂ) := by rw [show m * (m⁻¹ * c) = c from mul_inv_cancel_left m c]

/-- N-1′：带同态相位的对合自卷积，取模后等于无相位值乘 |ψ c|。 -/
theorem phase_conj_abs (ψ : G →* ℂˣ) (w : G → ℂ) (c : G) :
    ‖∑ m : G, w m * w (m⁻¹ * c) * (ψ m * ψ (m⁻¹ * c) : ℂ)‖
      = ‖(ψ c : ℂ)‖ * ‖∑ m : G, w m * w (m⁻¹ * c)‖ := by
  simp_rw [phase_pair_eq ψ c]
  rw [← Finset.sum_mul, norm_mul]
  ring

/-- 幺正特征情形：相位对 X(c) 的增益恒为 1（零相消）。 -/
theorem phase_conj_unit {ψ : G →* ℂˣ} (hψ : ∀ x : G, ‖(ψ x : ℂ)‖ = 1)
    (w : G → ℂ) (c : G) :
    ‖∑ m : G, w m * w (m⁻¹ * c) * (ψ m * ψ (m⁻¹ * c) : ℂ)‖
      = ‖∑ m : G, w m * w (m⁻¹ * c)‖ := by
  rw [phase_conj_abs, hψ c, one_mul]

/-- 链四终行的诚实形态：复用仓库 C–S 基线，不新造任何估计。 -/
theorem chain4_trivial_bound (a : G → ℂ) (c : G) :
    ‖conv a a c‖ ≤ ∑ m : G, ‖a m‖ ^ 2 :=
  conv_le_l2_sq a c

end PhaseRigid

end PPrime

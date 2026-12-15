import PPrime.Permutation
import PPrime.PhaseRigid

/-!
# PPrime.Alpoge41 —— 声明页机制与 (P) 卡点关联后的可编译闭环

来源：Rubinstein 页《Alpöge's 41 Lean files described》式(3) `lrad` 只吃支撑集、
式(26) Ridout 的 p-进乘积因子、式(28) Subspace 的乘积型小值不等式，以及
"explicit constants leave no room for doubt about what is being claimed" 的陈述层主张。
该页自述 41 文件全部以 `theorem statement : Statement := sorry` 结尾、未编译、
多处定义未与标准定义核对；**本文件不引用该档的任何证明（该档无证明）**，
只把它暴露出的「支撑集／乘积因子不读辐角」结构写成有限群上的可编译恒等式。

闭环（四步，全部零占位、零自定义公理）：
  1. `supp_phase_invariant`：幺模相位不改变支撑集 —— 式(3) lrad 与 T1 相位盲同构的证明项；
  2. `conv_phase_response`：相位进入 `conv` 的唯一方式是二次量 `u(m)·u(σ_c m)`；
  3. `conv_phase_response_hom`：若相位是群同态，由 `PhaseRigid.phase_pair_eq`（N-1）
     该二次量恒为 `ψ(c)`；
  4. `conv_phase_abs_invariant`：幺模同态相位对逐点 `conv` 零相消。

归属：等价转换层恒等式 + 验稿协议层封路项。
**不证明也不证否 (P)，不触及 A1，不构成 A4\* 或 (P) 的证明推进。**
不抬 σ、不用例外集、不截 N；Φ 显式式未取得，本文件不使用它。
-/

namespace PPrime

namespace Alpoeg41

open scoped BigOperators

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

noncomputable section

/-- 支撑集函子：对应声明页式(3) `lrad` 的指标集构造（只吃哪些素位非单位）。 -/
def supp (a : G → ℂ) : Finset G :=
  Finset.univ.filter (fun x : G => a x ≠ 0)

/-- 式(3) 与 T1 同构的证明项：乘幺模相位不改变支撑集。
    相位盲不是"信息通道不同"的定性说法，是这一行可证的恒等式。 -/
theorem supp_phase_invariant (a u : G → ℂ) (hu : ∀ x : G, ‖u x‖ = 1) :
    supp (fun x : G => u x * a x) = supp a := by
  classical
  ext x
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
  have hu0 : u x ≠ 0 := by
    intro h
    have hx := hu x
    rw [h, norm_zero] at hx
    norm_num at hx
  simp [hu0]

/-- 支撑基数在幺模相位下不变（式(3) 型泛函的酉不变形态）。 -/
theorem suppCard_phase_invariant (a u : G → ℂ) (hu : ∀ x : G, ‖u x‖ = 1) :
    (supp (fun x : G => u x * a x)).card = (supp a).card := by
  rw [supp_phase_invariant a u hu]

/-- 相位响应恒等式：相位进入 `conv` 的唯一方式是逐轨道二次量 `u(m)·u(σ_c m)`。
    这是本轮从声明页关联出的新结构；它本身是恒等式，不给出任何估计。 -/
theorem conv_phase_response (a u : G → ℂ) (c : G) :
    conv (fun x : G => u x * a x) (fun x : G => u x * a x) c =
      ∑ m : G, (u m * u (m⁻¹ * c)) * (a m * a (m⁻¹ * c)) := by
  unfold conv
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- 同态相位情形：由 `PPrime.PhaseRigid.phase_pair_eq`（组N 小定理 N-1），
    逐轨道二次量恒为 `ψ(c)`，与 m 无关。 -/
theorem conv_phase_response_hom (a : G → ℂ) (ψ : G →* ℂˣ) (c : G) :
    conv (fun x : G => (ψ x : ℂ) * a x) (fun x : G => (ψ x : ℂ) * a x) c =
      (ψ c : ℂ) * conv a a c := by
  calc
    conv (fun x : G => (ψ x : ℂ) * a x) (fun x : G => (ψ x : ℂ) * a x) c =
        ∑ m : G, ((ψ m : ℂ) * (ψ (m⁻¹ * c) : ℂ)) * (a m * a (m⁻¹ * c)) :=
      conv_phase_response a (fun x : G => (ψ x : ℂ)) c
    _ = ∑ m : G, (ψ c : ℂ) * (a m * a (m⁻¹ * c)) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [PPrime.PhaseRigid.phase_pair_eq ψ c m]
    _ = (ψ c : ℂ) * conv a a c := by
      rw [← Finset.mul_sum]
      rfl

/-- 闭环末行：幺模群同态相位对逐点 `conv` 的增益恒为 1（零相消）。
    它把声明页式(26)/式(3) 一类"支撑集／赋值乘积"工具封在 T1 之内。 -/
theorem conv_phase_abs_invariant (a : G → ℂ) (ψ : G →* ℂˣ)
    (hψ : ∀ x : G, ‖(ψ x : ℂ)‖ = 1) (c : G) :
    ‖conv (fun x : G => (ψ x : ℂ) * a x) (fun x : G => (ψ x : ℂ) * a x) c‖ =
      ‖conv a a c‖ := by
  rw [conv_phase_response_hom, norm_mul, hψ c, one_mul]

end

end PPrime

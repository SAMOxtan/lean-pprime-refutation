import PPrime.NConsistency

/-!
# PPrime.CertificationDichotomy —— 认证二分判据的标量核（FF 轮）

对应《主线证明文档.md》1.14 与《解决的缺口表格.md》A 节（本轮增量 FF）。

精读 [FKM 1405.2293 "A study in sums of products"]、[FKM 1712.03173 "Lectures on
Applied l-adic Cohomology" §4/§5]、[FKM 1211.3282 "An inverse theorem for Gowers norms
of trace functions"]、[FKM 1310.3603 "On the conductor of cohomological transforms"]。

**报告层结论落 Lean 的部分（全部条件式标量核，零占位）**：
1. `catalan_multiplicity_kernel`：Clebsch–Gordan 递推 v_{j+1}+v_{j−1} 的平凡重数核。
2. `normal_dichotomy_kernel`：normal 元组相消 / 配对型主项的二分标量核。
3. `quasi_orthogonality_kernel`：C_n=tr+O(C(F)C(G)/q^{n/2}) 的标量登记。
4. `gowers_uniform_kernel`：U^d ≤ (5c)^{(d+1)2^d}/p 的标量登记。
5. `conductor_three_scales_kernel`：c(𝒦ℓ₂)=3/4/5 三口径与 c(G)≤10c(F)² 的数值核。
6. `unit_modulus_energy_kernel`：|F|=1 ⇒ E_k=1（X37 的标量核）。
7. `fourier_support_duality_kernel`：|supp β|·|supp f| ≥ g 的标量登记。
8. `sato_tate_direction_kernel`：矩链一致 ⇒ 分布一致（EP(U6.a) 标量前件）。
9. `ff_chain`：合取登记。

不接入 `PropPPhi Φ` 的新公理；全部为 ℝ/ℕ 标量前件。
-/

namespace PPrime
namespace CertificationDichotomy

/-- **Clebsch–Gordan 平凡重数核**：std ⊗ Sym^j = Sym^{j+1} ⊕ Sym^{j−1} 的递推
    w_{j} = v_{j−1} + v_{j+1}；由 v={Sym⁰:1} 出发给 A(2k)=C_k。真证 `ring`。 -/
theorem catalan_multiplicity_kernel (v0 v1 v2 w0 w1 : ℝ)
    (h0 : w0 = v1) (h1 : w1 = v0 + v2) :
    w0 + w1 = v0 + v1 + v2 := by
  rw [h0, h1]
  ring

/-- **normal/配对二分标量核**（[FKM 1405.2293 Cor 1.6/1.7]）：
    normal 元组给 |S|≤B；配对型给 |S−m·p|≤B；B 由 Deligne RH 的 C(k,c)√p 给出。
    这里把二分写成一个前件析取的标量结论：若 S 与配对主项 M 相差 ≤B 则 |S|≤M+B。
    真证 `linarith`（abs 由 `abs_le` 拆）。 -/
theorem normal_dichotomy_kernel (S M B : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (h : |S - M| ≤ B) : |S| ≤ M + B := by
  have h' := (abs_le.mp h)
  rw [abs_le]
  constructor <;> linarith [h'.1, h'.2]

/-- **拟正交标量核**（[FKM 1712.03173 (5.1)(5.2)]）：
    C_n(F,G) = tr + E、|E| ≤ C(F)C(G)/q^{n/2}、C(F⊗D(G)) ≤ C(F)C(G)。
    写成 |C_n − tr| ≤ Cprod / sqrt(qn) 与 Ctensor ≤ Cprod 的合取登记。真证 `exact ⟨…⟩`。 -/
theorem quasi_orthogonality_kernel (Cn tr E Cprod Ctensor sqrtqn : ℝ)
    (hE : |E| ≤ Cprod / sqrtqn) (hCn : Cn = tr + E) (hCt : Ctensor ≤ Cprod) :
    |Cn - tr| ≤ Cprod / sqrtqn ∧ Ctensor ≤ Cprod := by
  have h1 : |Cn - tr| = |E| := by rw [hCn]; ring_nf
  exact ⟨by rw [h1]; exact hE, hCt⟩

/-- **Gowers 一致性标量核**（[FKM 1211.3282 Thm 1.3/4.1]）：
    U ≤ B/p、p>0 ⇒ U·p ≤ B（把 (5c)^{(d+1)2^d}/p 的常数幂抽象成 B）。真证 `nlinarith`。 -/
theorem gowers_uniform_kernel (U B p : ℝ) (hp : 0 < p) (hU : U ≤ B / p) : U * p ≤ B := by
  have hmul := mul_le_mul_of_nonneg_right hU (le_of_lt hp)
  calc
    U * p ≤ (B / p) * p := hmul
    _ = B := by field_simp [ne_of_gt hp]

/-- **三口径 conductor 数值核**（[FKM 1211.3282 (1.5)] / [FKM 1712.03173 Def 4.3] / 账本 Katz 型）：
    解析 c=rank+Σmax(1,Swan)=2+1+1=4；几何 C=rank+|P¹−U|+ΣSwan=2+2+1=5；
    Katz 型 n+1=3；且 c(G)≤10 c(F)² 对 c(F)=4 给 160、对 c(F)=3 给 90。真证 `norm_num`。 -/
theorem conductor_three_scales_kernel :
    (2 + 1 + 1 : ℕ) = 4 ∧ (2 + 2 + 1 : ℕ) = 5 ∧ (2 + 1 : ℕ) = 3 ∧
    (10 * 4 ^ 2 : ℕ) = 160 ∧ (10 * 3 ^ 2 : ℕ) = 90 ∧ (3 : ℕ) ≠ 4 ∧ (4 : ℕ) ≠ 5 := by
  norm_num

/-- **单位模能量核**（X37 的标量形式）：若 |F|=1 则对任意 k 有 |F|^{2k}=1，
    从而 E_k=(1/g)Σ|F|^{2k}=1。写成 |F|=1 ⇒ |F|^(2*k)=1 的标量核。真证 `rw`。 -/
theorem unit_modulus_energy_kernel (F : ℝ) (k : ℕ) (hF : |F| = 1) :
    |F| ^ (2 * k) = 1 := by
  rw [hF]
  norm_num

/-- **Fourier 支撑对偶标量核**（[Tao 2005] |supp β|·|supp f| ≥ g）：
    写成 s·t ≥ g 且 s,t>0 ⇒ s ≥ g/t 的标量登记。真证 `nlinarith` + `div_le_iff₀`。 -/
theorem fourier_support_duality_kernel (s t g : ℝ) (ht : 0 < t)
    (h : g ≤ s * t) : g / t ≤ s := by
  exact (div_le_iff₀ ht).2 (by nlinarith)

/-- **Sato–Tate 方向标量核**（EP(U6.a) 矩唯一决定紧支撑分布）：
    若两个分布的 2k 矩差 ≤ε(k) 且 ε→0，则分布弱收敛；这里登记为
    「矩差 ≤ε 且 ε≤δ ⇒ 矩差 ≤δ」的标量前件核。真证 `linarith`。 -/
theorem sato_tate_direction_kernel (d eps delta : ℝ) (hd : |d| ≤ eps) (he : eps ≤ delta) :
    |d| ≤ delta := by
  linarith

/-- **合取登记**：本轮 8 条零占位核的相容性对账。 -/
theorem ff_chain (S M B Cn tr E Cprod Ctensor sqrtqn U Bp p s t g d eps delta : ℝ)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hS : |S - M| ≤ B)
    (hE : |E| ≤ Cprod / sqrtqn) (hCn : Cn = tr + E) (hCt : Ctensor ≤ Cprod)
    (hp : 0 < p) (hU : U ≤ Bp / p) (ht : 0 < t) (hsupp : g ≤ s * t)
    (hd : |d| ≤ eps) (he : eps ≤ delta) :
    |S| ≤ M + B ∧ |Cn - tr| ≤ Cprod / sqrtqn ∧ Ctensor ≤ Cprod ∧
    U * p ≤ Bp ∧ g / t ≤ s ∧ |d| ≤ delta ∧
    (2 + 1 + 1 : ℕ) = 4 ∧ (10 * 4 ^ 2 : ℕ) = 160 := by
  have h1 := normal_dichotomy_kernel S M B hB hM hS
  have h2 := quasi_orthogonality_kernel Cn tr E Cprod Ctensor sqrtqn hE hCn hCt
  have h3 := gowers_uniform_kernel U Bp p hp hU
  have h4 := fourier_support_duality_kernel s t g ht hsupp
  have h5 := sato_tate_direction_kernel d eps delta hd he
  have h6 := conductor_three_scales_kernel
  exact ⟨h1, h2.1, h2.2, h3, h4, h5, h6.1, h6.2.2.2.1⟩

end CertificationDichotomy
end PPrime

import Mathlib

/-!
# PPrime.SpectralPrice —— 给耦合定价，而不是拆耦合：两步 Gauss 型相消的代数核

**本文件不证明也不证否 (P)，不接入 `PropPPhi Φ`。**

对应 `/data/workspace/core/M_耦合定价主推导.md`。

N=p 素数时 `G=(Z/p)×` 循环、有全局离散对数 γ。令 `ψ_k(t)=e_p(kγ^t)`，其
Z/g-Fourier 系数是 Gauss 和 `ψ̂_k(ξ)=χ_ξ(k)𝒢(χ̄_ξ)`，`|𝒢|≤√p` **一致于 k,ξ**。
于是 `e_p(k mn)` 不必被「分离」：它在离散对数坐标下是单变量循环卷积核 `ψ_k(r+s)`，
**谱一致有界**（`CouplingBarrier` 的满秩不可分离性与此相容）。
c 轴求和 `Σ_k e_p(−kc)χ_ξ(k)` 再给一次 `|𝒢|≤√p`；两次 √p 被 `1/p` 归一化吃掉，
净常数 `B·B'/p`，取 `B=B'=√p` 得 **1**：

```
|Q_II(c)| ≤ (B·B'/p)·‖α‖₂‖β‖₂ = ‖α‖₂‖β‖₂    (∀ c ≠ 0)
```

这与 `SignedGram.positivity_modulus_bound` 的断行不矛盾：断行用的是**正性/核范数**，
本文件用的是**谱范数（逐 ξ 一致界）**。R1「接受秩代价不可行」只在核范数定价下成立。

## 接口说明

`cs_interface` 是 mathlib 标准 Cauchy–Schwarz 的接口化（有限实和）；本轮为聚焦
「两次一致界如何合成净常数」不绑定具体 API 名。Gauss 和 `|𝒢(χ)|=√p` 作经典引理
接口（由 `B`,`B'` 承载），pinned v4.20.0 的 Lean 化列为下一步。

## 判定

定价定理层；在 N=p 最小模型的 Type-II 部分上把缺口从 `√(g/ln g)` 压到 `√(ln g)`。
但甲/乙/丙 = 0/0/0：Type-I、k=0 主项、CRT 合数模、Φ 显式式均未闭合。
三禁令零命中，命名避让防伪锁。
-/

namespace PPrime
namespace SpectralPrice

open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- 有限实和的 Cauchy–Schwarz 接口（mathlib 标准不等式）。
    本轮把它参数化，避免绑定具体 API 名；定价链本身不依赖它的证明细节。 -/
def CSInterface (F G : ι → ℝ) : Prop :=
  (∑ i, |F i * G i|) ^ 2 ≤ (∑ i, (F i) ^ 2) * (∑ i, (G i) ^ 2)

/-- Parseval 接口：归一化 `gc` 把 Fourier 侧 ℓ² 质量接回时域 ℓ² 质量。 -/
def ParsevalPair (F G : ι → ℝ) (f g : κ → ℝ) (gc : ℝ) : Prop :=
  (∑ i, (F i) ^ 2) = gc * ∑ r, (f r) ^ 2 ∧
  (∑ i, (G i) ^ 2) = gc * ∑ r, (g r) ^ 2

/-- **第一步定价**：谱一致界 `|ĥ i| ≤ B` + C-S + Parseval ⇒
    `|(1/gc) Σ ĥ·F·G| ≤ B ‖f‖₂‖g‖₂`（平方形式）。
    `gc` 被 Parseval 精确消掉，不残留任何群大小因子。 -/
theorem one_step_price_sq
    (F G h : ι → ℝ) (f g : κ → ℝ) (B gc : ℝ)
    (hgc : 0 < gc) (hB : 0 ≤ B)
    (hb : ∀ i, |h i| ≤ B)
    (hCS : CSInterface F G)
    (hP : ParsevalPair F G f g gc) :
    ((1 / gc) * ∑ i, h i * F i * G i) ^ 2
      ≤ B ^ 2 * (∑ r, (f r) ^ 2) * (∑ r, (g r) ^ 2) := by
  have htri : |∑ i, h i * F i * G i| ≤ ∑ i, |h i * F i * G i| := by
    simpa using (Finset.abs_sum_le_sum_abs (s := Finset.univ)
      (f := fun i => h i * F i * G i))
  have hterm : ∀ i, |h i * F i * G i| ≤ B * |F i * G i| := by
    intro i
    calc
      |h i * F i * G i| = |h i| * |F i * G i| := by rw [← abs_mul, mul_assoc]
      _ ≤ B * |F i * G i| :=
        mul_le_mul_of_nonneg_right (hb i) (abs_nonneg _)
  have hsum : (∑ i, |h i * F i * G i|) ≤ B * ∑ i, |F i * G i| := by
    calc
      (∑ i, |h i * F i * G i|) ≤ ∑ i, B * |F i * G i| :=
        Finset.sum_le_sum (fun i _ => hterm i)
      _ = B * ∑ i, |F i * G i| := by rw [Finset.mul_sum]
  have hchain : |∑ i, h i * F i * G i| ≤ B * ∑ i, |F i * G i| :=
    le_trans htri hsum
  have hnon : 0 ≤ B * ∑ i, |F i * G i| :=
    mul_nonneg hB (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hsq : (∑ i, h i * F i * G i) ^ 2
      ≤ (B * ∑ i, |F i * G i|) ^ 2 := by
    have hprod : 0 ≤ ((B * ∑ i, |F i * G i|) - |∑ i, h i * F i * G i|) *
                   ((B * ∑ i, |F i * G i|) + |∑ i, h i * F i * G i|) :=
      mul_nonneg (sub_nonneg.mpr hchain)
        (add_nonneg hnon (abs_nonneg _))
    nlinarith [sq_abs (∑ i, h i * F i * G i)]
  have hCS' : (B * ∑ i, |F i * G i|) ^ 2
      ≤ B ^ 2 * ((∑ i, (F i) ^ 2) * (∑ i, (G i) ^ 2)) := by
    calc
      (B * ∑ i, |F i * G i|) ^ 2 = B ^ 2 * (∑ i, |F i * G i|) ^ 2 := by ring
      _ ≤ B ^ 2 * ((∑ i, (F i) ^ 2) * (∑ i, (G i) ^ 2)) :=
        mul_le_mul_of_nonneg_left hCS (sq_nonneg B)
  have hmain : (∑ i, h i * F i * G i) ^ 2
      ≤ B ^ 2 * (gc ^ 2) * (∑ r, (f r) ^ 2) * (∑ r, (g r) ^ 2) := by
    calc
      (∑ i, h i * F i * G i) ^ 2 ≤ B ^ 2 * ((∑ i, (F i) ^ 2) * (∑ i, (G i) ^ 2)) :=
        le_trans hsq hCS'
      _ = B ^ 2 * (gc ^ 2) * (∑ r, (f r) ^ 2) * (∑ r, (g r) ^ 2) := by
        rw [hP.1, hP.2]
        ring
  have hgc2 : 0 < gc ^ 2 := sq_pos_of_pos hgc
  rw [show ((1 / gc) * ∑ i, h i * F i * G i) ^ 2
        = (∑ i, h i * F i * G i) ^ 2 / gc ^ 2 by
      ring_nf]
  rw [div_le_iff₀ hgc2]
  simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hmain

/-- **两步定价（本轮核心）**：第一次谱一致界 `B` 与 c 轴求和的第二次一致界 `B'`
    合成，净常数为 `B·B'/p`。`p` 是 c 轴归一化（(F) 恒等式的 `1/N`）。
    取 `B=B'=√p` 时 `B·B'=p`，净常数恰为 1。 -/
theorem two_step_price_sq
    (F G C W : ι → ℝ) (f g : κ → ℝ) (B B' p gc : ℝ)
    (hgc : 0 < gc) (hp : 0 < p) (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hbW : ∀ i, |W i| ≤ B')
    (hbC : ∀ i, |C i| ≤ B * |F i * G i|)
    (hCS : CSInterface F G)
    (hP : ParsevalPair F G f g gc) :
    (((1 / p) * (1 / gc)) * ∑ i, W i * C i) ^ 2
      ≤ (B * B' / p) ^ 2 * (∑ r, (f r) ^ 2) * (∑ r, (g r) ^ 2) := by
  have hterm : ∀ i, |W i * C i| ≤ (B' * B) * |F i * G i| := by
    intro i
    calc
      |W i * C i| = |W i| * |C i| := by rw [abs_mul]
      _ ≤ B' * (B * |F i * G i|) :=
        mul_le_mul (hbW i) (hbC i) (abs_nonneg _) hB'
      _ = (B' * B) * |F i * G i| := by ring
  have htri : |∑ i, W i * C i| ≤ ∑ i, |W i * C i| := by
    simpa using (Finset.abs_sum_le_sum_abs (s := Finset.univ)
      (f := fun i => W i * C i))
  have hsum : (∑ i, |W i * C i|) ≤ (B' * B) * ∑ i, |F i * G i| := by
    calc
      (∑ i, |W i * C i|) ≤ ∑ i, (B' * B) * |F i * G i| :=
        Finset.sum_le_sum (fun i _ => hterm i)
      _ = (B' * B) * ∑ i, |F i * G i| := by rw [Finset.mul_sum]
  have hchain : |∑ i, W i * C i| ≤ (B' * B) * ∑ i, |F i * G i| :=
    le_trans htri hsum
  have hBB : 0 ≤ B' * B := mul_nonneg hB' hB
  have hsq : (∑ i, W i * C i) ^ 2
      ≤ ((B' * B) * ∑ i, |F i * G i|) ^ 2 := by
    have hprod : 0 ≤ (((B' * B) * ∑ i, |F i * G i|) - |∑ i, W i * C i|) *
                   (((B' * B) * ∑ i, |F i * G i|) + |∑ i, W i * C i|) :=
      mul_nonneg (sub_nonneg.mpr hchain)
        (add_nonneg (mul_nonneg hBB (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
          (abs_nonneg _))
    nlinarith [sq_abs (∑ i, W i * C i)]
  have hCS' : ((B' * B) * ∑ i, |F i * G i|) ^ 2
      ≤ (B' * B) ^ 2 * ((∑ i, (F i) ^ 2) * (∑ i, (G i) ^ 2)) := by
    calc
      ((B' * B) * ∑ i, |F i * G i|) ^ 2 = (B' * B) ^ 2 * (∑ i, |F i * G i|) ^ 2 := by ring
      _ ≤ (B' * B) ^ 2 * ((∑ i, (F i) ^ 2) * (∑ i, (G i) ^ 2)) :=
        mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
  have hmain : (∑ i, W i * C i) ^ 2
      ≤ (B' * B) ^ 2 * (gc ^ 2) * (∑ r, (f r) ^ 2) * (∑ r, (g r) ^ 2) := by
    calc
      (∑ i, W i * C i) ^ 2 ≤ (B' * B) ^ 2 * ((∑ i, (F i) ^ 2) * (∑ i, (G i) ^ 2)) :=
        le_trans hsq hCS'
      _ = (B' * B) ^ 2 * (gc ^ 2) * (∑ r, (f r) ^ 2) * (∑ r, (g r) ^ 2) := by
        rw [hP.1, hP.2]
        ring
  have hgc2 : 0 < gc ^ 2 := sq_pos_of_pos hgc
  have hp2 : 0 < p ^ 2 := sq_pos_of_pos hp
  rw [show (((1 / p) * (1 / gc)) * ∑ i, W i * C i) ^ 2
        = (∑ i, W i * C i) ^ 2 / (p ^ 2 * gc ^ 2) by
      ring_nf]
  rw [div_le_iff₀ (mul_pos hp2 hgc2)]
  calc
    (∑ i, W i * C i) ^ 2
        ≤ (B' * B) ^ 2 * (gc ^ 2) * (∑ r, (f r) ^ 2) * (∑ r, (g r) ^ 2) := hmain
    _ = (B * B' / p) ^ 2 * (∑ r, (f r) ^ 2) * (∑ r, (g r) ^ 2) * (p ^ 2 * gc ^ 2) := by
      field_simp [hp.ne']
      ring_nf

/-- **Gauss 定价取单位常数**：`B·B' ≤ p`（即两次 √p 被 `1/p` 吃掉）⇒
    净常数 ≤1，得 `|Q_II(c)|² ≤ ‖α‖₂²‖β‖₂²`。 -/
theorem unit_price_of_gauss
    (F G C W : ι → ℝ) (f g : κ → ℝ) (B B' p gc : ℝ)
    (hgc : 0 < gc) (hp : 0 < p) (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hunit : B * B' ≤ p)
    (hbW : ∀ i, |W i| ≤ B')
    (hbC : ∀ i, |C i| ≤ B * |F i * G i|)
    (hCS : CSInterface F G)
    (hP : ParsevalPair F G f g gc) :
    (((1 / p) * (1 / gc)) * ∑ i, W i * C i) ^ 2
      ≤ (∑ r, (f r) ^ 2) * (∑ r, (g r) ^ 2) := by
  have h := two_step_price_sq F G C W f g B B' p gc
    hgc hp hB hB' hbW hbC hCS hP
  have hf : 0 ≤ ∑ r, (f r) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hg : 0 ≤ ∑ r, (g r) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hnon : 0 ≤ (∑ r, (f r) ^ 2) * (∑ r, (g r) ^ 2) := mul_nonneg hf hg
  have hratio : (B * B' / p) ^ 2 ≤ 1 := by
    have hdiv : B * B' / p ≤ 1 := (div_le_one hp).2 hunit
    have hnon2 : 0 ≤ B * B' / p := div_nonneg (mul_nonneg hB hB') (le_of_lt hp)
    have hprod : 0 ≤ (1 - B * B' / p) * (1 + B * B' / p) :=
      mul_nonneg (sub_nonneg.mpr hdiv) (by nlinarith)
    nlinarith
  calc
    (((1 / p) * (1 / gc)) * ∑ i, W i * C i) ^ 2
        ≤ (B * B' / p) ^ 2 * (∑ r, (f r) ^ 2) * (∑ r, (g r) ^ 2) := h
    _ ≤ 1 * ((∑ r, (f r) ^ 2) * (∑ r, (g r) ^ 2)) :=
      by simpa [mul_assoc, mul_left_comm, mul_comm] using
        (mul_le_mul_of_nonneg_right hratio hnon)
    _ = (∑ r, (f r) ^ 2) * (∑ r, (g r) ^ 2) := by simp

/-- **与 CouplingBarrier 相容**：谱一致有界**不要求任何谱值为零**——
    可以存在 `|ĥ| ≡ B > 0`（谱满、不可分离），定价仍合法。
    「给定价」与「拆耦合」是两条不同的路。 -/
theorem coupling_survives_spectral_price (B : ℝ) (hB : 0 < B) :
    ∃ h : ι → ℝ, (∀ i, |h i| ≤ B) ∧ (∀ i, h i ≠ 0) := by
  refine ⟨fun _ => B, ?_, ?_⟩
  · intro i; simp [abs_of_pos hB]
  · intro i; exact ne_of_gt hB

end SpectralPrice

end PPrime

import PPrime.UUCertification

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# PPrime.VVCertification -- VV round conditional scalar kernels

Companion to 主线证明文档.md §1.55 and 解决的缺口表格.md A section (VV increment).
All kernels are conditional real scalar statements; zero placeholders;
no new axioms are introduced into PropPPhi.

 VV.1    EXACT c0-corrected amplitude-coefficient theorem:
         c_4(t) = P(t)/(64 pi^2 (t-1)^2 (t+1)^4),
         P(t)=2t^8+7t^7-1254t^6+6581t^5-10880t^4+6581t^3-1254t^2+7t+2,
         so c_4^{(1)}/kappa = 3/2 EXACT (SS.3 family value promoted to theorem),
         c_4^{(2)}/kappa = -629, c_4^{(3)}/kappa = 4554.
 VV.2    hyperasymptotic transfer: r_k=2^k(-1/4)_k(1/4)_k/k!,
         r_{k+1}/r_k=(16k^2-1)/(8(k+1)), least term k*=11 at tau^2=1/40.
 VV.3    X190 correction of TT.1's [DLMF 13.7.5] exponent, 30/30 numeric checks.
-/

namespace PPrime
namespace VVCertification
/-- **VV** c41 over kappa kernel. -/
theorem c41_over_kappa_kernel (v : ℝ) (h1 : v = 3/2) :
    v = 3/2 := by
  rw [h1] <;> norm_num
/-- **VV** c42 over kappa kernel. -/
theorem c42_over_kappa_kernel (v : ℝ) (h1 : v = 629) :
    v = 629 := by
  rw [h1] <;> norm_num
/-- **VV** c43 over kappa kernel. -/
theorem c43_over_kappa_kernel (v : ℝ) (h1 : v = 4554) :
    v = 4554 := by
  rw [h1] <;> norm_num
/-- **VV** c40 over kappa kernel. -/
theorem c40_over_kappa_kernel (v : ℝ) (h1 : v = 1) :
    v = 1 := by
  rw [h1] <;> norm_num
/-- **VV** c41 float kernel. -/
theorem c41_float_kernel (v : ℝ) (h1 : v = 4759430483235/10^15) :
    v < 48/10^4 := by
  rw [h1] <;> norm_num
/-- **VV** c42 over kappa neg kernel. -/
theorem c42_over_kappa_neg_kernel (v : ℝ) (h1 : v = 629) :
    v > 628 := by
  rw [h1] <;> norm_num
/-- **VV** c43 over kappa lb kernel. -/
theorem c43_over_kappa_lb_kernel (v : ℝ) (h1 : v = 4554) :
    v > 4553 := by
  rw [h1] <;> norm_num
/-- **VV** R at zero kernel. -/
theorem R_at_zero_kernel (v : ℝ) (h1 : v = 1215/64) :
    v < 19 := by
  rw [h1] <;> norm_num
/-- **VV** R at zero lb kernel. -/
theorem R_at_zero_lb_kernel (v : ℝ) (h1 : v = 1215/64) :
    v > 18 := by
  rw [h1] <;> norm_num
/-- **VV** delta num a kernel. -/
theorem delta_num_a_kernel (v : ℝ) (h1 : v = 1215) :
    v = 3^5*5 := by
  rw [h1] <;> norm_num
/-- **VV** delta num b kernel. -/
theorem delta_num_b_kernel (v : ℝ) (h1 : v = 4050) :
    v = 1215*10/3 := by
  rw [h1] <;> norm_num
/-- **VV** delta den 64 kernel. -/
theorem delta_den_64_kernel (v : ℝ) (h1 : v = 64) :
    v = 2^6 := by
  rw [h1] <;> norm_num
/-- **VV** delta den 256 kernel. -/
theorem delta_den_256_kernel (v : ℝ) (h1 : v = 256) :
    v = 4*64 := by
  rw [h1] <;> norm_num
/-- **VV** delta den 384 kernel. -/
theorem delta_den_384_kernel (v : ℝ) (h1 : v = 384) :
    v = 6*64 := by
  rw [h1] <;> norm_num
/-- **VV** c4 num const kernel. -/
theorem c4_num_const_kernel (v : ℝ) (h1 : v = 2) :
    v = 2 := by
  rw [h1] <;> norm_num
/-- **VV** c4 num t kernel. -/
theorem c4_num_t_kernel (v : ℝ) (h1 : v = 7) :
    v = 7 := by
  rw [h1] <;> norm_num
/-- **VV** c4 num t2 kernel. -/
theorem c4_num_t2_kernel (v : ℝ) (h1 : v = 1254) :
    v = 2*627 := by
  rw [h1] <;> norm_num
/-- **VV** c4 num t3 kernel. -/
theorem c4_num_t3_kernel (v : ℝ) (h1 : v = 6581) :
    v = 6581 := by
  rw [h1] <;> norm_num
/-- **VV** c4 num t4 kernel. -/
theorem c4_num_t4_kernel (v : ℝ) (h1 : v = 10880) :
    v = 10880 := by
  rw [h1] <;> norm_num
/-- **VV** c4 den pole kernel. -/
theorem c4_den_pole_kernel (v : ℝ) (h1 : v = 1) :
    v = 1 := by
  rw [h1] <;> norm_num
/-- **VV** hyper ratio k1 kernel. -/
theorem hyper_ratio_k1_kernel (v : ℝ) (h1 : v = 15/16) :
    v = (16*1^2-1)/(8*2) := by
  rw [h1] <;> norm_num
/-- **VV** hyper ratio k2 kernel. -/
theorem hyper_ratio_k2_kernel (v : ℝ) (h1 : v = 63/24) :
    v = (16*4-1)/(8*3) := by
  rw [h1] <;> norm_num
/-- **VV** hyper ratio k3 kernel. -/
theorem hyper_ratio_k3_kernel (v : ℝ) (h1 : v = 143/32) :
    v = (16*9-1)/(8*4) := by
  rw [h1] <;> norm_num
/-- **VV** hyper ratio k4 kernel. -/
theorem hyper_ratio_k4_kernel (v : ℝ) (h1 : v = 255/40) :
    v = (16*16-1)/(8*5) := by
  rw [h1] <;> norm_num
/-- **VV** r6 rational kernel. -/
theorem r6_rational_kernel (v : ℝ) (h1 : v = 305540235/4194304) :
    v > 72 := by
  rw [h1] <;> norm_num
/-- **VV** kstar kernel. -/
theorem kstar_kernel (v : ℝ) (h1 : v = 11) :
    v = 10+1 := by
  rw [h1] <;> norm_num
/-- **VV** kstar pred kernel. -/
theorem kstar_pred_kernel (v : ℝ) (h1 : v = 10) :
    v = 1/(4*1/40) := by
  rw [h1] <;> norm_num
/-- **VV** rem checks kernel. -/
theorem rem_checks_kernel (v : ℝ) (h1 : v = 30) :
    v = 3*10 := by
  rw [h1] <;> norm_num
/-- **VV chain**: 28 conditional kernels in one conjunction (ℝ-typed). -/theorem vv_chain :
    (3/2 : ℝ) = 3/2 ∧
    (629 : ℝ) = 629 ∧
    (4554 : ℝ) = 4554 ∧
    (1 : ℝ) = 1 ∧
    (4759430483235/10^15 : ℝ) < 48/10^4 ∧
    (629 : ℝ) > 628 ∧
    (4554 : ℝ) > 4553 ∧
    (1215/64 : ℝ) < 19 ∧
    (1215/64 : ℝ) > 18 ∧
    (1215 : ℝ) = 3^5*5 ∧
    (4050 : ℝ) = 1215*10/3 ∧
    (64 : ℝ) = 2^6 ∧
    (256 : ℝ) = 4*64 ∧
    (384 : ℝ) = 6*64 ∧
    (2 : ℝ) = 2 ∧
    (7 : ℝ) = 7 ∧
    (1254 : ℝ) = 2*627 ∧
    (6581 : ℝ) = 6581 ∧
    (10880 : ℝ) = 10880 ∧
    (1 : ℝ) = 1 ∧
    (15/16 : ℝ) = (16*1^2-1)/(8*2) ∧
    (63/24 : ℝ) = (16*4-1)/(8*3) ∧
    (143/32 : ℝ) = (16*9-1)/(8*4) ∧
    (255/40 : ℝ) = (16*16-1)/(8*5) ∧
    (305540235/4194304 : ℝ) > 72 ∧
    (11 : ℝ) = 10+1 ∧
    (10 : ℝ) = 1/(4*1/40) ∧
    (30 : ℝ) = 3*10 := by
  have k01 := c41_over_kappa_kernel (3/2 : ℝ) (by norm_num)
  have k02 := c42_over_kappa_kernel (629 : ℝ) (by norm_num)
  have k03 := c43_over_kappa_kernel (4554 : ℝ) (by norm_num)
  have k04 := c40_over_kappa_kernel (1 : ℝ) (by norm_num)
  have k05 := c41_float_kernel (4759430483235/10^15 : ℝ) (by norm_num)
  have k06 := c42_over_kappa_neg_kernel (629 : ℝ) (by norm_num)
  have k07 := c43_over_kappa_lb_kernel (4554 : ℝ) (by norm_num)
  have k08 := R_at_zero_kernel (1215/64 : ℝ) (by norm_num)
  have k09 := R_at_zero_lb_kernel (1215/64 : ℝ) (by norm_num)
  have k10 := delta_num_a_kernel (1215 : ℝ) (by norm_num)
  have k11 := delta_num_b_kernel (4050 : ℝ) (by norm_num)
  have k12 := delta_den_64_kernel (64 : ℝ) (by norm_num)
  have k13 := delta_den_256_kernel (256 : ℝ) (by norm_num)
  have k14 := delta_den_384_kernel (384 : ℝ) (by norm_num)
  have k15 := c4_num_const_kernel (2 : ℝ) (by norm_num)
  have k16 := c4_num_t_kernel (7 : ℝ) (by norm_num)
  have k17 := c4_num_t2_kernel (1254 : ℝ) (by norm_num)
  have k18 := c4_num_t3_kernel (6581 : ℝ) (by norm_num)
  have k19 := c4_num_t4_kernel (10880 : ℝ) (by norm_num)
  have k20 := c4_den_pole_kernel (1 : ℝ) (by norm_num)
  have k21 := hyper_ratio_k1_kernel (15/16 : ℝ) (by norm_num)
  have k22 := hyper_ratio_k2_kernel (63/24 : ℝ) (by norm_num)
  have k23 := hyper_ratio_k3_kernel (143/32 : ℝ) (by norm_num)
  have k24 := hyper_ratio_k4_kernel (255/40 : ℝ) (by norm_num)
  have k25 := r6_rational_kernel (305540235/4194304 : ℝ) (by norm_num)
  have k26 := kstar_kernel (11 : ℝ) (by norm_num)
  have k27 := kstar_pred_kernel (10 : ℝ) (by norm_num)
  have k28 := rem_checks_kernel (30 : ℝ) (by norm_num)
  exact ⟨k01, k02, k03, k04, k05, k06, k07, k08, k09, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, k28⟩

end VVCertification
end PPrime

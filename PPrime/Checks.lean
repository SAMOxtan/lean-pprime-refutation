import PPrime.PhaseGate
import PPrime.FourierEquiv
import PPrime.Permutation

/-! # PPrime.Checks —— 验收输出
`lake env lean PPrime/Checks.lean` 输出进入 CI 日志；`#print axioms` 只显示
Mathlib 标准公理则各定理无自定义公理。零占位证明 / 零自定义公理由 workflow 独立 grep。 -/

#print axioms PPrime.conv_delta
#print axioms PPrime.conv_delta_norm
#print axioms PPrime.l2_delta
#print axioms PPrime.gamma_gt_one_of_pow
#print axioms PPrime.gap_eq_gamma
#print axioms PPrime.not_PropP'
#print axioms PPrime.pprime_implies_P
#print axioms PPrime.pprime_implies_instance
#print axioms PPrime.delta_tightness
#print axioms PPrime.refutation_is_about_Pprime_only
#print axioms PPrime.phaseInvariant_l2
#print axioms PPrime.phaseInvariant_flat_pair
#print axioms PPrime.conv_ones_eq_card
#print axioms PPrime.l2_ones
#print axioms PPrime.bucket_id
#print axioms PPrime.sqrt_lt_of_sq_lt
#print axioms PPrime.sq_lt_of_sqrt_lt
#print axioms PPrime.const_chain_iff
#print axioms PPrime.const_chain_suffices
#print axioms PPrime.bound_scale_iff
#print axioms PPrime.dft_sq_eq_conv
#print axioms PPrime.freq_bound_iff_time_bound
#print axioms PPrime.sum_norm_sq_sigma
#print axioms PPrime.conv_le_l2_sq
#print axioms PPrime.gapP_le_one

import PPrime.PhaseGate

/-! # PPrime.Checks —— 验收输出

`lake env lean PPrime/Checks.lean` 的输出进入 CI 日志：
若 `#print axioms` 只显示 Mathlib 标准公理（propext / Classical.choice / Quot.sound），
则各定理不依赖任何自定义公理。零占位证明 / 零自定义公理由 workflow 的 grep 步独立检查。
-/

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

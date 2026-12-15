import PPrime.Refutation

/-! # PPrime.Checks —— 验收输出

`lake env lean PPrime/Checks.lean` 的输出进入 CI 日志：
若 `#print axioms` 只显示 Mathlib 标准公理（propext / Classical.choice / Quot.sound），
则主定理不依赖任何自定义公理。零 sorry / 零 axiom 由 workflow 的 grep 步独立检查。
-/

#print axioms PPrime.conv_delta
#print axioms PPrime.conv_delta_norm
#print axioms PPrime.l2_delta
#print axioms PPrime.gamma_gt_one_of_pow
#print axioms PPrime.gap_eq_gamma
#print axioms PPrime.not_PropP'

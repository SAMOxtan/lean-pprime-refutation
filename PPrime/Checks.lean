import PPrime.InstanceRefutation
import PPrime.PhaseGate
import PPrime.OrbitSplit
import PPrime.Energy4
import PPrime.OffdiagMean
import PPrime.FourierIdentity
import PPrime.PhaseRigid
import PPrime.Alpoge41
import PPrime.GroupU
import PPrime.FourierEquiv
import PPrime.Permutation
import PPrime.ATGDec14
import PPrime.EquivBridge
import PPrime.FourierSquareReading
import PPrime.AddCharDecomp
import PPrime.CouplingBarrier
import PPrime.SparkGate
import PPrime.FiberGate
import PPrime.Compensator
import PPrime.Interpolation
import PPrime.StructureLift
import PPrime.TraceFormula
import PPrime.HeterogeneousReadout
import PPrime.BilinearLock
import PPrime.BilinearSide
import PPrime.DCFloor
import PPrime.MovingEndpoint
import PPrime.BridgeGate
import PPrime.CoreReduction
import PPrime.CoreAttack
import PPrime.WeakInput
import PPrime.Connection
import PPrime.InstanceBridge
import PPrime.ChebWindow
import PPrime.SignedGram
import PPrime.MinorantBridge
import PPrime.SpectralPrice
import PPrime.CharOrthogonality
import PPrime.PhaseSum
import PPrime.IntermediateBridge
import PPrime.MomentOrder
import PPrime.CorrelationFourth
import PPrime.WeilPointGate
import PPrime.InverseSpectrum
import PPrime.ResolventSplit
import PPrime.ModulatedModel
import PPrime.ExplicitFormula
import PPrime.ZeroResonance
import PPrime.ATGMoment
import PPrime.AFDFailure
import PPrime.ReadyTheoremGate
import PPrime.VaughanSplit
import PPrime.KloostermanSpectrum
import PPrime.SpectralInvolution
import PPrime.CAxisFourier
import PPrime.MomentClosure
import PPrime.CertificationBoundary
import PPrime.SparseConvolution
import PPrime.CumulantAudit
import PPrime.CumulantPath
import PPrime.ClusterGate
import PPrime.FubiniGate
import PPrime.ExplicitThreshold
import PPrime.ExplicitChain
import PPrime.DeltaBernstein
import PPrime.HigherCorrelation
import PPrime.SpitzerUniformity
import PPrime.SupportTransfer
import PPrime.ExactVarianceKernel
import PPrime.ExplicitCoordinate
import PPrime.PowerStructure
import PPrime.EndpointCalibration
import PPrime.FullConditionalChain
import PPrime.PaperPrecision
import PPrime.SpectralFixedPoint
import PPrime.FixedPointElimination
import PPrime.KloostermanSheafCalibration
import PPrime.CatalanMoments
import PPrime.ExactMomentBound
import PPrime.InstanceFront
import PPrime.InstanceLogic
import PPrime.InstanceExplicit
import PPrime.ClosedFormMain
import PPrime.ExplicitRemainder
import PPrime.EnergyDecomposition
import PPrime.NConsistency
import PPrime.CertificationDichotomy
import PPrime.ExplicitFormulaBridge
import PPrime.NewtonHilbertBridge
import PPrime.HistoricalClosure
import PPrime.MasterClosure
import PPrime.ExactRecalibration
import PPrime.FLCertification
import PPrime.FMCertification
import PPrime.FNCertification
import PPrime.FOCertification
import PPrime.FPCertification
import PPrime.FQCertification
import PPrime.FRCertification
import PPrime.FSCertification
import PPrime.FTCertification
import PPrime.FUCertification
import PPrime.FVCertification
import PPrime.FWCertification
import PPrime.FXCertification
import PPrime.FYCertification
import PPrime.FZCertification
import PPrime.GACertification
import PPrime.GBCertification
import PPrime.GCCertification
import PPrime.GDCertification
import PPrime.GECertification
import PPrime.GFCertification
import PPrime.GGCertification
import PPrime.HHCertification
import PPrime.IICertification
import PPrime.JJCertification
import PPrime.KKCertification
import PPrime.LLCertification
import PPrime.MMCertification
import PPrime.NNCertification
import PPrime.OOCertification
import PPrime.PPCertification
import PPrime.QQCertification
import PPrime.RRCertification
import PPrime.SSCertification
import PPrime.TTCertification
import PPrime.UUCertification
import PPrime.VVCertification
import PPrime.WWCertification
import PPrime.XXCertification
import PPrime.YYCertification
import PPrime.ZZCertification
import PPrime.AAACertification
import PPrime.BBBCertification
import PPrime.CCCCertification
import PPrime.EEECertification
import PPrime.FFFCertification
import PPrime.GGGCertification
import PPrime.HHHCertification
import PPrime.IIICertification
import PPrime.JJJCertification
import PPrime.KKKCertification
import PPrime.LLLCertification
import PPrime.MMMCertification
import PPrime.NNNCertification
import PPrime.OOOCertification
import PPrime.PPPCertification
import PPrime.QQQCertification
import PPrime.RRRCertification
import PPrime.SSSCertification
import PPrime.TTTCertification
import PPrime.UUUCertification
import PPrime.VVVCertification
import PPrime.WWWCertification
import PPrime.UnconditionalAttack
import PPrime.GrowthKernel
import PPrime.FinalKernel
import PPrime.AAAAKernel
import PPrime.MMCertification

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
#print axioms PPrime.sigma_fixed_iff
#print axioms PPrime.mem_freePart_iff
#print axioms PPrime.sigma_maps_freePart
#print axioms PPrime.conv_orbit_split
#print axioms PPrime.orbit_one_inv
#print axioms PPrime.conv_orbit_bound
#print axioms PPrime.orbit_bound_le_cs
#print axioms PPrime.orbit_pair_re
#print axioms PPrime.energy4_offdiag_decomp
#print axioms PPrime.offdiag_le
#print axioms PPrime.offdiag_le_of_S4a
#print axioms PPrime.sum_conv_all
#print axioms PPrime.conv_one_le_l2_I
#print axioms PPrime.sum_offdiag_eq
#print axioms PPrime.a1_a2_narrow
#print axioms PPrime.a1_a2_contradicts_lower
#print axioms PPrime.sum_convolution_char_eq_sq
#print axioms PPrime.PhaseRigid.phase_pair_eq
#print axioms PPrime.PhaseRigid.phase_conj_abs
#print axioms PPrime.PhaseRigid.phase_conj_unit
#print axioms PPrime.PhaseRigid.chain4_trivial_bound
#print axioms PPrime.Alpoge41.supp_phase_invariant
#print axioms PPrime.Alpoge41.suppCard_phase_invariant
#print axioms PPrime.Alpoge41.conv_phase_response
#print axioms PPrime.Alpoge41.conv_phase_response_hom
#print axioms PPrime.Alpoge41.conv_phase_abs_invariant
#print axioms PPrime.GroupU.sum_inv
#print axioms PPrime.GroupU.sum_inv_mul
#print axioms PPrime.GroupU.estar_three_term
#print axioms PPrime.GroupU.estar_orthogonal
#print axioms PPrime.GroupU.estar_self_pair
#print axioms PPrime.beta_phase_invariant
#print axioms PPrime.sum_norm_mul_unit
#print axioms PPrime.atg_phase_blind
#print axioms PPrime.atg_cannot_separate
#print axioms PPrime.crossTerm_eq_three_term
#print axioms PPrime.crossTerm_eq_spec
#print axioms PPrime.a4star_iff_spec
#print axioms PPrime.full_change_of_var_eq_reflForm
#print axioms PPrime.Xr_univ_eq_Qr
#print axioms PPrime.reflFormC_phase
#print axioms PPrime.conv_phase
#print axioms PPrime.bridge_cannot_separate

#print axioms PPrime.hat_inv_eq
#print axioms PPrime.hat_inv_eq_neg
#print axioms PPrime.absSq_eq_hatSq_of_invariant
#print axioms PPrime.hatSq_eq_absSq_iff_hat_zero
#print axioms PPrime.sum_char_eq_card_or_zero
#print axioms PPrime.sum_char_conj_mul_char_eq
#print axioms PPrime.addChar_decomp_F
#print axioms PPrime.norm_addChar_decomp_F
#print axioms PPrime.B0_eq_total_sq
#print axioms PPrime.hat_trivial_eq_total
#print axioms PPrime.norm_gap_factor
#print axioms PPrime.trivial_completion_bound

#print axioms PPrime.psi_zero
#print axioms PPrime.psi_mul_neg
#print axioms PPrime.psi_conj
#print axioms PPrime.coupling_survives_mixed_diff
#print axioms PPrime.coupling_nontrivial

#print axioms PPrime.convR_nonneg
#print axioms PPrime.convR_abs_eq
#print axioms PPrime.single_side_no_gain
#print axioms PPrime.balance_poly
#print axioms PPrime.balance_eq_of_sq

#print axioms PPrime.sum_fiberPart

#print axioms PPrime.residual_eq_other_fibers

#print axioms PPrime.sum_le_card_mul_bound

#print axioms PPrime.quad_roots_le_two

-- 本轮：参数/式子构造的四组机器化判据（不证明也不证否 (P)）
#print axioms PPrime.Compensator.gap_formula
#print axioms PPrime.Compensator.gap_homogeneous_scale
#print axioms PPrime.Compensator.unitary_compensator_no_gain
#print axioms PPrime.Interpolation.rho_theta_indep
#print axioms PPrime.Interpolation.absorb_gap_invariant
#print axioms PPrime.Interpolation.theta_star_lt_one_is_relaxation
#print axioms PPrime.StructureLift.phaseBlind_cannot_resolve_NF1
#print axioms PPrime.StructureLift.gap_homogeneous_scale
#print axioms PPrime.PGL2Trace.oneStepDeath_classAverage
#print axioms PPrime.PGL2Trace.a1_iff_localized_when_classFunction

-- 本轮：G1 异次读出 + G2 双线性一侧封锁（不证明也不证否 (P)）
#print axioms PPrime.HeterogeneousReadout.rho_closed_form
#print axioms PPrime.HeterogeneousReadout.rho_homogeneous_degenerate
#print axioms PPrime.HeterogeneousReadout.rho_homogeneous_value
#print axioms PPrime.HeterogeneousReadout.rho_mul_factor
#print axioms PPrime.HeterogeneousReadout.lambdaSelection_cyclic
#print axioms PPrime.BilinearLock.sum_le_bound_mul_sum_abs
#print axioms PPrime.BilinearLock.esFinite_bound
#print axioms PPrime.BilinearLock.oneside_lock
#print axioms PPrime.BilinearLock.two_sided_vs_budget
#print axioms PPrime.BilinearSide.l1_conservation
#print axioms PPrime.BilinearSide.const_signed_readout_eq

-- 直流地板：总质量守恒 / 非对角平均值下界 / 中心化恒等式（不证明也不证否 (P)）
#print axioms PPrime.DCFloor.sum_shift
#print axioms PPrime.DCFloor.sum_convR_all
#print axioms PPrime.DCFloor.convR_one_le_energy
#print axioms PPrime.DCFloor.sum_offdiag_eq
#print axioms PPrime.DCFloor.exists_offdiag_ge_mean
#print axioms PPrime.DCFloor.necessary_of_uniform_bound
#print axioms PPrime.DCFloor.necessary_of_a1_shape
#print axioms PPrime.DCFloor.dc_term_eq_mean
#print axioms PPrime.DCFloor.centered_mass_eq_zero
#print axioms PPrime.DCFloor.centered_conv_eq
#print axioms PPrime.DCFloor.centered_sum_eq_zero
#print axioms PPrime.DCFloor.dcFloor_contradicts_lower
#print axioms PPrime.DCFloor.abs_mass_le_sqrt_necessary

-- 移动端点量词接口（Huang–Li moving-cut 修补的无条件内核，不证明也不证否 (P)）
#print axioms PPrime.MovingEndpoint.pointwise_decomp
#print axioms PPrime.MovingEndpoint.sum_partial_eq_total_sub_tail
#print axioms PPrime.MovingEndpoint.trunc_all_eq_total
#print axioms PPrime.MovingEndpoint.uniform_endpoint_control
#print axioms PPrime.MovingEndpoint.endpoint_only_not_enough

-- 两篇 12/14 论文的搭桥接口层（半总质量守恒 / 记录增量代价，不证明也不证否 (P)）
#print axioms PPrime.BridgeGate.half_mass_no_overflow
#print axioms PPrime.BridgeGate.half_mass_le_complement
#print axioms PPrime.BridgeGate.increment_nonneg
#print axioms PPrime.BridgeGate.increment_deviation_le
#print axioms PPrime.BridgeGate.increment_eq_zero_of_cost_zero

-- 核心归约：hLower 压缩到参与率门槛（必要条件层/显式前提型，不接入 PropPPhi）
#print axioms PPrime.CoreReduction.energy_le_bound_mul_mass
#print axioms PPrime.CoreReduction.hLower_iff_participation_gt
#print axioms PPrime.CoreReduction.participation_ge_mass_div_bound
#print axioms PPrime.CoreReduction.hLower_of_weak_input
#print axioms PPrime.CoreReduction.weak_input_contradicts
#print axioms PPrime.CoreAttack.D4_eq
#print axioms PPrime.CoreAttack.exists_linf_sq_ge_mean

-- 弱算术输入：hE 升定理级 + WAP 缺口接口（显式前提型，不接入实例形态）
#print axioms PPrime.WeakInput.lambdaPhi_le
#print axioms PPrime.WeakInput.hE_of_lambdaPhi_bound
#print axioms PPrime.WeakInput.participation_ge_of_bound
#print axioms PPrime.WeakInput.hthr_of_relax
#print axioms PPrime.WeakInput.hLower_of_WAP
#print axioms PPrime.WeakInput.WAP_contradicts

-- 连接接口实化：ΛΦ 按同余类汇总在 (ZMod N)ˣ 上写实（消 a_eq_lambdaPhi 假设）
#print axioms PPrime.Connection.mem_windowFinset
#print axioms PPrime.Connection.window_injective
#print axioms PPrime.Connection.weightA_eq_sum_filter
#print axioms PPrime.Connection.weightA_term_eq_alphaHat_term
#print axioms PPrime.Connection.weight_index_card_le_one
#print axioms PPrime.Connection.weightA_eq_single
#print axioms PPrime.Connection.weightA_nonneg
#print axioms PPrime.Connection.weightA_le

-- 实例化闭环：Connection 定理级权真正接入 WAP_contradicts
#print axioms PPrime.InstanceBridge.WAP_contradicts_weightA
#print axioms PPrime.InstanceBridge.weightA_hE

-- hCross 构造骨架：中心二项式路第一步 + 合成链
#print axioms PPrime.ChebWindow.four_pow_log_lower
#print axioms PPrime.ChebWindow.window_mass_lower_of_binom
#print axioms PPrime.ChebWindow.mass_lower_of_window
#print axioms PPrime.ChebWindow.hCross_of_dominance
#print axioms PPrime.ChebWindow.hCross_of_chain
#print axioms PPrime.ChebWindow.hCross_of_mass_lower

-- 带符号 Gram 交叉项接口：极化恒等式 / 正性断行 / 相位敏感性 / 参与率缺口
#print axioms PPrime.SignedGram.gram_identity
#print axioms PPrime.SignedGram.pp_twistI
#print axioms PPrime.SignedGram.pd_twistI
#print axioms PPrime.SignedGram.positivity_modulus_bound
#print axioms PPrime.SignedGram.crossTerm_phase_sensitive
#print axioms PPrime.SignedGram.orbitCross_eq_pd
#print axioms PPrime.SignedGram.orbitCross_neg
#print axioms PPrime.SignedGram.sqNorm_neg
#print axioms PPrime.SignedGram.orbitCross_phase_sensitive
#print axioms PPrime.SignedGram.participation_gap

-- 两步谱定价（N=p 最小模型：给耦合定价而非拆耦合）
#print axioms PPrime.SpectralPrice.one_step_price_sq
#print axioms PPrime.SpectralPrice.two_step_price_sq
#print axioms PPrime.SpectralPrice.unit_price_of_gauss
#print axioms PPrime.SpectralPrice.coupling_survives_spectral_price

-- 承重真证明：乘法/加性特征正交性、Gauss 和对偶与换元核
#print axioms PPrime.CharOrthogonality.mulChar_sum_eq_zero
#print axioms PPrime.CharOrthogonality.additive_orthogonality
#print axioms PPrime.CharOrthogonality.additive_orthogonality_ne_zero
#print axioms PPrime.CharOrthogonality.sum_ne_zero_eq_neg_one
#print axioms PPrime.CharOrthogonality.psi_neg_eq_inv
#print axioms PPrime.CharOrthogonality.gauss_product_expand
#print axioms PPrime.CharOrthogonality.pairEquiv_phase

-- 相位和归约：参与率、A1必要条件、平坦谱归约、预算闭合、全局扭转
#print axioms PPrime.PhaseSum.decomp_sq_sum
#print axioms PPrime.PhaseSum.participation_lower
#print axioms PPrime.PhaseSum.a1_implies_spectrum
#print axioms PPrime.PhaseSum.flat_spectrum_reduce
#print axioms PPrime.PhaseSum.reduce_to_budget
#print axioms PPrime.PhaseSum.global_twist_sq

-- 中间过程补全：Fubini/展开桥/系数界/两值谱定价/量词封路/Λ(p)矩→sup
#print axioms PPrime.IntermediateBridge.fubini_weight
#print axioms PPrime.IntermediateBridge.expand_bridge
#print axioms PPrime.IntermediateBridge.expand_bridge_dual
#print axioms PPrime.IntermediateBridge.coeff_bound_of_fluctuation
#print axioms PPrime.IntermediateBridge.two_valued_gap
#print axioms PPrime.IntermediateBridge.parseval_cannot_exclude_spike
#print axioms PPrime.IntermediateBridge.lambda_moment_implies_sup

-- 矩阶定价：4阶不足、k≈ln g才是靶子、矩→逐点、k=1量词封路
#print axioms PPrime.MomentOrder.even_pow_nonneg
#print axioms PPrime.MomentOrder.moment_point_bound
#print axioms PPrime.MomentOrder.factor_moment
#print axioms PPrime.MomentOrder.moment_order_price
#print axioms PPrime.MomentOrder.fourth_moment_insufficient
#print axioms PPrime.MomentOrder.moment_closes_target
#print axioms PPrime.MomentOrder.k1_parseval_no_spike

-- T4(â²) 算术展开：四重Fubini/正交反演/Parseval/精确恒等式/参与率/止损/受控于sup
#print axioms PPrime.CorrelationFourth.fubini_four
#print axioms PPrime.CorrelationFourth.proj_of_ortho
#print axioms PPrime.CorrelationFourth.u_norm_of_Q
#print axioms PPrime.CorrelationFourth.T4_eq_g3_moment4
#print axioms PPrime.CorrelationFourth.ip_upper
#print axioms PPrime.CorrelationFourth.spike_of_ip_one
#print axioms PPrime.CorrelationFourth.T4_bounded_by_sup

-- 点态Weil界→全阶矩→靶子；AB1正交消元核；平坦谱A1归约
#print axioms PPrime.WeilPointGate.weil_identity_double_sum
#print axioms PPrime.WeilPointGate.weil_point_implies_all_moments
#print axioms PPrime.WeilPointGate.weil_moment_is_subgaussian
#print axioms PPrime.WeilPointGate.weil_point_closes_target
#print axioms PPrime.WeilPointGate.flat_spectrum_A1_reduction

-- 逆谱权：Fourier配对/(AF4)卷积恒等式/平坦谱退化/(AF6)能量平凡界
#print axioms PPrime.InverseSpectrum.invSpec_fourier
#print axioms PPrime.InverseSpectrum.specInv_fourier
#print axioms PPrime.InverseSpectrum.theta_hat_eq_conv
#print axioms PPrime.InverseSpectrum.flat_invSpec_is_delta
#print axioms PPrime.InverseSpectrum.flat_theta_is_Q
#print axioms PPrime.InverseSpectrum.cs_energy_trivial
#print axioms PPrime.InverseSpectrum.energy_method_trivial_bound

-- 笛卡尔分解/黎曼resolvent：eps下界/(AI2)/(AI4)/极点方程/(AI7)/极点实型/正乘子相位
#print axioms PPrime.ResolventSplit.eps_real_nonneg_lower
#print axioms PPrime.ResolventSplit.one_add_eps_eq
#print axioms PPrime.ResolventSplit.rhat_eq_neg_eps_over
#print axioms PPrime.ResolventSplit.neumann_first_order_bound
#print axioms PPrime.ResolventSplit.resolvent_pole_eq_zero
#print axioms PPrime.ResolventSplit.resolvent_eq_pole_sum
#print axioms PPrime.ResolventSplit.resolvent_pole_sign
#print axioms PPrime.ResolventSplit.sign_preserved_by_positive_multiplier
#print axioms PPrime.ResolventSplit.positive_multiplier_preserves_phase
#print axioms PPrime.ResolventSplit.theta_hat_phase_carrier

-- 欧拉高斯调制模型：有限几何积/单位根/(AL3)代数核/ℓ¹可和/Weil叠加/B常数/(W)/r̂实
#print axioms PPrime.ModulatedModel.geom_sum_mul
#print axioms PPrime.ModulatedModel.unit_root_geom
#print axioms PPrime.ModulatedModel.geometric_l1
#print axioms PPrime.ModulatedModel.phase_ratio_eq
#print axioms PPrime.ModulatedModel.orbit_weil_bound
#print axioms PPrime.ModulatedModel.B_is_constant
#print axioms PPrime.ModulatedModel.W_holds_for_modulated
#print axioms PPrime.ModulatedModel.rhat_is_real

-- 真实权显式公式：Mellin换序/零点对范数/平方展开/Q零点对/直流地板/正交δ消元/θ相位
#print axioms PPrime.ExplicitFormula.mellin_fubini
#print axioms PPrime.ExplicitFormula.zero_pair_norm_sq
#print axioms PPrime.ExplicitFormula.sum_sq_expand
#print axioms PPrime.ExplicitFormula.Q_pair_expansion
#print axioms PPrime.ExplicitFormula.dc_term_from_pole
#print axioms PPrime.ExplicitFormula.pair_constraint_delta
#print axioms PPrime.ExplicitFormula.theta_is_phase_of_pair

-- 零点共振轮：双和分裂/对角模方层/配对δ/群消元/随机型/结构型IP/C-S/矩sup/闭环消费/对角主导
#print axioms PPrime.ZeroResonance.sum_product_split
#print axioms PPrime.ZeroResonance.diag_is_modulus_layer
#print axioms PPrime.ZeroResonance.pair_delta_internal
#print axioms PPrime.ZeroResonance.group_cancel_right
#print axioms PPrime.ZeroResonance.T4_offdiag_small_bound
#print axioms PPrime.ZeroResonance.structural_IP_lower
#print axioms PPrime.ZeroResonance.sq_sum_le_card_mul_sum_sq
#print axioms PPrime.ZeroResonance.zeros_sup_le_moment
#print axioms PPrime.ZeroResonance.moment_to_target_chain
#print axioms PPrime.ZeroResonance.diag_of_off_zero

-- ATG重看轮：C-S下界/Hölder插值/A幂/插值不可能/同相M_k/sup相位下界/每副本层/闭环消费
#print axioms PPrime.ATGMoment.cs_lower_M2
#print axioms PPrime.ATGMoment.holder_interp
#print axioms PPrime.ATGMoment.A_pow_le
#print axioms PPrime.ATGMoment.interp_impossible
#print axioms PPrime.ATGMoment.flat_Mk
#print axioms PPrime.ATGMoment.phase_uniform_lower
#print axioms PPrime.ATGMoment.per_copy_implies_AR8
#print axioms PPrime.ATGMoment.per_copy_to_target_chain

-- AFD轮：规范保谱/共轭对称/theta变换/链不变/对齐峰值/预算冲突/闭环判假/参与率
#print axioms PPrime.AFDFailure.gauge_preserves_w
#print axioms PPrime.AFDFailure.gauge_conj_symm
#print axioms PPrime.AFDFailure.gauge_theta
#print axioms PPrime.AFDFailure.gauge_chain_invariant
#print axioms PPrime.AFDFailure.align_re_sum_lower
#print axioms PPrime.AFDFailure.spike_kills_budget
#print axioms PPrime.AFDFailure.cs_participation
#print axioms PPrime.AFDFailure.peak_from_gauge

-- 开放现成定理轮：挠贡献/预算吸收/Weil平方化/Weil⇒b/单值群二分/单位根z²/对角基线/全部矩
#print axioms PPrime.ReadyTheoremGate.torsion_contribution
#print axioms PPrime.ReadyTheoremGate.torsion_absorbed
#print axioms PPrime.ReadyTheoremGate.weil_pointwise_sq
#print axioms PPrime.ReadyTheoremGate.weil_implies_b
#print axioms PPrime.ReadyTheoremGate.dichotomy_finite_or_weil
#print axioms PPrime.ReadyTheoremGate.unit_root_theta_is_square
#print axioms PPrime.ReadyTheoremGate.fourth_moment_diagonal
#print axioms PPrime.ReadyTheoremGate.weil_supplies_all_moments

-- 双曲线拆分轮：Vaughan划分核/对数幂账/符号结论/可分离行列式
#print axioms PPrime.VaughanSplit.vaughan_partition
#print axioms PPrime.VaughanSplit.log_sq_le_four_mul
#print axioms PPrime.VaughanSplit.triangle_over_d_no_gain
#print axioms PPrime.VaughanSplit.log_power_is_cost_not_saving
#print axioms PPrime.VaughanSplit.separable_det_zero

-- Kloosterman谱归约轮：d解耦换元/Gram展开/Ramanujan投影/Gram是投影/谱无增益
#print axioms PPrime.KloostermanSpectrum.fubini_three
#print axioms PPrime.KloostermanSpectrum.orth_delta
#print axioms PPrime.KloostermanSpectrum.ramanujan_sq
#print axioms PPrime.KloostermanSpectrum.gram_is_projection
#print axioms PPrime.KloostermanSpectrum.spectral_no_saving

-- 谱幂恒等式轮：M²=p²I-(p+1)J / U² / 偶阶矩不衰减 / 对合分裂
#print axioms PPrime.SpectralInvolution.U_sq_of_M_sq
#print axioms PPrime.SpectralInvolution.even_moment_no_decay
#print axioms PPrime.SpectralInvolution.involution_split

-- c轴Fourier轮：Parseval方差核/平凡界核/对角非对角标量比
#print axioms PPrime.CAxisFourier.parseval_sigma_sq
#print axioms PPrime.CAxisFourier.cs_trivial_sq
#print axioms PPrime.CAxisFourier.diag_offdiag_scalar

-- 闭合轮：dc修正/C显式界/闭合传导/张量谱不足
#print axioms PPrime.MomentClosure.dc_correction_bound
#print axioms PPrime.MomentClosure.catalan_C_le_three
#print axioms PPrime.MomentClosure.catalan_conducts_sigma
#print axioms PPrime.MomentClosure.tensor_sigma2_insufficient

-- 认证边界轮：Gauss平方纯相位/参与率差/阶乘次高斯
#print axioms PPrime.CertificationBoundary.tau_sq_pure_phase
#print axioms PPrime.CertificationBoundary.ip_ratio_of_l4_gap
#print axioms PPrime.CertificationBoundary.factorial_le_subgaussian

-- 稀疏卷积轮：参与率/矩插值/平凡界缺口标量核
#print axioms PPrime.SparseConvolution.ip_le_sup_sq_over_l2
#print axioms PPrime.SparseConvolution.moment_interp_bound
#print axioms PPrime.SparseConvolution.conv_trivial_scalar

-- 归一化审计轮：中心化四阶展开/unit归一/Wick对角恒等
#print axioms PPrime.CumulantAudit.centered_fourth_expansion
#print axioms PPrime.CumulantAudit.unit_normalization
#print axioms PPrime.CumulantAudit.wick_diagonal_identity

-- 累积量路径轮：四阶递推/Bernstein四阶/阈值标量版
#print axioms PPrime.CumulantPath.cumulant_fourth_recurrence
#print axioms PPrime.CumulantPath.bernstein_fourth_moment
#print axioms PPrime.CumulantPath.bernstein_implies_threshold

-- 零点间距标度轮：Kl_j Fourier标量核/阈值反解/渐近闭合
#print axioms PPrime.ClusterGate.kl_fourier_prod
#print axioms PPrime.ClusterGate.bernstein_threshold_exact
#print axioms PPrime.ClusterGate.asymptotic_A_to_one

-- Fubini奇点轮：EGF导数/HS标量核/beta有限实例/带宽阈值闭合
#print axioms PPrime.FubiniGate.egf_derivative_scalar
#print axioms PPrime.FubiniGate.hs_trace_scalar
#print axioms PPrime.FubiniGate.beta_four_small_j
#print axioms PPrime.FubiniGate.bandwidth_closes_threshold

-- 显式阈值轮：β*实例/β*带宽闭合/逐N显式条件式链
#print axioms PPrime.ExplicitThreshold.beta_star_small_j
#print axioms PPrime.ExplicitThreshold.bandwidth_closes_threshold_star
#print axioms PPrime.ExplicitThreshold.explicit_r_bound_closes

-- 自洽闭合轮：C-S实例/γ因子/Lee常数上界/自洽条件式链
#print axioms PPrime.ExplicitChain.cs_lower_two
#print axioms PPrime.ExplicitChain.cs_lower_three
#print axioms PPrime.ExplicitChain.gamma_factor_exact
#print axioms PPrime.ExplicitChain.lee_grh_constant_bound
#print axioms PPrime.ExplicitChain.selfconsistent_closes

-- 前件弱化轮：带宽Bernstein闭合/c_B=3.5显式临界
#print axioms PPrime.DeltaBernstein.delta_closes_threshold
#print axioms PPrime.DeltaBernstein.critical_L_of_cB_3_5

-- 深度论文轮：Mayer符号/CL-Bernstein j=3,4/候选区间闭合
#print axioms PPrime.HigherCorrelation.rs_mayer_sign
#print axioms PPrime.HigherCorrelation.cluster_bernstein_three
#print axioms PPrime.HigherCorrelation.cluster_bernstein_four
#print axioms PPrime.HigherCorrelation.candidate_interval_closes

-- Spitzer归一与方差迁移轮：kernel值域/组合枚举/归一化Bernstein/EGF指数界
#print axioms PPrime.SpitzerUniformity.rs_spitzer_kernel_range
#print axioms PPrime.SpitzerUniformity.spitzer_partition_norm_four
#print axioms PPrime.SpitzerUniformity.normalized_kernel_bernstein_four
#print axioms PPrime.SpitzerUniformity.egf_bound_exponential

-- 受限支撑跨领域迁移轮：CS指数律/组合归一/kernel闭合/闭合链真消费
#print axioms PPrime.SupportTransfer.cs_exponent_identity
#print axioms PPrime.SupportTransfer.comb_vs_factorial_eight
#print axioms PPrime.SupportTransfer.kernel_closure_bounds
#print axioms PPrime.SupportTransfer.closure_kernel_closes_threshold

-- 精确方差核与Montgomery不变量轮：三角核同一性/方差比/alpha值域/主链双消费
#print axioms PPrime.ExactVarianceKernel.triangle_kernel_identity
#print axioms PPrime.ExactVarianceKernel.variance_kernel_ratio
#print axioms PPrime.ExactVarianceKernel.alpha_invariant_bounds
#print axioms PPrime.ExactVarianceKernel.montgomery_kernel_closes

-- 显式公式坐标闭合轮：换元恒等式/迁移根精确恒等式/Montgomery线性区/主链消费
#print axioms PPrime.ExplicitCoordinate.alpha_fourier_identity
#print axioms PPrime.ExplicitCoordinate.migration_root_identity
#print axioms PPrime.ExplicitCoordinate.montgomery_linear_region
#print axioms PPrime.ExplicitCoordinate.coordinate_chain_closes

-- 幂结构闭合与余量定理轮：容差恒等式/kernel因子/σ因子/根闭合/主链消费
#print axioms PPrime.PowerStructure.tolerance_identity
#print axioms PPrime.PowerStructure.kernel_factor_closes
#print axioms PPrime.PowerStructure.sigma_factor_core
#print axioms PPrime.PowerStructure.tolerance_kernel_root_closes
#print axioms PPrime.PowerStructure.power_structure_closes

-- 端点定标与 contour 闭合轮：容许带/联合最坏精确代数/形态排除/主链消费
#print axioms PPrime.EndpointCalibration.g4_f1_band
#print axioms PPrime.EndpointCalibration.joint_worst_delta_four
#print axioms PPrime.EndpointCalibration.joint_worst_excluded_cB
#print axioms PPrime.EndpointCalibration.endpoint_form_excluded
#print axioms PPrime.EndpointCalibration.endpoint_chain_closes

-- 完整条件式链轮：单文件 (b)⇒A1 链（12 条真消费）与 J3 根核
#print axioms PPrime.FullConditionalChain.b_path_conditional_chain
#print axioms PPrime.FullConditionalChain.j3_root_in_chain

-- 论文精度落地轮：Ḣ1/2 谱核 / CL 常数恒等式 / α 带 / 临界下沿 / X29 排除 / 主核
#print axioms PPrime.PaperPrecision.hhalf_spectral_kernel
#print axioms PPrime.PaperPrecision.cl_constant_identity
#print axioms PPrime.PaperPrecision.alpha_band_from_delta
#print axioms PPrime.PaperPrecision.crit_is_lower_track
#print axioms PPrime.PaperPrecision.gm_form_excluded
#print axioms PPrime.PaperPrecision.paper_precision_closes

-- 固定点消元与自由度吸收轮：r_CE²=δ / r_thr 推论 / X30 排除 / 口径分解 / K3 宽松 / 主核
#print axioms PPrime.FixedPointElimination.r_ce_square_identity
#print axioms PPrime.FixedPointElimination.rthr_is_derived
#print axioms PPrime.FixedPointElimination.naive_fixed_point_excluded
#print axioms PPrime.FixedPointElimination.compensation_factor_identity
#print axioms PPrime.FixedPointElimination.k3_loose_bound
#print axioms PPrime.FixedPointElimination.freedom_absorbed_closes

-- Dyson 固定点轮：cB*T=1/L 精确恒等式 / 谱边 / 判别式 / 间隙 / X30 / 主核
#print axioms PPrime.SpectralFixedPoint.cB_T_exact
#print axioms PPrime.SpectralFixedPoint.dyson_edge_identity
#print axioms PPrime.SpectralFixedPoint.dyson_discriminant_positive
#print axioms PPrime.SpectralFixedPoint.gap_positive_core
#print axioms PPrime.SpectralFixedPoint.egf_edge_excluded
#print axioms PPrime.SpectralFixedPoint.spectral_fixedpoint_closes

-- Kloosterman 层定标轮：4.1.1 归一化 / Katz4.0 单位模 / DS 矩饱和 / X31 / FKM conductor / K19 常数 / 主核
#print axioms PPrime.KloostermanSheafCalibration.primegaps_purity_identity
#print axioms PPrime.KloostermanSheafCalibration.gauss_monomial_normalization
#print axioms PPrime.KloostermanSheafCalibration.moment_saturation_rank
#print axioms PPrime.KloostermanSheafCalibration.x33_fixed_rank_excluded
#print axioms PPrime.KloostermanSheafCalibration.fkm_conductor_square
#print axioms PPrime.KloostermanSheafCalibration.k19_constant_bound
#print axioms PPrime.KloostermanSheafCalibration.deligne_error_purity_chain

-- Catalan 矩等分布轮：T1 小值/正性/OGF、T2 相对误差消去、T4 k=1 自洽、T5 X33 精确化、主核
#print axioms PPrime.CatalanMoments.catalan_small_values
#print axioms PPrime.CatalanMoments.catalan_pos
#print axioms PPrime.CatalanMoments.catalan_ogf_identity
#print axioms PPrime.CatalanMoments.relative_error_cancels
#print axioms PPrime.CatalanMoments.moment_k1_parsEval
#print axioms PPrime.CatalanMoments.x33_refined_tensor_family
#print axioms PPrime.CatalanMoments.catalan_moment_chain

-- 核心卡点解决轮：显式Catalan分解/Katz精确常数1/2/k=2精确恒等式/相对误差无回涨/判定门
#print axioms PPrime.ExactMomentBound.ballot_decomposition_k2
#print axioms PPrime.ExactMomentBound.catalan_dim_identity
#print axioms PPrime.ExactMomentBound.fourth_moment_closed
#print axioms PPrime.ExactMomentBound.katz_constant_half
#print axioms PPrime.ExactMomentBound.katz_linear_two
#print axioms PPrime.ExactMomentBound.relative_error_kappa_half
#print axioms PPrime.ExactMomentBound.parseval_k1_anchor
#print axioms PPrime.ExactMomentBound.exact_moment_chain
#print axioms PPrime.ExactMomentBound.exact_moment_gate

-- 实例形态证否轮：参与率精确渐近/直流地板矛盾/门槛与比值发散/计数界/B子句相容
#print axioms PPrime.InstanceFront.participation_ratio
#print axioms PPrime.InstanceFront.hlower_contradicts_A
#print axioms PPrime.InstanceFront.main_term_kernel
#print axioms PPrime.InstanceFront.threshold_kernel
#print axioms PPrime.InstanceFront.ratio_divergence_kernel
#print axioms PPrime.InstanceFront.gcd_count_kernel
#print axioms PPrime.InstanceFront.b_clause_kernel
#print axioms PPrime.InstanceFront.instance_front_chain

-- 扩样精度/逐N显式门槛/两条独立证否量词结构轮
#print axioms PPrime.InstanceLogic.instance_refutation_implies_universal
#print axioms PPrime.InstanceLogic.refutation_direction
#print axioms PPrime.InstanceLogic.refutation_direction_not_reversible
#print axioms PPrime.InstanceLogic.universal_refutation_registered
#print axioms PPrime.InstanceLogic.independent_refutations_structure

-- 二阶展开订正/分段拼接/条件式显式门槛轮
#print axioms PPrime.InstanceExplicit.pmin_from_kernel
#print axioms PPrime.InstanceExplicit.explicit_threshold_kernel
#print axioms PPrime.InstanceExplicit.explicit_chain

-- 闭式主项/几何余项/分段拼接轮
#print axioms PPrime.ClosedFormMain.closed_form_kernel
#print axioms PPrime.ClosedFormMain.closed_form_ge_main
#print axioms PPrime.ClosedFormMain.geometric_expansion_kernel
#print axioms PPrime.ClosedFormMain.deltaA_cancel_kernel
#print axioms PPrime.ClosedFormMain.layer_stitch_kernel
#print axioms PPrime.ClosedFormMain.closed_form_chain

-- 显式公式残差定标与A1通道结构判别轮
#print axioms PPrime.ExplicitRemainder.closed_form_ratio_identity
#print axioms PPrime.ExplicitRemainder.closed_form_error_kernel
#print axioms PPrime.ExplicitRemainder.weighted_tv_kernel
#print axioms PPrime.ExplicitRemainder.deltaA_improvement_numeric
#print axioms PPrime.ExplicitRemainder.zero_sum_suppression_kernel
#print axioms PPrime.ExplicitRemainder.moment_sequence_discrimination
#print axioms PPrime.ExplicitRemainder.explicit_remainder_chain

-- additive energy 分解 / n一致性缺口 / toy model 边界轮
#print axioms PPrime.EnergyDecomposition.energy_holder_lower
#print axioms PPrime.EnergyDecomposition.additive_energy_kernel
#print axioms PPrime.EnergyDecomposition.uncertainty_support_kernel
#print axioms PPrime.EnergyDecomposition.catalan_scale_numeric
#print axioms PPrime.EnergyDecomposition.n_uniformity_gap_kernel
#print axioms PPrime.EnergyDecomposition.scale_separation_numeric
#print axioms PPrime.EnergyDecomposition.energy_chain

-- 显式k一致误差/格论判据/余量比轮
#print axioms PPrime.NConsistency.ell0_exact_kernel
#print axioms PPrime.NConsistency.explicit_error_kernel
#print axioms PPrime.NConsistency.relative_error_correction_kernel
#print axioms PPrime.NConsistency.chebyshev_coeff_kernel
#print axioms PPrime.NConsistency.factorial_vs_sqrt_kernel
#print axioms PPrime.NConsistency.mobius_lattice_numeric
#print axioms PPrime.NConsistency.support_bound_kernel
#print axioms PPrime.NConsistency.margin_kernel
#print axioms PPrime.NConsistency.fe_chain

-- 认证二分判据轮
#print axioms PPrime.CertificationDichotomy.catalan_multiplicity_kernel
#print axioms PPrime.CertificationDichotomy.normal_dichotomy_kernel
#print axioms PPrime.CertificationDichotomy.quasi_orthogonality_kernel
#print axioms PPrime.CertificationDichotomy.gowers_uniform_kernel
#print axioms PPrime.CertificationDichotomy.conductor_three_scales_kernel
#print axioms PPrime.CertificationDichotomy.unit_modulus_energy_kernel
#print axioms PPrime.CertificationDichotomy.fourier_support_duality_kernel
#print axioms PPrime.CertificationDichotomy.sato_tate_direction_kernel
#print axioms PPrime.CertificationDichotomy.ff_chain

-- 显式公式桥轮
#print axioms PPrime.ExplicitFormulaBridge.weil_explicit_formula_kernel
#print axioms PPrime.ExplicitFormulaBridge.weil_quadratic_cauchy_schwarz
#print axioms PPrime.ExplicitFormulaBridge.gaussian_wick_divergence_kernel
#print axioms PPrime.ExplicitFormulaBridge.multiplicative_additive_duality_kernel
#print axioms PPrime.ExplicitFormulaBridge.ck_dependency_kernel
#print axioms PPrime.ExplicitFormulaBridge.moment_rate_kernel
#print axioms PPrime.ExplicitFormulaBridge.formfactor_linear_kernel
#print axioms PPrime.ExplicitFormulaBridge.conductor_overconservative_kernel
#print axioms PPrime.ExplicitFormulaBridge.fg_chain

-- Newton--Hilbert diagonalization round
#print axioms PPrime.NewtonHilbertBridge.newton_recursion_kernel
#print axioms PPrime.NewtonHilbertBridge.newton_exponential_kernel
#print axioms PPrime.NewtonHilbertBridge.mv_hilbert_diagonal_kernel
#print axioms PPrime.NewtonHilbertBridge.gamma_catalan_kernel
#print axioms PPrime.NewtonHilbertBridge.moment_rate_cauchy_kernel
#print axioms PPrime.NewtonHilbertBridge.kappa_consolidation_kernel
#print axioms PPrime.NewtonHilbertBridge.multiplicative_hilbert_kernel
#print axioms PPrime.NewtonHilbertBridge.noncrossing_basis_kernel
#print axioms PPrime.NewtonHilbertBridge.pascadi_exponent_kernel
#print axioms PPrime.NewtonHilbertBridge.fh_chain

-- Historical-gap closure round
#print axioms PPrime.HistoricalClosure.complex_fourier_completeness_kernel
#print axioms PPrime.HistoricalClosure.gram_kloosterman_kernel
#print axioms PPrime.HistoricalClosure.magic_square_equivalence_kernel
#print axioms PPrime.HistoricalClosure.l2_suffices_kernel
#print axioms PPrime.HistoricalClosure.unconditional_montgomery_kernel
#print axioms PPrime.HistoricalClosure.secular_moment_kernel
#print axioms PPrime.HistoricalClosure.I15_saving_kernel
#print axioms PPrime.HistoricalClosure.chebyshev_sylvester_kernel
#print axioms PPrime.HistoricalClosure.weingarten_orthogonality_kernel
#print axioms PPrime.HistoricalClosure.kappa_numeric_kernel
#print axioms PPrime.HistoricalClosure.fi_chain

-- Master-input closure round
#print axioms PPrime.MasterClosure.master_input_I1_kernel
#print axioms PPrime.MasterClosure.delocalization_union_kernel
#print axioms PPrime.MasterClosure.moment_window_kernel
#print axioms PPrime.MasterClosure.wasserstein_optimality_kernel
#print axioms PPrime.MasterClosure.smooth_landau_kernel
#print axioms PPrime.MasterClosure.gaussian_IP_kernel
#print axioms PPrime.MasterClosure.normalization_consistency_kernel
#print axioms PPrime.MasterClosure.sigma_ratio_kernel
#print axioms PPrime.MasterClosure.threshold_kernel
#print axioms PPrime.MasterClosure.effective_que_kernel
#print axioms PPrime.MasterClosure.fj_chain

-- Explicit recalibration round
#print axioms PPrime.ExactRecalibration.ehrhart_vertex_kernel
#print axioms PPrime.ExactRecalibration.stanley_ratio_kernel
#print axioms PPrime.ExactRecalibration.buthe_psi_kernel
#print axioms PPrime.ExactRecalibration.buthe_threshold_kernel
#print axioms PPrime.ExactRecalibration.closure_equation_kernel
#print axioms PPrime.ExactRecalibration.sawin_linear_conductor_kernel
#print axioms PPrime.ExactRecalibration.sawin_quasiorth_kernel
#print axioms PPrime.ExactRecalibration.archimedean_law_kernel
#print axioms PPrime.ExactRecalibration.debranges_kernel
#print axioms PPrime.ExactRecalibration.prolate_concentration_kernel
#print axioms PPrime.ExactRecalibration.wu_taper_kernel
#print axioms PPrime.ExactRecalibration.cumulant_cycle_kernel
#print axioms PPrime.ExactRecalibration.beta_star_kernel
#print axioms PPrime.ExactRecalibration.fk_chain

-- FL certification round
#print axioms PPrime.FLCertification.ebadi_rank_kernel
#print axioms PPrime.FLCertification.chernoff_certification_kernel
#print axioms PPrime.FLCertification.union_bound_kernel
#print axioms PPrime.FLCertification.wasserstein_rate_kernel
#print axioms PPrime.FLCertification.wasserstein_obstruction_kernel
#print axioms PPrime.FLCertification.weingarten_budget_kernel
#print axioms PPrime.FLCertification.fiori_pnt_kernel
#print axioms PPrime.FLCertification.c_seg_bracket_kernel
#print axioms PPrime.FLCertification.prolate_plunge_kernel
#print axioms PPrime.FLCertification.heisenberg_exclusion_kernel
#print axioms PPrime.FLCertification.weil_positivity_bootstrap_kernel
#print axioms PPrime.FLCertification.integer_deltaS_kernel
#print axioms PPrime.FLCertification.hankel_catalan_kernel
#print axioms PPrime.FLCertification.bernstein_nikolskii_kernel
#print axioms PPrime.FLCertification.displacement_rank_kernel
#print axioms PPrime.FLCertification.fl_chain

-- FM certification round
#print axioms PPrime.FMCertification.swan_boundary_kernel
#print axioms PPrime.FMCertification.determinant_twist_kernel
#print axioms PPrime.FMCertification.amberger_s1_kernel
#print axioms PPrime.FMCertification.turing_completeness_kernel
#print axioms PPrime.FMCertification.gk_rank_window_kernel
#print axioms PPrime.FMCertification.ej_s4_exclusion_kernel
#print axioms PPrime.FMCertification.strong_convergence_exclusion_kernel
#print axioms PPrime.FMCertification.kim_weyl_kernel
#print axioms PPrime.FMCertification.local_paley_wiener_kernel
#print axioms PPrime.FMCertification.two_interval_kernel
#print axioms PPrime.FMCertification.dudek_interval_kernel
#print axioms PPrime.FMCertification.matrix_spencer_kernel
#print axioms PPrime.FMCertification.amgf_exclusion_kernel
#print axioms PPrime.FMCertification.ep_fft_exactness_kernel
#print axioms PPrime.FMCertification.segmented_sieve_kernel
#print axioms PPrime.FMCertification.xi_toeplitz_kernel
#print axioms PPrime.FMCertification.fm_chain

-- FN certification round
#print axioms PPrime.FNCertification.ch_main_kernel
#print axioms PPrime.FNCertification.amberger_K_kernel
#print axioms PPrime.FNCertification.ch_buethe_complement_kernel
#print axioms PPrime.FNCertification.ramare_l2gap_kernel
#print axioms PPrime.FNCertification.ramare_parseval_kernel
#print axioms PPrime.FNCertification.li_tail_kernel
#print axioms PPrime.FNCertification.li_order4_exclusion_kernel
#print axioms PPrime.FNCertification.zhilova_kernel
#print axioms PPrime.FNCertification.hindov_kernel
#print axioms PPrime.FNCertification.alekseyev_kernel
#print axioms PPrime.FNCertification.zhuang_budget_kernel
#print axioms PPrime.FNCertification.zhuang_constants_kernel
#print axioms PPrime.FNCertification.elkaouni_kernel
#print axioms PPrime.FNCertification.kumar_kernel
#print axioms PPrime.FNCertification.amri_exponent_kernel
#print axioms PPrime.FNCertification.adriazola_kernel
#print axioms PPrime.FNCertification.gabeta_kernel
#print axioms PPrime.FNCertification.bour_gade_kernel
#print axioms PPrime.FNCertification.sono_exclusion_kernel
#print axioms PPrime.FNCertification.gonzalez_kernel
#print axioms PPrime.FNCertification.trust_base_kernel
#print axioms PPrime.FNCertification.conductor_kernel
#print axioms PPrime.FNCertification.fn_chain

-- FO certification round
#print axioms PPrime.FOCertification.dk_closed_form_kernel
#print axioms PPrime.FOCertification.gautschi_bracket_kernel
#print axioms PPrime.FOCertification.chebyshev_coefficient_kernel
#print axioms PPrime.FOCertification.diagonal_orbit_anchor_kernel
#print axioms PPrime.FOCertification.paired_orbit_exclusion_kernel
#print axioms PPrime.FOCertification.dipole_free_kernel
#print axioms PPrime.FOCertification.dipole_deviation_kernel
#print axioms PPrime.FOCertification.markov_window_kernel
#print axioms PPrime.FOCertification.gkr_optimality_kernel
#print axioms PPrime.FOCertification.gkr_higher_moment_exclusion_kernel
#print axioms PPrime.FOCertification.conductor_wedge_kernel
#print axioms PPrime.FOCertification.conductor_exclusion_kernel
#print axioms PPrime.FOCertification.c_seg_bracket_kernel
#print axioms PPrime.FOCertification.truncation_window_kernel
#print axioms PPrime.FOCertification.v1_boundary_kernel
#print axioms PPrime.FOCertification.parseval_LN_kernel
#print axioms PPrime.FOCertification.three_term_budget_kernel
#print axioms PPrime.FOCertification.fo_chain

-- FP certification round
#print axioms PPrime.FPCertification.cheb_split_kernel
#print axioms PPrime.FPCertification.conductor_linearization_kernel
#print axioms PPrime.FPCertification.normalization_exclusion_kernel
#print axioms PPrime.FPCertification.kershaw_ratio_bracket_kernel
#print axioms PPrime.FPCertification.slavic_width_kernel
#print axioms PPrime.FPCertification.galois_invariance_kernel
#print axioms PPrime.FPCertification.parseval_anchor_kernel
#print axioms PPrime.FPCertification.sixth_moment_exclusion_kernel
#print axioms PPrime.FPCertification.ebadi_three_interval_kernel
#print axioms PPrime.FPCertification.markov_chernoff_kernel
#print axioms PPrime.FPCertification.connes_localization_kernel
#print axioms PPrime.FPCertification.schur_positivity_kernel
#print axioms PPrime.FPCertification.c_seg_receipt_kernel
#print axioms PPrime.FPCertification.mesh_density_kernel
#print axioms PPrime.FPCertification.erdos_turan_requirement_kernel
#print axioms PPrime.FPCertification.weyl_exact_kernel
#print axioms PPrime.FPCertification.digamma_kershaw_kernel
#print axioms PPrime.FPCertification.swan_recursion_kernel
#print axioms PPrime.FPCertification.wedge_invariant_kernel
#print axioms PPrime.FPCertification.plunge_width_kernel
#print axioms PPrime.FPCertification.fp_chain

-- FQ certification round
#print axioms PPrime.FQCertification.swan_coefficient_correction_kernel
#print axioms PPrime.FQCertification.symmetric_degree_kernel
#print axioms PPrime.FQCertification.exterior_degree_kernel
#print axioms PPrime.FQCertification.slavic_constant_kernel
#print axioms PPrime.FQCertification.kershaw_constant_kernel
#print axioms PPrime.FQCertification.wallis_ratio_bracket_kernel
#print axioms PPrime.FQCertification.eighth_moment_exclusion_kernel
#print axioms PPrime.FQCertification.linearization_bound_kernel
#print axioms PPrime.FQCertification.conductor_lin_identity_kernel
#print axioms PPrime.FQCertification.erdos_turan_threshold_kernel
#print axioms PPrime.FQCertification.gevrey_positivity_kernel
#print axioms PPrime.FQCertification.gram_receipt_kernel
#print axioms PPrime.FQCertification.c_axis_exclusion_kernel
#print axioms PPrime.FQCertification.fq_chain

-- FR certification round
#print axioms PPrime.FRCertification.ej_s4_window_kernel
#print axioms PPrime.FRCertification.linear_conductor_recal_kernel
#print axioms PPrime.FRCertification.rank_transfer_k2_kernel
#print axioms PPrime.FRCertification.thm46_d1_kernel
#print axioms PPrime.FRCertification.gevrey_gershgorin_kernel
#print axioms PPrime.FRCertification.sylvester_minor_kernel
#print axioms PPrime.FRCertification.theta_transfer_kernel
#print axioms PPrime.FRCertification.cstar_ceiling_kernel
#print axioms PPrime.FRCertification.rounding_lemma_kernel
#print axioms PPrime.FRCertification.c_seg_recompute_kernel
#print axioms PPrime.FRCertification.tenth_moment_exclusion_kernel
#print axioms PPrime.FRCertification.chebyshev_constant_kernel
#print axioms PPrime.FRCertification.xi_general_identity_kernel
#print axioms PPrime.FRCertification.second_order_correction_kernel
#print axioms PPrime.FRCertification.fr_chain
-- FS certification round
#print axioms PPrime.FSCertification.thm46_degree_k2_kernel
#print axioms PPrime.FSCertification.thm46_rank_slope_kernel
#print axioms PPrime.FSCertification.vandermonde_closed_kernel
#print axioms PPrime.FSCertification.ar_collapse_kernel
#print axioms PPrime.FSCertification.gevrey_two_sided_kernel
#print axioms PPrime.FSCertification.sylvester_64_kernel
#print axioms PPrime.FSCertification.eta_ceiling_kernel
#print axioms PPrime.FSCertification.E12_anchor_kernel
#print axioms PPrime.FSCertification.chebyshev_budget_kernel
#print axioms PPrime.FSCertification.erfc_rate_kernel
#print axioms PPrime.FSCertification.two_term_excess_kernel
#print axioms PPrime.FSCertification.coefficient_correction_kernel
#print axioms PPrime.FSCertification.backend_kwin_kernel
#print axioms PPrime.FSCertification.fs_chain

-- FT certification round
#print axioms PPrime.FTCertification.gevrey_16minor_kernel
#print axioms PPrime.FTCertification.erfc_restricted_kernel
#print axioms PPrime.FTCertification.E14_anchor_kernel
#print axioms PPrime.FTCertification.second_rank_caliber_kernel
#print axioms PPrime.FTCertification.collapse_Ap_kernel
#print axioms PPrime.FTCertification.coding_min_distance_kernel
#print axioms PPrime.FTCertification.k3_degree_kernel
#print axioms PPrime.FTCertification.slope_h2_kernel
#print axioms PPrime.FTCertification.empty_window_kernel
#print axioms PPrime.FTCertification.cseg_ratio_kernel
#print axioms PPrime.FTCertification.k7_anchor_kernel
#print axioms PPrime.FTCertification.swan_slack_kernel
#print axioms PPrime.FTCertification.backend_ceff_kernel
#print axioms PPrime.FTCertification.ft_chain

-- FU certification round
#print axioms PPrime.FUCertification.group_ring_orthogonality_kernel
#print axioms PPrime.FUCertification.symmetrized_exponent_kernel
#print axioms PPrime.FUCertification.rank6_dual_kernel
#print axioms PPrime.FUCertification.DP_validation_kernel
#print axioms PPrime.FUCertification.second_rank_nonintegrality_kernel
#print axioms PPrime.FUCertification.Rcorr_residual_kernel
#print axioms PPrime.FUCertification.resolution_law_kernel
#print axioms PPrime.FUCertification.schur_lower_kernel
#print axioms PPrime.FUCertification.naive_extension_exclusion_kernel
#print axioms PPrime.FUCertification.erfc_largeR_kernel
#print axioms PPrime.FUCertification.two_translate_kernel
#print axioms PPrime.FUCertification.E16_anchor_kernel
#print axioms PPrime.FUCertification.chebyshev_coefficient_kernel
#print axioms PPrime.FUCertification.cseg_1e5_kernel
#print axioms PPrime.FUCertification.fu_chain

-- FV certification round
#print axioms PPrime.FVCertification.support_rank_kernel
#print axioms PPrime.FVCertification.pg_incidence_kernel
#print axioms PPrime.FVCertification.singer_orbit_kernel
#print axioms PPrime.FVCertification.pair_T_kernel
#print axioms PPrime.FVCertification.joint_DP_kernel
#print axioms PPrime.FVCertification.phase_deficit_kernel
#print axioms PPrime.FVCertification.schur256_kernel
#print axioms PPrime.FVCertification.resolution_exclusion_kernel
#print axioms PPrime.FVCertification.erfc_1e12_kernel
#print axioms PPrime.FVCertification.talpha_bridge_kernel
#print axioms PPrime.FVCertification.empty_window_III_kernel
#print axioms PPrime.FVCertification.E18_E20_anchor_kernel
#print axioms PPrime.FVCertification.chebyshev_C9C10_kernel
#print axioms PPrime.FVCertification.cseg_1e6_kernel
#print axioms PPrime.FVCertification.fv_chain

-- FW certification round
#print axioms PPrime.FWCertification.second_grading_code_kernel
#print axioms PPrime.FWCertification.phase_sum_kernel
#print axioms PPrime.FWCertification.swan_congruence_kernel
#print axioms PPrime.FWCertification.k7_inert_kernel
#print axioms PPrime.FWCertification.k6_landing_kernel
#print axioms PPrime.FWCertification.deficit_complement_kernel
#print axioms PPrime.FWCertification.schur512_kernel
#print axioms PPrime.FWCertification.erfc_1e18_kernel
#print axioms PPrime.FWCertification.thm114_lambert_kernel
#print axioms PPrime.FWCertification.theta_mechanism_kernel
#print axioms PPrime.FWCertification.E22_E24_anchor_kernel
#print axioms PPrime.FWCertification.cseg_1e7_kernel
#print axioms PPrime.FWCertification.fw_chain

-- FX certification round
#print axioms PPrime.FXCertification.cwe_local_kernel
#print axioms PPrime.FXCertification.lee_parity_kernel
#print axioms PPrime.FXCertification.zero_codeword_kernel
#print axioms PPrime.FXCertification.mitm_kernel
#print axioms PPrime.FXCertification.swan_k6_kernel
#print axioms PPrime.FXCertification.phase_budget_kernel
#print axioms PPrime.FXCertification.swan_k7_kernel
#print axioms PPrime.FXCertification.schur1024_kernel
#print axioms PPrime.FXCertification.effective_CK_kernel
#print axioms PPrime.FXCertification.erfc_1e24_kernel
#print axioms PPrime.FXCertification.E26_E28_anchor_kernel
#print axioms PPrime.FXCertification.receipt_1e8_kernel
#print axioms PPrime.FXCertification.fx_chain

-- FY certification round
#print axioms PPrime.FYCertification.cwe_exact_kernel
#print axioms PPrime.FYCertification.crt_primes_kernel
#print axioms PPrime.FYCertification.coverage_kernel
#print axioms PPrime.FYCertification.witt_local_kernel
#print axioms PPrime.FYCertification.heisenberg_order_kernel
#print axioms PPrime.FYCertification.swan_modulus_kernel
#print axioms PPrime.FYCertification.X82_kernel
#print axioms PPrime.FYCertification.X84_inertia_kernel
#print axioms PPrime.FYCertification.X83_calibration_kernel
#print axioms PPrime.FYCertification.schur2048_kernel
#print axioms PPrime.FYCertification.E30_E32_kernel
#print axioms PPrime.FYCertification.CK_sharpness_kernel
#print axioms PPrime.FYCertification.erfc_1e30_kernel
#print axioms PPrime.FYCertification.fy_chain

-- FZ certification round
#print axioms PPrime.FZCertification.extraspecial_order_kernel
#print axioms PPrime.FZCertification.witt3_ghost_kernel
#print axioms PPrime.FZCertification.clifford_reduction_kernel
#print axioms PPrime.FZCertification.divisibility_kernel
#print axioms PPrime.FZCertification.X86_kernel
#print axioms PPrime.FZCertification.X88_inertia_kernel
#print axioms PPrime.FZCertification.X87_sl2_kernel
#print axioms PPrime.FZCertification.schur4096_kernel
#print axioms PPrime.FZCertification.E34_E36_kernel
#print axioms PPrime.FZCertification.receipt_1e9_kernel
#print axioms PPrime.FZCertification.spin_lattice_kernel
#print axioms PPrime.FZCertification.erfc_1e36_kernel
#print axioms PPrime.FZCertification.fz_chain

-- GA certification round
#print axioms PPrime.GACertification.fourth_witt_kernel
#print axioms PPrime.GACertification.ghost4_kernel
#print axioms PPrime.GACertification.clifford_exact_kernel
#print axioms PPrime.GACertification.delta_orbit_kernel
#print axioms PPrime.GACertification.swan_surviving_kernel
#print axioms PPrime.GACertification.x86_preserve_kernel
#print axioms PPrime.GACertification.x91_class3_kernel
#print axioms PPrime.GACertification.spin_swan_kernel
#print axioms PPrime.GACertification.toeplitz_band_kernel
#print axioms PPrime.GACertification.schur8192_kernel
#print axioms PPrime.GACertification.anchors_kernel
#print axioms PPrime.GACertification.x90_k7_kernel
#print axioms PPrime.GACertification.receipt_erfc_kernel
#print axioms PPrime.GACertification.ga_chain

-- GB certification round
#print axioms PPrime.GBCertification.power_sum_kernel
#print axioms PPrime.GBCertification.fourth_power_kernel
#print axioms PPrime.GBCertification.fifth_witt_kernel
#print axioms PPrime.GBCertification.orbit_kernel
#print axioms PPrime.GBCertification.certificate_word_kernel
#print axioms PPrime.GBCertification.c7_kernel
#print axioms PPrime.GBCertification.x94_kernel
#print axioms PPrime.GBCertification.spin_lattice_kernel
#print axioms PPrime.GBCertification.sprime7_kernel
#print axioms PPrime.GBCertification.schur16384_kernel
#print axioms PPrime.GBCertification.anchors_kernel
#print axioms PPrime.GBCertification.receipt_erfc_kernel
#print axioms PPrime.GBCertification.cocycle_kernel
#print axioms PPrime.GBCertification.gb_chain

-- GC certification round
#print axioms PPrime.GCCertification.spin_generator_kernel
#print axioms PPrime.GCCertification.spin_duality_kernel
#print axioms PPrime.GCCertification.x98_kernel
#print axioms PPrime.GCCertification.newton_kernel
#print axioms PPrime.GCCertification.mitm_kernel
#print axioms PPrime.GCCertification.coboundary_kernel
#print axioms PPrime.GCCertification.threshold_kernel
#print axioms PPrime.GCCertification.divisibility_kernel
#print axioms PPrime.GCCertification.multiples_kernel
#print axioms PPrime.GCCertification.schur32768_kernel
#print axioms PPrime.GCCertification.anchors_kernel
#print axioms PPrime.GCCertification.receipt_lattice_kernel
#print axioms PPrime.GCCertification.gc_chain

-- GD certification round
#print axioms PPrime.GDCertification.weighted_mitm_kernel
#print axioms PPrime.GDCertification.self_cancellation_kernel
#print axioms PPrime.GDCertification.half_lattice_kernel
#print axioms PPrime.GDCertification.herbrand_swan_kernel
#print axioms PPrime.GDCertification.support_lemma_kernel
#print axioms PPrime.GDCertification.trace_target_kernel
#print axioms PPrime.GDCertification.gc25_kernel
#print axioms PPrime.GDCertification.schur65536_kernel
#print axioms PPrime.GDCertification.anchors_kernel
#print axioms PPrime.GDCertification.receipt_lattice_kernel
#print axioms PPrime.GDCertification.gd_chain
#print axioms PPrime.GDCertification.olson_kernel
#print axioms PPrime.GDCertification.coboundary_dict_kernel
#print axioms PPrime.GDCertification.multiples_kernel

-- GE certification round
#print axioms PPrime.GECertification.phase_invariance_kernel
#print axioms PPrime.GECertification.herbrand_kernel
#print axioms PPrime.GECertification.thm44_kernel
#print axioms PPrime.GECertification.thm5121_kernel
#print axioms PPrime.GECertification.swan_parity_kernel
#print axioms PPrime.GECertification.trace_lattice_kernel
#print axioms PPrime.GECertification.parity_obstruction_kernel
#print axioms PPrime.GECertification.rigidity_kernel
#print axioms PPrime.GECertification.schur131072_kernel
#print axioms PPrime.GECertification.anchors_kernel
#print axioms PPrime.GECertification.receipt_erfc_kernel
#print axioms PPrime.GECertification.spin_lattice_kernel
#print axioms PPrime.GECertification.ge_chain

-- GF certification round
#print axioms PPrime.GFCertification.kat35_kernel
#print axioms PPrime.GFCertification.heisenberg_kernel
#print axioms PPrime.GFCertification.thm5122_kernel
#print axioms PPrime.GFCertification.herbrand_kernel
#print axioms PPrime.GFCertification.d14_kernel
#print axioms PPrime.GFCertification.parity14_kernel
#print axioms PPrime.GFCertification.valuation_kernel
#print axioms PPrime.GFCertification.universality_kernel
#print axioms PPrime.GFCertification.exhaustion_kernel
#print axioms PPrime.GFCertification.schur262144_kernel
#print axioms PPrime.GFCertification.anchors_kernel
#print axioms PPrime.GFCertification.receipt_erfc_kernel
#print axioms PPrime.GFCertification.gf_chain

-- GG certification round
#print axioms PPrime.GGCertification.schur524288_kernel
#print axioms PPrime.GGCertification.unit_obstruction_kernel
#print axioms PPrime.GGCertification.d4_kernel
#print axioms PPrime.GGCertification.mod14_kernel
#print axioms PPrime.GGCertification.d4_parity_kernel
#print axioms PPrime.GGCertification.anchors_kernel
#print axioms PPrime.GGCertification.spin_kernel
#print axioms PPrime.GGCertification.lattice_kernel
#print axioms PPrime.GGCertification.receipt_kernel
#print axioms PPrime.GGCertification.heisenberg_kernel
#print axioms PPrime.GGCertification.valuation_kernel
#print axioms PPrime.GGCertification.resolvent_kernel
#print axioms PPrime.GGCertification.gg_chain

-- HH certification round
#print axioms PPrime.HHCertification.schur1048576_kernel
#print axioms PPrime.HHCertification.unit_obstruction_d5_kernel
#print axioms PPrime.HHCertification.d5_kernel
#print axioms PPrime.HHCertification.heisenberg_kernel
#print axioms PPrime.HHCertification.d5_parity_kernel
#print axioms PPrime.HHCertification.anchors_kernel
#print axioms PPrime.HHCertification.spin_kernel
#print axioms PPrime.HHCertification.lattice_kernel
#print axioms PPrime.HHCertification.receipt_kernel
#print axioms PPrime.HHCertification.herbrand_kernel
#print axioms PPrime.HHCertification.valuation_kernel
#print axioms PPrime.HHCertification.resolvent_kernel
#print axioms PPrime.HHCertification.hh_chain

-- II certification round
#print axioms PPrime.IICertification.schur2097152_kernel
#print axioms PPrime.IICertification.unit_obstruction_d7_kernel
#print axioms PPrime.IICertification.d7_kernel
#print axioms PPrime.IICertification.katz_J_kernel
#print axioms PPrime.IICertification.d7_parity_kernel
#print axioms PPrime.IICertification.anchors_kernel
#print axioms PPrime.IICertification.spin_kernel
#print axioms PPrime.IICertification.lattice_kernel
#print axioms PPrime.IICertification.receipt_kernel
#print axioms PPrime.IICertification.concentration_threshold_kernel
#print axioms PPrime.IICertification.valuation_kernel
#print axioms PPrime.IICertification.resolvent_kernel
#print axioms PPrime.IICertification.ii_chain

-- JJ certification round
#print axioms PPrime.JJCertification.kappa_exact_kernel
#print axioms PPrime.JJCertification.cstar_kernel
#print axioms PPrime.JJCertification.symbol_cancellation_kernel
#print axioms PPrime.JJCertification.tail_identity_kernel
#print axioms PPrime.JJCertification.spectral_audit_kernel
#print axioms PPrime.JJCertification.schur4194304_kernel
#print axioms PPrime.JJCertification.unit_obstruction_d11_kernel
#print axioms PPrime.JJCertification.d11_kernel
#print axioms PPrime.JJCertification.katz_J_d11_kernel
#print axioms PPrime.JJCertification.d11_parity_kernel
#print axioms PPrime.JJCertification.anchors_kernel
#print axioms PPrime.JJCertification.spin_kernel
#print axioms PPrime.JJCertification.lattice_kernel
#print axioms PPrime.JJCertification.receipt_kernel
#print axioms PPrime.JJCertification.unit_constant_kernel
#print axioms PPrime.JJCertification.valuation_kernel
#print axioms PPrime.JJCertification.resolvent_kernel
#print axioms PPrime.JJCertification.jj_chain

-- KK certification round
#print axioms PPrime.KKCertification.K0_kernel
#print axioms PPrime.KKCertification.diagonal_n1_kernel
#print axioms PPrime.KKCertification.diagonal_constant_kernel
#print axioms PPrime.KKCertification.L1_constant_kernel
#print axioms PPrime.KKCertification.eta_kernel
#print axioms PPrime.KKCertification.L2_Iminus_kernel
#print axioms PPrime.KKCertification.L2_Iplus_kernel
#print axioms PPrime.KKCertification.offdiag_constant_kernel
#print axioms PPrime.KKCertification.stationary_kernel
#print axioms PPrime.KKCertification.Phi_second_kernel
#print axioms PPrime.KKCertification.Ba_law_kernel
#print axioms PPrime.KKCertification.d22_kernel
#print axioms PPrime.KKCertification.d22_q2s_kernel
#print axioms PPrime.KKCertification.d22_phi_kernel
#print axioms PPrime.KKCertification.deficit_kernel
#print axioms PPrime.KKCertification.gf_kernel
#print axioms PPrime.KKCertification.d22_S6_kernel
#print axioms PPrime.KKCertification.schur8388608_kernel
#print axioms PPrime.KKCertification.anchors_kernel
#print axioms PPrime.KKCertification.spin_kernel
#print axioms PPrime.KKCertification.lattice_kernel
#print axioms PPrime.KKCertification.receipt_kernel
#print axioms PPrime.KKCertification.eta2_kernel
#print axioms PPrime.KKCertification.kk_chain

-- LL certification round
#print axioms PPrime.LLCertification.LG1_kernel
#print axioms PPrime.LLCertification.LG2_psi_kernel
#print axioms PPrime.LLCertification.LG2_den_kernel
#print axioms PPrime.LLCertification.psi_pole_kernel
#print axioms PPrime.LLCertification.bessel_order_kernel
#print axioms PPrime.LLCertification.V1_kernel
#print axioms PPrime.LLCertification.olver_scale_kernel
#print axioms PPrime.LLCertification.Cder_kernel
#print axioms PPrime.LLCertification.Ig_kernel
#print axioms PPrime.LLCertification.w_kernel
#print axioms PPrime.LLCertification.logmeasure_kernel
#print axioms PPrime.LLCertification.strip_kernel
#print axioms PPrime.LLCertification.eta2_kernel
#print axioms PPrime.LLCertification.d37_kernel
#print axioms PPrime.LLCertification.d37_s_kernel
#print axioms PPrime.LLCertification.d37_rank_kernel
#print axioms PPrime.LLCertification.d37_h_kernel
#print axioms PPrime.LLCertification.d37_S4_kernel
#print axioms PPrime.LLCertification.lucas_swan_kernel
#print axioms PPrime.LLCertification.schur16777216_kernel
#print axioms PPrime.LLCertification.anchors82_kernel
#print axioms PPrime.LLCertification.anchors84_kernel
#print axioms PPrime.LLCertification.lattice32_kernel
#print axioms PPrime.LLCertification.spin32_kernel
#print axioms PPrime.LLCertification.receipt21_kernel
#print axioms PPrime.LLCertification.ll_chain

-- MM certification round
#print axioms PPrime.MMCertification.arcsin_pi_cancel_kernel
#print axioms PPrime.MMCertification.Cstar_upper_kernel
#print axioms PPrime.MMCertification.Cstar_lower_kernel
#print axioms PPrime.MMCertification.Sarcsin_kernel
#print axioms PPrime.MMCertification.tail_v1_kernel
#print axioms PPrime.MMCertification.olver_scale_kernel
#print axioms PPrime.MMCertification.olver_full_kernel
#print axioms PPrime.MMCertification.A2_lower_kernel
#print axioms PPrime.MMCertification.A2_upper_kernel
#print axioms PPrime.MMCertification.pole_res_kernel
#print axioms PPrime.MMCertification.pole_theorem_kernel
#print axioms PPrime.MMCertification.mertens_kernel
#print axioms PPrime.MMCertification.cM_kernel
#print axioms PPrime.MMCertification.d41_M_kernel
#print axioms PPrime.MMCertification.d41_n_kernel
#print axioms PPrime.MMCertification.d41_phi_kernel
#print axioms PPrime.MMCertification.d41_s_kernel
#print axioms PPrime.MMCertification.d41_rank_kernel
#print axioms PPrime.MMCertification.d41_h_kernel
#print axioms PPrime.MMCertification.d41_S4_kernel
#print axioms PPrime.MMCertification.d41_Q_kernel
#print axioms PPrime.MMCertification.anchors_C43_kernel
#print axioms PPrime.MMCertification.anchors_D43_kernel
#print axioms PPrime.MMCertification.anchors_D44_kernel
#print axioms PPrime.MMCertification.lattice36_kernel
#print axioms PPrime.MMCertification.spin36_kernel
#print axioms PPrime.MMCertification.mm_chain

-- MM certification round

-- MM certification round

-- NN certification round
#print axioms PPrime.NNCertification.A2_lam4_kernel
#print axioms PPrime.NNCertification.A2_lam16_kernel
#print axioms PPrime.NNCertification.K0half_upper_kernel
#print axioms PPrime.NNCertification.K0half_lower_kernel
#print axioms PPrime.NNCertification.pole_constant_kernel
#print axioms PPrime.NNCertification.tail_bound_kernel
#print axioms PPrime.NNCertification.resonant_tail_kernel
#print axioms PPrime.NNCertification.alpha_kernel
#print axioms PPrime.NNCertification.exponent_kernel
#print axioms PPrime.NNCertification.cancel_lam12_kernel
#print axioms PPrime.NNCertification.c0_lam4_kernel
#print axioms PPrime.NNCertification.c0_lam12_kernel
#print axioms PPrime.NNCertification.d43_M_kernel
#print axioms PPrime.NNCertification.d43_n_kernel
#print axioms PPrime.NNCertification.d43_phi_kernel
#print axioms PPrime.NNCertification.d43_s_kernel
#print axioms PPrime.NNCertification.d43_rank_kernel
#print axioms PPrime.NNCertification.d43_h_kernel
#print axioms PPrime.NNCertification.d43_S1_kernel
#print axioms PPrime.NNCertification.d43_S4_kernel
#print axioms PPrime.NNCertification.d43_Q_kernel
#print axioms PPrime.NNCertification.anchors_C45_kernel
#print axioms PPrime.NNCertification.anchors_D45_kernel
#print axioms PPrime.NNCertification.anchors_D46_kernel
#print axioms PPrime.NNCertification.receipt23_kernel
#print axioms PPrime.NNCertification.erfc132_kernel
#print axioms PPrime.NNCertification.schur_R_kernel
#print axioms PPrime.NNCertification.lattice38_spin37_kernel
#print axioms PPrime.NNCertification.nn_chain

-- NN certification round

-- OO certification round
#print axioms PPrime.OOCertification.Cstar_kernel
#print axioms PPrime.OOCertification.Cs_kernel
#print axioms PPrime.OOCertification.CB_16_11_kernel
#print axioms PPrime.OOCertification.hessian_a2_kernel
#print axioms PPrime.OOCertification.stationary_a2_kernel
#print axioms PPrime.OOCertification.majorant_exponent_kernel
#print axioms PPrime.OOCertification.majorant_sum_kernel
#print axioms PPrime.OOCertification.zeta32_kernel
#print axioms PPrime.OOCertification.Cstar_8_11_kernel
#print axioms PPrime.OOCertification.delta4_power_kernel
#print axioms PPrime.OOCertification.d47_M_kernel
#print axioms PPrime.OOCertification.d47_n_kernel
#print axioms PPrime.OOCertification.d47_phi_kernel
#print axioms PPrime.OOCertification.d47_s_kernel
#print axioms PPrime.OOCertification.d47_rank_kernel
#print axioms PPrime.OOCertification.d47_dimR_kernel
#print axioms PPrime.OOCertification.d47_h_kernel
#print axioms PPrime.OOCertification.d47_S1_kernel
#print axioms PPrime.OOCertification.d47_S4_kernel
#print axioms PPrime.OOCertification.d47_Q_kernel
#print axioms PPrime.OOCertification.anchors_C47_kernel
#print axioms PPrime.OOCertification.anchors_D47_kernel
#print axioms PPrime.OOCertification.anchors_D48_kernel
#print axioms PPrime.OOCertification.receipt24_kernel
#print axioms PPrime.OOCertification.erfc138_kernel
#print axioms PPrime.OOCertification.schur_R_kernel
#print axioms PPrime.OOCertification.lattice40_spin38_kernel
#print axioms PPrime.OOCertification.H2_probe_kernel
#print axioms PPrime.OOCertification.oo_chain

-- PP certification round
#print axioms PPrime.PPCertification.C2_16_over_11pi_kernel
#print axioms PPrime.PPCertification.S_exact_kernel
#print axioms PPrime.PPCertification.sharp_sum_kernel
#print axioms PPrime.PPCertification.factor_kernel
#print axioms PPrime.PPCertification.a3_exclude_kernel
#print axioms PPrime.PPCertification.Cstar_kernel
#print axioms PPrime.PPCertification.Cs_kernel
#print axioms PPrime.PPCertification.hessian_a2_kernel
#print axioms PPrime.PPCertification.stationary_a2_kernel
#print axioms PPrime.PPCertification.series_zeta2_kernel
#print axioms PPrime.PPCertification.series_zeta6_kernel
#print axioms PPrime.PPCertification.d53_M_kernel
#print axioms PPrime.PPCertification.d53_n_kernel
#print axioms PPrime.PPCertification.d53_phi_kernel
#print axioms PPrime.PPCertification.d53_s_kernel
#print axioms PPrime.PPCertification.d53_rank_kernel
#print axioms PPrime.PPCertification.d53_dimR_kernel
#print axioms PPrime.PPCertification.d53_h_kernel
#print axioms PPrime.PPCertification.d53_S1_kernel
#print axioms PPrime.PPCertification.d53_S4_kernel
#print axioms PPrime.PPCertification.d53_Q_kernel
#print axioms PPrime.PPCertification.anchors_C49_kernel
#print axioms PPrime.PPCertification.anchors_D50_kernel
#print axioms PPrime.PPCertification.receipt25_kernel
#print axioms PPrime.PPCertification.erfc144_kernel
#print axioms PPrime.PPCertification.schur_R_kernel
#print axioms PPrime.PPCertification.lattice42_spin39_kernel
#print axioms PPrime.PPCertification.H2_probe_kernel
#print axioms PPrime.PPCertification.pp_chain

-- QQ certification round
#print axioms PPrime.QQCertification.c4_1_over_32pi2_kernel
#print axioms PPrime.QQCertification.j2_1_over_16pi_kernel
#print axioms PPrime.QQCertification.j4_15_over_512pi2_kernel
#print axioms PPrime.QQCertification.j6_315_over_8192pi3_kernel
#print axioms PPrime.QQCertification.c4_residue_identity_kernel
#print axioms PPrime.QQCertification.c1_sharp_sum_kernel
#print axioms PPrime.QQCertification.Cs_2Cstar_kernel
#print axioms PPrime.QQCertification.S_exact_kernel
#print axioms PPrime.QQCertification.Cstar_kernel
#print axioms PPrime.QQCertification.Ac_exponent_kernel
#print axioms PPrime.QQCertification.d59_M_kernel
#print axioms PPrime.QQCertification.d59_n_kernel
#print axioms PPrime.QQCertification.d59_phi_kernel
#print axioms PPrime.QQCertification.d59_s_kernel
#print axioms PPrime.QQCertification.d59_deg_kernel
#print axioms PPrime.QQCertification.d59_rank_kernel
#print axioms PPrime.QQCertification.d59_h_kernel
#print axioms PPrime.QQCertification.d59_S1_kernel
#print axioms PPrime.QQCertification.d59_S4_kernel
#print axioms PPrime.QQCertification.d59_vectors_kernel
#print axioms PPrime.QQCertification.anchors_C51_kernel
#print axioms PPrime.QQCertification.anchors_D51_kernel
#print axioms PPrime.QQCertification.anchors_C52_kernel
#print axioms PPrime.QQCertification.receipt26_kernel
#print axioms PPrime.QQCertification.erfc150_kernel
#print axioms PPrime.QQCertification.schur_R_kernel
#print axioms PPrime.QQCertification.lattice44_spin40_kernel
#print axioms PPrime.QQCertification.H2_probe_kernel
#print axioms PPrime.QQCertification.qq_chain

-- RR certification round
#print axioms PPrime.RRCertification.c8_exact_const_kernel
#print axioms PPrime.RRCertification.j8_rational_const_kernel
#print axioms PPrime.RRCertification.A6_zero_kernel
#print axioms PPrime.RRCertification.A4_twokappa_kernel
#print axioms PPrime.RRCertification.c2_16over11pi_kernel
#print axioms PPrime.RRCertification.c1_sharp_sum_kernel
#print axioms PPrime.RRCertification.Cs_2Cstar_kernel
#print axioms PPrime.RRCertification.exact_a_c1_kernel
#print axioms PPrime.RRCertification.exact_a_c0_kernel
#print axioms PPrime.RRCertification.exact_a_c2_kernel
#print axioms PPrime.RRCertification.Ac_exponent_kernel
#print axioms PPrime.RRCertification.d61_M_kernel
#print axioms PPrime.RRCertification.d61_n_kernel
#print axioms PPrime.RRCertification.d61_phi_kernel
#print axioms PPrime.RRCertification.d61_s_kernel
#print axioms PPrime.RRCertification.d61_deg_kernel
#print axioms PPrime.RRCertification.d61_rank_kernel
#print axioms PPrime.RRCertification.d61_dimR_kernel
#print axioms PPrime.RRCertification.d61_h_kernel
#print axioms PPrime.RRCertification.d61_S1_kernel
#print axioms PPrime.RRCertification.d61_S4_kernel
#print axioms PPrime.RRCertification.d61_deficit_kernel
#print axioms PPrime.RRCertification.d61_vectors_kernel
#print axioms PPrime.RRCertification.anchors_C53_kernel
#print axioms PPrime.RRCertification.anchors_C54_kernel
#print axioms PPrime.RRCertification.receipt27_kernel
#print axioms PPrime.RRCertification.erfc156_kernel
#print axioms PPrime.RRCertification.schur_R_kernel
#print axioms PPrime.RRCertification.rr_chain

-- SS certification round
#print axioms PPrime.SSCertification.c12_exact_const_kernel
#print axioms PPrime.SSCertification.j10_rational_const_kernel
#print axioms PPrime.SSCertification.A10_zero_kernel
#print axioms PPrime.SSCertification.chat12_kernel
#print axioms PPrime.SSCertification.chat4_kernel
#print axioms PPrime.SSCertification.chat8_kernel
#print axioms PPrime.SSCertification.r5_rational_kernel
#print axioms PPrime.SSCertification.c4_1_family_kernel
#print axioms PPrime.SSCertification.c2_16over11pi_kernel
#print axioms PPrime.SSCertification.c1_sharp_sum_kernel
#print axioms PPrime.SSCertification.Cs_2Cstar_kernel
#print axioms PPrime.SSCertification.exact_a_c1_kernel
#print axioms PPrime.SSCertification.exact_a_th2_t2_kernel
#print axioms PPrime.SSCertification.d67_M_kernel
#print axioms PPrime.SSCertification.d67_n_kernel
#print axioms PPrime.SSCertification.d67_phi_kernel
#print axioms PPrime.SSCertification.d67_s_kernel
#print axioms PPrime.SSCertification.d67_deg_kernel
#print axioms PPrime.SSCertification.d67_rank_kernel
#print axioms PPrime.SSCertification.d67_dimR_kernel
#print axioms PPrime.SSCertification.d67_h_kernel
#print axioms PPrime.SSCertification.d67_S1_kernel
#print axioms PPrime.SSCertification.d67_S4_kernel
#print axioms PPrime.SSCertification.d67_vectors_kernel
#print axioms PPrime.SSCertification.anchors_C55_kernel
#print axioms PPrime.SSCertification.anchors_C56_kernel
#print axioms PPrime.SSCertification.receipt28_kernel
#print axioms PPrime.SSCertification.schur_bound_kernel
#print axioms PPrime.SSCertification.ss_chain

-- TT certification round
#print axioms PPrime.TTCertification.c12_exact_const_kernel
#print axioms PPrime.TTCertification.chat12_correct_kernel
#print axioms PPrime.TTCertification.chat16_kernel
#print axioms PPrime.TTCertification.c16_over_k4_kernel
#print axioms PPrime.TTCertification.A12_nonzero_kernel
#print axioms PPrime.TTCertification.j12_rational_kernel
#print axioms PPrime.TTCertification.r6_rational_kernel
#print axioms PPrime.TTCertification.r7_rational_kernel
#print axioms PPrime.TTCertification.r8_rational_kernel
#print axioms PPrime.TTCertification.Ahat12_kernel
#print axioms PPrime.TTCertification.Ahat16_kernel
#print axioms PPrime.TTCertification.chat4_kernel
#print axioms PPrime.TTCertification.chat8_kernel
#print axioms PPrime.TTCertification.c1_sharp_sum_kernel
#print axioms PPrime.TTCertification.Cs_2Cstar_kernel
#print axioms PPrime.TTCertification.exact_a_t3_kernel
#print axioms PPrime.TTCertification.d71_M_kernel
#print axioms PPrime.TTCertification.d71_n_kernel
#print axioms PPrime.TTCertification.d71_phi_kernel
#print axioms PPrime.TTCertification.d71_s_kernel
#print axioms PPrime.TTCertification.d71_rank_kernel
#print axioms PPrime.TTCertification.d71_h_kernel
#print axioms PPrime.TTCertification.d71_S4_kernel
#print axioms PPrime.TTCertification.d71_vectors_kernel
#print axioms PPrime.TTCertification.anchors_C57_kernel
#print axioms PPrime.TTCertification.anchors_C58_kernel
#print axioms PPrime.TTCertification.receipt29_kernel
#print axioms PPrime.TTCertification.schur_envelope_kernel
#print axioms PPrime.TTCertification.tt_chain

-- UU certification round
#print axioms PPrime.UUCertification.d73_M_kernel
#print axioms PPrime.UUCertification.d73_n_kernel
#print axioms PPrime.UUCertification.d73_phi_kernel
#print axioms PPrime.UUCertification.d73_s_kernel
#print axioms PPrime.UUCertification.d73_rank_kernel
#print axioms PPrime.UUCertification.d73_dimR_kernel
#print axioms PPrime.UUCertification.d73_h_kernel
#print axioms PPrime.UUCertification.d73_S4_kernel
#print axioms PPrime.UUCertification.d73_vectors_kernel
#print axioms PPrime.UUCertification.d73_rho_kernel
#print axioms PPrime.UUCertification.anchors_C59_kernel
#print axioms PPrime.UUCertification.anchors_C60_kernel
#print axioms PPrime.UUCertification.receipt30_kernel
#print axioms PPrime.UUCertification.receipt30_lower_kernel
#print axioms PPrime.UUCertification.erfc174_kernel
#print axioms PPrime.UUCertification.erfc174_omega_kernel
#print axioms PPrime.UUCertification.chat20_kernel
#print axioms PPrime.UUCertification.c20_over_k5_kernel
#print axioms PPrime.UUCertification.c20_float_kernel
#print axioms PPrime.UUCertification.Ahat20_kernel
#print axioms PPrime.UUCertification.r9_rational_kernel
#print axioms PPrime.UUCertification.r10_rational_kernel
#print axioms PPrime.UUCertification.lattice51_kernel
#print axioms PPrime.UUCertification.lattice52_kernel
#print axioms PPrime.UUCertification.spin44_swan_kernel
#print axioms PPrime.UUCertification.probe_maxC_kernel
#print axioms PPrime.UUCertification.exact_a_t3_kernel
#print axioms PPrime.UUCertification.schur_envelope_kernel
#print axioms PPrime.UUCertification.uu_chain

-- VV certification round
#print axioms PPrime.VVCertification.c41_over_kappa_kernel
#print axioms PPrime.VVCertification.c42_over_kappa_kernel
#print axioms PPrime.VVCertification.c43_over_kappa_kernel
#print axioms PPrime.VVCertification.c40_over_kappa_kernel
#print axioms PPrime.VVCertification.c41_float_kernel
#print axioms PPrime.VVCertification.c42_over_kappa_neg_kernel
#print axioms PPrime.VVCertification.c43_over_kappa_lb_kernel
#print axioms PPrime.VVCertification.R_at_zero_kernel
#print axioms PPrime.VVCertification.R_at_zero_lb_kernel
#print axioms PPrime.VVCertification.delta_num_a_kernel
#print axioms PPrime.VVCertification.delta_num_b_kernel
#print axioms PPrime.VVCertification.delta_den_64_kernel
#print axioms PPrime.VVCertification.delta_den_256_kernel
#print axioms PPrime.VVCertification.delta_den_384_kernel
#print axioms PPrime.VVCertification.c4_num_const_kernel
#print axioms PPrime.VVCertification.c4_num_t_kernel
#print axioms PPrime.VVCertification.c4_num_t2_kernel
#print axioms PPrime.VVCertification.c4_num_t3_kernel
#print axioms PPrime.VVCertification.c4_num_t4_kernel
#print axioms PPrime.VVCertification.c4_den_pole_kernel
#print axioms PPrime.VVCertification.hyper_ratio_k1_kernel
#print axioms PPrime.VVCertification.hyper_ratio_k2_kernel
#print axioms PPrime.VVCertification.hyper_ratio_k3_kernel
#print axioms PPrime.VVCertification.hyper_ratio_k4_kernel
#print axioms PPrime.VVCertification.r6_rational_kernel
#print axioms PPrime.VVCertification.kstar_kernel
#print axioms PPrime.VVCertification.kstar_pred_kernel
#print axioms PPrime.VVCertification.rem_checks_kernel
#print axioms PPrime.VVCertification.vv_chain

-- WW certification round
#print axioms PPrime.WWCertification.c8_zero_over_k2_kernel
#print axioms PPrime.WWCertification.c81_over_k2_kernel
#print axioms PPrime.WWCertification.c82_over_k2_kernel
#print axioms PPrime.WWCertification.c83_over_k2_kernel
#print axioms PPrime.WWCertification.c8_den_pole_order_kernel
#print axioms PPrime.WWCertification.c8_num_degree_kernel
#print axioms PPrime.WWCertification.c8_palindrome_endpoints_kernel
#print axioms PPrime.WWCertification.c8_middle_coeff_kernel
#print axioms PPrime.WWCertification.recip_c4_exponent_kernel
#print axioms PPrime.WWCertification.recip_c8_exponent_kernel
#print axioms PPrime.WWCertification.stokes_s1_squared_kernel
#print axioms PPrime.WWCertification.borel_C_sq_pi_kernel
#print axioms PPrime.WWCertification.kstar_sharp_kernel
#print axioms PPrime.WWCertification.kstar_tentative_kernel
#print axioms PPrime.WWCertification.sharp_exponent_z_kernel
#print axioms PPrime.WWCertification.universal_const_sq_kernel
#print axioms PPrime.WWCertification.d79_s_kernel
#print axioms PPrime.WWCertification.d79_rank_kernel
#print axioms PPrime.WWCertification.d79_phi_kernel
#print axioms PPrime.WWCertification.d79_vectors_kernel
#print axioms PPrime.WWCertification.d79_S4_over_d_kernel
#print axioms PPrime.WWCertification.anchor_C61_div_kernel
#print axioms PPrime.WWCertification.spin45_swan_kernel
#print axioms PPrime.WWCertification.lattice53_kernel
#print axioms PPrime.WWCertification.chat24_over_k6_kernel
#print axioms PPrime.WWCertification.CK_bound_vs_2pow_kernel
#print axioms PPrime.WWCertification.erfc_1e180_kernel
#print axioms PPrime.WWCertification.receipt_1e31_kernel
#print axioms PPrime.WWCertification.probe_C_bound_kernel
#print axioms PPrime.WWCertification.schur_falsifier_kernel
#print axioms PPrime.WWCertification.schur_2p32_first_kernel
#print axioms PPrime.WWCertification.ww_chain

-- XX certification round
#print axioms PPrime.XXCertification.c12_zero_over_k3_kernel
#print axioms PPrime.XXCertification.c121_over_k3_kernel
#print axioms PPrime.XXCertification.c122_over_k3_kernel
#print axioms PPrime.XXCertification.c123_over_k3_kernel
#print axioms PPrime.XXCertification.c12_den_pole_order_kernel
#print axioms PPrime.XXCertification.c12_num_degree_kernel
#print axioms PPrime.XXCertification.c12_palindrome_endpoints_kernel
#print axioms PPrime.XXCertification.c12_R0_scaled_kernel
#print axioms PPrime.XXCertification.c12_limit_scaled_kernel
#print axioms PPrime.XXCertification.recip_c12_exponent_kernel
#print axioms PPrime.XXCertification.lambda_g_second_kernel
#print axioms PPrime.XXCertification.lambda_F2_over_u_kernel
#print axioms PPrime.XXCertification.lambda_s2_inverse_kernel
#print axioms PPrime.XXCertification.univ_const_identity_kernel
#print axioms PPrime.XXCertification.univ_float_sq_kernel
#print axioms PPrime.XXCertification.terminant_kstar_200_kernel
#print axioms PPrime.XXCertification.d83_rank_full_kernel
#print axioms PPrime.XXCertification.d83_s_kernel
#print axioms PPrime.XXCertification.d83_phi_kernel
#print axioms PPrime.XXCertification.d83_vectors_kernel
#print axioms PPrime.XXCertification.d83_S4_over_d_kernel
#print axioms PPrime.XXCertification.anchor_C63_div_kernel
#print axioms PPrime.XXCertification.anchor_C64_div_kernel
#print axioms PPrime.XXCertification.spin46_swan_kernel
#print axioms PPrime.XXCertification.lattice55_kernel
#print axioms PPrime.XXCertification.chat28_over_k7_kernel
#print axioms PPrime.XXCertification.CK_bound_vs_concavity_kernel
#print axioms PPrime.XXCertification.erfc_1e200_kernel
#print axioms PPrime.XXCertification.receipt_1e33_kernel
#print axioms PPrime.XXCertification.probe_C_bound_kernel
#print axioms PPrime.XXCertification.schur_2p32_second_kernel
#print axioms PPrime.XXCertification.schur_2p32_max_kernel
#print axioms PPrime.XXCertification.c12_holdouts_kernel
#print axioms PPrime.XXCertification.recip12_pairs_kernel
#print axioms PPrime.XXCertification.pod_kernel_constant_kernel
#print axioms PPrime.XXCertification.xx_chain

-- YY certification round
#print axioms PPrime.YYCertification.c16_zero_over_k4_kernel
#print axioms PPrime.YYCertification.c161_over_k4_kernel
#print axioms PPrime.YYCertification.c162_over_k4_kernel
#print axioms PPrime.YYCertification.c163_over_k4_kernel
#print axioms PPrime.YYCertification.c164_over_k4_kernel
#print axioms PPrime.YYCertification.c16_den_pole_order_kernel
#print axioms PPrime.YYCertification.c16_num_degree_kernel
#print axioms PPrime.YYCertification.c16_limit_scaled_kernel
#print axioms PPrime.YYCertification.recip_c16_exponent_kernel
#print axioms PPrime.YYCertification.c16_holdouts_kernel
#print axioms PPrime.YYCertification.lower_order_consistency_33_kernel
#print axioms PPrime.YYCertification.univ_B_inf_scaled_kernel
#print axioms PPrime.YYCertification.univ_d_scaled_kernel
#print axioms PPrime.YYCertification.univ_Im_a2_kernel
#print axioms PPrime.YYCertification.univ_Re_a2_kernel
#print axioms PPrime.YYCertification.univ_a2_abs_sq_kernel
#print axioms PPrime.YYCertification.subleading_p_eff_kernel
#print axioms PPrime.YYCertification.subleading_alpha_kernel
#print axioms PPrime.YYCertification.subleading_falsifier_300_kernel
#print axioms PPrime.YYCertification.subleading_high_rho_kernel
#print axioms PPrime.YYCertification.uniform_aB2_identity_kernel
#print axioms PPrime.YYCertification.uniform_F2_over_u_kernel
#print axioms PPrime.YYCertification.uniform_dwdx2_kernel
#print axioms PPrime.YYCertification.uniform_lambda_breakdown_kernel
#print axioms PPrime.YYCertification.uniform_endpoint_suppression_kernel
#print axioms PPrime.YYCertification.rank89_full_minus_one_kernel
#print axioms PPrime.YYCertification.rank89_s_kernel
#print axioms PPrime.YYCertification.rank89_phi_kernel
#print axioms PPrime.YYCertification.rank89_vectors_kernel
#print axioms PPrime.YYCertification.rank89_S4_over_d_kernel
#print axioms PPrime.YYCertification.rank_orbit_equivalence_kernel
#print axioms PPrime.YYCertification.anchor_C65_div_kernel
#print axioms PPrime.YYCertification.anchor_C66_div_kernel
#print axioms PPrime.YYCertification.spin47_swan_kernel
#print axioms PPrime.YYCertification.lattice57_kernel
#print axioms PPrime.YYCertification.chat32_over_k8_kernel
#print axioms PPrime.YYCertification.CK_fifth_order_valid_kernel
#print axioms PPrime.YYCertification.erfc_1e220_kernel
#print axioms PPrime.YYCertification.receipt_1e35_kernel
#print axioms PPrime.YYCertification.probe_C_bound_kernel
#print axioms PPrime.YYCertification.yy_chain

-- ZZ certification round
#print axioms PPrime.ZZCertification.c20_zero_over_k5_kernel
#print axioms PPrime.ZZCertification.c201_over_k5_kernel
#print axioms PPrime.ZZCertification.c202_over_k5_kernel
#print axioms PPrime.ZZCertification.c203_over_k5_kernel
#print axioms PPrime.ZZCertification.c204_over_k5_kernel
#print axioms PPrime.ZZCertification.c205_over_k5_kernel
#print axioms PPrime.ZZCertification.c20_chat_identity_kernel
#print axioms PPrime.ZZCertification.c20_den_pole_order_kernel
#print axioms PPrime.ZZCertification.c20_num_degree_kernel
#print axioms PPrime.ZZCertification.c20_holdouts_kernel
#print axioms PPrime.ZZCertification.c20_recip_exponent_kernel
#print axioms PPrime.ZZCertification.c20_limit_scaled_kernel
#print axioms PPrime.ZZCertification.lower_order_consistency_53_kernel
#print axioms PPrime.ZZCertification.F1_exact_endpoint_kernel
#print axioms PPrime.ZZCertification.F2_doublefactorial_kernel
#print axioms PPrime.ZZCertification.F4_doublefactorial_kernel
#print axioms PPrime.ZZCertification.F6_doublefactorial_kernel
#print axioms PPrime.ZZCertification.Fs_closed_form_m5_kernel
#print axioms PPrime.ZZCertification.F3_at_zero_kernel
#print axioms PPrime.ZZCertification.F5_at_zero_kernel
#print axioms PPrime.ZZCertification.phi2_theta2_identity_kernel
#print axioms PPrime.ZZCertification.theta4_3phi4_identity_kernel
#print axioms PPrime.ZZCertification.a2_Re_kernel
#print axioms PPrime.ZZCertification.a2_Im_kernel
#print axioms PPrime.ZZCertification.a4_Re_kernel
#print axioms PPrime.ZZCertification.a4_Im_kernel
#print axioms PPrime.ZZCertification.a4_abs_sq_kernel
#print axioms PPrime.ZZCertification.d1_kernel
#print axioms PPrime.ZZCertification.d2_corrected_kernel
#print axioms PPrime.ZZCertification.d2_beta_weight_ratio_kernel
#print axioms PPrime.ZZCertification.p_eff_kernel
#print axioms PPrime.ZZCertification.rank61_closed_kernel
#print axioms PPrime.ZZCertification.rank101_closed_kernel
#print axioms PPrime.ZZCertification.rank103_closed_kernel
#print axioms PPrime.ZZCertification.rank127_closed_kernel
#print axioms PPrime.ZZCertification.cyclotomic_row_103_kernel
#print axioms PPrime.ZZCertification.anchor_C67_div_kernel
#print axioms PPrime.ZZCertification.anchor_C68_div_kernel
#print axioms PPrime.ZZCertification.spin48_swan_kernel
#print axioms PPrime.ZZCertification.chat36_over_k9_kernel
#print axioms PPrime.ZZCertification.CK7_valid_kernel
#print axioms PPrime.ZZCertification.erfc_1e240_kernel
#print axioms PPrime.ZZCertification.receipt_1e37_kernel
#print axioms PPrime.ZZCertification.probe_C_bound_kernel
#print axioms PPrime.ZZCertification.rank_branches_6_kernel
#print axioms PPrime.ZZCertification.zz_chain

-- AAA certification round
#print axioms PPrime.AAACertification.c24_zero_over_k6_kernel
#print axioms PPrime.AAACertification.c241_over_k6_kernel
#print axioms PPrime.AAACertification.c242_over_k6_kernel
#print axioms PPrime.AAACertification.c243_over_k6_kernel
#print axioms PPrime.AAACertification.c244_over_k6_kernel
#print axioms PPrime.AAACertification.c245_over_k6_kernel
#print axioms PPrime.AAACertification.c24_chat_identity_kernel
#print axioms PPrime.AAACertification.c24_den_pole_order_kernel
#print axioms PPrime.AAACertification.c24_num_degree_kernel
#print axioms PPrime.AAACertification.c24_holdouts_kernel
#print axioms PPrime.AAACertification.c24_recip_exponent_kernel
#print axioms PPrime.AAACertification.c24_limit_scaled_kernel
#print axioms PPrime.AAACertification.lower_order_consistency_73_kernel
#print axioms PPrime.AAACertification.bracket_c1_kernel
#print axioms PPrime.AAACertification.bracket_c2_kernel
#print axioms PPrime.AAACertification.bracket_c3_kernel
#print axioms PPrime.AAACertification.bracket_c4_kernel
#print axioms PPrime.AAACertification.bracket_finf_times_sqrt2_kernel
#print axioms PPrime.AAACertification.delta0_bracket_u2_kernel
#print axioms PPrime.AAACertification.delta2_bracket_u3_kernel
#print axioms PPrime.AAACertification.beta_identity_G_kernel
#print axioms PPrime.AAACertification.d1_kernel
#print axioms PPrime.AAACertification.d2_kernel
#print axioms PPrime.AAACertification.d3_kernel
#print axioms PPrime.AAACertification.weight_s1_kernel
#print axioms PPrime.AAACertification.weight_s2_kernel
#print axioms PPrime.AAACertification.weight_s3_kernel
#print axioms PPrime.AAACertification.a2_verbatim_kernel
#print axioms PPrime.AAACertification.a4_Re_kernel
#print axioms PPrime.AAACertification.a4_Im_kernel
#print axioms PPrime.AAACertification.a6_Re_kernel
#print axioms PPrime.AAACertification.a6_Im_kernel
#print axioms PPrime.AAACertification.a8_alpha_degree_kernel
#print axioms PPrime.AAACertification.shift_leading_a8_kernel
#print axioms PPrime.AAACertification.L_u1_kernel
#print axioms PPrime.AAACertification.L_u2_kernel
#print axioms PPrime.AAACertification.A_n_a1_kernel
#print axioms PPrime.AAACertification.A_n_a2_kernel
#print axioms PPrime.AAACertification.phi6_pairing_coefficient_kernel
#print axioms PPrime.AAACertification.cyclotomic_bound_d61_kernel
#print axioms PPrime.AAACertification.rank131_closed_kernel
#print axioms PPrime.AAACertification.rank137_closed_kernel
#print axioms PPrime.AAACertification.rank139_closed_kernel
#print axioms PPrime.AAACertification.rank149_closed_kernel
#print axioms PPrime.AAACertification.anchor_C69_div_kernel
#print axioms PPrime.AAACertification.anchor_C70_div_kernel
#print axioms PPrime.AAACertification.chat40_rational_kernel
#print axioms PPrime.AAACertification.CK9_valid_kernel
#print axioms PPrime.AAACertification.erfc_1e260_kernel
#print axioms PPrime.AAACertification.receipt_1e39_kernel
#print axioms PPrime.AAACertification.probe_C_bound_kernel
#print axioms PPrime.AAACertification.spin49_swan_kernel
#print axioms PPrime.AAACertification.aaa_chain

-- BBB certification round
#print axioms PPrime.BBBCertification.c28_zero_over_k7_kernel
#print axioms PPrime.BBBCertification.c281_over_k7_kernel
#print axioms PPrime.BBBCertification.c282_over_k7_kernel
#print axioms PPrime.BBBCertification.c283_over_k7_kernel
#print axioms PPrime.BBBCertification.c284_over_k7_kernel
#print axioms PPrime.BBBCertification.c285_over_k7_kernel
#print axioms PPrime.BBBCertification.c28_chat_identity_kernel
#print axioms PPrime.BBBCertification.c28_den_pole_order_kernel
#print axioms PPrime.BBBCertification.c28_num_degree_kernel
#print axioms PPrime.BBBCertification.c28_holdouts_kernel
#print axioms PPrime.BBBCertification.c28_recip_exponent_kernel
#print axioms PPrime.BBBCertification.lower_order_consistency_93_kernel
#print axioms PPrime.BBBCertification.bracket_c1_kernel
#print axioms PPrime.BBBCertification.bracket_c2_kernel
#print axioms PPrime.BBBCertification.bracket_c3_kernel
#print axioms PPrime.BBBCertification.bracket_c4_kernel
#print axioms PPrime.BBBCertification.bracket_c5_kernel
#print axioms PPrime.BBBCertification.L_u5_kernel
#print axioms PPrime.BBBCertification.L_u4_kernel
#print axioms PPrime.BBBCertification.ell_1_kernel
#print axioms PPrime.BBBCertification.ell_2_kernel
#print axioms PPrime.BBBCertification.ell_3_kernel
#print axioms PPrime.BBBCertification.ell_4_kernel
#print axioms PPrime.BBBCertification.ell_5_kernel
#print axioms PPrime.BBBCertification.ell_6_kernel
#print axioms PPrime.BBBCertification.T1_u5_Re_kernel
#print axioms PPrime.BBBCertification.absT1_u5_kernel
#print axioms PPrime.BBBCertification.a10_constant_g5_kernel
#print axioms PPrime.BBBCertification.a10_lam10_coeff_kernel
#print axioms PPrime.BBBCertification.a10_alpha_degree_kernel
#print axioms PPrime.BBBCertification.a10_shift_leading_kernel
#print axioms PPrime.BBBCertification.a2_verbatim_kernel
#print axioms PPrime.BBBCertification.phi8_pairing_coefficient_kernel
#print axioms PPrime.BBBCertification.exceptional_E_formula_kernel
#print axioms PPrime.BBBCertification.parseval_e26_d157_kernel
#print axioms PPrime.BBBCertification.sharp_center_e26_d157_kernel
#print axioms PPrime.BBBCertification.sharp_bound_squared_e26_kernel
#print axioms PPrime.BBBCertification.C_e_d_leading_kernel
#print axioms PPrime.BBBCertification.rank151_closed_kernel
#print axioms PPrime.BBBCertification.rank157_closed_kernel
#print axioms PPrime.BBBCertification.rank163_closed_kernel
#print axioms PPrime.BBBCertification.rank167_closed_kernel
#print axioms PPrime.BBBCertification.rank173_closed_kernel
#print axioms PPrime.BBBCertification.rank61_Nlt_e_kernel
#print axioms PPrime.BBBCertification.anchor_C70_div_kernel
#print axioms PPrime.BBBCertification.anchor_C71_div_kernel
#print axioms PPrime.BBBCertification.chat44_rational_kernel
#print axioms PPrime.BBBCertification.chat44_over_k11_scaled_kernel
#print axioms PPrime.BBBCertification.CK11_valid_kernel
#print axioms PPrime.BBBCertification.erfc_1e280_kernel
#print axioms PPrime.BBBCertification.receipt_1e41_kernel
#print axioms PPrime.BBBCertification.probe_C_bound_kernel
#print axioms PPrime.BBBCertification.lattice_63_kernel
#print axioms PPrime.BBBCertification.lattice_64_kernel
#print axioms PPrime.BBBCertification.spin50_swan_kernel
#print axioms PPrime.BBBCertification.rho8000_pending_kernel
#print axioms PPrime.BBBCertification.f_slope_scaled_kernel
#print axioms PPrime.BBBCertification.pairing_7_points_kernel
#print axioms PPrime.BBBCertification.new_rank_branches_5_kernel
#print axioms PPrime.BBBCertification.N_lt_e_branches_13_kernel
#print axioms PPrime.BBBCertification.exclusions_total_kernel
#print axioms PPrime.BBBCertification.bbb_chain

-- CCC certification round
#print axioms PPrime.CCCCertification.c6_exact_kernel
#print axioms PPrime.CCCCertification.c6_times_8192_kernel
#print axioms PPrime.CCCCertification.L_u6_exact_kernel
#print axioms PPrime.CCCCertification.ell6_kernel
#print axioms PPrime.CCCCertification.bracket_c5_kernel
#print axioms PPrime.CCCCertification.g2_scaled_kernel
#print axioms PPrime.CCCCertification.a12_lam12_coeff_kernel
#print axioms PPrime.CCCCertification.a12_alpha_degree_kernel
#print axioms PPrime.CCCCertification.a12_constant_scaled_kernel
#print axioms PPrime.CCCCertification.c32_chat_scaled_kernel
#print axioms PPrime.CCCCertification.c32_den_pole_order_kernel
#print axioms PPrime.CCCCertification.c32_num_degree_kernel
#print axioms PPrime.CCCCertification.c32_fitting_points_kernel
#print axioms PPrime.CCCCertification.c32_assembly_points_kernel
#print axioms PPrime.CCCCertification.c32_recip_exponent_kernel
#print axioms PPrime.CCCCertification.pairing_coeff_945_kernel
#print axioms PPrime.CCCCertification.pairing_matched_kernel
#print axioms PPrime.CCCCertification.strict_threshold_branches_kernel
#print axioms PPrime.CCCCertification.primes_scanned_kernel
#print axioms PPrime.CCCCertification.sharp_true_kernel
#print axioms PPrime.CCCCertification.aaa_true_kernel
#print axioms PPrime.CCCCertification.N_lt_e_branches_kernel
#print axioms PPrime.CCCCertification.l2_necessary_all_kernel
#print axioms PPrime.CCCCertification.no_counterexample_sufficiency_kernel
#print axioms PPrime.CCCCertification.anchor_C72_div_kernel
#print axioms PPrime.CCCCertification.anchor_C73_div_kernel
#print axioms PPrime.CCCCertification.chat48_rational_kernel
#print axioms PPrime.CCCCertification.CK13_valid_kernel
#print axioms PPrime.CCCCertification.erfc_1e300_kernel
#print axioms PPrime.CCCCertification.receipt_1e43_kernel
#print axioms PPrime.CCCCertification.probe_primes_26_kernel
#print axioms PPrime.CCCCertification.exclusions_total_kernel
#print axioms PPrime.CCCCertification.ledger_rows_kernel
#print axioms PPrime.CCCCertification.eps32_pade_delimited_kernel
#print axioms PPrime.CCCCertification.seventh_order_delimited_kernel
#print axioms PPrime.CCCCertification.rank_general_law_retained_kernel
#print axioms PPrime.CCCCertification.six_order_c1_c6_kernel
#print axioms PPrime.CCCCertification.c28_reciprocity_retained_kernel
#print axioms PPrime.CCCCertification.gap_closures_12_kernel
#print axioms PPrime.CCCCertification.nextsteps_5_kernel
#print axioms PPrime.CCCCertification.new_exclusions_6_kernel
#print axioms PPrime.CCCCertification.abc_0_kernel
#print axioms PPrime.CCCCertification.ccc_chain

#print axioms PPrime.EEECertification.jacobi_lam1_k2
#print axioms PPrime.EEECertification.jacobi_lam2_k2
#print axioms PPrime.EEECertification.hankel_D3_k2
#print axioms PPrime.EEECertification.hankel_D3_k3
#print axioms PPrime.EEECertification.hankel_D4_k0
#print axioms PPrime.EEECertification.ratio_R_k2
#print axioms PPrime.EEECertification.logconv_gap_k2
#print axioms PPrime.EEECertification.conductor_k2
#print axioms PPrime.EEECertification.swan_k2
#print axioms PPrime.EEECertification.kappa_eff_k2
#print axioms PPrime.EEECertification.gap_closures_12
#print axioms PPrime.EEECertification.new_exclusions_4
#print axioms PPrime.EEECertification.nextsteps_5
#print axioms PPrime.EEECertification.abc_0
#print axioms PPrime.EEECertification.eee_chain

#print axioms PPrime.FFFCertification.schurweyl_C5
#print axioms PPrime.FFFCertification.crossing_defect_k4
#print axioms PPrime.FFFCertification.TL_dim_C4
#print axioms PPrime.FFFCertification.free_r3_C
#print axioms PPrime.FFFCertification.free_a3
#print axioms PPrime.FFFCertification.free_uniform_r2_eps2
#print axioms PPrime.FFFCertification.verblunsky_alpha0_k2
#print axioms PPrime.FFFCertification.verblunsky_alpha1_k2
#print axioms PPrime.FFFCertification.verblunsky_alpha2_k3
#print axioms PPrime.FFFCertification.toeplitz_D2_k0
#print axioms PPrime.FFFCertification.toeplitz_D3_k1
#print axioms PPrime.FFFCertification.FH_exponent_k2
#print axioms PPrime.FFFCertification.zero_lattice_L3_k2
#print axioms PPrime.FFFCertification.zero_lattice_L2_k3
#print axioms PPrime.FFFCertification.diagonal_S4_minus_C4
#print axioms PPrime.FFFCertification.gap_closures_12
#print axioms PPrime.FFFCertification.new_exclusions_4
#print axioms PPrime.FFFCertification.nextsteps_5
#print axioms PPrime.FFFCertification.abc_0
#print axioms PPrime.FFFCertification.fff_chain

#print axioms PPrime.GGGCertification.mu1_exact
#print axioms PPrime.GGGCertification.Q1_over_S
#print axioms PPrime.GGGCertification.P_threshold_g1e6
#print axioms PPrime.GGGCertification.crossing_d3
#print axioms PPrime.GGGCertification.crossing_d4
#print axioms PPrime.GGGCertification.crossing_d5
#print axioms PPrime.GGGCertification.crossing_d6
#print axioms PPrime.GGGCertification.hook_bound_k6
#print axioms PPrime.GGGCertification.hook_over_Catalan_k6
#print axioms PPrime.GGGCertification.TL_modules_k8
#print axioms PPrime.GGGCertification.EGF_C4_coeff
#print axioms PPrime.GGGCertification.EGF_d5_coeff
#print axioms PPrime.GGGCertification.r2_max_Weil
#print axioms PPrime.GGGCertification.mu2_max_Weil
#print axioms PPrime.GGGCertification.gap_closures_12
#print axioms PPrime.GGGCertification.new_exclusions_6
#print axioms PPrime.GGGCertification.nextsteps_5
#print axioms PPrime.GGGCertification.abc_0
#print axioms PPrime.GGGCertification.ggg_chain

#print axioms PPrime.HHHCertification.dimH1_k1
#print axioms PPrime.HHHCertification.dimH1_k2
#print axioms PPrime.HHHCertification.dimH1_k3
#print axioms PPrime.HHHCertification.dimH1_k4
#print axioms PPrime.HHHCertification.dimH1_k5
#print axioms PPrime.HHHCertification.swan_inf_k4
#print axioms PPrime.HHHCertification.kappa_eff_k4
#print axioms PPrime.HHHCertification.extremal_K3_lower
#print axioms PPrime.HHHCertification.extremal_K3_upper
#print axioms PPrime.HHHCertification.C3_inside
#print axioms PPrime.HHHCertification.extremal_K4_lower
#print axioms PPrime.HHHCertification.extremal_K4_upper
#print axioms PPrime.HHHCertification.C4_inside
#print axioms PPrime.HHHCertification.poisson_k2_M3
#print axioms PPrime.HHHCertification.poisson_lead_k2_M3
#print axioms PPrime.HHHCertification.corr_sum_k3
#print axioms PPrime.HHHCertification.corr_sum_k4
#print axioms PPrime.HHHCertification.TL_gamma2_exact
#print axioms PPrime.HHHCertification.TL_gamma4_exact
#print axioms PPrime.HHHCertification.gap_closures_12
#print axioms PPrime.HHHCertification.new_exclusions_6
#print axioms PPrime.HHHCertification.nextsteps_5
#print axioms PPrime.HHHCertification.abc_0
#print axioms PPrime.HHHCertification.hhh_chain

#print axioms PPrime.IIICertification.Nfail_m4_M2
#print axioms PPrime.IIICertification.Nfail_m6_M3
#print axioms PPrime.IIICertification.Nfail_odd_zero
#print axioms PPrime.IIICertification.Tk1_k5
#print axioms PPrime.IIICertification.Tk1_k4
#print axioms PPrime.IIICertification.Tk2_M2
#print axioms PPrime.IIICertification.Tk2_M3
#print axioms PPrime.IIICertification.A2nu_C3
#print axioms PPrime.IIICertification.NC_orbits_n4
#print axioms PPrime.IIICertification.NC_orbits_n6
#print axioms PPrime.IIICertification.NC_orbits_n8
#print axioms PPrime.IIICertification.Fix_c
#print axioms PPrime.IIICertification.pair_orbits_k5
#print axioms PPrime.IIICertification.pair_orbits_k7
#print axioms PPrime.IIICertification.cross_fixed
#print axioms PPrime.IIICertification.F_r2_k2
#print axioms PPrime.IIICertification.F_r2_k4
#print axioms PPrime.IIICertification.F_r3_k2
#print axioms PPrime.IIICertification.F_r3_k3
#print axioms PPrime.IIICertification.F_r5_k4
#print axioms PPrime.IIICertification.extremal_mu3
#print axioms PPrime.IIICertification.extremal_mu4
#print axioms PPrime.IIICertification.gap_closures_12
#print axioms PPrime.IIICertification.new_exclusions_6
#print axioms PPrime.IIICertification.nextsteps_5
#print axioms PPrime.IIICertification.abc_0
#print axioms PPrime.IIICertification.iii_chain

#print axioms PPrime.JJJCertification.L_5_1
#print axioms PPrime.JJJCertification.L_8_1
#print axioms PPrime.JJJCertification.L_8_2
#print axioms PPrime.JJJCertification.L_rowsum_5
#print axioms PPrime.JJJCertification.Linv_4_2
#print axioms PPrime.JJJCertification.Linv_5_3
#print axioms PPrime.JJJCertification.Lucas_8
#print axioms PPrime.JJJCertification.Lucas_10
#print axioms PPrime.JJJCertification.Lucas_20
#print axioms PPrime.JJJCertification.c_L0
#print axioms PPrime.JJJCertification.central_binomial_5
#print axioms PPrime.JJJCertification.FFF_kernel_coeff
#print axioms PPrime.JJJCertification.P_k3
#print axioms PPrime.JJJCertification.P_k4
#print axioms PPrime.JJJCertification.two_C3
#print axioms PPrime.JJJCertification.Dcirc_4_1
#print axioms PPrime.JJJCertification.Dcirc_3_3
#print axioms PPrime.JJJCertification.d_8
#print axioms PPrime.JJJCertification.d_12
#print axioms PPrime.JJJCertification.hook_k5
#print axioms PPrime.JJJCertification.equiv_k5
#print axioms PPrime.JJJCertification.DS_k5
#print axioms PPrime.JJJCertification.DS_k4_n3
#print axioms PPrime.JJJCertification.eps1_root
#print axioms PPrime.JJJCertification.gap_closures_12
#print axioms PPrime.JJJCertification.new_exclusions_8
#print axioms PPrime.JJJCertification.nextsteps_5
#print axioms PPrime.JJJCertification.abc_0
#print axioms PPrime.JJJCertification.jjj_chain

#print axioms PPrime.KKKCertification.P4_necessary
#print axioms PPrime.KKKCertification.P_le_g
#print axioms PPrime.KKKCertification.bracket_base
#print axioms PPrime.KKKCertification.Nfail_k2_M6
#print axioms PPrime.KKKCertification.Nfail_k4_M6
#print axioms PPrime.KKKCertification.Nfail_k6_M6
#print axioms PPrime.KKKCertification.Nfail_odd_zero
#print axioms PPrime.KKKCertification.C_const_k1
#print axioms PPrime.KKKCertification.C_const_k4
#print axioms PPrime.KKKCertification.C_const_k6
#print axioms PPrime.KKKCertification.Bessel_T1_6
#print axioms PPrime.KKKCertification.Bessel_T2_6
#print axioms PPrime.KKKCertification.Bessel_T2_10
#print axioms PPrime.KKKCertification.U2_collision
#print axioms PPrime.KKKCertification.U2_collision_11
#print axioms PPrime.KKKCertification.Q_isometry
#print axioms PPrime.KKKCertification.Thm63_lead_m2
#print axioms PPrime.KKKCertification.Thm63_lead_m3
#print axioms PPrime.KKKCertification.Thm63_count_m3_M4
#print axioms PPrime.KKKCertification.Thm63_count_m2_M4
#print axioms PPrime.KKKCertification.Lucas20
#print axioms PPrime.KKKCertification.C_tail_k1
#print axioms PPrime.KKKCertification.eps_root
#print axioms PPrime.KKKCertification.c_star
#print axioms PPrime.KKKCertification.gap_closures_12
#print axioms PPrime.KKKCertification.new_exclusions_8
#print axioms PPrime.KKKCertification.nextsteps_5
#print axioms PPrime.KKKCertification.abc_0
#print axioms PPrime.KKKCertification.kkk_chain

#print axioms PPrime.LLLCertification.AO4_duality
#print axioms PPrime.LLLCertification.USp_SU2_det_k1
#print axioms PPrime.LLLCertification.USp_SU2_det_k2
#print axioms PPrime.LLLCertification.USp_SU2_det_k3
#print axioms PPrime.LLLCertification.USp4_det_k1
#print axioms PPrime.LLLCertification.USp4_det_k2
#print axioms PPrime.LLLCertification.trace_SU2_k2
#print axioms PPrime.LLLCertification.trace_USp4_k2
#print axioms PPrime.LLLCertification.Tm_m2
#print axioms PPrime.LLLCertification.T2_M6
#print axioms PPrime.LLLCertification.Nfail4_M6
#print axioms PPrime.LLLCertification.T2_Nfail_ratio
#print axioms PPrime.LLLCertification.diff_m2_M6
#print axioms PPrime.LLLCertification.diff_lead_m3
#print axioms PPrime.LLLCertification.diff_lead_m4
#print axioms PPrime.LLLCertification.diff_lead_m5
#print axioms PPrime.LLLCertification.S2_p7
#print axioms PPrime.LLLCertification.S4_p7
#print axioms PPrime.LLLCertification.Nr3_m2
#print axioms PPrime.LLLCertification.Nr3_22_M4
#print axioms PPrime.LLLCertification.Nr3_33_M4
#print axioms PPrime.LLLCertification.graded_P_k3
#print axioms PPrime.LLLCertification.c_free
#print axioms PPrime.LLLCertification.eps_free_g6
#print axioms PPrime.LLLCertification.S2m_residual
#print axioms PPrime.LLLCertification.gap_closures_12
#print axioms PPrime.LLLCertification.new_exclusions_10
#print axioms PPrime.LLLCertification.nextsteps_5
#print axioms PPrime.LLLCertification.abc_0
#print axioms PPrime.LLLCertification.lll_chain

#print axioms PPrime.MMMCertification.gauss_square
#print axioms PPrime.MMMCertification.S_exact
#print axioms PPrime.MMMCertification.t_nontrivial_p7
#print axioms PPrime.MMMCertification.t_trivial_p7
#print axioms PPrime.MMMCertification.mu2_minus1_p7
#print axioms PPrime.MMMCertification.P_bound_sq_p7
#print axioms PPrime.MMMCertification.C3
#print axioms PPrime.MMMCertification.exclusion
#print axioms PPrime.MMMCertification.N6_p7
#print axioms PPrime.MMMCertification.Z6_p7
#print axioms PPrime.MMMCertification.c0_p7
#print axioms PPrime.MMMCertification.S6_bound
#print axioms PPrime.MMMCertification.weyl_C4
#print axioms PPrime.MMMCertification.large_sieve_counter
#print axioms PPrime.MMMCertification.L20
#print axioms PPrime.MMMCertification.p_thr_eps
#print axioms PPrime.MMMCertification.Delta_TL_zero
#print axioms PPrime.MMMCertification.Nfail2_M100
#print axioms PPrime.MMMCertification.Nfail_rate_M100
#print axioms PPrime.MMMCertification.ahat_max
#print axioms PPrime.MMMCertification.K19_window
#print axioms PPrime.MMMCertification.margin_c03
#print axioms PPrime.MMMCertification.gap_closures_12
#print axioms PPrime.MMMCertification.new_exclusions_11
#print axioms PPrime.MMMCertification.nextsteps_5
#print axioms PPrime.MMMCertification.abc_0
#print axioms PPrime.MMMCertification.mmm_chain

#print axioms PPrime.NNNCertification.trivial_character_identity
#print axioms PPrime.NNNCertification.spike_bound_k2
#print axioms PPrime.NNNCertification.variance_min
#print axioms PPrime.NNNCertification.GGG_participation
#print axioms PPrime.NNNCertification.asym_window
#print axioms PPrime.NNNCertification.crossover
#print axioms PPrime.NNNCertification.Z6_p7
#print axioms PPrime.NNNCertification.c0_p7
#print axioms PPrime.NNNCertification.c0_p11
#print axioms PPrime.NNNCertification.c0_p23
#print axioms PPrime.NNNCertification.N6_p23
#print axioms PPrime.NNNCertification.Z6_p23
#print axioms PPrime.NNNCertification.N6_p31
#print axioms PPrime.NNNCertification.MP1_C3
#print axioms PPrime.NNNCertification.Weyl_C3
#print axioms PPrime.NNNCertification.E1_spike
#print axioms PPrime.NNNCertification.equispaced_diag_M6_k2
#print axioms PPrime.NNNCertification.cond_FT_Kl2
#print axioms PPrime.NNNCertification.large_sieve_counter2
#print axioms PPrime.NNNCertification.L20
#print axioms PPrime.NNNCertification.K19_window
#print axioms PPrime.NNNCertification.gap_closures_12
#print axioms PPrime.NNNCertification.new_exclusions_11
#print axioms PPrime.NNNCertification.nextsteps_5
#print axioms PPrime.NNNCertification.abc_0
#print axioms PPrime.NNNCertification.nnn_chain

#print axioms PPrime.OOOCertification.mu2_MP1
#print axioms PPrime.OOOCertification.logconvex_k4
#print axioms PPrime.OOOCertification.A_ceiling_coeff
#print axioms PPrime.OOOCertification.Pasym
#print axioms PPrime.OOOCertification.hcrit
#print axioms PPrime.OOOCertification.crossover_gln
#print axioms PPrime.OOOCertification.Pbound_g101
#print axioms PPrime.OOOCertification.Pbound_g1009
#print axioms PPrime.OOOCertification.Pbound_g1e6
#print axioms PPrime.OOOCertification.weingarten_sympl_C3
#print axioms PPrime.OOOCertification.weingarten_orth_C3
#print axioms PPrime.OOOCertification.TL_det_k2
#print axioms PPrime.OOOCertification.TL_det_k3
#print axioms PPrime.OOOCertification.TL_rank_k4
#print axioms PPrime.OOOCertification.Nfail_leading_m4
#print axioms PPrime.OOOCertification.Tm_diff_m4
#print axioms PPrime.OOOCertification.Nfail_limit
#print axioms PPrime.OOOCertification.GKR_diag_density
#print axioms PPrime.OOOCertification.D2_EEE_scale
#print axioms PPrime.OOOCertification.ET_clip
#print axioms PPrime.OOOCertification.crossing_leakage
#print axioms PPrime.OOOCertification.L20
#print axioms PPrime.OOOCertification.K19_window
#print axioms PPrime.OOOCertification.gap_closures_12
#print axioms PPrime.OOOCertification.new_exclusions_11
#print axioms PPrime.OOOCertification.nextsteps_5
#print axioms PPrime.OOOCertification.abc_0
#print axioms PPrime.OOOCertification.ooo_chain

#print axioms PPrime.PPPCertification.diag_k4
#print axioms PPrime.PPPCertification.Catalan_C4
#print axioms PPrime.PPPCertification.crossing_d4
#print axioms PPrime.PPPCertification.MP1cf_h1_re
#print axioms PPrime.PPPCertification.MP1cf_h1_im
#print axioms PPrime.PPPCertification.old_formula_h1
#print axioms PPrime.PPPCertification.old_formula_error
#print axioms PPrime.PPPCertification.GJ_C1
#print axioms PPrime.PPPCertification.GJ_C2
#print axioms PPrime.PPPCertification.GJ_C3
#print axioms PPrime.PPPCertification.GJ_C4
#print axioms PPrime.PPPCertification.GJ_C5
#print axioms PPrime.PPPCertification.GJ_C6
#print axioms PPrime.PPPCertification.eps_free
#print axioms PPrime.PPPCertification.L20
#print axioms PPrime.PPPCertification.ET_clip_H10
#print axioms PPrime.PPPCertification.formfactor_scale
#print axioms PPrime.PPPCertification.PPP_over_exact_k8
#print axioms PPrime.PPPCertification.cross_refute_k8
#print axioms PPrime.PPPCertification.parseval_mu1
#print axioms PPrime.PPPCertification.Linv_Catalan_3
#print axioms PPrime.PPPCertification.Linv_orth_4
#print axioms PPrime.PPPCertification.GF_z8
#print axioms PPrime.PPPCertification.Delta_TL_k8
#print axioms PPrime.PPPCertification.d_k8
#print axioms PPrime.PPPCertification.EEE_root
#print axioms PPrime.PPPCertification.K19_window
#print axioms PPrime.PPPCertification.gap_closures_12
#print axioms PPrime.PPPCertification.new_exclusions_11
#print axioms PPrime.PPPCertification.total_exclusions
#print axioms PPrime.PPPCertification.ledger_ids
#print axioms PPrime.PPPCertification.nextsteps_5
#print axioms PPrime.PPPCertification.abc_0
#print axioms PPrime.PPPCertification.ppp_chain

#print axioms PPrime.QQQCertification.gram_nullity_k3
#print axioms PPrime.QQQCertification.gram_nullity_k4
#print axioms PPrime.QQQCertification.d_k4
#print axioms PPrime.QQQCertification.Catalan_C8
#print axioms PPrime.QQQCertification.Motzkin_M8
#print axioms PPrime.QQQCertification.P_upper_214e6
#print axioms PPrime.QQQCertification.crossover_root
#print axioms PPrime.QQQCertification.c_ln4
#print axioms PPrime.QQQCertification.exponent_1_8318
#print axioms PPrime.QQQCertification.FKM_ratio_48
#print axioms PPrime.QQQCertification.p_required_48
#print axioms PPrime.QQQCertification.Thm61_density
#print axioms PPrime.QQQCertification.ET_floor_H20
#print axioms PPrime.QQQCertification.ET_floor_limit
#print axioms PPrime.QQQCertification.ET_QQQ_D100_wrong
#print axioms PPrime.QQQCertification.Delta_TL_k5
#print axioms PPrime.QQQCertification.d_k5
#print axioms PPrime.QQQCertification.Delta_TL_k6
#print axioms PPrime.QQQCertification.f_corrected_n20
#print axioms PPrime.QQQCertification.bound_k3
#print axioms PPrime.QQQCertification.Wg_exponent
#print axioms PPrime.QQQCertification.NC_partitions_k3
#print axioms PPrime.QQQCertification.K19_window
#print axioms PPrime.QQQCertification.eps_g_48
#print axioms PPrime.QQQCertification.gap_closures_12
#print axioms PPrime.QQQCertification.new_exclusions_11
#print axioms PPrime.QQQCertification.total_exclusions
#print axioms PPrime.QQQCertification.ledger_ids
#print axioms PPrime.QQQCertification.nextsteps_5
#print axioms PPrime.QQQCertification.abc_0
#print axioms PPrime.QQQCertification.qqq_chain

#print axioms PPrime.RRRCertification.rho_3
#print axioms PPrime.RRRCertification.rho_10
#print axioms PPrime.RRRCertification.rho_33
#print axioms PPrime.RRRCertification.rho_limit_slope
#print axioms PPrime.RRRCertification.inflation_exponent
#print axioms PPrime.RRRCertification.pstar_log10
#print axioms PPrime.RRRCertification.HHH_log10
#print axioms PPrime.RRRCertification.eps_g_48
#print axioms PPrime.RRRCertification.f_bound_t12
#print axioms PPrime.RRRCertification.eps_g_t12
#print axioms PPrime.RRRCertification.PPP_box_t12
#print axioms PPrime.RRRCertification.C33
#print axioms PPrime.RRRCertification.k4k_over_Ck
#print axioms PPrime.RRRCertification.equality_p_k2g
#print axioms PPrime.RRRCertification.Weingarten_ratio_48
#print axioms PPrime.RRRCertification.max_ahat_1009
#print axioms PPrime.RRRCertification.t_chi_1009
#print axioms PPrime.RRRCertification.gstar
#print axioms PPrime.RRRCertification.P_window_gstar
#print axioms PPrime.RRRCertification.ceiling_exact
#print axioms PPrime.RRRCertification.ceiling_RRR_wrong
#print axioms PPrime.RRRCertification.participation_gstar
#print axioms PPrime.RRRCertification.EEE_48
#print axioms PPrime.RRRCertification.EEE_64
#print axioms PPrime.RRRCertification.gram_nullity_k5
#print axioms PPrime.RRRCertification.gram_nullity_k6
#print axioms PPrime.RRRCertification.d_k6
#print axioms PPrime.RRRCertification.Delta_TL_k6
#print axioms PPrime.RRRCertification.K19_window
#print axioms PPrime.RRRCertification.gap_closures_12
#print axioms PPrime.RRRCertification.new_exclusions_11
#print axioms PPrime.RRRCertification.total_exclusions
#print axioms PPrime.RRRCertification.ledger_ids
#print axioms PPrime.RRRCertification.nextsteps_6
#print axioms PPrime.RRRCertification.abc_0
#print axioms PPrime.RRRCertification.rrr_chain

#print axioms PPrime.SSSCertification.rho_1
#print axioms PPrime.SSSCertification.rho_3
#print axioms PPrime.SSSCertification.rho_6
#print axioms PPrime.SSSCertification.K19_bound
#print axioms PPrime.SSSCertification.c_ln4
#print axioms PPrime.SSSCertification.half_minus_cln4
#print axioms PPrime.SSSCertification.threshold_root
#print axioms PPrime.SSSCertification.eps4K_25
#print axioms PPrime.SSSCertification.eps4K_48
#print axioms PPrime.SSSCertification.eps4K_64
#print axioms PPrime.SSSCertification.exponent_1_8318
#print axioms PPrime.SSSCertification.bare_48
#print axioms PPrime.SSSCertification.bare_64
#print axioms PPrime.SSSCertification.Hankel_det_0
#print axioms PPrime.SSSCertification.Hankel_rank_k6
#print axioms PPrime.SSSCertification.TL_dim_k6
#print axioms PPrime.SSSCertification.TL_trace_k6
#print axioms PPrime.SSSCertification.Delta_TL_k6
#print axioms PPrime.SSSCertification.d_k6
#print axioms PPrime.SSSCertification.gram_nullity_k6
#print axioms PPrime.SSSCertification.flat_mu_1009_nu2
#print axioms PPrime.SSSCertification.flat_mu_1009_nu4
#print axioms PPrime.SSSCertification.Catalan_C4
#print axioms PPrime.SSSCertification.P_window_1e6
#print axioms PPrime.SSSCertification.participation_1e6
#print axioms PPrime.SSSCertification.ceiling_1e6
#print axioms PPrime.SSSCertification.hLower_P_1e6
#print axioms PPrime.SSSCertification.gstar
#print axioms PPrime.SSSCertification.Toeplitz_taut_1
#print axioms PPrime.SSSCertification.Toeplitz_taut_2
#print axioms PPrime.SSSCertification.L20
#print axioms PPrime.SSSCertification.rho3_eps_g_1009
#print axioms PPrime.SSSCertification.f_n60
#print axioms PPrime.SSSCertification.pstar_log10
#print axioms PPrime.SSSCertification.HHH_log10
#print axioms PPrime.SSSCertification.gap_closures_12
#print axioms PPrime.SSSCertification.new_exclusions_11
#print axioms PPrime.SSSCertification.total_exclusions
#print axioms PPrime.SSSCertification.ledger_ids
#print axioms PPrime.SSSCertification.nextsteps_6
#print axioms PPrime.SSSCertification.abc_0
#print axioms PPrime.SSSCertification.sss_chain

#print axioms PPrime.TTTCertification.C6
#print axioms PPrime.TTTCertification.C12
#print axioms PPrime.TTTCertification.binom12_6
#print axioms PPrime.TTTCertification.m6_sq_sum
#print axioms PPrime.TTTCertification.dim_check_k6
#print axioms PPrime.TTTCertification.nontriv_weighted_k6
#print axioms PPrime.TTTCertification.kC6
#print axioms PPrime.TTTCertification.d6
#print axioms PPrime.TTTCertification.d6_decomp
#print axioms PPrime.TTTCertification.k3_weighted
#print axioms PPrime.TTTCertification.k3_dk
#print axioms PPrime.TTTCertification.C2k_identity_k3
#print axioms PPrime.TTTCertification.rankGminus2_k1
#print axioms PPrime.TTTCertification.rankGminus2_k2
#print axioms PPrime.TTTCertification.rankGminus2_k3
#print axioms PPrime.TTTCertification.rankGminus2_k4
#print axioms PPrime.TTTCertification.rankGminus2_k5
#print axioms PPrime.TTTCertification.rankGplus2_k3
#print axioms PPrime.TTTCertification.rankGplus2_k4
#print axioms PPrime.TTTCertification.rankGplus2_k5
#print axioms PPrime.TTTCertification.Delta_TL_k4
#print axioms PPrime.TTTCertification.Delta_TL_k5
#print axioms PPrime.TTTCertification.Gram_nullity_k5
#print axioms PPrime.TTTCertification.pairings_k5
#print axioms PPrime.TTTCertification.End_SL2_k5
#print axioms PPrime.TTTCertification.rho6_exact
#print axioms PPrime.TTTCertification.rho_coef1
#print axioms PPrime.TTTCertification.rho_coef2
#print axioms PPrime.TTTCertification.rho100_fit
#print axioms PPrime.TTTCertification.rho33
#print axioms PPrime.TTTCertification.rho33_pred
#print axioms PPrime.TTTCertification.rho4
#print axioms PPrime.TTTCertification.eps_g_1e6_k4
#print axioms PPrime.TTTCertification.rho_eps_1e6_k4
#print axioms PPrime.TTTCertification.PPP_box_1e6_k4
#print axioms PPrime.TTTCertification.Pwin_1e6
#print axioms PPrime.TTTCertification.Aceiling_1e6
#print axioms PPrime.TTTCertification.Pwin_1e12
#print axioms PPrime.TTTCertification.Aceiling_1e12
#print axioms PPrime.TTTCertification.Pwin_1e25
#print axioms PPrime.TTTCertification.window_ceiling_4e
#print axioms PPrime.TTTCertification.Toep_ratio_1e3
#print axioms PPrime.TTTCertification.Toep_ratio_1e6
#print axioms PPrime.TTTCertification.Toep_ratio_1e9
#print axioms PPrime.TTTCertification.eps_times_N_1e3
#print axioms PPrime.TTTCertification.eps_times_N_1e6
#print axioms PPrime.TTTCertification.eps_times_N_1e9
#print axioms PPrime.TTTCertification.T_over_N_1e3
#print axioms PPrime.TTTCertification.flat_mu_p1009_nu3
#print axioms PPrime.TTTCertification.C3
#print axioms PPrime.TTTCertification.crossorb_diff_k6
#print axioms PPrime.TTTCertification.Gram_nullity_k6
#print axioms PPrime.TTTCertification.Delta_TL_k6
#print axioms PPrime.TTTCertification.K19
#print axioms PPrime.TTTCertification.threshold_root
#print axioms PPrime.TTTCertification.exponent_1831776
#print axioms PPrime.TTTCertification.half_minus_cln4
#print axioms PPrime.TTTCertification.gap_closures_12
#print axioms PPrime.TTTCertification.new_exclusions_11
#print axioms PPrime.TTTCertification.total_exclusions
#print axioms PPrime.TTTCertification.ledger_ids
#print axioms PPrime.TTTCertification.nextsteps_6
#print axioms PPrime.TTTCertification.abc_0
#print axioms PPrime.TTTCertification.ttt_chain

#print axioms PPrime.UUUCertification.gamma_coeff
#print axioms PPrime.UUUCertification.log10_LB_C0_1
#print axioms PPrime.UUUCertification.log10_LB_C0_53
#print axioms PPrime.UUUCertification.log10_LB_C0_100
#print axioms PPrime.UUUCertification.log10_UB_C0_1
#print axioms PPrime.UUUCertification.log10_UB_C0_53
#print axioms PPrime.UUUCertification.log10_UB_C0_100
#print axioms PPrime.UUUCertification.LB_C0_100
#print axioms PPrime.UUUCertification.qup_at_LB_C0_100
#print axioms PPrime.UUUCertification.h_at_LB_C0_100
#print axioms PPrime.UUUCertification.gamma_at_LB_C0_100
#print axioms PPrime.UUUCertification.Aroot_C0_1
#print axioms PPrime.UUUCertification.Aroot_C0_53
#print axioms PPrime.UUUCertification.Aroot_C0_100
#print axioms PPrime.UUUCertification.Aroot_safety_C0_53
#print axioms PPrime.UUUCertification.Aroot_coefeff_C0_53
#print axioms PPrime.UUUCertification.coef_eff
#print axioms PPrime.UUUCertification.F_at_409
#print axioms PPrime.UUUCertification.T_k_1
#print axioms PPrime.UUUCertification.T_k_2
#print axioms PPrime.UUUCertification.T_k_3
#print axioms PPrime.UUUCertification.T_k_4
#print axioms PPrime.UUUCertification.T_k_5
#print axioms PPrime.UUUCertification.T_k_6
#print axioms PPrime.UUUCertification.T_k_7
#print axioms PPrime.UUUCertification.T_k_8
#print axioms PPrime.UUUCertification.a_k_6
#print axioms PPrime.UUUCertification.a_k_7
#print axioms PPrime.UUUCertification.a_k_8
#print axioms PPrime.UUUCertification.b_k_6
#print axioms PPrime.UUUCertification.b_k_7
#print axioms PPrime.UUUCertification.b_k_8
#print axioms PPrime.UUUCertification.df_7
#print axioms PPrime.UUUCertification.df_8
#print axioms PPrime.UUUCertification.TTT_mixed_k7
#print axioms PPrime.UUUCertification.aligned_k7_df_minus_b
#print axioms PPrime.UUUCertification.aligned_k7_df_minus_T
#print axioms PPrime.UUUCertification.aligned_k8_df_minus_b
#print axioms PPrime.UUUCertification.aligned_k8_df_minus_T
#print axioms PPrime.UUUCertification.rank_minus2_k6
#print axioms PPrime.UUUCertification.rank_plus2_k6
#print axioms PPrime.UUUCertification.nullity_minus2_k6
#print axioms PPrime.UUUCertification.rank_minus2_k7
#print axioms PPrime.UUUCertification.rank_plus2_k7
#print axioms PPrime.UUUCertification.rank_minus2_k8
#print axioms PPrime.UUUCertification.rank_plus2_k8
#print axioms PPrime.UUUCertification.rank_delta_minus4_k4
#print axioms PPrime.UUUCertification.rank_delta_minus1_k4
#print axioms PPrime.UUUCertification.rank_delta_1_k4
#print axioms PPrime.UUUCertification.rank_delta_3_k4
#print axioms PPrime.UUUCertification.Delta_TL_k6
#print axioms PPrime.UUUCertification.rho8_exact
#print axioms PPrime.UUUCertification.rho8_expansion
#print axioms PPrime.UUUCertification.rho17_exact
#print axioms PPrime.UUUCertification.eps_g_1e12_k8
#print axioms PPrime.UUUCertification.rho_eps_1e12_k8
#print axioms PPrime.UUUCertification.eps_g_1e25_k17
#print axioms PPrime.UUUCertification.rho_eps_1e25_k17
#print axioms PPrime.UUUCertification.K19
#print axioms PPrime.UUUCertification.threshold_root
#print axioms PPrime.UUUCertification.rho_coef1
#print axioms PPrime.UUUCertification.rho_coef2
#print axioms PPrime.UUUCertification.gap_closures_12
#print axioms PPrime.UUUCertification.new_exclusions_11
#print axioms PPrime.UUUCertification.total_exclusions
#print axioms PPrime.UUUCertification.ledger_ids
#print axioms PPrime.UUUCertification.nextsteps_6
#print axioms PPrime.UUUCertification.abc_0
#print axioms PPrime.UUUCertification.uuu_chain

#print axioms PPrime.VVVCertification.eta3
#print axioms PPrime.VVVCertification.eta2
#print axioms PPrime.VVVCertification.x0_3
#print axioms PPrime.VVVCertification.x0_2
#print axioms PPrime.VVVCertification.NPNT
#print axioms PPrime.VVVCertification.log10_NPNT
#print axioms PPrime.VVVCertification.I1
#print axioms PPrime.VVVCertification.I2
#print axioms PPrime.VVVCertification.I1sq_over_I2
#print axioms PPrime.VVVCertification.eps_psi_at_NPNT
#print axioms PPrime.VVVCertification.delta_A
#print axioms PPrime.VVVCertification.delta_S
#print axioms PPrime.VVVCertification.coef_min
#print axioms PPrime.VVVCertification.coef_eff_exact
#print axioms PPrime.VVVCertification.coef_eff_ledger
#print axioms PPrime.VVVCertification.coef_eff_N9
#print axioms PPrime.VVVCertification.coef_eff_N12
#print axioms PPrime.VVVCertification.coef_eff_N25
#print axioms PPrime.VVVCertification.coef_eff_N48
#print axioms PPrime.VVVCertification.eps_N9
#print axioms PPrime.VVVCertification.eps_N12
#print axioms PPrime.VVVCertification.eps_N25
#print axioms PPrime.VVVCertification.eps_N48
#print axioms PPrime.VVVCertification.NAeff_C0_1
#print axioms PPrime.VVVCertification.NAeff_C0_53
#print axioms PPrime.VVVCertification.NAeff_C0_100
#print axioms PPrime.VVVCertification.NAeff_old_C0_100
#print axioms PPrime.VVVCertification.C0_min
#print axioms PPrime.VVVCertification.log10_LB_C0_100
#print axioms PPrime.VVVCertification.log10_LB_C0_1
#print axioms PPrime.VVVCertification.C0min_check
#print axioms PPrime.VVVCertification.corridor_a
#print axioms PPrime.VVVCertification.corridor_Xmax
#print axioms PPrime.VVVCertification.C_9
#print axioms PPrime.VVVCertification.df_9
#print axioms PPrime.VVVCertification.T_9
#print axioms PPrime.VVVCertification.a_9
#print axioms PPrime.VVVCertification.b_9
#print axioms PPrime.VVVCertification.T_10
#print axioms PPrime.VVVCertification.T_11
#print axioms PPrime.VVVCertification.T_12
#print axioms PPrime.VVVCertification.a_10
#print axioms PPrime.VVVCertification.a_11
#print axioms PPrime.VVVCertification.a_12
#print axioms PPrime.VVVCertification.b_10
#print axioms PPrime.VVVCertification.b_11
#print axioms PPrime.VVVCertification.b_12
#print axioms PPrime.VVVCertification.C_10
#print axioms PPrime.VVVCertification.C_11
#print axioms PPrime.VVVCertification.C_12
#print axioms PPrime.VVVCertification.df_10
#print axioms PPrime.VVVCertification.df_11
#print axioms PPrime.VVVCertification.df_12
#print axioms PPrime.VVVCertification.mixed_k7
#print axioms PPrime.VVVCertification.mixed_k8
#print axioms PPrime.VVVCertification.mixed_k9
#print axioms PPrime.VVVCertification.aligned_k9
#print axioms PPrime.VVVCertification.fix_k9_L2
#print axioms PPrime.VVVCertification.fix_k9_L3
#print axioms PPrime.VVVCertification.fix_k9_L6
#print axioms PPrime.VVVCertification.fix_k9_L18
#print axioms PPrime.VVVCertification.fix_k9_L1
#print axioms PPrime.VVVCertification.OGF_coeff_9
#print axioms PPrime.VVVCertification.singularity_radius_L3
#print axioms PPrime.VVVCertification.singularity_radius_L4
#print axioms PPrime.VVVCertification.K19
#print axioms PPrime.VVVCertification.threshold_root
#print axioms PPrime.VVVCertification.rho_coef1
#print axioms PPrime.VVVCertification.rho_coef2
#print axioms PPrime.VVVCertification.gap_closures_12
#print axioms PPrime.VVVCertification.new_exclusions_11
#print axioms PPrime.VVVCertification.total_exclusions
#print axioms PPrime.VVVCertification.ledger_ids
#print axioms PPrime.VVVCertification.nextsteps_6
#print axioms PPrime.VVVCertification.abc_0
#print axioms PPrime.VVVCertification.vvv_chain

#print axioms PPrime.InstanceRefutation.sum_conv_eq_mass_sq
#print axioms PPrime.InstanceRefutation.complex_mass_bound
#print axioms PPrime.InstanceRefutation.necessary_of_complex_a1_shape
#print axioms PPrime.InstanceRefutation.not_PropPPhi_of_inputs
#print axioms PPrime.InstanceRefutation.P_iff_DMin_conditional
#print axioms PPrime.InstanceRefutation.not_DMin_of_inputs
#print axioms PPrime.InstanceRefutation.negation_sync
#print axioms PPrime.InstanceRefutation.not_DMin_of_not_P
#print axioms PPrime.InstanceRefutation.refutation_chain_to_DMin
#print axioms PPrime.InstanceRefutation.deff_lower_kernel
#print axioms PPrime.InstanceRefutation.rho_req_constant
#print axioms PPrime.InstanceRefutation.gamma_constant
#print axioms PPrime.InstanceRefutation.instance_refutation_chain
#print axioms PPrime.WWWCertification.www_N0
#print axioms PPrime.WWWCertification.www_C0min
#print axioms PPrime.WWWCertification.www_K_lower
#print axioms PPrime.WWWCertification.www_corr_min
#print axioms PPrime.WWWCertification.www_min_ratio
#print axioms PPrime.WWWCertification.www_chain_min
#print axioms PPrime.WWWCertification.www_boundary_identity
#print axioms PPrime.WWWCertification.www_dcCeiling_chain
#print axioms PPrime.WWWCertification.www_delta4_bound
#print axioms PPrime.WWWCertification.www_holder_exponent
#print axioms PPrime.WWWCertification.www_holder_deficit
#print axioms PPrime.WWWCertification.www_delta_1_32
#print axioms PPrime.WWWCertification.www_katz_p135
#print axioms PPrime.WWWCertification.www_dusart_sqrtx
#print axioms PPrime.WWWCertification.www_dusart_ratio
#print axioms PPrime.WWWCertification.www_fks_factor
#print axioms PPrime.WWWCertification.www_buthe_relative
#print axioms PPrime.WWWCertification.www_a13
#print axioms PPrime.WWWCertification.www_a14
#print axioms PPrime.WWWCertification.www_a15
#print axioms PPrime.WWWCertification.www_a16
#print axioms PPrime.WWWCertification.www_bin_necklace_5
#print axioms PPrime.WWWCertification.www_2pow7_32
#print axioms PPrime.WWWCertification.www_rho7
#print axioms PPrime.WWWCertification.www_TL_det1
#print axioms PPrime.WWWCertification.www_TL_det2
#print axioms PPrime.WWWCertification.www_TL_det3
#print axioms PPrime.WWWCertification.www_TL_det4
#print axioms PPrime.WWWCertification.www_TL_lambda_min_k4
#print axioms PPrime.WWWCertification.www_B16_B18_crossover
#print axioms PPrime.WWWCertification.www_B18_D3_ratio_at_x0
#print axioms PPrime.WWWCertification.www_B18_D3_ratio_at_1e19
#print axioms PPrime.WWWCertification.www_participation_identity
#print axioms PPrime.WWWCertification.www_H2_trivial
#print axioms PPrime.WWWCertification.www_gap_closures_12
#print axioms PPrime.WWWCertification.www_new_exclusions_11
#print axioms PPrime.WWWCertification.www_total_exclusions
#print axioms PPrime.WWWCertification.www_ledger_ids
#print axioms PPrime.WWWCertification.www_chain
#print axioms PPrime.UnconditionalAttack.dcFloor_algebra_kernel
#print axioms PPrime.UnconditionalAttack.refutationInputs_of_pnt
#print axioms PPrime.UnconditionalAttack.not_PropPPhi_of_pnt
#print axioms PPrime.UnconditionalAttack.not_DMin_of_pnt
#print axioms PPrime.UnconditionalAttack.pnt_chain
#print axioms PPrime.UnconditionalAttack.alphaHat_zero
#print axioms PPrime.UnconditionalAttack.zero_phi_first_clause
#print axioms PPrime.UnconditionalAttack.zero_phi_l2
#print axioms PPrime.UnconditionalAttack.chebyshev_cancellation
#print axioms PPrime.UnconditionalAttack.buthe_coefficient
#print axioms PPrime.UnconditionalAttack.W1_K
#print axioms PPrime.UnconditionalAttack.coef_min
#print axioms PPrime.UnconditionalAttack.xxx_gaps_12
#print axioms PPrime.UnconditionalAttack.xxx_exclusions_11
#print axioms PPrime.UnconditionalAttack.xxx_total_exclusions
#print axioms PPrime.UnconditionalAttack.xxx_ledger_ids
#print axioms PPrime.UnconditionalAttack.xxx_chain
#print axioms PPrime.GrowthKernel.lt_of_sq_lt_sq_of_nonneg
#print axioms PPrime.GrowthKernel.growth_algebra_kernel
#print axioms PPrime.GrowthKernel.totient_times_hN_le
#print axioms PPrime.GrowthKernel.tendsto_log_cube_div
#print axioms PPrime.GrowthKernel.eventually_log_cube_div_lt
#print axioms PPrime.GrowthKernel.exists_even_nat_above
#print axioms PPrime.GrowthKernel.growthData_kernel
#print axioms PPrime.GrowthKernel.not_PropPPhi_of_pntData
#print axioms PPrime.GrowthKernel.not_DMin_of_pntData
#print axioms PPrime.GrowthKernel.pntData_chain
#print axioms PPrime.GrowthKernel.yyy_kernel_status
#print axioms PPrime.GrowthKernel.yyy_gaps_12
#print axioms PPrime.GrowthKernel.yyy_exclusions_11
#print axioms PPrime.GrowthKernel.yyy_total_exclusions
#print axioms PPrime.GrowthKernel.yyy_ledger_ids
#print axioms PPrime.GrowthKernel.yyy_chain
#print axioms PPrime.GrowthKernel.pntData_realizer
#print axioms PPrime.FinalKernel.abs_bound_two_sided
#print axioms PPrime.FinalKernel.interval_lower_of_psi_cert
#print axioms PPrime.FinalKernel.psi_cert_interval_lower_of_large
#print axioms PPrime.FinalKernel.alphaHat_eq_single
#print axioms PPrime.FinalKernel.log_four_eq_two_log_two
#print axioms PPrime.FinalKernel.chebyshev_interval_const_neg_four_thirds
#print axioms PPrime.FinalKernel.chebyshev_ratio_two
#print axioms PPrime.FinalKernel.certificate_c
#print axioms PPrime.FinalKernel.certificate_X0
#print axioms PPrime.FinalKernel.interval_margin
#print axioms PPrime.FinalKernel.interval_margin_ge
#print axioms PPrime.FinalKernel.PNTData_of_cert_and_bridge
#print axioms PPrime.FinalKernel.not_PropPPhi_of_certificate
#print axioms PPrime.FinalKernel.not_DMin_of_certificate
#print axioms PPrime.FinalKernel.certificate_chain
#print axioms PPrime.FinalKernel.certificate_realizer
#print axioms PPrime.FinalKernel.zzz_gaps_12
#print axioms PPrime.FinalKernel.zzz_exclusions_11
#print axioms PPrime.FinalKernel.zzz_total_exclusions
#print axioms PPrime.FinalKernel.zzz_ledger_ids
#print axioms PPrime.FinalKernel.zzz_cA
#print axioms PPrime.FinalKernel.zzz_interval_const
#print axioms PPrime.FinalKernel.zzz_chain
#print axioms PPrime.AAAAKernel.l2_sq_eq_sum
#print axioms PPrime.AAAAKernel.alphaHat_norm_sq_le
#print axioms PPrime.AAAAKernel.units_val_injective
#print axioms PPrime.AAAAKernel.unit_coe_ne_zero
#print axioms PPrime.AAAAKernel.sum_units_image_eq
#print axioms PPrime.AAAAKernel.units_image_subset_Ioo
#print axioms PPrime.AAAAKernel.vonMangoldt_sq_sum_le
#print axioms PPrime.AAAAKernel.chebyshev_s_upper
#print axioms PPrime.AAAAKernel.sum_alphaHat_eq_coprime
#print axioms PPrime.AAAAKernel.growth_algebra_kernel2
#print axioms PPrime.AAAAKernel.tendsto_log_fifth_div
#print axioms PPrime.AAAAKernel.eventually_log_fifth_div_lt
#print axioms PPrime.AAAAKernel.growthData2_kernel
#print axioms PPrime.AAAAKernel.refutationInputs_of_pnt2
#print axioms PPrime.AAAAKernel.PNTData2_of_cert_and_bridge
#print axioms PPrime.AAAAKernel.not_PropPPhi_of_certificate2
#print axioms PPrime.AAAAKernel.not_DMin_of_certificate2
#print axioms PPrime.AAAAKernel.certificate_chain2
#print axioms PPrime.AAAAKernel.certificate_realizer2
#print axioms PPrime.AAAAKernel.aaaa_gap_status
#print axioms PPrime.AAAAKernel.aaaa_gaps_12
#print axioms PPrime.AAAAKernel.aaaa_exclusions_11
#print axioms PPrime.AAAAKernel.aaaa_total_exclusions
#print axioms PPrime.AAAAKernel.aaaa_ledger_ids
#print axioms PPrime.AAAAKernel.aaaa_exponents
#print axioms PPrime.AAAAKernel.aaaa_chain

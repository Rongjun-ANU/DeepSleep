import DeepSleep

/-! Print the main theorem statements and audit each public theorem in the library. -/

#check DeepSleep.RealModel.𝒮
#check DeepSleep.RealModel.final_year_share
#check DeepSleep.RealModel.deepsleep_theorem
#check DeepSleep.RealModel.S_tendsto
#check DeepSleep.RealModel.table_shares
#check DeepSleep.RealModel.deepsleep_isGLB
#check DeepSleep.Exponential.percentage
#check DeepSleep.RealModel.output_limit
#check DeepSleep.RealModel.rolling_guarantee
#check DeepSleep.RealModel.rolling_isGLB
#check DeepSleep.RealModel.endpoint_counterexample
#check DeepSleep.RealModel.bounded_skill_criterion
#check DeepSleep.RealModel.positive_share_iff_finite_skill_limit
#check DeepSleep.RealModel.skill_ratio_decay
#check DeepSleep.RealModel.W_spec
#check DeepSleep.RealModel.training_optimal
#check DeepSleep.RealModel.gain_certificate
#check DeepSleep.RealModel.allocation_theorem
#check DeepSleep.RealModel.policy_optimal
#check DeepSleep.RealModel.unrestricted_training

-- Core
#print axioms DeepSleep.Exponential.window_mul
#print axioms DeepSleep.Exponential.window_zero
#print axioms DeepSleep.Exponential.window_mono
#print axioms DeepSleep.Exponential.window_pos
#print axioms DeepSleep.Exponential.window_add
#print axioms DeepSleep.Exponential.work_factor
#print axioms DeepSleep.Exponential.ratio
#print axioms DeepSleep.Exponential.share_eq
#print axioms DeepSleep.Exponential.overtaking
#print axioms DeepSleep.Exponential.floor_error
#print axioms DeepSleep.Exponential.floor_limit
#print axioms DeepSleep.Exponential.zero_limit
#print axioms DeepSleep.Exponential.share_decreases
#print axioms DeepSleep.Exponential.S_eq_share
#print axioms DeepSleep.Exponential.S_bounds
#print axioms DeepSleep.Exponential.S_limit
#print axioms DeepSleep.Exponential.displacement
#print axioms DeepSleep.Exponential.strict_gain
#print axioms DeepSleep.Exponential.critical_eq
#print axioms DeepSleep.Exponential.immediate
#print axioms DeepSleep.Exponential.switch_equation
#print axioms DeepSleep.Exponential.interior
#print axioms DeepSleep.Exponential.rolling_floor
#print axioms DeepSleep.Exponential.skill_eventual
#print axioms DeepSleep.Exponential.bounded_skill_limit
#print axioms DeepSleep.Exponential.unbounded_skill_limit
#print axioms DeepSleep.Exponential.skill_criterion
#print axioms DeepSleep.Exponential.joint_equation
#print axioms DeepSleep.Exponential.margin_decreases
#print axioms DeepSleep.Exponential.joint_immediate
#print axioms DeepSleep.Exponential.joint_interior
#print axioms DeepSleep.Exponential.F_diagonal
#print axioms DeepSleep.Exponential.earlier_training
#print axioms DeepSleep.Exponential.level_optimal
#print axioms DeepSleep.Exponential.allocation_optimal
#print axioms DeepSleep.Exponential.joint_switch
#print axioms DeepSleep.Exponential.percentage
#print axioms DeepSleep.Exponential.deepsleep_guarantee

-- Base
#print axioms DeepSleep.RealModel.E_exp
#print axioms DeepSleep.RealModel.integral_exp
#print axioms DeepSleep.RealModel.continuous_window

-- Output
#print axioms DeepSleep.RealModel.output_eq
#print axioms DeepSleep.RealModel.output_positive
#print axioms DeepSleep.RealModel.output_ratio
#print axioms DeepSleep.RealModel.output_overtaking
#print axioms DeepSleep.RealModel.deepsleep_theorem
#print axioms DeepSleep.RealModel.deepsleep_isGLB
#print axioms DeepSleep.RealModel.output_limit
#print axioms DeepSleep.RealModel.discounted_output

-- Static
#print axioms DeepSleep.RealModel.S_gap
#print axioms DeepSleep.RealModel.S_coth
#print axioms DeepSleep.RealModel.S_pole
#print axioms DeepSleep.RealModel.S_derivative
#print axioms DeepSleep.RealModel.S_primitive
#print axioms DeepSleep.RealModel.S_inverse
#print axioms DeepSleep.RealModel.S_extension
#print axioms DeepSleep.RealModel.window_rate_analytic
#print axioms DeepSleep.RealModel.finite_share_analytic
#print axioms DeepSleep.RealModel.zero_growth_limit
#print axioms DeepSleep.RealModel.doubling_factor
#print axioms DeepSleep.RealModel.long_doubling_limit
#print axioms DeepSleep.RealModel.small_sprint
#print axioms DeepSleep.RealModel.effort_limit
#print axioms DeepSleep.RealModel.effort_ratio
#print axioms DeepSleep.RealModel.sprint_total_limit
#print axioms DeepSleep.RealModel.break_even_minimum
#print axioms DeepSleep.RealModel.break_even_equal_skill
#print axioms DeepSleep.RealModel.break_even_limit
#print axioms DeepSleep.RealModel.no_break_even
#print axioms DeepSleep.RealModel.redQueen_limit
#print axioms DeepSleep.RealModel.redQueen_continuous
#print axioms DeepSleep.RealModel.redQueen_left
#print axioms DeepSleep.RealModel.redQueen_right
#print axioms DeepSleep.RealModel.redQueen_not_differentiable
#print axioms DeepSleep.RealModel.early_bird
#print axioms DeepSleep.RealModel.early_bird_decay
#print axioms DeepSleep.RealModel.one_year_delay
#print axioms DeepSleep.RealModel.canonical_threshold
#print axioms DeepSleep.RealModel.canonical_at_threshold
#print axioms DeepSleep.RealModel.canonical_sprint_limit
#print axioms DeepSleep.RealModel.doubling_formula
#print axioms DeepSleep.RealModel.doubling_limit
#print axioms DeepSleep.RealModel.doubling_overtaking

-- Rolling
#print axioms DeepSleep.RealModel.rolling_shift
#print axioms DeepSleep.RealModel.rolling_share_eq
#print axioms DeepSleep.RealModel.rolling_guarantee
#print axioms DeepSleep.RealModel.rolling_annual_guarantee
#print axioms DeepSleep.RealModel.geometric_continuous
#print axioms DeepSleep.RealModel.geometric_growth
#print axioms DeepSleep.RealModel.rolling_witness
#print axioms DeepSleep.RealModel.rolling_head_vanishes
#print axioms DeepSleep.RealModel.rolling_limit
#print axioms DeepSleep.RealModel.rolling_sharp_integer
#print axioms DeepSleep.RealModel.rolling_isGLB
#print axioms DeepSleep.RealModel.annualSteps_growth
#print axioms DeepSleep.RealModel.staircase_guarantee
#print axioms DeepSleep.RealModel.lateUpgrade_continuous
#print axioms DeepSleep.RealModel.lateUpgrade_positive
#print axioms DeepSleep.RealModel.lateUpgrade_share
#print axioms DeepSleep.RealModel.endpoint_counterexample

-- Skill
#print axioms DeepSleep.RealModel.skillOutput_integrable
#print axioms DeepSleep.RealModel.skillOutput_eq
#print axioms DeepSleep.RealModel.B_integrable
#print axioms DeepSleep.RealModel.B_mono
#print axioms DeepSleep.RealModel.B_pos
#print axioms DeepSleep.RealModel.B_estimates
#print axioms DeepSleep.RealModel.skill_tendsto_of_isLUB
#print axioms DeepSleep.RealModel.skill_tendsto_of_unbounded
#print axioms DeepSleep.RealModel.B_tendsto_bounded
#print axioms DeepSleep.RealModel.B_tendsto_unbounded
#print axioms DeepSleep.RealModel.skill_ratio_eq
#print axioms DeepSleep.RealModel.skill_ratio_no_decay
#print axioms DeepSleep.RealModel.skill_ratio_bounded
#print axioms DeepSleep.RealModel.skill_ratio_unbounded
#print axioms DeepSleep.RealModel.bounded_skill_criterion
#print axioms DeepSleep.RealModel.positive_share_iff_finite_skill_limit
#print axioms DeepSleep.RealModel.skill_ratio_decay

-- Examples
#print axioms DeepSleep.RealModel.linear_work_full
#print axioms DeepSleep.RealModel.linear_work_sprint
#print axioms DeepSleep.RealModel.linear_window
#print axioms DeepSleep.RealModel.linear_share_equiv
#print axioms DeepSleep.RealModel.linear_coefficient_pos
#print axioms DeepSleep.RealModel.linear_output_equiv
#print axioms DeepSleep.RealModel.linear_output_ratio_tendsto_one
#print axioms DeepSleep.RealModel.linear_share_tendsto_zero
#print axioms DeepSleep.RealModel.saturationKernel_pos
#print axioms DeepSleep.RealModel.saturationKernel_ne
#print axioms DeepSleep.RealModel.saturationKernel_eq
#print axioms DeepSleep.RealModel.saturationKernel_removable
#print axioms DeepSleep.RealModel.saturating_window
#print axioms DeepSleep.RealModel.saturating_window_lt_ceiling
#print axioms DeepSleep.RealModel.saturating_window_limit
#print axioms DeepSleep.RealModel.saturationLimit_ratio
#print axioms DeepSleep.RealModel.saturating_share_limit
#print axioms DeepSleep.RealModel.saturationLimit_ne
#print axioms DeepSleep.RealModel.saturationLimit_eq
#print axioms DeepSleep.RealModel.saturationLimit_pos
#print axioms DeepSleep.RealModel.saturationLimit_lt_static
#print axioms DeepSleep.RealModel.logarithmic_share_tendsto_zero

-- Paths
#print axioms DeepSleep.RealModel.Admissible.integrable
#print axioms DeepSleep.RealModel.block_admissible
#print axioms DeepSleep.RealModel.H_bounds
#print axioms DeepSleep.RealModel.H_block_before
#print axioms DeepSleep.RealModel.H_block
#print axioms DeepSleep.RealModel.J_congr

-- ControlIntegrals
#print axioms DeepSleep.RealModel.training_triangle
#print axioms DeepSleep.RealModel.level_eq
#print axioms DeepSleep.RealModel.gain_eq

-- Training
#print axioms DeepSleep.RealModel.lambert_exists
#print axioms DeepSleep.RealModel.W_spec
#print axioms DeepSleep.RealModel.W_unique
#print axioms DeepSleep.RealModel.W_law
#print axioms DeepSleep.RealModel.remaining_window
#print axioms DeepSleep.RealModel.trainingValue_eq
#print axioms DeepSleep.RealModel.trainingValue_closed
#print axioms DeepSleep.RealModel.trainingValue_deriv
#print axioms DeepSleep.RealModel.trainingMargin_deriv
#print axioms DeepSleep.RealModel.trainingMargin_strictAnti
#print axioms DeepSleep.RealModel.training_root_iff
#print axioms DeepSleep.RealModel.training_shape
#print axioms DeepSleep.RealModel.trainingTime_closed
#print axioms DeepSleep.RealModel.training_optimal
#print axioms DeepSleep.RealModel.learner_advantage
#print axioms DeepSleep.RealModel.learner_dominates
#print axioms DeepSleep.RealModel.continuous_rate_integral
#print axioms DeepSleep.RealModel.trainingValue_limit
#print axioms DeepSleep.RealModel.training_threshold_limit
#print axioms DeepSleep.RealModel.training_threshold_strictAnti
#print axioms DeepSleep.RealModel.training_threshold_decay

-- Allocation
#print axioms DeepSleep.RealModel.continuous_reward
#print axioms DeepSleep.RealModel.reward_pos
#print axioms DeepSleep.RealModel.reward_zero
#print axioms DeepSleep.RealModel.gain_bound
#print axioms DeepSleep.RealModel.block_gain
#print axioms DeepSleep.RealModel.reward_total
#print axioms DeepSleep.RealModel.reward_strict
#print axioms DeepSleep.RealModel.training_equality
#print axioms DeepSleep.RealModel.training_support
#print axioms DeepSleep.RealModel.cont_H
#print axioms DeepSleep.RealModel.gain_certificate
#print axioms DeepSleep.RealModel.block_optimal
#print axioms DeepSleep.RealModel.allocation_theorem

-- Policy
#print axioms DeepSleep.RealModel.policy_integrable
#print axioms DeepSleep.RealModel.policy_eq
#print axioms DeepSleep.RealModel.policy_crossing
#print axioms DeepSleep.RealModel.policy_optimal
#print axioms DeepSleep.RealModel.policyTime_no_work_learning
#print axioms DeepSleep.RealModel.policy_block_no_work_learning
#print axioms DeepSleep.RealModel.unrestricted_training

-- Headline
#print axioms DeepSleep.RealModel.final_year_share
#print axioms DeepSleep.RealModel.S_strictAnti
#print axioms DeepSleep.RealModel.S_tendsto
#print axioms DeepSleep.RealModel.table_shares

-- Connections
#print axioms DeepSleep.RealModel.tail_positive
#print axioms DeepSleep.RealModel.tail_strictAnti
#print axioms DeepSleep.RealModel.marginal_quotient
#print axioms DeepSleep.RealModel.marginal_strictAnti
#print axioms DeepSleep.RealModel.policy_root_iff
#print axioms DeepSleep.RealModel.plant_correspondence
#print axioms DeepSleep.RealModel.signed_rescaling
#print axioms DeepSleep.RealModel.ruin_recurrence

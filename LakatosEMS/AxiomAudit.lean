import LakatosEMS

/-!
# LakatosEMS.AxiomAudit: Auditoría formal de axiomas de la suite `LakatosEMS`

Verifica mediante `#print axioms` que los 6 ciclos dialécticos lakatosianos y las extensiones
`RelationalOrder` (Davýdov) y `SetsLogic` (Kolmogórov / CECyT 20) dependen exclusivamente de
`{propext, Classical.choice, Quot.sound}` (o de ningún axioma) y cero `sorryAx`.
-/

-- Common
#print axioms LakatosEMS.absF_triangle
#print axioms LakatosEMS.absF_mul
#print axioms LakatosEMS.normSq_nonneg

-- Ciclo 1: Álgebra
#print axioms LakatosEMS.Algebra.cancel_monster_rat
#print axioms LakatosEMS.Algebra.not_naive_cancellation_rat
#print axioms LakatosEMS.Algebra.quadratic_monster_rat
#print axioms LakatosEMS.Algebra.not_naive_quadratic_rat
#print axioms LakatosEMS.Algebra.mul_right_cancel_of_ne_zero
#print axioms LakatosEMS.Algebra.completing_the_square
#print axioms LakatosEMS.Algebra.no_root_of_neg_discriminant
#print axioms LakatosEMS.Algebra.quadratic_has_root_iff

-- Ciclo 2: Geometría Plana
#print axioms LakatosEMS.PlaneGeometry.pythagoras_monster_rat
#print axioms LakatosEMS.PlaneGeometry.not_naive_pythagoras_rat
#print axioms LakatosEMS.PlaneGeometry.triangle_monster_rat
#print axioms LakatosEMS.PlaneGeometry.not_naive_triangle_sides_rat
#print axioms LakatosEMS.PlaneGeometry.normSq_add_eq
#print axioms LakatosEMS.PlaneGeometry.lagrange_identity
#print axioms LakatosEMS.PlaneGeometry.cauchy_schwarz_sq
#print axioms LakatosEMS.PlaneGeometry.pythagoras_iff_orthogonal
#print axioms LakatosEMS.PlaneGeometry.triangle_ineq_sq
#print axioms LakatosEMS.PlaneGeometry.metric_triangle_ineq

-- Ciclo 3: Geometría Analítica
#print axioms LakatosEMS.AnalyticGeometry.parallel_lines_monster_rat
#print axioms LakatosEMS.AnalyticGeometry.not_naive_line_intersection_rat
#print axioms LakatosEMS.AnalyticGeometry.vertical_line_not_slope_intercept_rat
#print axioms LakatosEMS.AnalyticGeometry.cramer_elimination
#print axioms LakatosEMS.AnalyticGeometry.line_intersection_unique_of_det_ne_zero
#print axioms LakatosEMS.AnalyticGeometry.slope_ne_implies_det_ne_zero
#print axioms LakatosEMS.AnalyticGeometry.proj_residual_orthogonal
#print axioms LakatosEMS.AnalyticGeometry.orthogonal_projection_minimizes_distSq

-- Ciclo 4: Precálculo
#print axioms LakatosEMS.Precalculus.indeterminate_zero_div_zero_rat
#print axioms LakatosEMS.Precalculus.not_naive_rational_identity_rat
#print axioms LakatosEMS.Precalculus.diff_squares_div_of_ne
#print axioms LakatosEMS.Precalculus.inv_nat_succ_lt_of_archimedean
#print axioms LakatosEMS.Precalculus.limit_diff_squares_ratio
#print axioms LakatosEMS.Precalculus.tendsto_inv_nat_zero
#print axioms LakatosEMS.Precalculus.seq_limit_comp_of_hasLimitAt
#print axioms LakatosEMS.Precalculus.discrete_rational_limit_archimedean

-- Ciclo 5: Cálculo Diferencial
#print axioms LakatosEMS.DifferentialCalculus.cubic_monster_discrete_witness_rat
#print axioms LakatosEMS.DifferentialCalculus.cubic_taylor_shift
#print axioms LakatosEMS.DifferentialCalculus.cubic_inflection_no_extremum
#print axioms LakatosEMS.DifferentialCalculus.cubic_monster_not_extremum_rat
#print axioms LakatosEMS.DifferentialCalculus.not_naive_critical_extremum_rat
#print axioms LakatosEMS.DifferentialCalculus.quadratic_strict_convex_global_min
#print axioms LakatosEMS.DifferentialCalculus.cubic_second_deriv_local_min
#print axioms LakatosEMS.DifferentialCalculus.cubic_second_deriv_local_max

-- Ciclo 6: Cálculo Integral
#print axioms LakatosEMS.IntegralCalculus.symmetric_integral_monster_rat
#print axioms LakatosEMS.IntegralCalculus.not_naive_integral_equals_area_rat
#print axioms LakatosEMS.IntegralCalculus.sumFin_telescope
#print axioms LakatosEMS.IntegralCalculus.riemannMid_sample_bounds
#print axioms LakatosEMS.IntegralCalculus.riemannMid_nonneg
#print axioms LakatosEMS.IntegralCalculus.riemannMid_eq_geomArea_of_nonneg
#print axioms LakatosEMS.IntegralCalculus.riemannMid_mono
#print axioms LakatosEMS.IntegralCalculus.riemannMid_id_exact
#print axioms LakatosEMS.IntegralCalculus.riemannMid_id_symmetric_zero

-- Módulo relacional (Davýdov): orden, monotonía y monstruos
#print axioms LakatosEMS.RelationalOrder.rel_gt_trans
#print axioms LakatosEMS.RelationalOrder.rel_lt_asymm
#print axioms LakatosEMS.RelationalOrder.rel_add_left_iff
#print axioms LakatosEMS.RelationalOrder.rel_add_lt_add
#print axioms LakatosEMS.RelationalOrder.rel_mul_pos_iff
#print axioms LakatosEMS.RelationalOrder.rel_mul_pos
#print axioms LakatosEMS.RelationalOrder.rel_mul_neg_iff
#print axioms LakatosEMS.RelationalOrder.rel_inv_lt_inv_of_pos
#print axioms LakatosEMS.RelationalOrder.square_lt_square_of_nonneg
#print axioms LakatosEMS.RelationalOrder.square_lt_square_iff_of_nonneg
#print axioms LakatosEMS.RelationalOrder.rel_mul_lt_mul_of_nonneg
#print axioms LakatosEMS.RelationalOrder.square_order_monster_rat
#print axioms LakatosEMS.RelationalOrder.not_naive_square_preserves_order_rat
#print axioms LakatosEMS.RelationalOrder.mul_order_monster_rat
#print axioms LakatosEMS.RelationalOrder.not_naive_mul_preserves_order_rat
#print axioms LakatosEMS.RelationalOrder.inv_order_monster_rat
#print axioms LakatosEMS.RelationalOrder.not_naive_inv_preserves_order_rat
#print axioms LakatosEMS.RelationalOrder.inv_mixed_sign_monster_rat
#print axioms LakatosEMS.RelationalOrder.not_naive_inv_reverses_all_nonzero_rat

-- Módulo lógica y conjuntos (Kolmogórov / CECyT 20)
#print axioms LakatosEMS.SetsLogic.exists_forall_imp_forall_exists
#print axioms LakatosEMS.SetsLogic.quantifier_swap_monster_bool
#print axioms LakatosEMS.SetsLogic.not_naive_quantifier_swap
#print axioms LakatosEMS.SetsLogic.contrapositive_imp
#print axioms LakatosEMS.SetsLogic.contrapositive_iff
#print axioms LakatosEMS.SetsLogic.biconditional_iff_imp_and_converse
#print axioms LakatosEMS.SetsLogic.converse_monster_prop
#print axioms LakatosEMS.SetsLogic.not_naive_converse_holds
#print axioms LakatosEMS.SetsLogic.converse_monster_square_rat
#print axioms LakatosEMS.SetsLogic.not_or_iff
#print axioms LakatosEMS.SetsLogic.not_and_iff
#print axioms LakatosEMS.SetsLogic.not_forall_iff
#print axioms LakatosEMS.SetsLogic.not_exists_iff
#print axioms LakatosEMS.SetsLogic.neg_and_monster_prop
#print axioms LakatosEMS.SetsLogic.not_naive_neg_and_is_and_neg
#print axioms LakatosEMS.SetsLogic.sSub_refl
#print axioms LakatosEMS.SetsLogic.sSub_trans
#print axioms LakatosEMS.SetsLogic.sUnion_sub_iff
#print axioms LakatosEMS.SetsLogic.sCompl_sUnion_iff
#print axioms LakatosEMS.SetsLogic.sCompl_sInter_iff
#print axioms LakatosEMS.SetsLogic.sInter_sUnion_distrib_iff
#print axioms LakatosEMS.SetsLogic.inter_union_sub_monster_bool
#print axioms LakatosEMS.SetsLogic.not_naive_inter_sub_implies_union_sub

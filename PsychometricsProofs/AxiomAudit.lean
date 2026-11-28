import PsychometricsProofs

/-!
# AxiomAudit: Auditoría formal de axiomas de la suite `PsychometricsProofs`

Verifica mediante `#print axioms` que todos los teoremas principales dependen exclusivamente
de los axiomas estándar del núcleo de Lean 4 (`propext`, `Classical.choice`, `Quot.sound`)
y contienen **cero** `sorryAx` ni axiomas personalizados.
-/

-- WeightedKappa
#print axioms PsychometricsProofs.poMatrix_eq_po
#print axioms PsychometricsProofs.peMatrix_eq_pe
#print axioms PsychometricsProofs.kappaMatrix_eq_kappaQuad
#print axioms PsychometricsProofs.po_eq_one_sub_mse
#print axioms PsychometricsProofs.pe_eq_one_sub_mseExpected
#print axioms PsychometricsProofs.kappaQuad_eq_one_sub_mse_div
#print axioms PsychometricsProofs.kappaQuad_scale_invariant
#print axioms PsychometricsProofs.kappaQuad_eq_linCCC
#print axioms PsychometricsProofs.kappaQuad_affine_invariant
#print axioms PsychometricsProofs.kappaQuad_symm
#print axioms PsychometricsProofs.kappaQuad_le_one
#print axioms PsychometricsProofs.neg_one_le_kappaQuad
#print axioms PsychometricsProofs.kappaQuad_eq_one_iff
#print axioms PsychometricsProofs.mseExpected_eq_zero_iff
#print axioms PsychometricsProofs.pe_eq_one_iff
#print axioms PsychometricsProofs.sklearn_compression_changes_kappa

-- Aggregation
#print axioms PsychometricsProofs.kappaRetest_eq_spearmanBrown
#print axioms PsychometricsProofs.kappaRetest_independent_of_beta
#print axioms PsychometricsProofs.kappaRetest_bounds
#print axioms PsychometricsProofs.kappaRetest_strictMono
#print axioms PsychometricsProofs.kappaRetest_diminishing_returns
#print axioms PsychometricsProofs.kappaRetest_inflated_by_construct_error
#print axioms PsychometricsProofs.kappaRetest_ge_threshold_iff
#print axioms PsychometricsProofs.kappaRetest_tendsto_one

-- ReliabilityValidity
#print axioms PsychometricsProofs.kappaVal_le_ceiling
#print axioms PsychometricsProofs.kappaVal_lt_ceiling
#print axioms PsychometricsProofs.validityCeiling_lt_one
#print axioms PsychometricsProofs.kappaVal_strictMono
#print axioms PsychometricsProofs.kappaVal_tendsto_ceiling
#print axioms PsychometricsProofs.retest_gt_val_iff
#print axioms PsychometricsProofs.retest_eventually_exceeds_val
#print axioms PsychometricsProofs.aggregation_impossibility
#print axioms PsychometricsProofs.bias_calibration_strictly_improves
#print axioms PsychometricsProofs.calibrated_ceiling_still_bounded_by_construct
#print axioms PsychometricsProofs.human_intrarater_attenuation_ceiling
#print axioms PsychometricsProofs.cheap_pass_paradox_witness

-- NoiseFloor
#print axioms PsychometricsProofs.sigmaE2_from_mseRetest
#print axioms PsychometricsProofs.irreducible_error_identity
#print axioms PsychometricsProofs.construct_error_isolation
#print axioms PsychometricsProofs.kappaVal_from_mse
#print axioms PsychometricsProofs.kappaRetest_from_mseRetest

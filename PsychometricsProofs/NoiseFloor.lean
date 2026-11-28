import PsychometricsProofs.ReliabilityValidity

/-!
# NoiseFloor: Descomposición del Piso de Ruido e Identificación de Componentes

Conecta el piso de ruido medible vía test-retest (`mseRetest`) y el error frente al criterio
(`mseCriterion`) para aislar matemáticamente el error irreducible de constructo `σ_c²`.
-/

namespace PsychometricsProofs

open Std
open Lean.Grind

attribute [local instance] Lean.Grind.Semiring.natCast

section NoiseFloorDefs

variable {F : Type} [OrderedField F]

/-- MSE esperado entre el agregado de `k` corridas y el criterio humano (sin ruido). -/
def mseCriterion (m : RaterModel F) (k : Nat) : F :=
  m.beta ^ 2 + m.sigmaC2 + m.sigmaE2 / (k : F)

/-- MSE esperado entre dos agregados independientes de `k` corridas. -/
def mseRetest (m : RaterModel F) (k : Nat) : F :=
  2 * (m.sigmaE2 / (k : F))

end NoiseFloorDefs

section NoiseFloorProofs

variable {F : Type} [OrderedField F]

/-- Identificación exacta del piso de ruido por corrida `σ_e²` desde el MSE test-retest. -/
theorem sigmaE2_from_mseRetest (m : RaterModel F) {k : Nat} (hk : 1 ≤ k) :
    m.sigmaE2 = ((k : F) / 2) * mseRetest m k := by
  have hk0 : (k : F) ≠ 0 := natCast_ne_zero (by omega)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  simp only [mseRetest]
  grind

/-- Identidad del error irreducible: `MSE_crit(k) - MSE_retest(k) / 2 = β² + σ_c²`. -/
theorem irreducible_error_identity (m : RaterModel F) (k : Nat) :
    mseCriterion m k - mseRetest m k / 2 = m.beta ^ 2 + m.sigmaC2 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  simp only [mseCriterion, mseRetest]
  grind

/-- Aislamiento exacto de la varianza de error de constructo `σ_c²`. -/
theorem construct_error_isolation (m : RaterModel F) (k : Nat) :
    m.sigmaC2 = mseCriterion m k - mseRetest m k / 2 - m.beta ^ 2 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  simp only [mseCriterion, mseRetest]
  grind

/-- Expresión de `kappaVal` directamente en términos de `mseCriterion` y `σ_T²`. -/
theorem kappaVal_from_mse (m : RaterModel F) (k : Nat) :
    kappaVal m k = (2 * m.sigmaT2) / (2 * m.sigmaT2 + mseCriterion m k) := by
  simp only [kappaVal, mseCriterion]
  grind

/-- Expresión de `kappaRetest` directamente en términos de `mseRetest` y `σ_T² + σ_c²`. -/
theorem kappaRetest_from_mseRetest (m : RaterModel F) (k : Nat) :
    kappaRetest m k = (m.sigmaT2 + m.sigmaC2) / (m.sigmaT2 + m.sigmaC2 + mseRetest m k / 2) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  simp only [kappaRetest, mseRetest]
  grind

end NoiseFloorProofs

end PsychometricsProofs

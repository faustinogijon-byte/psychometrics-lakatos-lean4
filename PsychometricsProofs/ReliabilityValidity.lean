import PsychometricsProofs.Aggregation

/-!
# ReliabilityValidity: Separación Fiabilidad vs. Validez y Teorema de Imposibilidad

Formaliza la distinción matemática entre fiabilidad interna (`kappaRetest`) y validez de criterio
(`kappaVal`) en el modelo de 3 componentes. Demuestra:
1. El techo duro de validez (`validityCeiling m`) estrictamente menor que 1 si `σ_c² + β² > 0`.
2. La condición exacta y asintótica bajo la cual `kappaRetest > kappaVal`.
3. El Teorema de Imposibilidad de remediación solo por agregación (`aggregation_impossibility`).
4. Que recalibrar el sesgo `β ↦ 0` mejora estrictamente la validez, pero persiste un techo
   irreducible dado por `σ_c²` (fundamento formal del Human-in-the-Loop).
5. La atenuación por ruido intrarráter humano `σ_h²`.
6. Un testigo concreto sobre `Rat` inspirado en la «pasada barata» de Titan-Core (`β = -2.96`).
-/

namespace PsychometricsProofs

open Std
open Lean.Grind

attribute [local instance] Lean.Grind.Semiring.natCast

section ReliabilityValidityDefs

variable {F : Type} [OrderedField F]

/-- Validez de criterio `κ_w` entre agregado de `k` corridas y criterio humano libre de ruido. -/
def kappaVal (m : RaterModel F) (k : Nat) : F :=
  (2 * m.sigmaT2) / (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k : F))

/-- Techo asintótico de validez cuando `k → ∞` (anula `σ_e² / k`, persisten `σ_c²` y `β²`). -/
def validityCeiling (m : RaterModel F) : F :=
  (2 * m.sigmaT2) / (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2)

/-- Validez observada frente a un criterio humano con varianza de ruido intrarráter `σ_h²`. -/
def kappaValWithHumanNoise (m : RaterModel F) (sigmaH2 : F) (k : Nat) : F :=
  (2 * m.sigmaT2) / (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + sigmaH2 + m.sigmaE2 / (k : F))

end ReliabilityValidityDefs

section ReliabilityValidityProofs

variable {F : Type} [OrderedField F]

private theorem two_sigmaT2_pos {m : RaterModel F} (hm : ValidModel m) :
    0 < 2 * m.sigmaT2 :=
  mul_pos two_pos hm.1

private theorem ceiling_denom_pos {m : RaterModel F} (hm : ValidModel m) :
    0 < 2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 := by
  have h1 := two_sigmaT2_pos hm
  have h2 := hm.2.1
  have h3 := sq_nonneg m.beta
  grind

private theorem val_denom_pos {m : RaterModel F} (hm : ValidModel m) {k : Nat} (_hk : 1 ≤ k) :
    0 < 2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k : F) := by
  have hc := ceiling_denom_pos hm
  have he := div_nonneg hm.2.2 (natCast_nonneg k)
  grind

/-- La validez con `k` corridas nunca supera al techo asintótico `validityCeiling`. -/
theorem kappaVal_le_ceiling (m : RaterModel F) (hm : ValidModel m) {k : Nat} (hk : 1 ≤ k) :
    kappaVal m k ≤ validityCeiling m := by
  have hnum := two_sigmaT2_pos hm
  have hcd := ceiling_denom_pos hm
  have hvd := val_denom_pos hm hk
  simp only [kappaVal, validityCeiling]
  rw [le_div_iff hcd]
  have hcross : 2 * m.sigmaT2 * (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2) ≤
      2 * m.sigmaT2 * (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k : F)) := by
    have he : 0 ≤ m.sigmaE2 / (k : F) := div_nonneg hm.2.2 (natCast_nonneg k)
    have hmul : 0 ≤ 2 * m.sigmaT2 * (m.sigmaE2 / (k : F)) :=
      mul_nonneg (Lean.Grind.Preorder.le_of_lt hnum) he
    grind
  have hdiv := div_le_div_of_nonneg_right hcross (Lean.Grind.Preorder.le_of_lt hvd)
  have hvd_ne := ne_of_pos hvd
  have hrhs : (2 * m.sigmaT2 * (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k : F))) /
      (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k : F)) = 2 * m.sigmaT2 := by grind
  rw [hrhs] at hdiv
  have hlhs : (2 * m.sigmaT2 * (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2)) /
      (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k : F)) =
      (2 * m.sigmaT2) / (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k : F)) *
        (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2) := by grind
  rw [hlhs] at hdiv
  exact hdiv

/-- Si `σ_e² > 0`, `kappaVal m k` es estrictamente menor que el techo `validityCeiling`. -/
theorem kappaVal_lt_ceiling (m : RaterModel F) (hm : ValidModel m)
    (he : 0 < m.sigmaE2) {k : Nat} (hk : 1 ≤ k) :
    kappaVal m k < validityCeiling m := by
  have hnum := two_sigmaT2_pos hm
  have hcd := ceiling_denom_pos hm
  have hek : 0 < m.sigmaE2 / (k : F) := div_pos he (natCast_pos hk)
  have hlt : 2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 <
      2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k : F) := by grind
  exact div_lt_div_of_pos_left hnum hcd hlt

/-- El techo de validez es estrictamente menor que 1 siempre que haya error de constructo o sesgo. -/
theorem validityCeiling_lt_one (m : RaterModel F) (hm : ValidModel m)
    (herr : 0 < m.sigmaC2 + m.beta ^ 2) :
    validityCeiling m < 1 := by
  have hcd := ceiling_denom_pos hm
  simp only [validityCeiling]
  rw [div_lt_iff hcd]
  grind

/-- `kappaVal` es estrictamente creciente en `k` cuando `σ_e² > 0` (pero acotada por el techo). -/
theorem kappaVal_strictMono (m : RaterModel F) (hm : ValidModel m)
    (he : 0 < m.sigmaE2) {k₁ k₂ : Nat} (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂) :
    kappaVal m k₁ < kappaVal m k₂ := by
  have hnum := two_sigmaT2_pos hm
  have hk1_pos : (0 : F) < (k₁ : F) := natCast_pos hk₁
  have h12 : (k₁ : F) < (k₂ : F) := natCast_lt_of_lt hlt
  have hnoise : m.sigmaE2 / (k₂ : F) < m.sigmaE2 / (k₁ : F) :=
    div_lt_div_of_pos_left he hk1_pos h12
  have hvd2 := val_denom_pos hm (Nat.le_trans hk₁ (Nat.le_of_lt hlt))
  have hdenlt : 2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k₂ : F) <
      2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k₁ : F) := by grind
  exact div_lt_div_of_pos_left hnum hvd2 hdenlt

/-- Convergencia asintótica al techo de validez (`[ArchimedeanField F]`). -/
theorem kappaVal_tendsto_ceiling [ArchimedeanField F] (m : RaterModel F) (hm : ValidModel m) :
    ∀ ε : F, 0 < ε → ∃ N : Nat, ∀ k : Nat, N ≤ k → 1 ≤ k →
      validityCeiling m - kappaVal m k < ε := by
  intro ε hε
  have hnum := two_sigmaT2_pos hm
  have hcd := ceiling_denom_pos hm
  have hden_pos : 0 < ε * (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2) ^ 2 :=
    mul_pos hε (sq_pos (ne_of_pos hcd))
  obtain ⟨N, hN⟩ := ArchimedeanField.archimedean
    ((2 * m.sigmaT2 * m.sigmaE2) / (ε * (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2) ^ 2))
  refine ⟨N + 1, ?_⟩
  intro k hkN hk1
  have hk_pos : (0 : F) < (k : F) := natCast_pos hk1
  have hN_lt_k : OfNat.ofNat (α := F) N < (k : F) := by
    rw [ofNat_eq_natCast]
    exact natCast_lt_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) hkN)
  have hbound : (2 * m.sigmaT2 * m.sigmaE2) / (ε * (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2) ^ 2) < (k : F) :=
    Lean.Grind.Preorder.lt_trans hN hN_lt_k
  have hmul : 2 * m.sigmaT2 * m.sigmaE2 < (k : F) * (ε * (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2) ^ 2) :=
    (div_lt_iff hden_pos).mp hbound
  have hvd := val_denom_pos hm hk1
  have hdiff : validityCeiling m - kappaVal m k =
      (2 * m.sigmaT2 * m.sigmaE2) /
        ((k : F) * (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2) *
         (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k : F))) := by
    simp only [validityCeiling, kappaVal]
    have hcd0 := ne_of_pos hcd
    have hvd0 := ne_of_pos hvd
    have hk0 := ne_of_pos hk_pos
    have hkd0 : (k : F) * (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2) *
        (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k : F)) ≠ 0 :=
      ne_of_pos (mul_pos (mul_pos hk_pos hcd) hvd)
    grind
  rw [hdiff]
  have hkd_pos : 0 < (k : F) * (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2) *
      (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k : F)) :=
    mul_pos (mul_pos hk_pos hcd) hvd
  rw [div_lt_iff hkd_pos]
  have hrest : 0 ≤ ε * ((2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2) * m.sigmaE2) :=
    mul_nonneg (Lean.Grind.Preorder.le_of_lt hε)
      (mul_nonneg (Lean.Grind.Preorder.le_of_lt hcd) hm.2.2)
  have hcomb : (k : F) * (ε * (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2) ^ 2) +
      ε * ((2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2) * m.sigmaE2) =
      ε * ((k : F) * (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2) *
        (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k : F))) := by
    have hk0 := ne_of_pos hk_pos
    grind
  grind

/-- Condición exacta para que la fiabilidad interna exceda la validez de criterio. -/
theorem retest_gt_val_iff (m : RaterModel F) (hm : ValidModel m) {k : Nat} (hk : 1 ≤ k) :
    kappaRetest m k > kappaVal m k ↔
      m.sigmaC2 * (m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k : F)) +
        m.sigmaT2 * m.beta ^ 2 > m.sigmaT2 * (m.sigmaE2 / (k : F)) := by
  have hrd : 0 < m.sigmaT2 + m.sigmaC2 + m.sigmaE2 / (k : F) := by
    have hkpos : (0 : F) < (k : F) := natCast_pos hk
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hm.1 hm.2.1)
      (div_nonneg hm.2.2 (Lean.Grind.Preorder.le_of_lt hkpos))
  have hvd := val_denom_pos hm hk
  simp only [kappaRetest, kappaVal]
  constructor
  · intro h
    have h1 := (lt_div_iff hrd).mp h
    have h2 : 2 * m.sigmaT2 * (m.sigmaT2 + m.sigmaC2 + m.sigmaE2 / (k : F)) <
        (m.sigmaT2 + m.sigmaC2) * (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k : F)) := by
      have hmul := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h1 hvd
      have hvd0 := ne_of_pos hvd
      have hsimp : (2 * m.sigmaT2 / (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k : F))) *
          (m.sigmaT2 + m.sigmaC2 + m.sigmaE2 / (k : F)) *
          (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k : F)) =
          2 * m.sigmaT2 * (m.sigmaT2 + m.sigmaC2 + m.sigmaE2 / (k : F)) := by grind
      rw [hsimp] at hmul
      exact hmul
    grind
  · intro h
    show (2 * m.sigmaT2) / (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k : F)) <
      (m.sigmaT2 + m.sigmaC2) / (m.sigmaT2 + m.sigmaC2 + m.sigmaE2 / (k : F))
    rw [lt_div_iff hrd]
    have hcross : 2 * m.sigmaT2 * (m.sigmaT2 + m.sigmaC2 + m.sigmaE2 / (k : F)) <
        (m.sigmaT2 + m.sigmaC2) * (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k : F)) := by
      grind
    have hdiv := div_lt_div_of_pos_right hcross hvd
    have hvd0 := ne_of_pos hvd
    have hrhs : ((m.sigmaT2 + m.sigmaC2) *
        (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k : F))) /
        (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k : F)) = m.sigmaT2 + m.sigmaC2 := by
      grind
    rw [hrhs] at hdiv
    have hlhs : (2 * m.sigmaT2 * (m.sigmaT2 + m.sigmaC2 + m.sigmaE2 / (k : F))) /
        (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k : F)) =
        (2 * m.sigmaT2 / (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k : F))) *
          (m.sigmaT2 + m.sigmaC2 + m.sigmaE2 / (k : F)) := by grind
    rw [hlhs] at hdiv
    exact hdiv

/--
Si existe cualquier error de constructo o sesgo (`σ_c² > 0 ∨ β ≠ 0`), para `k` suficientemente
grande la fiabilidad test-retest termina superando estrictamente a la validez.
-/
theorem retest_eventually_exceeds_val [ArchimedeanField F] (m : RaterModel F) (hm : ValidModel m)
    (herr : 0 < m.sigmaC2 ∨ m.beta ≠ 0) :
    ∃ K₀ : Nat, ∀ k : Nat, K₀ ≤ k → 1 ≤ k → kappaRetest m k > kappaVal m k := by
  have hdelta : 0 < m.sigmaC2 * (m.sigmaT2 + m.sigmaC2 + m.beta ^ 2) + m.sigmaT2 * m.beta ^ 2 := by
    rcases herr with hc | hb
    · have h1 : 0 < m.sigmaC2 * (m.sigmaT2 + m.sigmaC2 + m.beta ^ 2) :=
        mul_pos hc (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hm.1 hm.2.1) (sq_nonneg m.beta))
      have h2 : 0 ≤ m.sigmaT2 * m.beta ^ 2 :=
        mul_nonneg (Lean.Grind.Preorder.le_of_lt hm.1) (sq_nonneg m.beta)
      grind
    · have h1 : 0 ≤ m.sigmaC2 * (m.sigmaT2 + m.sigmaC2 + m.beta ^ 2) :=
        mul_nonneg hm.2.1
          (add_nonneg (add_nonneg (Lean.Grind.Preorder.le_of_lt hm.1) hm.2.1) (sq_nonneg m.beta))
      have h2 : 0 < m.sigmaT2 * m.beta ^ 2 := mul_pos hm.1 (sq_pos hb)
      grind
  obtain ⟨N, hN⟩ := ArchimedeanField.archimedean
    ((m.sigmaT2 * m.sigmaE2) /
      (m.sigmaC2 * (m.sigmaT2 + m.sigmaC2 + m.beta ^ 2) + m.sigmaT2 * m.beta ^ 2))
  refine ⟨N + 1, ?_⟩
  intro k hkN hk1
  rw [retest_gt_val_iff m hm hk1]
  have hk_pos : (0 : F) < (k : F) := natCast_pos hk1
  have hN_lt_k : OfNat.ofNat (α := F) N < (k : F) := by
    rw [ofNat_eq_natCast]
    exact natCast_lt_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) hkN)
  have hbound : (m.sigmaT2 * m.sigmaE2) /
      (m.sigmaC2 * (m.sigmaT2 + m.sigmaC2 + m.beta ^ 2) + m.sigmaT2 * m.beta ^ 2) < (k : F) :=
    Lean.Grind.Preorder.lt_trans hN hN_lt_k
  have hmul : m.sigmaT2 * m.sigmaE2 <
      (k : F) * (m.sigmaC2 * (m.sigmaT2 + m.sigmaC2 + m.beta ^ 2) + m.sigmaT2 * m.beta ^ 2) :=
    (div_lt_iff hdelta).mp hbound
  have hdivk : m.sigmaT2 * (m.sigmaE2 / (k : F)) <
      m.sigmaC2 * (m.sigmaT2 + m.sigmaC2 + m.beta ^ 2) + m.sigmaT2 * m.beta ^ 2 := by
    have hdiv := div_lt_div_of_pos_right hmul hk_pos
    have hk0 := ne_of_pos hk_pos
    have hlhs : (m.sigmaT2 * m.sigmaE2) / (k : F) = m.sigmaT2 * (m.sigmaE2 / (k : F)) := by grind
    have hrhs : ((k : F) * (m.sigmaC2 * (m.sigmaT2 + m.sigmaC2 + m.beta ^ 2) + m.sigmaT2 * m.beta ^ 2)) /
        (k : F) = m.sigmaC2 * (m.sigmaT2 + m.sigmaC2 + m.beta ^ 2) + m.sigmaT2 * m.beta ^ 2 := by grind
    rw [hlhs, hrhs] at hdiv
    exact hdiv
  have hc_nonneg : 0 ≤ m.sigmaC2 * (m.sigmaE2 / (k : F)) :=
    mul_nonneg hm.2.1 (div_nonneg hm.2.2 (Lean.Grind.Preorder.le_of_lt hk_pos))
  grind

/--
**Teorema de Imposibilidad de Remediación solo por Agregación:**
Si `τ * (σ_c² + β²) ≥ 2 * (1 - τ) * σ_T²` y `σ_e² > 0`, entonces **ningún** número de corridas
`k ≥ 1` alcanza jamás el umbral de validez `τ` (aunque `kappaRetest m k` pueda superar `τ`!).
-/
theorem aggregation_impossibility (m : RaterModel F) (hm : ValidModel m)
    (he : 0 < m.sigmaE2) {τ : F} (hτ0 : 0 < τ)
    (himposs : 2 * (1 - τ) * m.sigmaT2 ≤ τ * (m.sigmaC2 + m.beta ^ 2)) :
    ∀ k : Nat, 1 ≤ k → kappaVal m k < τ := by
  intro k hk
  have hvd := val_denom_pos hm hk
  have hek : 0 < m.sigmaE2 / (k : F) := div_pos he (natCast_pos hk)
  simp only [kappaVal]
  rw [div_lt_iff hvd]
  have hτ_ek : 0 < τ * (m.sigmaE2 / (k : F)) := mul_pos hτ0 hek
  grind

/-- Recalibrar el sesgo (`β ↦ 0`) mejora estrictamente `kappaVal` para todo `k ≥ 1` cuando `β ≠ 0`. -/
theorem bias_calibration_strictly_improves (m : RaterModel F) (hm : ValidModel m)
    (hb : m.beta ≠ 0) {k : Nat} (hk : 1 ≤ k) :
    kappaVal m k < kappaVal { m with beta := 0 } k := by
  have hnum := two_sigmaT2_pos hm
  have hm0 : ValidModel { m with beta := 0 } := hm
  have hvd0 := val_denom_pos hm0 hk
  have hb2 : 0 < m.beta ^ 2 := sq_pos hb
  simp only [kappaVal]
  have hdenlt : 2 * m.sigmaT2 + m.sigmaC2 + (0 : F) ^ 2 + m.sigmaE2 / (k : F) <
      2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k : F) := by grind
  exact div_lt_div_of_pos_left hnum hvd0 hdenlt

/--
Incluso tras calibrar perfectamente el sesgo (`β = 0`), si persiste error de constructo `σ_c² > 0`,
la validez queda estrictamente por debajo de `2 σ_T² / (2 σ_T² + σ_c²) < 1` para todo `k ≥ 1`.
-/
theorem calibrated_ceiling_still_bounded_by_construct (m : RaterModel F) (hm : ValidModel m)
    (hc : 0 < m.sigmaC2) (he : 0 < m.sigmaE2) {k : Nat} (hk : 1 ≤ k) :
    kappaVal { m with beta := 0 } k < (2 * m.sigmaT2) / (2 * m.sigmaT2 + m.sigmaC2) ∧
      (2 * m.sigmaT2) / (2 * m.sigmaT2 + m.sigmaC2) < 1 := by
  have hm0 : ValidModel { m with beta := 0 } := hm
  have hlt := kappaVal_lt_ceiling { m with beta := 0 } hm0 he hk
  have hceil : validityCeiling { m with beta := 0 } = (2 * m.sigmaT2) / (2 * m.sigmaT2 + m.sigmaC2) := by
    simp [validityCeiling]
    grind
  rw [hceil] at hlt
  have hlt1 : (2 * m.sigmaT2) / (2 * m.sigmaT2 + m.sigmaC2) < 1 := by
    have hd : 0 < 2 * m.sigmaT2 + m.sigmaC2 := add_pos (two_sigmaT2_pos hm) hc
    rw [div_lt_iff hd]
    grind
  exact ⟨hlt, hlt1⟩

/-- Atenuación por ruido intrarráter humano `σ_h² ≥ 0`: techo teórico `2 σ_T² / (2 σ_T² + σ_h²)`. -/
theorem human_intrarater_attenuation_ceiling (m : RaterModel F) (hm : ValidModel m)
    {sigmaH2 : F} (hh : 0 ≤ sigmaH2) {k : Nat} (_hk : 1 ≤ k) :
    kappaValWithHumanNoise m sigmaH2 k ≤ (2 * m.sigmaT2) / (2 * m.sigmaT2 + sigmaH2) := by
  have hnum := two_sigmaT2_pos hm
  have hdh : 0 < 2 * m.sigmaT2 + sigmaH2 := add_pos_of_pos_of_nonneg hnum hh
  have hek : 0 ≤ m.sigmaE2 / (k : F) := div_nonneg hm.2.2 (natCast_nonneg k)
  have hd_full : 0 < 2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + sigmaH2 + m.sigmaE2 / (k : F) := by
    have hcb : 0 ≤ m.sigmaC2 + m.beta ^ 2 := add_nonneg hm.2.1 (sq_nonneg m.beta)
    grind
  simp only [kappaValWithHumanNoise]
  rw [le_div_iff hdh]
  have hcross : 2 * m.sigmaT2 * (2 * m.sigmaT2 + sigmaH2) ≤
      2 * m.sigmaT2 * (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + sigmaH2 + m.sigmaE2 / (k : F)) := by
    have hdiff : 0 ≤ 2 * m.sigmaT2 * (m.sigmaC2 + m.beta ^ 2 + m.sigmaE2 / (k : F)) :=
      mul_nonneg (Lean.Grind.Preorder.le_of_lt hnum)
        (add_nonneg (add_nonneg hm.2.1 (sq_nonneg m.beta)) hek)
    grind
  have hdiv := div_le_div_of_nonneg_right hcross (Lean.Grind.Preorder.le_of_lt hd_full)
  have hd_full_ne := ne_of_pos hd_full
  have hrhs : (2 * m.sigmaT2 *
      (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + sigmaH2 + m.sigmaE2 / (k : F))) /
      (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + sigmaH2 + m.sigmaE2 / (k : F)) =
      2 * m.sigmaT2 := by grind
  rw [hrhs] at hdiv
  have hlhs : (2 * m.sigmaT2 * (2 * m.sigmaT2 + sigmaH2)) /
      (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + sigmaH2 + m.sigmaE2 / (k : F)) =
      (2 * m.sigmaT2 / (2 * m.sigmaT2 + m.sigmaC2 + m.beta ^ 2 + sigmaH2 + m.sigmaE2 / (k : F))) *
        (2 * m.sigmaT2 + sigmaH2) := by grind
  rw [hlhs] at hdiv
  exact hdiv

end ReliabilityValidityProofs

section CheapPassWitness

/--
Testigo concreto sobre `Rat` inspirado en la «pasada barata» de Titan-Core (`19_pasada_barata.py`):
`σ_T² = 5`, `σ_c² = 0`, `σ_e² = 1/5`, `β = -296/100`.
Demuestra que `kappaRetest cheap 1 > 0.95`, pero para todo `k ≥ 1`, `kappaVal cheap k < 0.80`.
-/
theorem cheap_pass_paradox_witness :
    let cheap : RaterModel Rat := ⟨5, 0, 1 / 5, -296 / 100⟩
    kappaRetest cheap 1 > (95 : Rat) / 100 ∧
    ∀ k : Nat, 1 ≤ k → kappaVal cheap k < (4 : Rat) / 5 := by
  intro cheap
  have hm : ValidModel cheap := by
    refine ⟨by grind, by grind, by grind⟩
  have hret : kappaRetest cheap 1 > (95 : Rat) / 100 := by
    simp only [kappaRetest, cheap, natCast_one]
    grind
  have himposs : 2 * (1 - (4 : Rat) / 5) * cheap.sigmaT2 ≤
      ((4 : Rat) / 5) * (cheap.sigmaC2 + cheap.beta ^ 2) := by
    simp only [cheap]
    grind
  have hval : ∀ k : Nat, 1 ≤ k → kappaVal cheap k < (4 : Rat) / 5 :=
    aggregation_impossibility cheap hm (by simp [cheap]; grind) (by grind) himposs
  exact ⟨hret, hval⟩

end CheapPassWitness

end PsychometricsProofs

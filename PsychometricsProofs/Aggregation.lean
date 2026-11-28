import PsychometricsProofs.FieldOrder

/-!
# Aggregation: Modelo de Medición de 3 Componentes y Profecía de Spearman–Brown

Formaliza el modelo aditivo de medición para evaluadores estocásticos (LLMs):
`X^(r) = T + β + C + E^(r)`
donde `T` es el puntaje verdadero (`Var(T) = σ_T²`), `β` es el sesgo aditivo de severidad/lenidad,
`C` es el error sistemático de constructo invariante entre corridas (`Var(C) = σ_c²`), y `E^(r)` es
el piso de ruido estocástico i.i.d. por corrida (`Var(E^(r)) = σ_e²`).
-/

namespace PsychometricsProofs

open Std
open Lean.Grind

attribute [local instance] Lean.Grind.Semiring.natCast

/-- Parámetros de un modelo de medición de 3 componentes para un evaluador LLM. -/
structure RaterModel (F : Type) where
  sigmaT2 : F
  sigmaC2 : F
  sigmaE2 : F
  beta : F

/-- Condiciones de validez estructural sobre las componentes de varianza. -/
def ValidModel {F : Type} [OrderedField F] (m : RaterModel F) : Prop :=
  0 < m.sigmaT2 ∧ 0 ≤ m.sigmaC2 ∧ 0 ≤ m.sigmaE2

section AggregationDefs

variable {F : Type} [OrderedField F]

/-- Fiabilidad `κ_w` test-retest entre dos agregados independientes de `k` corridas. -/
def kappaRetest (m : RaterModel F) (k : Nat) : F :=
  (m.sigmaT2 + m.sigmaC2) / (m.sigmaT2 + m.sigmaC2 + m.sigmaE2 / (k : F))

/-- Fórmula profética de Spearman–Brown para agregación de `k` mediciones paralelas. -/
def spearmanBrown (r1 : F) (k : Nat) : F :=
  ((k : F) * r1) / (1 + ((k : F) - 1) * r1)

end AggregationDefs

section AggregationProofs

variable {F : Type} [OrderedField F]

private theorem signal_pos {m : RaterModel F} (hm : ValidModel m) :
    0 < m.sigmaT2 + m.sigmaC2 :=
  add_pos_of_pos_of_nonneg hm.1 hm.2.1

private theorem retest_denom_pos {m : RaterModel F} (hm : ValidModel m) {k : Nat} (hk : 1 ≤ k) :
    0 < m.sigmaT2 + m.sigmaC2 + m.sigmaE2 / (k : F) := by
  have hkpos : (0 : F) < (k : F) := natCast_pos hk
  exact add_pos_of_pos_of_nonneg (signal_pos hm) (div_nonneg hm.2.2 (Lean.Grind.Preorder.le_of_lt hkpos))

/-- `kappaRetest` coincide algebraicamente con la profecía de Spearman–Brown aplicada a `k = 1`. -/
theorem kappaRetest_eq_spearmanBrown (m : RaterModel F) (hm : ValidModel m)
    {k : Nat} (hk : 1 ≤ k) :
    kappaRetest m k = spearmanBrown (kappaRetest m 1) k := by
  have hk0 : (k : F) ≠ 0 := natCast_ne_zero (by omega)
  have hsig : m.sigmaT2 + m.sigmaC2 ≠ 0 := ne_of_pos (signal_pos hm)
  have hd1 : m.sigmaT2 + m.sigmaC2 + m.sigmaE2 / ((1 : Nat) : F) ≠ 0 :=
    ne_of_pos (retest_denom_pos hm (le_refl 1))
  have hdk : m.sigmaT2 + m.sigmaC2 + m.sigmaE2 / (k : F) ≠ 0 :=
    ne_of_pos (retest_denom_pos hm hk)
  have hsb_den : 1 + ((k : F) - 1) * kappaRetest m 1 ≠ 0 := by
    simp only [kappaRetest]
    rw [natCast_one]
    have hs1 : 0 < m.sigmaT2 + m.sigmaC2 + m.sigmaE2 / (1 : F) := by
      simpa [natCast_one] using retest_denom_pos hm (le_refl 1)
    have h1 : (m.sigmaT2 + m.sigmaC2 + m.sigmaE2 / 1) + ((k : F) - 1) * (m.sigmaT2 + m.sigmaC2) =
        (k : F) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2 := by grind
    have hpos : 0 < (k : F) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2 :=
      add_pos_of_pos_of_nonneg (mul_pos (natCast_pos hk) (signal_pos hm)) hm.2.2
    intro h0
    have hmul := congrArg (· * (m.sigmaT2 + m.sigmaC2 + m.sigmaE2 / (1 : F))) h0
    have h1' : (m.sigmaT2 + m.sigmaC2 + m.sigmaE2 / (1 : F)) +
        ((k : F) - 1) * (m.sigmaT2 + m.sigmaC2) = 0 := by
      grind
    rw [h1] at h1'
    exact ne_of_pos hpos h1'
  simp only [kappaRetest, spearmanBrown] at hsb_den ⊢
  rw [natCast_one] at hd1 hsb_den ⊢
  grind

/-- La fiabilidad test-retest es completamente insensible al sesgo aditivo `β`. -/
theorem kappaRetest_independent_of_beta (m : RaterModel F) (β' : F) (k : Nat) :
    kappaRetest { m with beta := β' } k = kappaRetest m k := rfl

/-- Cotas de `kappaRetest`: siempre en `(0, 1]`, y estrictamente `< 1` si `σ_e² > 0`. -/
theorem kappaRetest_bounds (m : RaterModel F) (hm : ValidModel m) {k : Nat} (hk : 1 ≤ k) :
    0 < kappaRetest m k ∧ kappaRetest m k ≤ 1 := by
  have hsig := signal_pos hm
  have hden := retest_denom_pos hm hk
  simp only [kappaRetest]
  constructor
  · exact div_pos hsig hden
  · rw [div_le_iff hden]
    have hnoise : 0 ≤ m.sigmaE2 / (k : F) :=
      div_nonneg hm.2.2 (natCast_nonneg k)
    grind

theorem kappaRetest_lt_one (m : RaterModel F) (hm : ValidModel m)
    (he : 0 < m.sigmaE2) {k : Nat} (hk : 1 ≤ k) :
    kappaRetest m k < 1 := by
  have hden := retest_denom_pos hm hk
  simp only [kappaRetest]
  rw [div_lt_iff hden]
  have hnoise : 0 < m.sigmaE2 / (k : F) := div_pos he (natCast_pos hk)
  grind

/-- Monotonía estricta de `kappaRetest` en `k` cuando `σ_e² > 0`. -/
theorem kappaRetest_strictMono (m : RaterModel F) (hm : ValidModel m)
    (he : 0 < m.sigmaE2) {k₁ k₂ : Nat} (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂) :
    kappaRetest m k₁ < kappaRetest m k₂ := by
  have hsig := signal_pos hm
  have h1 : (0 : F) < (k₁ : F) := natCast_pos hk₁
  have h12 : (k₁ : F) < (k₂ : F) := natCast_lt_of_lt hlt
  have hnoise : m.sigmaE2 / (k₂ : F) < m.sigmaE2 / (k₁ : F) :=
    div_lt_div_of_pos_left he h1 h12
  have hden2 : 0 < m.sigmaT2 + m.sigmaC2 + m.sigmaE2 / (k₂ : F) :=
    retest_denom_pos hm (Nat.le_trans hk₁ (Nat.le_of_lt hlt))
  have hdenlt : m.sigmaT2 + m.sigmaC2 + m.sigmaE2 / (k₂ : F) <
      m.sigmaT2 + m.sigmaC2 + m.sigmaE2 / (k₁ : F) := by grind
  exact div_lt_div_of_pos_left hsig hden2 hdenlt

private theorem kappaRetest_scaled (m : RaterModel F) (hm : ValidModel m) {k : Nat} (hk : 1 ≤ k) :
    kappaRetest m k =
      ((k : F) * (m.sigmaT2 + m.sigmaC2)) / ((k : F) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2) := by
  have hk0 : (k : F) ≠ 0 := natCast_ne_zero (by omega)
  have hd0 : m.sigmaT2 + m.sigmaC2 + m.sigmaE2 / (k : F) ≠ 0 :=
    ne_of_pos (retest_denom_pos hm hk)
  have hkd0 : (k : F) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2 ≠ 0 :=
    ne_of_pos (add_pos_of_pos_of_nonneg (mul_pos (natCast_pos hk) (signal_pos hm)) hm.2.2)
  simp only [kappaRetest]
  grind

private theorem retest_step_diff (S e a : F) (ha : a * S + e ≠ 0) (hb : (a + 1) * S + e ≠ 0) :
    ((a + 1) * S) / ((a + 1) * S + e) - (a * S) / (a * S + e) =
      (S * e) / ((a * S + e) * ((a + 1) * S + e)) := by
  have hab : (a * S + e) * ((a + 1) * S + e) ≠ 0 := by
    intro h0
    rcases Lean.Grind.Field.of_mul_eq_zero h0 with h | h
    · exact ha h
    · exact hb h
  grind

/-- Rendimientos marginales decrecientes: el salto `k+1 → k+2` es menor que `k → k+1`. -/
theorem kappaRetest_diminishing_returns (m : RaterModel F) (hm : ValidModel m)
    (he : 0 < m.sigmaE2) {k : Nat} (hk : 1 ≤ k) :
    kappaRetest m (k + 2) - kappaRetest m (k + 1) <
      kappaRetest m (k + 1) - kappaRetest m k := by
  have hsig := signal_pos hm
  have hk0_pos : (0 : F) < (k : F) := natCast_pos hk
  have hk1_pos : (0 : F) < ((k + 1 : Nat) : F) := natCast_pos (by omega)
  have hk2_pos : (0 : F) < ((k + 2 : Nat) : F) := natCast_pos (by omega)
  have hk_add1 : ((k + 1 : Nat) : F) = (k : F) + 1 := natCast_succ k
  have hk_add2 : ((k + 2 : Nat) : F) = (k : F) + 2 := by
    rw [natCast_succ, natCast_succ]; grind
  have hA_pos : 0 < (k : F) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2 :=
    add_pos (mul_pos hk0_pos hsig) he
  have hB_pos : 0 < ((k : F) + 1) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2 :=
    add_pos (mul_pos (by rw [← hk_add1]; exact hk1_pos) hsig) he
  have hC_pos : 0 < ((k : F) + 2) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2 :=
    add_pos (mul_pos (by rw [← hk_add2]; exact hk2_pos) hsig) he
  have hA : (k : F) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2 ≠ 0 := ne_of_pos hA_pos
  have hB : ((k : F) + 1) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2 ≠ 0 := ne_of_pos hB_pos
  have hC : ((k : F) + 2) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2 ≠ 0 := ne_of_pos hC_pos
  have hdiff1 : kappaRetest m (k + 1) - kappaRetest m k =
      ((m.sigmaT2 + m.sigmaC2) * m.sigmaE2) /
        (((k : F) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2) *
         (((k : F) + 1) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2)) := by
    rw [kappaRetest_scaled m hm (Nat.le_trans hk (Nat.le_succ k)), kappaRetest_scaled m hm hk, hk_add1]
    exact retest_step_diff (m.sigmaT2 + m.sigmaC2) m.sigmaE2 (k : F) hA hB
  have hdiff2 : kappaRetest m (k + 2) - kappaRetest m (k + 1) =
      ((m.sigmaT2 + m.sigmaC2) * m.sigmaE2) /
        ((((k : F) + 1) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2) *
         (((k : F) + 2) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2)) := by
    rw [kappaRetest_scaled m hm (Nat.le_trans hk (Nat.le_add_right k 2)),
        kappaRetest_scaled m hm (Nat.le_trans hk (Nat.le_succ k)), hk_add1, hk_add2]
    have hC' : (((k : F) + 1) + 1) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2 ≠ 0 := by
      have heq : ((k : F) + 1) + 1 = (k : F) + 2 := by grind
      rw [heq]; exact hC
    simpa [show ((k : F) + 1) + 1 = (k : F) + 2 by grind] using
      retest_step_diff (m.sigmaT2 + m.sigmaC2) m.sigmaE2 ((k : F) + 1) hB hC'
  rw [hdiff1, hdiff2]
  have hnum : 0 < (m.sigmaT2 + m.sigmaC2) * m.sigmaE2 := mul_pos hsig he
  have hAC : (k : F) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2 <
      ((k : F) + 2) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2 := by
    have h2s : 0 < 2 * (m.sigmaT2 + m.sigmaC2) := mul_pos two_pos hsig
    grind
  have hden_lt :
      ((k : F) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2) *
        (((k : F) + 1) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2) <
      (((k : F) + 1) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2) *
        (((k : F) + 2) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2) := by
    have h := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hAC hB_pos
    simpa [Lean.Grind.CommSemiring.mul_comm] using h
  have hden1_pos :
      0 < ((k : F) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2) *
          (((k : F) + 1) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2) :=
    mul_pos hA_pos hB_pos
  exact div_lt_div_of_pos_left hnum hden1_pos hden_lt

/--
Aumentar el error de constructo `σ_c²` (manteniendo `σ_T²` y `σ_e²` fijos) **infla estrictamente**
la fiabilidad test-retest `kappaRetest` cuando `σ_e² > 0`.
-/
theorem kappaRetest_inflated_by_construct_error (m₁ m₂ : RaterModel F)
    (hm₁ : ValidModel m₁) (hm₂ : ValidModel m₂)
    (he : 0 < m₁.sigmaE2)
    (hT : m₁.sigmaT2 = m₂.sigmaT2) (hE : m₁.sigmaE2 = m₂.sigmaE2)
    (hC : m₁.sigmaC2 < m₂.sigmaC2) {k : Nat} (hk : 1 ≤ k) :
    kappaRetest m₁ k < kappaRetest m₂ k := by
  have hkpos : (0 : F) < (k : F) := natCast_pos hk
  have hek : 0 < m₁.sigmaE2 / (k : F) := div_pos he hkpos
  have hd1 := retest_denom_pos hm₁ hk
  have hd2 := retest_denom_pos hm₂ hk
  simp only [kappaRetest]
  rw [← hT, ← hE] at hd2 ⊢
  rw [lt_div_iff hd2]
  have hcross : (m₁.sigmaT2 + m₁.sigmaC2) * (m₁.sigmaT2 + m₂.sigmaC2 + m₁.sigmaE2 / (k : F)) <
      (m₁.sigmaT2 + m₂.sigmaC2) * (m₁.sigmaT2 + m₁.sigmaC2 + m₁.sigmaE2 / (k : F)) := by
    have h1 : (m₁.sigmaT2 + m₂.sigmaC2) * (m₁.sigmaT2 + m₁.sigmaC2 + m₁.sigmaE2 / (k : F)) -
        (m₁.sigmaT2 + m₁.sigmaC2) * (m₁.sigmaT2 + m₂.sigmaC2 + m₁.sigmaE2 / (k : F)) =
        (m₂.sigmaC2 - m₁.sigmaC2) * (m₁.sigmaE2 / (k : F)) := by grind
    have hpos : 0 < (m₂.sigmaC2 - m₁.sigmaC2) * (m₁.sigmaE2 / (k : F)) :=
      mul_pos (by grind) hek
    grind
  have := div_lt_div_of_pos_right hcross hd1
  have hd1_ne : m₁.sigmaT2 + m₁.sigmaC2 + m₁.sigmaE2 / (k : F) ≠ 0 := ne_of_pos hd1
  have hsimp : ((m₁.sigmaT2 + m₂.sigmaC2) * (m₁.sigmaT2 + m₁.sigmaC2 + m₁.sigmaE2 / (k : F))) /
      (m₁.sigmaT2 + m₁.sigmaC2 + m₁.sigmaE2 / (k : F)) = m₁.sigmaT2 + m₂.sigmaC2 := by grind
  rw [hsimp] at this
  have hassoc : ((m₁.sigmaT2 + m₁.sigmaC2) * (m₁.sigmaT2 + m₂.sigmaC2 + m₁.sigmaE2 / (k : F))) /
      (m₁.sigmaT2 + m₁.sigmaC2 + m₁.sigmaE2 / (k : F)) =
      (m₁.sigmaT2 + m₁.sigmaC2) / (m₁.sigmaT2 + m₁.sigmaC2 + m₁.sigmaE2 / (k : F)) *
        (m₁.sigmaT2 + m₂.sigmaC2 + m₁.sigmaE2 / (k : F)) := by grind
  rw [hassoc] at this
  exact this

/-- Condición algebraica exacta para cruzar un umbral de fiabilidad `τ ∈ (0, 1)`. -/
theorem kappaRetest_ge_threshold_iff (m : RaterModel F) (hm : ValidModel m)
    {τ : F} (_hτ0 : 0 < τ) (_hτ1 : τ < 1) {k : Nat} (hk : 1 ≤ k) :
    τ ≤ kappaRetest m k ↔
      (k : F) * kappaRetest m 1 * (1 - τ) ≥ τ * (1 - kappaRetest m 1) := by
  rw [kappaRetest_eq_spearmanBrown m hm hk]
  simp only [spearmanBrown]
  have hr1_bounds := kappaRetest_bounds m hm (le_refl 1)
  have hsb_den_pos : 0 < 1 + ((k : F) - 1) * kappaRetest m 1 := by
    have hk1 : (1 : F) ≤ (k : F) := by simpa [natCast_one] using natCast_le_of_le hk
    have hprod : 0 ≤ ((k : F) - 1) * kappaRetest m 1 :=
      mul_nonneg (by grind) (Lean.Grind.Preorder.le_of_lt hr1_bounds.1)
    grind
  rw [le_div_iff hsb_den_pos]
  constructor <;> intro h <;> grind

/-- Límite asintótico: con `ArchimedeanField F`, `kappaRetest m k → 1` cuando `k → ∞`. -/
theorem kappaRetest_tendsto_one [ArchimedeanField F] (m : RaterModel F) (hm : ValidModel m) :
    ∀ ε : F, 0 < ε → ∃ N : Nat, ∀ k : Nat, N ≤ k → 1 ≤ k → 1 - kappaRetest m k < ε := by
  intro ε hε
  have hsig := signal_pos hm
  obtain ⟨N, hN⟩ := ArchimedeanField.archimedean (m.sigmaE2 / (ε * (m.sigmaT2 + m.sigmaC2)))
  refine ⟨N + 1, ?_⟩
  intro k hkN hk1
  have hk_pos : (0 : F) < (k : F) := natCast_pos hk1
  have hN_lt_k : OfNat.ofNat (α := F) N < (k : F) := by
    rw [ofNat_eq_natCast]
    exact natCast_lt_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) hkN)
  have hbound : m.sigmaE2 / (ε * (m.sigmaT2 + m.sigmaC2)) < (k : F) :=
    Lean.Grind.Preorder.lt_trans hN hN_lt_k
  have hden_pos : 0 < ε * (m.sigmaT2 + m.sigmaC2) := mul_pos hε hsig
  have hmul : m.sigmaE2 < (k : F) * (ε * (m.sigmaT2 + m.sigmaC2)) :=
    (div_lt_iff hden_pos).mp hbound
  have hdiff : 1 - kappaRetest m k =
      m.sigmaE2 / ((k : F) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2) := by
    simp only [kappaRetest]
    have hd := ne_of_pos (retest_denom_pos hm hk1)
    have hk0 := ne_of_pos hk_pos
    have hkd : (k : F) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2 ≠ 0 :=
      ne_of_pos (add_pos_of_pos_of_nonneg (mul_pos hk_pos hsig) hm.2.2)
    grind
  rw [hdiff]
  have hkd_pos : 0 < (k : F) * (m.sigmaT2 + m.sigmaC2) + m.sigmaE2 :=
    add_pos_of_pos_of_nonneg (mul_pos hk_pos hsig) hm.2.2
  rw [div_lt_iff hkd_pos]
  have he_nonneg : 0 ≤ ε * m.sigmaE2 := mul_nonneg (Lean.Grind.Preorder.le_of_lt hε) hm.2.2
  grind

end AggregationProofs

end PsychometricsProofs

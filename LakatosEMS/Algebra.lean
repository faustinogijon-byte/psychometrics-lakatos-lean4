import LakatosEMS.Common

/-!
# LakatosEMS.Algebra: Ciclo Lakatosiano 1 — Cancelación Algebraica y Ecuaciones Cuadráticas

Módulo mapeado a Cuadro 12.1 (Álgebra/Aritmética, Temas 3 y 4):
1. Conjeturas ingenuas: cancelación incondicional (`ac = bc ⇒ a = b`) y solubilidad universal
   de cuadráticas (`a ≠ 0 ⇒ ∃ x, ax² + bx + c = 0`).
2. Monstruos formales en `Rat`: `1·0 = 2·0` con `1 ≠ 2`, y `x² + 1 = 0` sin solución ordenada.
3. Lema culpable: invertibilidad de `c ≠ 0` y completación de cuadrados con el discriminante `Δ`.
4. Teoremas refinados: cancelación condicionada y caracterización `∃ x, ax²+bx+c = 0 ↔ ∃ d, d² = Δ`.
-/

namespace LakatosEMS.Algebra

open PsychometricsProofs
open Std
open Lean.Grind

attribute [local instance] Lean.Grind.Semiring.natCast

section Definitions

variable {F : Type} [OrderedField F]

/-- Discriminante cuadrático `Δ = b² - 4ac`. -/
def discriminant (a b c : F) : F :=
  b ^ 2 - 4 * a * c

/-- Conjetura ingenua 1: todo factor común puede cancelarse sin condición. -/
def NaiveCancellation (F : Type) [OrderedField F] : Prop :=
  ∀ a b c : F, a * c = b * c → a = b

/-- Conjetura ingenua 2: toda cuadrática con `a ≠ 0` tiene raíz en `F`. -/
def NaiveQuadraticSolvable (F : Type) [OrderedField F] : Prop :=
  ∀ a b c : F, a ≠ 0 → ∃ x : F, a * x ^ 2 + b * x + c = 0

end Definitions

section Counterexamples

/-- Monstruo 1: aniquilación por cero (`1·0 = 2·0` pero `1 ≠ 2`). -/
theorem cancel_monster_rat :
    (1 : Rat) * 0 = (2 : Rat) * 0 ∧ (1 : Rat) ≠ 2 := by
  grind

/-- Refutación formal de la cancelación incondicional en `Rat`. -/
theorem not_naive_cancellation_rat : ¬ NaiveCancellation Rat := by
  intro h
  have h12 : (1 : Rat) = 2 := h 1 2 0 (by grind)
  grind

/-- Monstruo 2: `x² + 1 = 0` carece de raíz en `Rat` (su discriminante es `-4 < 0`). -/
theorem quadratic_monster_rat :
    (1 : Rat) ≠ 0 ∧ ∀ x : Rat, (1 : Rat) * x ^ 2 + 0 * x + 1 ≠ 0 := by
  refine ⟨by grind, ?_⟩
  intro x
  have hx : (0 : Rat) ≤ x ^ 2 := sq_nonneg x
  grind

/-- Refutación formal de la solubilidad cuadrática universal en `Rat`. -/
theorem not_naive_quadratic_rat : ¬ NaiveQuadraticSolvable Rat := by
  intro h
  obtain ⟨x, hx⟩ := h 1 0 1 (by grind)
  exact quadratic_monster_rat.2 x hx

end Counterexamples

section LemmasAndRefinedTheorems

variable {F : Type} [OrderedField F]

/-- Teorema refinado de cancelación (incorpora el lema culpable `c ≠ 0`). -/
theorem mul_right_cancel_of_ne_zero {a b c : F} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have hsub : (a - b) * c = 0 := by grind
  rcases Lean.Grind.Field.of_mul_eq_zero hsub with hab | hc0
  · grind
  · exact absurd hc0 hc

/-- Identidad de completación de cuadrados: `4a(ax² + bx + c) = (2ax + b)² - Δ`. -/
theorem completing_the_square (a b c x : F) :
    4 * a * (a * x ^ 2 + b * x + c) = (2 * a * x + b) ^ 2 - discriminant a b c := by
  simp only [discriminant]
  grind

/-- Lema de exclusión: si `Δ < 0`, la ecuación cuadrática no tiene raíz en ningún `OrderedField`. -/
theorem no_root_of_neg_discriminant {a b c : F} (hΔ : discriminant a b c < 0) (x : F) :
    a * x ^ 2 + b * x + c ≠ 0 := by
  intro hx
  have hcs := completing_the_square a b c x
  have h0 : (2 * a * x + b) ^ 2 - discriminant a b c = 0 := by
    rw [← hcs, hx]
    grind
  have hsq : 0 ≤ (2 * a * x + b) ^ 2 := sq_nonneg (2 * a * x + b)
  grind

/--
**Teorema refinado (cuadrática completa sin `sqrt`):**
Para `a ≠ 0`, `ax² + bx + c = 0` tiene solución en `F` si y solo si `Δ = b² - 4ac`
admite una raíz cuadrada `d ∈ F` (`d² = Δ`).
-/
theorem quadratic_has_root_iff {a b c : F} (ha : a ≠ 0) :
    (∃ x : F, a * x ^ 2 + b * x + c = 0) ↔ ∃ d : F, d ^ 2 = discriminant a b c := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨2 * a * x + b, ?_⟩
    have hcs := completing_the_square a b c x
    rw [hx] at hcs
    grind
  · rintro ⟨d, hd⟩
    refine ⟨(-b + d) / (2 * a), ?_⟩
    have h2 : (2 : F) ≠ 0 := two_ne_zero
    have h4 : (4 : F) ≠ 0 := ofNat_ne_zero (n := 4) (by decide)
    have h2a : 2 * a ≠ 0 := by
      intro h0
      rcases Lean.Grind.Field.of_mul_eq_zero h0 with h20 | ha0
      · exact h2 h20
      · exact ha ha0
    have h4a : 4 * a ≠ 0 := by
      intro h0
      rcases Lean.Grind.Field.of_mul_eq_zero h0 with h40 | ha0
      · exact h4 h40
      · exact ha ha0
    have hcs := completing_the_square a b c ((-b + d) / (2 * a))
    have hlin : 2 * a * ((-b + d) / (2 * a)) + b = d := by grind
    rw [hlin, hd] at hcs
    have hmul0 : 4 * a * (a * ((-b + d) / (2 * a)) ^ 2 + b * ((-b + d) / (2 * a)) + c) = 0 := by
      grind
    rcases Lean.Grind.Field.of_mul_eq_zero hmul0 with h4a0 | hroot
    · exact absurd h4a0 h4a
    · exact hroot

end LemmasAndRefinedTheorems

end LakatosEMS.Algebra

import LakatosEMS.Common

/-!
# LakatosEMS.DifferentialCalculus: Ciclo Lakatosiano 5 — Puntos Críticos vs. Extremos Locales

Módulo mapeado a Cuadro 12.1 (Cálculo Diferencial, Temas 1 y 3):
1. Conjetura ingenua: `f'(c) = 0 ⇒ c` es máximo o mínimo local (inverso falso de Fermat).
2. Monstruo formal en `Rat`: la cúbica `f(x) = x³` en `c = 0`, con `f(-1) < f(0) < f(1)` y sin
   extremo en ningún entorno `(-δ, δ)`.
3. Lema culpable: desarrollo exacto de Taylor cúbico `f(c+h) - f(c) = f'(c)h + (f''(c)/2)h² + a₃h³`.
4. Teoremas refinados: criterio de la segunda derivada para mínimo/máximo local en cúbicos y
   mínimo global en cuadráticas convexas.
-/

namespace LakatosEMS.DifferentialCalculus

open PsychometricsProofs
open LakatosEMS
open Std
open Lean.Grind

attribute [local instance] Lean.Grind.Semiring.natCast

section Definitions

variable {F : Type} [OrderedField F]

/-- Polinomio cúbico `a₃ x³ + a₂ x² + a₁ x + a₀`. -/
structure Cubic (F : Type) where
  a3 : F
  a2 : F
  a1 : F
  a0 : F

def eval (p : Cubic F) (x : F) : F :=
  p.a3 * x ^ 3 + p.a2 * x ^ 2 + p.a1 * x + p.a0

def deriv (p : Cubic F) (x : F) : F :=
  3 * p.a3 * x ^ 2 + 2 * p.a2 * x + p.a1

def deriv2 (p : Cubic F) (x : F) : F :=
  6 * p.a3 * x + 2 * p.a2

def IsLocalMin (f : F → F) (c : F) : Prop :=
  ∃ δ : F, 0 < δ ∧ ∀ x : F, absF (x - c) < δ → f c ≤ f x

def IsLocalMax (f : F → F) (c : F) : Prop :=
  ∃ δ : F, 0 < δ ∧ ∀ x : F, absF (x - c) < δ → f x ≤ f c

def IsLocalExtremum (f : F → F) (c : F) : Prop :=
  IsLocalMin f c ∨ IsLocalMax f c

/-- Conjetura ingenua: todo punto crítico `f'(c) = 0` es un extremo local. -/
def NaiveCriticalExtremum (F : Type) [OrderedField F] : Prop :=
  ∀ (p : Cubic F) (c : F), deriv p c = 0 → IsLocalExtremum (eval p) c

end Definitions

section Counterexamples

/-- Monstruo clásico: `f(x) = x³`. -/
def cubicMonster : Cubic Rat := ⟨1, 0, 0, 0⟩

/-- Testigo discreto del punto de inflexión horizontal en `Rat`. -/
theorem cubic_monster_discrete_witness_rat :
    deriv cubicMonster 0 = 0 ∧
    eval cubicMonster (-1) = (-1 : Rat) ∧
    eval cubicMonster 0 = (0 : Rat) ∧
    eval cubicMonster 1 = (1 : Rat) ∧
    eval cubicMonster (-1) < eval cubicMonster 0 ∧
    eval cubicMonster 0 < eval cubicMonster 1 := by
  simp only [deriv, eval, cubicMonster]
  grind

end Counterexamples

section LemmasAndRefinedTheorems

variable {F : Type} [OrderedField F]

/-- Lema culpable: expansión algebraica exacta de Taylor de grado 3 alrededor de `c`. -/
theorem cubic_taylor_shift (p : Cubic F) (c h : F) :
    eval p (c + h) - eval p c =
      deriv p c * h + (deriv2 p c / 2) * h ^ 2 + p.a3 * h ^ 3 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  simp only [eval, deriv, deriv2]
  grind

private theorem pow_three_eq {F : Type} [OrderedField F] (u : F) :
    u ^ 3 = u ^ 2 * u := by
  rw [show (3 : Nat) = 2 + 1 from rfl, Lean.Grind.Semiring.pow_succ]

/--
Cualquier punto de inflexión cúbico (`f'(c) = 0`, `f''(c) = 0`, `a₃ ≠ 0`) **no** es extremo local.
-/
theorem cubic_inflection_no_extremum {p : Cubic F} {c : F}
    (h1 : deriv p c = 0) (h2 : deriv2 p c = 0) (h3 : p.a3 ≠ 0) :
    ¬ IsLocalExtremum (eval p) c := by
  have h2pos : (0 : F) < 2 := two_pos
  have ha3_cases : 0 < p.a3 ∨ p.a3 < 0 := by
    rcases Lean.Grind.LinearOrder.trichotomy 0 p.a3 with hp | heq | hn
    · exact Or.inl hp
    · exact absurd heq.symm h3
    · exact Or.inr hn
  rintro (⟨δ, hδ, hmin⟩ | ⟨δ, hδ, hmax⟩)
  · have hhalf_pos : 0 < δ / 2 := div_pos hδ h2pos
    have hhalf_lt : δ / 2 < δ := by
      rw [div_lt_iff h2pos]; grind
    have hneg_lt : absF ((c - δ / 2) - c) < δ := by
      have hsub : (c - δ / 2) - c = -(δ / 2) := by grind
      rw [hsub, absF_neg, absF_eq_self_of_nonneg (Lean.Grind.Preorder.le_of_lt hhalf_pos)]
      exact hhalf_lt
    have hpos_lt : absF ((c + δ / 2) - c) < δ := by
      have hsub : (c + δ / 2) - c = δ / 2 := by grind
      rw [hsub, absF_eq_self_of_nonneg (Lean.Grind.Preorder.le_of_lt hhalf_pos)]
      exact hhalf_lt
    have htneg := cubic_taylor_shift p c (-(δ / 2))
    have htpos := cubic_taylor_shift p c (δ / 2)
    rw [h1, h2] at htneg htpos
    have hcube_pos : 0 < (δ / 2) ^ (3 : Nat) := by
      rw [pow_three_eq]
      exact mul_pos (sq_pos (ne_of_pos hhalf_pos)) hhalf_pos
    have hcube_neg : (-(δ / 2)) ^ (3 : Nat) = -((δ / 2) ^ (3 : Nat)) := by
      rw [pow_three_eq, pow_three_eq]; grind
    rcases ha3_cases with ha3 | ha3
    · have hle := hmin (c - δ / 2) hneg_lt
      have heval : eval p (c + -(δ / 2)) - eval p c = -(p.a3 * (δ / 2) ^ 3) := by
        rw [htneg, hcube_neg]; grind
      have hlt0 : eval p (c - δ / 2) - eval p c < 0 := by
        have hp : 0 < p.a3 * (δ / 2) ^ 3 := mul_pos ha3 hcube_pos
        have heq : eval p (c - δ / 2) = eval p (c + -(δ / 2)) := by grind
        rw [heq, heval]; grind
      grind
    · have hle := hmin (c + δ / 2) hpos_lt
      have heval : eval p (c + δ / 2) - eval p c = p.a3 * (δ / 2) ^ 3 := by
        rw [htpos]; grind
      have hlt0 : eval p (c + δ / 2) - eval p c < 0 := by
        have hn : p.a3 * (δ / 2) ^ 3 < 0 :=
          Lean.Grind.OrderedRing.mul_neg_of_neg_of_pos ha3 hcube_pos
        rw [heval]; exact hn
      grind
  · have hhalf_pos : 0 < δ / 2 := div_pos hδ h2pos
    have hhalf_lt : δ / 2 < δ := by
      rw [div_lt_iff h2pos]; grind
    have hneg_lt : absF ((c - δ / 2) - c) < δ := by
      have hsub : (c - δ / 2) - c = -(δ / 2) := by grind
      rw [hsub, absF_neg, absF_eq_self_of_nonneg (Lean.Grind.Preorder.le_of_lt hhalf_pos)]
      exact hhalf_lt
    have hpos_lt : absF ((c + δ / 2) - c) < δ := by
      have hsub : (c + δ / 2) - c = δ / 2 := by grind
      rw [hsub, absF_eq_self_of_nonneg (Lean.Grind.Preorder.le_of_lt hhalf_pos)]
      exact hhalf_lt
    have htneg := cubic_taylor_shift p c (-(δ / 2))
    have htpos := cubic_taylor_shift p c (δ / 2)
    rw [h1, h2] at htneg htpos
    have hcube_pos : 0 < (δ / 2) ^ (3 : Nat) := by
      rw [pow_three_eq]
      exact mul_pos (sq_pos (ne_of_pos hhalf_pos)) hhalf_pos
    have hcube_neg : (-(δ / 2)) ^ (3 : Nat) = -((δ / 2) ^ (3 : Nat)) := by
      rw [pow_three_eq, pow_three_eq]; grind
    rcases ha3_cases with ha3 | ha3
    · have hle := hmax (c + δ / 2) hpos_lt
      have heval : eval p (c + δ / 2) - eval p c = p.a3 * (δ / 2) ^ 3 := by
        rw [htpos]; grind
      have hgt0 : 0 < eval p (c + δ / 2) - eval p c := by
        rw [heval]; exact mul_pos ha3 hcube_pos
      grind
    · have hle := hmax (c - δ / 2) hneg_lt
      have heval : eval p (c + -(δ / 2)) - eval p c = -(p.a3 * (δ / 2) ^ 3) := by
        rw [htneg, hcube_neg]; grind
      have hgt0 : 0 < eval p (c - δ / 2) - eval p c := by
        have hn : p.a3 * (δ / 2) ^ 3 < 0 :=
          Lean.Grind.OrderedRing.mul_neg_of_neg_of_pos ha3 hcube_pos
        have heq : eval p (c - δ / 2) = eval p (c + -(δ / 2)) := by grind
        rw [heq, heval]; grind
      grind

/-- Refutación completa para el monstruo `f(x) = x³` en cualquier entorno. -/
theorem cubic_monster_not_extremum_rat :
    deriv cubicMonster 0 = 0 ∧ ¬ IsLocalExtremum (eval cubicMonster) 0 := by
  refine ⟨by simp [deriv, cubicMonster]; grind, ?_⟩
  exact cubic_inflection_no_extremum
    (by simp [deriv, cubicMonster]; grind)
    (by simp [deriv2, cubicMonster]; grind)
    (by simp [cubicMonster])

/-- Refutación formal de `NaiveCriticalExtremum Rat`. -/
theorem not_naive_critical_extremum_rat : ¬ NaiveCriticalExtremum Rat := by
  intro h
  exact cubic_monster_not_extremum_rat.2 (h cubicMonster 0 cubic_monster_not_extremum_rat.1)

/-- En una cuadrática convexa (`a₃ = 0`, `f''(c) > 0`), todo punto crítico es mínimo **global**. -/
theorem quadratic_strict_convex_global_min {p : Cubic F} {c : F}
    (hquad : p.a3 = 0) (h1 : deriv p c = 0) (h2 : 0 < deriv2 p c) :
    ∀ x : F, eval p c ≤ eval p x := by
  intro x
  have ht := cubic_taylor_shift p c (x - c)
  rw [h1, hquad] at ht
  have hx : c + (x - c) = x := by grind
  rw [hx] at ht
  have hcoef : 0 < deriv2 p c / 2 := div_pos h2 two_pos
  have hterm : 0 ≤ (deriv2 p c / 2) * (x - c) ^ 2 :=
    mul_nonneg (Lean.Grind.Preorder.le_of_lt hcoef) (sq_nonneg _)
  grind

/--
**Teorema refinado (criterio de la segunda derivada — mínimo local):**
Si `f'(c) = 0` y `f''(c) > 0`, entonces `c` es mínimo local estricto en una vecindad explícita.
-/
theorem cubic_second_deriv_local_min {p : Cubic F} {c : F}
    (h1 : deriv p c = 0) (h2 : 0 < deriv2 p c) :
    IsLocalMin (eval p) c := by
  have hden_pos : 0 < 2 * (absF p.a3 + 1) := by
    have ha := absF_nonneg p.a3
    have h1pos : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    exact mul_pos two_pos (by grind)
  refine ⟨deriv2 p c / (2 * (absF p.a3 + 1)), div_pos h2 hden_pos, ?_⟩
  intro x hx
  have ht := cubic_taylor_shift p c (x - c)
  rw [h1] at ht
  have hcx : c + (x - c) = x := by grind
  rw [hcx] at ht
  have hfact : eval p x - eval p c = (x - c) ^ 2 * (deriv2 p c / 2 + p.a3 * (x - c)) := by
    grind
  have hbound_a3 : absF p.a3 < absF p.a3 + 1 := by grind
  have hmul_abs : absF (p.a3 * (x - c)) ≤ absF p.a3 * absF (x - c) := by
    rw [absF_mul]; exact Std.le_refl _
  have hprod_lt : absF p.a3 * absF (x - c) < deriv2 p c / 2 := by
    have hle1 : absF p.a3 * absF (x - c) ≤ (absF p.a3 + 1) * absF (x - c) :=
      Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right (by grind) (absF_nonneg (x - c))
    have hlt2 : (absF p.a3 + 1) * absF (x - c) <
        (absF p.a3 + 1) * (deriv2 p c / (2 * (absF p.a3 + 1))) :=
      Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hx (by have := absF_nonneg p.a3; grind)
    have hsimp : (absF p.a3 + 1) * (deriv2 p c / (2 * (absF p.a3 + 1))) = deriv2 p c / 2 := by
      have ha1 : absF p.a3 + 1 ≠ 0 := by have := absF_nonneg p.a3; grind
      have h2ne : (2 : F) ≠ 0 := two_ne_zero
      grind
    rw [hsimp] at hlt2
    exact Lean.Grind.Preorder.lt_of_le_of_lt hle1 hlt2
  have habs_lt : absF (p.a3 * (x - c)) < deriv2 p c / 2 := by
    rw [absF_mul]; exact hprod_lt
  have hlower := neg_absF_le (p.a3 * (x - c))
  have hinner_pos : 0 < deriv2 p c / 2 + p.a3 * (x - c) := by grind
  have hprod_nn : 0 ≤ (x - c) ^ 2 * (deriv2 p c / 2 + p.a3 * (x - c)) :=
    mul_nonneg (sq_nonneg _) (Lean.Grind.Preorder.le_of_lt hinner_pos)
  grind

/--
**Teorema refinado (criterio de la segunda derivada — máximo local):**
Si `f'(c) = 0` y `f''(c) < 0`, entonces `c` es máximo local.
-/
theorem cubic_second_deriv_local_max {p : Cubic F} {c : F}
    (h1 : deriv p c = 0) (h2 : deriv2 p c < 0) :
    IsLocalMax (eval p) c := by
  let q : Cubic F := ⟨-p.a3, -p.a2, -p.a1, -p.a0⟩
  have hq1 : deriv q c = 0 := by
    simp only [deriv, q] at h1 ⊢; grind
  have hq2 : 0 < deriv2 q c := by
    simp only [deriv2, q] at h2 ⊢; grind
  obtain ⟨δ, hδ, hmin⟩ := cubic_second_deriv_local_min hq1 hq2
  refine ⟨δ, hδ, ?_⟩
  intro x hx
  have hmx := hmin x hx
  have heq_eval : ∀ z : F, eval q z = -eval p z := by
    intro z; simp only [eval, q]; grind
  rw [heq_eval c, heq_eval x] at hmx
  grind

end LemmasAndRefinedTheorems

end LakatosEMS.DifferentialCalculus

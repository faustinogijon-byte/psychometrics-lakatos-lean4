import LakatosEMS.Common

/-!
# LakatosEMS.RelationalOrder: orden, monotonía y monstruos relacionales (capa Davýdov)

Este módulo formaliza la **capa relacional** de la línea Davýdov–Lakatos–Lean 4: el orden
estricto entendido como una relación estructural, independiente de valores numéricos
particulares, y el análisis lakatosiano de conjeturas ingenuas sobre su preservación bajo
operaciones.

## Propósito

La heurística de Imre Lakatos (*Proofs and Refutations*, 1976) muestra que una conjetura
ingenua sobrevive hasta que aparece un **monstruo** (contraejemplo), se aísla el **lema
culpable** (hipótesis oculta) y se formula un **teorema refinado**. Este módulo aplica ese
esquema a cuatro intuiciones frecuentes sobre desigualdades:

| Conjetura ingenua | Monstruo en `Rat` | Lema culpable | Teorema refinado |
|---|---|---|---|
| **R1:** `a < b → a² < b²` (`NaiveSquarePreservesOrder`) | `-2 < 1` pero `(-2)² = 4 > 1 = 1²` (`square_order_monster_rat`) | Falta la hipótesis `0 ≤ a` | `square_lt_square_iff_of_nonneg`: con `0 ≤ a, 0 ≤ b`, `a² < b² ↔ a < b` |
| **R2:** `a < b ∧ c < d → ac < bd` (`NaiveMulPreservesOrder`) | `-2 < 1`, `-3 < 2`, pero `(-2)(-3) = 6 > 2 = (1)(2)` (`mul_order_monster_rat`) | Falta la no negatividad de los factores | `rel_mul_lt_mul_of_nonneg`: con `0 ≤ a < b` y `0 ≤ c < d`, `ac < bd` |
| **R3:** `0 < a < b → a⁻¹ < b⁻¹` (`NaiveInvPreservesOrder`) | `0 < 1 < 2` pero `1⁻¹ = 1 > 1/2 = 2⁻¹` (`inv_order_monster_rat`) | La reciprocidad **invierte** el orden en positivos | `rel_inv_lt_inv_of_pos`: `0 < a < b → b⁻¹ < a⁻¹` |
| **R3b:** `a ≠ 0 ∧ b ≠ 0 ∧ a < b → b⁻¹ < a⁻¹` (`NaiveInvReversesAllNonzero`) | `-1 < 1` pero `1⁻¹ = 1 > -1 = (-1)⁻¹` (`inv_mixed_sign_monster_rat`) | Falta la positividad / mismo signo (`0 < a`) | `rel_inv_lt_inv_of_pos`: `0 < a < b → b⁻¹ < a⁻¹` |

## Leyes relacionales base

Además de los cuatro ciclos anteriores, se demuestran las leyes de orden que funcionan sin
hipótesis de signo y que constituyen el núcleo del pensamiento relacional:

- `rel_gt_trans`: `A > B → B > C → A > C` — el ejemplo emblemático de Davýdov de una
  relación invariante que se establece antes de cualquier cálculo numérico.
- `rel_lt_asymm`: una desigualdad no puede sostenerse en ambos sentidos.
- `rel_add_left_iff`: sumar un mismo término a ambos lados conserva (y refleja) `<`.
- `rel_add_lt_add`: las desigualdades se suman término a término sin restricciones de signo.
- `rel_mul_pos_iff` y `rel_mul_pos`: multiplicar por un factor positivo conserva `<`.
- `rel_mul_neg_iff`: multiplicar por un factor negativo invierte `<`.
- `rel_inv_lt_inv_of_pos`: la reciprocidad invierte `<` sobre los positivos.

## Interpretación didáctica (PTR-EMS / Modo Lakatos–Davýdov)

Los enunciados están redactados sobre un `OrderedField F` genérico; por tanto, no dependen
de números concretos y pueden usarse como **plantillas de ítems sin datos numéricos** para
la prueba de Pensamiento Teórico-Relacional (PTR-EMS) y para la capa 1 (epistémica-cognitiva)
de la arquitectura de evaluación neuro-simbólica dialéctica. Los monstruos en `Rat` son
testigos exactos que un docente o un oráculo Lean pueden exhibir al estudiante; los teoremas
refinados explicitan la condición que el estudiante debe descubrir.

Ejemplos de consigna (para banco de ítems):

1. «Si `A > B` y `B > C`, ¿qué relación tiene necesariamente `A` con `C`? Justifica sin
   asignar valores.»
2. «¿Es verdad que si `a < b` entonces `a² < b²`? Si no, exhibe un ejemplo y corrige la
   conjetura con la condición que falta.»
3. «¿Qué ocurre con una desigualdad al multiplicar ambos lados por un número negativo?
   Forma el teorema corregido.»

## Nota de rigor

La referencia a Davýdov es **operativa**: se formaliza la idea de relación estructural y
transitiva como objeto de pensamiento previo al cómputo, tal como se planteó en la línea de
trabajo del proyecto; no se pretende reconstruir todas las tesis psicológicas de Davýdov.
Las pruebas usan únicamente Lean 4.36.0 puro (sin Mathlib), el campo ordenado definido en
`PsychometricsProofs.FieldOrder`, el motor `grind` y los lemas del núcleo de Lean.

## Verificación

```bash
lake build
python3 scripts/audit_lean.py
python3 scripts/verify_relational_order.py
```

La auditoría de axiomas del módulo está en `LakatosEMS/AxiomAudit.lean`. El script de Python
repite los testigos con aritmética racional exacta (`fractions.Fraction`) y recorre un
universo finito de racionales para comprobar las leyes y los contraejemplos.
-/

namespace LakatosEMS.RelationalOrder

open PsychometricsProofs
open Std
open Lean.Grind

attribute [local instance] Lean.Grind.Semiring.natCast

section NaiveConjectures

/-! ### Conjeturas ingenuas

Se cuantifican sobre cualquier campo linealmente ordenado `F`, de modo que su refutación en
`Rat` funciona como monstruo formal. La versión ingenua omite las hipótesis de signo que
aparecerán en los lemas culpables. -/

/-- **R1 (ingenua):** el cuadrado preserva el orden estricto.
Refutada por `not_naive_square_preserves_order_rat`. -/
def NaiveSquarePreservesOrder (F : Type) [OrderedField F] : Prop :=
  ∀ a b : F, a < b → a ^ 2 < b ^ 2

/-- **R2 (ingenua):** el producto de dos desigualdades conserva el orden.
Refutada por `not_naive_mul_preserves_order_rat`. -/
def NaiveMulPreservesOrder (F : Type) [OrderedField F] : Prop :=
  ∀ a b c d : F, a < b → c < d → a * c < b * d

/-- **R3 (ingenua):** la reciprocidad preserva el orden en positivos.
Refutada por `not_naive_inv_preserves_order_rat`. -/
def NaiveInvPreservesOrder (F : Type) [OrderedField F] : Prop :=
  ∀ a b : F, 0 < a → 0 < b → a < b → a⁻¹ < b⁻¹

/-- **R3b (ingenua de signo mixto):** la reciprocidad invierte el orden para cualesquiera
términos no nulos (sin exigir el mismo signo).
Refutada por `not_naive_inv_reverses_all_nonzero_rat`. -/
def NaiveInvReversesAllNonzero (F : Type) [OrderedField F] : Prop :=
  ∀ a b : F, a ≠ 0 → b ≠ 0 → a < b → b⁻¹ < a⁻¹

end NaiveConjectures

section RelationalLaws

variable {F : Type} [OrderedField F]

/-! ### Leyes relacionales base y teoremas refinados -/

/-- **Transitividad del orden estricto (forma davydoviana):**
si `A > B` y `B > C`, entonces `A > C`. Es el ejemplo emblemático de relación estructural
que se conserva sin conocer valores numéricos. -/
theorem rel_gt_trans {a b c : F} (h1 : a > b) (h2 : b > c) : a > c := by
  grind

/-- **Asimetría:** si `a < b`, no puede ocurrir `b < a`. -/
theorem rel_lt_asymm {a b : F} (h : a < b) : ¬ b < a := by
  grind

/-- **Invarianza bajo traslación:** sumar el mismo `c` a ambos lados conserva exactamente
la comparación `a < b`. -/
theorem rel_add_left_iff (a b c : F) : a + c < b + c ↔ a < b := by
  grind

/-- **Suma de desigualdades:** si `a < b` y `c < d`, entonces `a + c < b + d`.
No requiere hipótesis de signo. -/
theorem rel_add_lt_add {a b c d : F} (hab : a < b) (hcd : c < d) : a + c < b + d := by
  grind

/-- **Multiplicación por positivo (equivalencia):** si `0 < c`, entonces
`a * c < b * c ↔ a < b`. -/
theorem rel_mul_pos_iff {a b c : F} (hc : 0 < c) : a * c < b * c ↔ a < b :=
  Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_right hc

/-- **Multiplicación por positivo (dirección útil):** si `0 < c` y `a < b`, entonces
`a * c < b * c`. -/
theorem rel_mul_pos {a b c : F} (hc : 0 < c) (hab : a < b) : a * c < b * c :=
  Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hab hc

/-- **Multiplicación por negativo (inversión):** si `c < 0`, entonces
`a * c < b * c ↔ b < a`. -/
theorem rel_mul_neg_iff {a b c : F} (hc : c < 0) : a * c < b * c ↔ b < a :=
  Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_neg_right hc

/-- **Reciprocidad en positivos:** si `0 < a < b`, entonces `b⁻¹ < a⁻¹`.
La reciprocidad invierte el orden; la positividad es indispensable. -/
theorem rel_inv_lt_inv_of_pos {a b : F} (ha : 0 < a) (hab : a < b) : b⁻¹ < a⁻¹ := by
  have h : (1 : F) / b < (1 : F) / a := div_lt_div_of_pos_left (by grind) ha hab
  simpa [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Semiring.one_mul] using h

/-- **Teorema refinado de R1 (dirección suficiente):** si `0 ≤ a` y `a < b`, entonces
`a² < b²`. La hipótesis culpable es la no negatividad del término menor. -/
theorem square_lt_square_of_nonneg {a b : F} (ha : 0 ≤ a) (hab : a < b) :
    a ^ 2 < b ^ 2 := by
  have hba : 0 < b - a := by grind
  have hsum : 0 < b + a := by grind
  have hmul : 0 < (b - a) * (b + a) := mul_pos hba hsum
  have hfact : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by grind
  rw [hfact] at hmul
  grind

/-- **Teorema refinado de R1 (equivalencia):** para `0 ≤ a` y `0 ≤ b`,
`a² < b² ↔ a < b`. La no negatividad de ambos términos elimina el monstruo del signo. -/
theorem square_lt_square_iff_of_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 < b ^ 2 ↔ a < b := by
  constructor
  · intro h
    by_cases hab : a < b
    · exact hab
    · have hle : b ≤ a := by grind
      have hdiff : 0 ≤ a - b := by grind
      have hsum : 0 ≤ a + b := by grind
      have hprod : 0 ≤ (a - b) * (a + b) := mul_nonneg hdiff hsum
      have hfact : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by grind
      rw [hfact] at hprod
      grind
  · intro hab
    exact square_lt_square_of_nonneg ha hab

/-- **Teorema refinado de R2:** si `0 ≤ a < b` y `0 ≤ c < d`, entonces `a * c < b * d`.
La no negatividad de `a` y `c` es la condición que faltaba en la conjetura ingenua. -/
theorem rel_mul_lt_mul_of_nonneg {a b c d : F}
    (ha : 0 ≤ a) (hab : a < b) (hc : 0 ≤ c) (hcd : c < d) :
    a * c < b * d := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hd : 0 < d := lt_of_le_of_lt hc hcd
  by_cases hc0 : c = 0
  · subst hc0
    have hpos : 0 < b * d := mul_pos hb hd
    simpa [Lean.Grind.Semiring.mul_zero] using hpos
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have h1 : a * c < b * c := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hab hcpos
    have h2 : b * c < b * d := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hcd hb
    exact lt_trans h1 h2

end RelationalLaws

section Counterexamples

/-! ### Monstruos relacionales en `Rat`

Todos los testigos usan aritmética racional exacta. Cada `¬ Naive… Rat` se obtiene
aplicando la conjetura refutada al monstruo correspondiente. -/

/-- **Monstruo R1:** en `Rat`, `-2 < 1` pero `(-2)² = 4` no es menor que `1² = 1`. -/
theorem square_order_monster_rat :
    (-2 : Rat) < 1 ∧ ¬ ((-2 : Rat) ^ 2 < (1 : Rat) ^ 2) := by
  grind

/-- **Refutación formal de R1** en `Rat`. -/
theorem not_naive_square_preserves_order_rat : ¬ NaiveSquarePreservesOrder Rat := by
  intro h
  have hh := h (-2) 1 (by grind)
  grind

/-- **Monstruo R2:** en `Rat`, `-2 < 1` y `-3 < 2`, pero
`(-2)(-3) = 6 > 2 = (1)(2)`. -/
theorem mul_order_monster_rat :
    (-2 : Rat) < 1 ∧ (-3 : Rat) < 2 ∧
      ¬ ((-2 : Rat) * (-3 : Rat) < (1 : Rat) * 2) := by
  grind

/-- **Refutación formal de R2** en `Rat`. -/
theorem not_naive_mul_preserves_order_rat : ¬ NaiveMulPreservesOrder Rat := by
  intro h
  have hh := h (-2) 1 (-3) 2 (by grind) (by grind)
  grind

/-- **Monstruo R3:** en `Rat`, `0 < 1 < 2` pero `1⁻¹ = 1` no es menor que
`2⁻¹ = 1/2`. -/
theorem inv_order_monster_rat :
    (0 : Rat) < 1 ∧ (0 : Rat) < 2 ∧ (1 : Rat) < 2 ∧
      ¬ ((1 : Rat)⁻¹ < (2 : Rat)⁻¹) := by
  grind

/-- **Refutación formal de R3** en `Rat`. -/
theorem not_naive_inv_preserves_order_rat : ¬ NaiveInvPreservesOrder Rat := by
  intro h
  have hh := h 1 2 (by grind) (by grind) (by grind)
  grind

/-- **Monstruo R3b (signo mixto):** en `Rat`, `-1 ≠ 0`, `1 ≠ 0` y `-1 < 1`, pero
`1⁻¹ = 1` no es menor que `(-1)⁻¹ = -1`. Muestra por qué `0 < a` es indispensable
en `rel_inv_lt_inv_of_pos`. -/
theorem inv_mixed_sign_monster_rat :
    (-1 : Rat) ≠ 0 ∧ (1 : Rat) ≠ 0 ∧ (-1 : Rat) < 1 ∧
      ¬ ((1 : Rat)⁻¹ < (-1 : Rat)⁻¹) := by
  grind

/-- **Refutación formal de R3b** en `Rat`. -/
theorem not_naive_inv_reverses_all_nonzero_rat : ¬ NaiveInvReversesAllNonzero Rat := by
  intro h
  have hh := h (-1) 1 (by grind) (by grind) (by grind)
  grind

end Counterexamples

end LakatosEMS.RelationalOrder

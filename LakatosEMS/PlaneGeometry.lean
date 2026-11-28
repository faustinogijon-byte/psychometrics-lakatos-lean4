import LakatosEMS.Common

/-!
# LakatosEMS.PlaneGeometry: Ciclo Lakatosiano 2 — Teorema de Pitágoras y Desigualdad Triangular

Módulo mapeado a Cuadro 12.1 (Geometría Plana, Tema 2):
1. Conjeturas ingenuas: aditividad pitagórica universal `‖u + v‖² = ‖u‖² + ‖v‖²` y validez
   universal de cualquier terna positiva como lados de un triángulo.
2. Monstruos formales en `Rat`: vectores colineales `u = v = (1, 0)` y terna `(1, 1, 3)`.
3. Lemas culpables: término cruzado `2⟨u, v⟩` (ley de cosenos algebraica) e identidad de Lagrange.
4. Teoremas refinados: `‖u + v‖² = ‖u‖² + ‖v‖² ↔ ⟨u, v⟩ = 0`, Cauchy–Schwarz y desigualdad triangular.
-/

namespace LakatosEMS.PlaneGeometry

open PsychometricsProofs
open LakatosEMS
open Std
open Lean.Grind

attribute [local instance] Lean.Grind.Semiring.natCast

section Definitions

variable {F : Type} [OrderedField F]

/-- Ortogonalidad euclidiana en `F²` mediante producto punto. -/
def orthogonal (u v : Vec2 F) : Prop :=
  dot u v = 0

/-- Conjetura ingenua 1: Pitágoras vale para cualquier par de vectores. -/
def NaivePythagoras (F : Type) [OrderedField F] : Prop :=
  ∀ u v : Vec2 F, normSq (vecAdd u v) = normSq u + normSq v

/-- Conjetura ingenua 2: cualesquiera tres longitudes positivas satisfacen las desigualdades triangulares. -/
def NaiveTriangleSides (F : Type) [OrderedField F] : Prop :=
  ∀ a b c : F, 0 < a → 0 < b → 0 < c → a + b > c ∧ a + c > b ∧ b + c > a

end Definitions

section Counterexamples

/-- Monstruo 1: dos vectores unitarios colineales dan `4 ≠ 2`. -/
theorem pythagoras_monster_rat :
    let u : Vec2 Rat := ⟨1, 0⟩
    let v : Vec2 Rat := ⟨1, 0⟩
    normSq (vecAdd u v) = (4 : Rat) ∧
    normSq u + normSq v = (2 : Rat) ∧
    normSq (vecAdd u v) ≠ normSq u + normSq v := by
  simp only [normSq, vecAdd, dot]
  grind

/-- Refutación formal de Pitágoras universal. -/
theorem not_naive_pythagoras_rat : ¬ NaivePythagoras Rat := by
  intro h
  have heq := h ⟨1, 0⟩ ⟨1, 0⟩
  exact pythagoras_monster_rat.2.2 heq

/-- Monstruo 2: terna positiva `(1, 1, 3)` que viola la desigualdad triangular. -/
theorem triangle_monster_rat :
    (0 : Rat) < 1 ∧ (0 : Rat) < 3 ∧ ¬ ((1 : Rat) + 1 > 3) := by
  grind

/-- Refutación formal de la conjetura ingenua de existencia de triángulos. -/
theorem not_naive_triangle_sides_rat : ¬ NaiveTriangleSides Rat := by
  intro h
  have htri := h 1 1 3 (by grind) (by grind) (by grind)
  exact triangle_monster_rat.2.2 htri.1

end Counterexamples

section LemmasAndRefinedTheorems

variable {F : Type} [OrderedField F]

/-- Ley de cosenos algebraica: aparece el término cruzado `2 ⟨u, v⟩`. -/
theorem normSq_add_eq (u v : Vec2 F) :
    normSq (vecAdd u v) = normSq u + normSq v + 2 * dot u v := by
  simp only [normSq, vecAdd, dot]
  grind

/-- Identidad de Lagrange en `F²`. -/
theorem lagrange_identity (u v : Vec2 F) :
    normSq u * normSq v - (dot u v) ^ 2 = (u.x * v.y - u.y * v.x) ^ 2 := by
  simp only [normSq, dot]
  grind

/-- Desigualdad de Cauchy–Schwarz cuadrática en `F²`. -/
theorem cauchy_schwarz_sq (u v : Vec2 F) :
    (dot u v) ^ 2 ≤ normSq u * normSq v := by
  have hlag := lagrange_identity u v
  have hsq : 0 ≤ (u.x * v.y - u.y * v.x) ^ 2 := sq_nonneg _
  rw [← hlag] at hsq
  grind

/--
**Teorema refinado de Pitágoras:**
`‖u + v‖² = ‖u‖² + ‖v‖²` ocurre **si y solo si** `u` y `v` son ortogonales (`⟨u, v⟩ = 0`).
-/
theorem pythagoras_iff_orthogonal (u v : Vec2 F) :
    normSq (vecAdd u v) = normSq u + normSq v ↔ orthogonal u v := by
  rw [normSq_add_eq]
  simp only [orthogonal]
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  constructor
  · intro h
    have hmul : 2 * dot u v = 0 := by grind
    rcases Lean.Grind.Field.of_mul_eq_zero hmul with h20 | hd0
    · exact absurd h20 h2
    · exact hd0
  · intro h
    rw [h]
    grind

/-- Versión cuadrática de la desigualdad triangular vía Cauchy–Schwarz. -/
theorem triangle_ineq_sq (u v : Vec2 F) :
    (normSq (vecAdd u v) - normSq u - normSq v) ^ 2 ≤ 4 * normSq u * normSq v := by
  have hadd := normSq_add_eq u v
  have hcs := cauchy_schwarz_sq u v
  have hdiff : normSq (vecAdd u v) - normSq u - normSq v = 2 * dot u v := by grind
  rw [hdiff]
  have hsq : (2 * dot u v) ^ 2 = 4 * (dot u v) ^ 2 := by grind
  rw [hsq]
  have h4 : (0 : F) ≤ 4 := by
    rw [ofNat_eq_natCast (F := F) 4]; exact natCast_nonneg (F := F) 4
  have hmul := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hcs h4
  grind

/-- Paso métrico sin raíces: si `a, b, c ≥ 0` y `c² ≤ (a + b)²`, entonces `c ≤ a + b`. -/
theorem metric_triangle_ineq {a b c : F} (ha : 0 ≤ a) (hb : 0 ≤ b) (_hc : 0 ≤ c)
    (hsq : c ^ 2 ≤ (a + b) ^ 2) : c ≤ a + b := by
  by_cases hle : c ≤ a + b
  · exact hle
  · exfalso
    have hgt : a + b < c := Lean.Grind.LinearOrder.lt_of_not_le hle
    have hsum_pos : 0 < c + (a + b) := by grind
    have hdiff_pos : 0 < c - (a + b) := by grind
    have hprod_pos : 0 < (c + (a + b)) * (c - (a + b)) := mul_pos hsum_pos hdiff_pos
    have hid : (c + (a + b)) * (c - (a + b)) = c ^ 2 - (a + b) ^ 2 := by grind
    rw [hid] at hprod_pos
    grind

end LemmasAndRefinedTheorems

end LakatosEMS.PlaneGeometry

import PsychometricsProofs.FieldOrder

/-!
# LakatosEMS.Common: Primitivos comunes para la suite didáctica lakatosiana

Provee valor absoluto (`absF`) sobre cualquier campo linealmente ordenado `OrderedField F`
y vectores en el plano `Vec2 F` con producto punto y norma al cuadrado, sin depender de Mathlib.
-/

namespace LakatosEMS

open PsychometricsProofs
open Std
open Lean.Grind

attribute [local instance] Lean.Grind.Semiring.natCast

section AbsF

variable {F : Type} [OrderedField F]

/-- Valor absoluto sobre cualquier campo linealmente ordenado `F`. -/
noncomputable def absF (x : F) : F := by
  classical exact if 0 ≤ x then x else -x

theorem absF_eq_self_of_nonneg {x : F} (hx : 0 ≤ x) : absF x = x := by
  classical
  simp only [absF, hx, ↓reduceIte]

theorem absF_eq_neg_of_nonpos {x : F} (hx : x ≤ 0) : absF x = -x := by
  classical
  by_cases h0 : 0 ≤ x
  · have heq : x = 0 := by grind
    subst heq
    simp only [absF, h0, ↓reduceIte]
    grind
  · simp only [absF, h0, ↓reduceIte]

theorem absF_eq_neg_of_neg {x : F} (hx : x < 0) : absF x = -x :=
  absF_eq_neg_of_nonpos (Lean.Grind.Preorder.le_of_lt hx)

theorem absF_nonneg (x : F) : 0 ≤ absF x := by
  by_cases h : 0 ≤ x
  · rw [absF_eq_self_of_nonneg h]; exact h
  · have hlt : x < 0 := Lean.Grind.LinearOrder.lt_of_not_le h
    rw [absF_eq_neg_of_neg hlt]; grind

theorem absF_neg (x : F) : absF (-x) = absF x := by
  by_cases h : 0 ≤ x
  · have hn : -x ≤ 0 := by grind
    rw [absF_eq_self_of_nonneg h, absF_eq_neg_of_nonpos hn]
    grind
  · have hlt : x < 0 := Lean.Grind.LinearOrder.lt_of_not_le h
    have hp : 0 ≤ -x := by grind
    rw [absF_eq_neg_of_neg hlt, absF_eq_self_of_nonneg hp]

theorem absF_sub_comm (x y : F) : absF (x - y) = absF (y - x) := by
  have h : y - x = -(x - y) := by grind
  rw [h, absF_neg]

theorem le_absF (x : F) : x ≤ absF x := by
  by_cases h : 0 ≤ x
  · rw [absF_eq_self_of_nonneg h]; grind
  · have hlt : x < 0 := Lean.Grind.LinearOrder.lt_of_not_le h
    rw [absF_eq_neg_of_neg hlt]; grind

theorem neg_absF_le (x : F) : -absF x ≤ x := by
  by_cases h : 0 ≤ x
  · rw [absF_eq_self_of_nonneg h]; grind
  · have hlt : x < 0 := Lean.Grind.LinearOrder.lt_of_not_le h
    rw [absF_eq_neg_of_neg hlt]; grind

theorem absF_le_iff {x b : F} : absF x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  by_cases h : 0 ≤ x
  · rw [absF_eq_self_of_nonneg h]
    constructor <;> intro ha <;> grind
  · have hlt : x < 0 := Lean.Grind.LinearOrder.lt_of_not_le h
    rw [absF_eq_neg_of_neg hlt]
    constructor <;> intro ha <;> grind

theorem absF_lt_iff {x b : F} : absF x < b ↔ -b < x ∧ x < b := by
  by_cases h : 0 ≤ x
  · rw [absF_eq_self_of_nonneg h]
    constructor <;> intro ha <;> grind
  · have hlt : x < 0 := Lean.Grind.LinearOrder.lt_of_not_le h
    rw [absF_eq_neg_of_neg hlt]
    constructor <;> intro ha <;> grind

theorem absF_triangle (x y : F) : absF (x + y) ≤ absF x + absF y := by
  rw [absF_le_iff]
  have hx1 := neg_absF_le x
  have hx2 := le_absF x
  have hy1 := neg_absF_le y
  have hy2 := le_absF y
  grind

theorem absF_mul (x y : F) : absF (x * y) = absF x * absF y := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [absF_eq_self_of_nonneg hx, absF_eq_self_of_nonneg hy,
        absF_eq_self_of_nonneg (mul_nonneg hx hy)]
  · have hylt : y < 0 := Lean.Grind.LinearOrder.lt_of_not_le hy
    have hxy : x * y ≤ 0 := Lean.Grind.OrderedRing.mul_nonpos_of_nonneg_of_nonpos hx (Lean.Grind.Preorder.le_of_lt hylt)
    rw [absF_eq_self_of_nonneg hx, absF_eq_neg_of_neg hylt, absF_eq_neg_of_nonpos hxy]
    grind
  · have hxlt : x < 0 := Lean.Grind.LinearOrder.lt_of_not_le hx
    have hxy : x * y ≤ 0 := Lean.Grind.OrderedRing.mul_nonpos_of_nonpos_of_nonneg (Lean.Grind.Preorder.le_of_lt hxlt) hy
    rw [absF_eq_neg_of_neg hxlt, absF_eq_self_of_nonneg hy, absF_eq_neg_of_nonpos hxy]
    grind
  · have hxlt : x < 0 := Lean.Grind.LinearOrder.lt_of_not_le hx
    have hylt : y < 0 := Lean.Grind.LinearOrder.lt_of_not_le hy
    have hxy : 0 ≤ x * y := Lean.Grind.OrderedRing.mul_nonneg_of_nonpos_of_nonpos
      (Lean.Grind.Preorder.le_of_lt hxlt) (Lean.Grind.Preorder.le_of_lt hylt)
    rw [absF_eq_neg_of_neg hxlt, absF_eq_neg_of_neg hylt, absF_eq_self_of_nonneg hxy]
    grind

end AbsF

section Vec2

/-- Vector bidimensional sobre el campo `F`. -/
@[ext]
structure Vec2 (F : Type) where
  x : F
  y : F

variable {F : Type} [OrderedField F]

def vecAdd (u v : Vec2 F) : Vec2 F := ⟨u.x + v.x, u.y + v.y⟩
def vecSub (u v : Vec2 F) : Vec2 F := ⟨u.x - v.x, u.y - v.y⟩
def vecScale (c : F) (u : Vec2 F) : Vec2 F := ⟨c * u.x, c * u.y⟩
def dot (u v : Vec2 F) : F := u.x * v.x + u.y * v.y
def normSq (u : Vec2 F) : F := dot u u

theorem normSq_nonneg (u : Vec2 F) : 0 ≤ normSq u := by
  simp only [normSq, dot]
  have h1 : 0 ≤ u.x * u.x := mul_self_nonneg u.x
  have h2 : 0 ≤ u.y * u.y := mul_self_nonneg u.y
  grind

end Vec2

end LakatosEMS

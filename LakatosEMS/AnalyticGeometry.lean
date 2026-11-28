import LakatosEMS.Common

/-!
# LakatosEMS.AnalyticGeometry: Ciclo Lakatosiano 3 — Rectas, Determinante y Proyección Ortogonal

Módulo mapeado a Cuadro 12.1 (Geometría Analítica, Temas 1, 2 y 3):
1. Conjeturas ingenuas: dos rectas distintas siempre se intersecan y toda recta es `y = m x + b`.
2. Monstruos formales en `Rat`: rectas paralelas `x + y = 0`, `x + y = 1` y recta vertical `x = 1`.
3. Lema culpable: el determinante `det2 L₁ L₂ = a₁b₂ - a₂b₁` en la eliminación de Cramer.
4. Teoremas refinados: existencia/unicidad bajo `det2 ≠ 0` y minimización de distancia punto-recta
   mediante proyección ortogonal.
-/

namespace LakatosEMS.AnalyticGeometry

open PsychometricsProofs
open LakatosEMS
open Std
open Lean.Grind

attribute [local instance] Lean.Grind.Semiring.natCast

section Definitions

variable {F : Type} [OrderedField F]

/-- Recta en forma general `a x + b y = c`. -/
@[ext]
structure Line (F : Type) where
  a : F
  b : F
  c : F

/-- Condición de no degeneración: al menos un coeficiente director es no nulo. -/
def NonDegenerate (L : Line F) : Prop :=
  L.a ≠ 0 ∨ L.b ≠ 0

/-- Pertenencia del punto `p` a la recta `L`. -/
def OnLine (L : Line F) (p : Vec2 F) : Prop :=
  L.a * p.x + L.b * p.y = L.c

/-- Determinante `2 × 2` de las normales de dos rectas. -/
def det2 (L₁ L₂ : Line F) : F :=
  L₁.a * L₂.b - L₂.a * L₁.b

/-- Conjetura ingenua: dos rectas distintas no degeneradas siempre se intersecan. -/
def NaiveLineIntersection (F : Type) [OrderedField F] : Prop :=
  ∀ L₁ L₂ : Line F, NonDegenerate L₁ → NonDegenerate L₂ → L₁ ≠ L₂ →
    ∃ p : Vec2 F, OnLine L₁ p ∧ OnLine L₂ p

end Definitions

section Counterexamples

/-- Monstruo 1: dos rectas paralelas distintas sin punto de intersección en `ℚ²`. -/
theorem parallel_lines_monster_rat :
    let L₁ : Line Rat := ⟨1, 1, 0⟩
    let L₂ : Line Rat := ⟨1, 1, 1⟩
    NonDegenerate L₁ ∧ NonDegenerate L₂ ∧ L₁ ≠ L₂ ∧
      ∀ p : Vec2 Rat, ¬ (OnLine L₁ p ∧ OnLine L₂ p) := by
  intro L₁ L₂
  refine ⟨Or.inl (by grind), Or.inl (by grind), ?_, ?_⟩
  · intro heq
    have hc := congrArg Line.c heq
    simp only [L₁, L₂] at hc
    grind
  · intro p ⟨h1, h2⟩
    simp only [OnLine, L₁, L₂] at h1 h2
    grind

/-- Refutación formal de la intersección universal de rectas distintas. -/
theorem not_naive_line_intersection_rat : ¬ NaiveLineIntersection Rat := by
  intro h
  have hm := parallel_lines_monster_rat
  obtain ⟨p, hp⟩ := h ⟨1, 1, 0⟩ ⟨1, 1, 1⟩ hm.1 hm.2.1 hm.2.2.1
  exact hm.2.2.2 p hp

/-- Monstruo 2: la recta vertical `x = 1` no puede expresarse como gráfica `y = m x + b`. -/
theorem vertical_line_not_slope_intercept_rat :
    let Lv : Line Rat := ⟨1, 0, 1⟩
    NonDegenerate Lv ∧
      ∀ m b : Rat, ∃ p : Vec2 Rat, OnLine Lv p ∧ p.y ≠ m * p.x + b := by
  intro Lv
  refine ⟨Or.inl (by grind), ?_⟩
  intro m b
  refine ⟨⟨1, m + b + 1⟩, ?_, ?_⟩
  · simp only [OnLine, Lv]; grind
  · grind

end Counterexamples

section LemmasAndRefinedTheorems

variable {F : Type} [OrderedField F]

/-- Lema de eliminación de Cramer: aísla el rol del determinante `det2 L₁ L₂`. -/
theorem cramer_elimination (L₁ L₂ : Line F) (p : Vec2 F)
    (h₁ : OnLine L₁ p) (h₂ : OnLine L₂ p) :
    det2 L₁ L₂ * p.x = L₁.c * L₂.b - L₂.c * L₁.b ∧
    det2 L₁ L₂ * p.y = L₁.a * L₂.c - L₂.a * L₁.c := by
  simp only [OnLine, det2] at h₁ h₂ ⊢
  constructor <;> grind

/--
**Teorema refinado de intersección:**
Si `det2 L₁ L₂ ≠ 0`, el sistema admite existencia y **unicidad** del punto de intersección.
-/
theorem line_intersection_unique_of_det_ne_zero {L₁ L₂ : Line F} (hdet : det2 L₁ L₂ ≠ 0) :
    ∃ p : Vec2 F, OnLine L₁ p ∧ OnLine L₂ p ∧
      ∀ q : Vec2 F, OnLine L₁ q → OnLine L₂ q → q = p := by
  let D := det2 L₁ L₂
  let px := (L₁.c * L₂.b - L₂.c * L₁.b) / D
  let py := (L₁.a * L₂.c - L₂.a * L₁.c) / D
  refine ⟨⟨px, py⟩, ?_, ?_, ?_⟩
  · simp only [OnLine, px, py, D, det2]
    have hdet' : L₁.a * L₂.b - L₂.a * L₁.b ≠ 0 := hdet
    grind
  · simp only [OnLine, px, py, D, det2]
    have hdet' : L₁.a * L₂.b - L₂.a * L₁.b ≠ 0 := hdet
    grind
  · intro q hq1 hq2
    have hc := cramer_elimination L₁ L₂ q hq1 hq2
    ext
    · have h1 : D * q.x = L₁.c * L₂.b - L₂.c * L₁.b := hc.1
      have h2 : px = (L₁.c * L₂.b - L₂.c * L₁.b) / D := rfl
      grind
    · have h1 : D * q.y = L₁.a * L₂.c - L₂.a * L₁.c := hc.2
      have h2 : py = (L₁.a * L₂.c - L₂.a * L₁.c) / D := rfl
      grind

/-- Corolario para rectas en forma pendiente-ordenada: pendientes distintas garantizan `det2 ≠ 0`. -/
theorem slope_ne_implies_det_ne_zero {m₁ b₁ m₂ b₂ : F} (hm : m₁ ≠ m₂) :
    det2 (⟨m₁, -1, -b₁⟩ : Line F) ⟨m₂, -1, -b₂⟩ ≠ 0 := by
  simp only [det2]
  intro h0
  apply hm
  grind

/-- El residuo de proyección ortogonal es perpendicular al vector director `v`. -/
theorem proj_residual_orthogonal {v : Vec2 F} (hv : normSq v ≠ 0) (p : Vec2 F) :
    let t0 := dot p v / normSq v
    dot (vecSub p (vecScale t0 v)) v = 0 := by
  intro t0
  dsimp only [t0]
  simp only [dot, vecSub, vecScale, normSq] at hv ⊢
  grind

/--
**Teorema de distancia mínima punto-recta:**
La proyección ortogonal `t₀ = ⟨p, v⟩ / ‖v‖²` minimiza la distancia cuadrática sobre la recta `t · v`.
-/
theorem orthogonal_projection_minimizes_distSq {v : Vec2 F} (hv : normSq v ≠ 0) (p : Vec2 F) (t : F) :
    let t0 := dot p v / normSq v
    normSq (vecSub p (vecScale t0 v)) ≤ normSq (vecSub p (vecScale t v)) := by
  intro t0
  have hid : normSq (vecSub p (vecScale t v)) =
      normSq (vecSub p (vecScale t0 v)) + (t - t0) ^ 2 * normSq v := by
    simp only [normSq, vecSub, vecScale, dot, t0] at hv ⊢
    grind
  rw [hid]
  have hnonneg : 0 ≤ (t - t0) ^ 2 * normSq v := mul_nonneg (sq_nonneg _) (normSq_nonneg v)
  grind

end LemmasAndRefinedTheorems

end LakatosEMS.AnalyticGeometry

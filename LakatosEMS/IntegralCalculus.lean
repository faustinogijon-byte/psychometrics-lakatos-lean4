import LakatosEMS.Common

/-!
# LakatosEMS.IntegralCalculus: Ciclo Lakatosiano 6 — Integral con Signo vs. Área y TFC Discreto

Módulo mapeado a Cuadro 12.1 (Cálculo Integral, Tema 1):
1. Conjetura ingenua: identificar la suma de Riemann (integral definida) con el área geométrica.
2. Monstruo formal en `Rat`: `f(x) = x` en `[-1, 1]` con `n = 2`, donde `∫ = 0` pero `Área = 1`.
3. Lemas culpables: TFC discreto telescópico (`sumFin_telescope`) y cotas de muestreo en `[a, b]`.
4. Teoremas refinados: positividad y coincidencia `riemannMid = geomAreaMid` bajo `0 ≤ f` en `[a, b]`,
   monotonicidad e identidad exacta `riemannMid (fun x => x) a b n = (b² - a²) / 2` para todo `n ≥ 1`.
-/

namespace LakatosEMS.IntegralCalculus

open PsychometricsProofs
open LakatosEMS
open Std
open Lean.Grind

attribute [local instance] Lean.Grind.Semiring.natCast

section Definitions

variable {F : Type} [OrderedField F]

/-- Suma de Riemann por regla del punto medio en `[a, b]` con `n` subintervalos. -/
def riemannMid (f : F → F) (a b : F) (n : Nat) : F :=
  let dx := (b - a) / (n : F)
  sumFin n (fun i => f (a + ((i.val : F) + 1 / 2) * dx) * dx)

/-- Área geométrica aproximada por punto medio (integrando `|f(x)|`). -/
noncomputable def geomAreaMid (f : F → F) (a b : F) (n : Nat) : F :=
  riemannMid (fun x => absF (f x)) a b n

/-- Conjetura ingenua: la integral definida coincide siempre con el área geométrica. -/
def NaiveIntegralEqualsArea (F : Type) [OrderedField F] : Prop :=
  ∀ (f : F → F) (a b : F) (n : Nat),
    a ≤ b → 1 ≤ n → riemannMid f a b n = geomAreaMid f a b n

end Definitions

section Counterexamples

/-- Monstruo formal en `Rat`: `f(x) = x` sobre `[-1, 1]` con `n = 2` da integral `0` y área `1`. -/
theorem symmetric_integral_monster_rat :
    riemannMid (fun x : Rat => x) (-1) 1 2 = (0 : Rat) ∧
    geomAreaMid (fun x : Rat => x) (-1) 1 2 = (1 : Rat) ∧
    riemannMid (fun x : Rat => x) (-1) 1 2 ≠ geomAreaMid (fun x : Rat => x) (-1) 1 2 := by
  have hint : riemannMid (fun x : Rat => x) (-1) 1 2 = 0 := by
    simp only [riemannMid, sumFin_succ, sumFin_zero, Fin.val_castSucc, natCast_zero, natCast_succ]
    grind
  have harea : geomAreaMid (fun x : Rat => x) (-1) 1 2 = 1 := by
    simp only [geomAreaMid, riemannMid, sumFin_succ, sumFin_zero, Fin.val_castSucc,
      natCast_zero, natCast_succ]
    have h0 : (-1 : Rat) + ((0 : Rat) + 1 / 2) * ((1 - -1) / (0 + 1 + 1)) = -(1 / 2 : Rat) := by grind
    have h1 : (-1 : Rat) + (0 + 1 + 1 / 2) * ((1 - -1) / (0 + 1 + 1)) = (1 / 2 : Rat) := by grind
    have hneg : absF (-(1 / 2 : Rat)) = (1 / 2 : Rat) := by
      rw [absF_eq_neg_of_neg (by grind)]; grind
    have hpos : absF (1 / 2 : Rat) = (1 / 2 : Rat) :=
      absF_eq_self_of_nonneg (by grind)
    rw [h0, h1, hneg, hpos]
    grind
  refine ⟨hint, harea, ?_⟩
  rw [hint, harea]
  grind

/-- Refutación formal de `NaiveIntegralEqualsArea Rat`. -/
theorem not_naive_integral_equals_area_rat : ¬ NaiveIntegralEqualsArea Rat := by
  intro h
  have heq := h (fun x : Rat => x) (-1) 1 2 (by grind) (by decide)
  exact symmetric_integral_monster_rat.2.2 heq

end Counterexamples

section LemmasAndRefinedTheorems

variable {F : Type} [OrderedField F]

/-- Teorema Fundamental del Cálculo Discreto (suma telescópica). -/
theorem sumFin_telescope (n : Nat) (G : Nat → F) :
    sumFin n (fun i => G (i.val + 1) - G i.val) = G n - G 0 := by
  induction n with
  | zero =>
    simp only [sumFin_zero]
    grind
  | succ n ih =>
    simp only [sumFin_succ, Fin.val_castSucc]
    have ih' : sumFin n (fun i : Fin n => G (i.val + 1) - G i.val) = G n - G 0 := ih
    rw [ih']
    grind

/-- Cada punto medio `a + (i + 1/2) dx` pertenece al intervalo `[a, b]`. -/
theorem riemannMid_sample_bounds {a b : F} (hab : a ≤ b) {n : Nat} (hn : 1 ≤ n) (i : Fin n) :
    let dx := (b - a) / (n : F)
    a ≤ a + ((i.val : F) + 1 / 2) * dx ∧ a + ((i.val : F) + 1 / 2) * dx ≤ b := by
  intro dx
  have hn_pos : (0 : F) < (n : F) := natCast_pos hn
  have hdx_nn : 0 ≤ dx := div_nonneg (by grind) (Lean.Grind.Preorder.le_of_lt hn_pos)
  have hi_nn : (0 : F) ≤ (i.val : F) := natCast_nonneg i.val
  have hhalf_pos : (0 : F) ≤ 1 / 2 := div_nonneg Lean.Grind.OrderedRing.zero_le_one (Lean.Grind.Preorder.le_of_lt two_pos)
  have hleft : 0 ≤ ((i.val : F) + 1 / 2) * dx := mul_nonneg (by grind) hdx_nn
  have hi_le : ((i.val : F) + 1 / 2) ≤ (n : F) := by
    have hilt : (i.val : F) + 1 ≤ (n : F) := by
      have hsucc : i.val + 1 ≤ n := i.isLt
      simpa [natCast_succ] using natCast_le_of_le (F := F) hsucc
    have h2 : (1 : F) / 2 ≤ 1 := by
      rw [div_le_iff two_pos]; grind
    grind
  have hright : ((i.val : F) + 1 / 2) * dx ≤ (n : F) * dx :=
    Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hi_le hdx_nn
  have hndx : (n : F) * dx = b - a := by
    have hn0 := ne_of_pos hn_pos
    simp only [dx]
    grind
  rw [hndx] at hright
  constructor <;> grind

/-- Positividad de la suma de Riemann para integrandos no negativos en `[a, b]`. -/
theorem riemannMid_nonneg {f : F → F} {a b : F} {n : Nat}
    (hab : a ≤ b) (hn : 1 ≤ n)
    (hf : ∀ x : F, a ≤ x → x ≤ b → 0 ≤ f x) :
    0 ≤ riemannMid f a b n := by
  simp only [riemannMid]
  apply sumFin_nonneg
  intro i
  have hb := riemannMid_sample_bounds hab hn i
  have hf_nn : 0 ≤ f (a + ((i.val : F) + 1 / 2) * ((b - a) / (n : F))) := hf _ hb.1 hb.2
  have hn_pos : (0 : F) < (n : F) := natCast_pos hn
  have hdx_nn : 0 ≤ (b - a) / (n : F) := div_nonneg (by grind) (Lean.Grind.Preorder.le_of_lt hn_pos)
  exact mul_nonneg hf_nn hdx_nn

/--
**Teorema refinado 1 (integral vs. área):**
Bajo la condición `∀ x ∈ [a, b], 0 ≤ f x`, la integral de Riemann coincide exactamente con el área geométrica.
-/
theorem riemannMid_eq_geomArea_of_nonneg {f : F → F} {a b : F} {n : Nat}
    (hab : a ≤ b) (hn : 1 ≤ n)
    (hf : ∀ x : F, a ≤ x → x ≤ b → 0 ≤ f x) :
    riemannMid f a b n = geomAreaMid f a b n := by
  simp only [geomAreaMid, riemannMid]
  apply sumFin_congr
  intro i
  have hb := riemannMid_sample_bounds hab hn i
  have hf_nn : 0 ≤ f (a + ((i.val : F) + 1 / 2) * ((b - a) / (n : F))) := hf _ hb.1 hb.2
  rw [absF_eq_self_of_nonneg hf_nn]

/-- Monotonicidad de la integral de Riemann respecto a desigualdades puntuales en `[a, b]`. -/
theorem riemannMid_mono {f g : F → F} {a b : F} {n : Nat}
    (hab : a ≤ b) (hn : 1 ≤ n)
    (hfg : ∀ x : F, a ≤ x → x ≤ b → f x ≤ g x) :
    riemannMid f a b n ≤ riemannMid g a b n := by
  simp only [riemannMid]
  apply sumFin_le_sumFin
  intro i
  have hb := riemannMid_sample_bounds hab hn i
  have hle := hfg _ hb.1 hb.2
  have hn_pos : (0 : F) < (n : F) := natCast_pos hn
  have hdx_nn : 0 ≤ (b - a) / (n : F) := div_nonneg (by grind) (Lean.Grind.Preorder.le_of_lt hn_pos)
  exact Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hle hdx_nn

/--
**Teorema refinado 2 (TFC discreto exacto para `f(x) = x`):**
Para todo `n ≥ 1`, la regla del punto medio integra `f(x) = x` exactamente como `(b² - a²) / 2`
vía suma telescópica sobre `G(k) = (a + k·dx)² / 2`.
-/
theorem riemannMid_id_exact (a b : F) {n : Nat} (hn : 1 ≤ n) :
    riemannMid (fun x => x) a b n = (b ^ 2 - a ^ 2) / 2 := by
  let dx := (b - a) / (n : F)
  let G : Nat → F := fun k => (a + (k : F) * dx) ^ 2 / 2
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hn0 : (n : F) ≠ 0 := natCast_ne_zero (by omega)
  have hterm : ∀ i : Fin n,
      (a + ((i.val : F) + 1 / 2) * dx) * dx = G (i.val + 1) - G i.val := by
    intro i
    simp only [G]
    rw [natCast_succ]
    grind
  simp only [riemannMid]
  rw [sumFin_congr hterm, sumFin_telescope]
  simp only [G, natCast_zero]
  have hbn : a + (n : F) * dx = b := by
    simp only [dx]; grind
  rw [hbn]
  grind

/-- Corolario de simetría: en `[-r, r]`, la integral con signo de `f(x) = x` es `0` para todo `n ≥ 1`. -/
theorem riemannMid_id_symmetric_zero (r : F) {n : Nat} (hn : 1 ≤ n) :
    riemannMid (fun x => x) (-r) r n = 0 := by
  rw [riemannMid_id_exact (-r) r hn]
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  grind

end LemmasAndRefinedTheorems

end LakatosEMS.IntegralCalculus

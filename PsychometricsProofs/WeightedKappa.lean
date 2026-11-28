import PsychometricsProofs.FieldOrder

/-!
# WeightedKappa: Formalización del Kappa Ponderado Cuadrático (Fleiss–Cohen) y CCC de Lin

Formaliza `kappaQuad` sobre cualquier campo linealmente ordenado `F`, demuestra su puente
exacto con la formulación matricial `K × K` de `scripts_utils.py`, el Teorema de Cancelación
de Escala (`kappaQuad_scale_invariant`), la equivalencia con el Coeficiente de Concordancia
de Lin (`kappaQuad_eq_linCCC`), invariancia afín, cotas `[-1, 1]`, caracterización del caso
degenerado `pe = 1` y el contraejemplo formal de compresión ordinal de scikit-learn sobre `Rat`.
-/

namespace PsychometricsProofs

open Std
open Lean.Grind

attribute [local instance] Lean.Grind.Semiring.natCast

section WeightedKappaDefs

variable {F : Type} [OrderedField F]

/-- Media muestral de `x : Fin n → F`. -/
def mean {n : Nat} (x : Fin n → F) : F :=
  sumFin n x / (n : F)

/-- Varianza poblacional muestral (divisor `n`) de `x : Fin n → F`. -/
def var {n : Nat} (x : Fin n → F) : F :=
  sumFin n (fun i => (x i - mean x) ^ 2) / (n : F)

/-- Covarianza poblacional muestral (divisor `n`) de `x, y : Fin n → F`. -/
def cov {n : Nat} (x y : Fin n → F) : F :=
  sumFin n (fun i => (x i - mean x) * (y i - mean y)) / (n : F)

/-- Error cuadrático medio empírico entre dos evaluadores. -/
def mse {n : Nat} (x y : Fin n → F) : F :=
  sumFin n (fun i => (x i - y i) ^ 2) / (n : F)

/-- Error cuadrático medio esperado bajo independencia marginal. -/
def mseExpected {n : Nat} (x y : Fin n → F) : F :=
  sumFin n (fun i => sumFin n (fun j => (x i - y j) ^ 2)) / ((n : F) * (n : F))

/-- Peso cuadrático de Fleiss–Cohen para escala discreta `[0, K - 1]`. -/
def quadWeight (K : Nat) (u v : F) : F :=
  1 - (u - v) ^ 2 / ((K - 1 : Nat) : F) ^ 2

/-- Acuerdo observado ponderado `p_o`. -/
def po (K : Nat) {n : Nat} (x y : Fin n → F) : F :=
  sumFin n (fun i => quadWeight K (x i) (y i)) / (n : F)

/-- Acuerdo esperado por azar `p_e`. -/
def pe (K : Nat) {n : Nat} (x y : Fin n → F) : F :=
  sumFin n (fun i => sumFin n (fun j => quadWeight K (x i) (y j))) / ((n : F) * (n : F))

/-- Kappa ponderado cuadrático de Fleiss–Cohen. -/
def kappaQuad (K : Nat) {n : Nat} (x y : Fin n → F) : F :=
  (po K x y - pe K x y) / (1 - pe K x y)

/-- Coeficiente de Concordancia de Lin (CCC). -/
def linCCC {n : Nat} (x y : Fin n → F) : F :=
  (2 * cov x y) / (var x + var y + (mean x - mean y) ^ 2)

/-- Matriz de confusión `K × K` (conteos) para puntuaciones discretas en `Fin K`. -/
def confMat {n K : Nat} (x y : Fin n → Fin K) (a b : Fin K) : F :=
  (countPair x y a b : F)

/-- Conteo marginal para categoría `a : Fin K`. -/
def marginal {n K : Nat} (x : Fin n → Fin K) (a : Fin K) : F :=
  (countEq x a : F)

/-- `p_o` calculado directamente desde la matriz de confusión `K × K` (como `scripts_utils.py`). -/
def poMatrix (K : Nat) {n : Nat} (x y : Fin n → Fin K) : F :=
  sumFin K (fun a => sumFin K (fun b =>
    quadWeight K (a.val : F) (b.val : F) * confMat x y a b)) / (n : F)

/-- `p_e` calculado desde el producto exterior de marginales `p1 ⊗ p2` (como `scripts_utils.py`). -/
def peMatrix (K : Nat) {n : Nat} (x y : Fin n → Fin K) : F :=
  sumFin K (fun a => sumFin K (fun b =>
    quadWeight K (a.val : F) (b.val : F) * ((marginal x a / (n : F)) * (marginal y b / (n : F)))))

/-- `κ_w` calculado desde la formulación matricial de `scripts_utils.py`. -/
def kappaMatrix (K : Nat) {n : Nat} (x y : Fin n → Fin K) : F :=
  (poMatrix K x y - peMatrix K x y) / (1 - peMatrix K x y)

end WeightedKappaDefs

section WeightedKappaProofs

variable {F : Type} [OrderedField F]

/-- Lema auxiliar: suma de desviaciones respecto a la media es cero (`n > 0`). -/
theorem sumFin_sub_mean {n : Nat} (hn : 0 < n) (x : Fin n → F) :
    sumFin n (fun i => x i - mean x) = 0 := by
  have hn0 : (n : F) ≠ 0 := natCast_ne_zero (Nat.ne_of_gt hn)
  rw [sumFin_sub, sumFin_const]
  simp only [mean]
  grind

/-- Puente exacto `poMatrix = po`. -/
theorem poMatrix_eq_po (K : Nat) {n : Nat} (x y : Fin n → Fin K) :
    poMatrix K x y = po K (fun i => ((x i).val : F)) (fun i => ((y i).val : F)) := by
  simp only [poMatrix, po, confMat]
  congr 1
  symm
  rw [sumFin_pair_fiber x y (fun a b => quadWeight K (a.val : F) (b.val : F))]
  apply sumFin_congr
  intro a
  apply sumFin_congr
  intro b
  grind

/-- Puente exacto `peMatrix = pe`. -/
theorem peMatrix_eq_pe (K : Nat) {n : Nat} (hn : 0 < n) (x y : Fin n → Fin K) :
    peMatrix K x y = pe K (fun i => ((x i).val : F)) (fun i => ((y i).val : F)) := by
  have hn0 : (n : F) ≠ 0 := natCast_ne_zero (Nat.ne_of_gt hn)
  simp only [peMatrix, pe, marginal]
  have hrhs :
      sumFin n (fun i => sumFin n (fun j => quadWeight K ((x i).val : F) ((y j).val : F))) =
      sumFin K (fun a => sumFin K (fun b =>
        quadWeight K (a.val : F) (b.val : F) * ((countEq x a : F) * (countEq y b : F)))) := by
    rw [sumFin_fiber x (fun a => sumFin n (fun j => quadWeight K (a.val : F) ((y j).val : F)))]
    apply sumFin_congr
    intro a
    rw [sumFin_fiber y (fun b => quadWeight K (a.val : F) (b.val : F)), ← sumFin_mul_left]
    apply sumFin_congr
    intro b
    grind
  rw [hrhs]
  have hdiv : ∀ a : Fin K,
      sumFin K (fun b => quadWeight K (a.val : F) (b.val : F) * ((countEq x a : F) / (n : F) * ((countEq y b : F) / (n : F)))) =
      sumFin K (fun b => quadWeight K (a.val : F) (b.val : F) * ((countEq x a : F) * (countEq y b : F))) / ((n : F) * (n : F)) := by
    intro a
    rw [Lean.Grind.Field.div_eq_mul_inv _ ((n : F) * (n : F)), ← sumFin_mul_right]
    apply sumFin_congr
    intro b
    grind
  rw [sumFin_congr hdiv, Lean.Grind.Field.div_eq_mul_inv, ← sumFin_mul_right]
  apply sumFin_congr
  intro a
  rw [Lean.Grind.Field.div_eq_mul_inv]

/-- Puente exacto `kappaMatrix = kappaQuad`. -/
theorem kappaMatrix_eq_kappaQuad (K : Nat) {n : Nat} (hn : 0 < n) (x y : Fin n → Fin K) :
    kappaMatrix K x y = kappaQuad K (fun i => ((x i).val : F)) (fun i => ((y i).val : F)) := by
  simp only [kappaMatrix, kappaQuad]
  rw [poMatrix_eq_po, peMatrix_eq_pe K hn]

/-- Identidad de `p_o` en términos de `mse`. -/
theorem po_eq_one_sub_mse (K : Nat) {n : Nat} (hn : 0 < n) (hK : 2 ≤ K) (x y : Fin n → F) :
    po K x y = 1 - mse x y / ((K - 1 : Nat) : F) ^ 2 := by
  have hn0 : (n : F) ≠ 0 := natCast_ne_zero (Nat.ne_of_gt hn)
  have hD0 : ((K - 1 : Nat) : F) ≠ 0 := natCast_ne_zero (by omega)
  simp only [po, mse, quadWeight]
  have hsub : sumFin n (fun i => 1 - (x i - y i) ^ 2 / ((K - 1 : Nat) : F) ^ 2) =
      (n : F) - sumFin n (fun i => (x i - y i) ^ 2) / ((K - 1 : Nat) : F) ^ 2 := by
    rw [sumFin_sub, sumFin_const, Lean.Grind.Field.div_eq_mul_inv, ← sumFin_mul_right]
    congr 1
    · grind
    · apply sumFin_congr; intro i; grind
  rw [hsub]
  grind

/-- Identidad de `p_e` en términos de `mseExpected`. -/
theorem pe_eq_one_sub_mseExpected (K : Nat) {n : Nat} (hn : 0 < n) (hK : 2 ≤ K) (x y : Fin n → F) :
    pe K x y = 1 - mseExpected x y / ((K - 1 : Nat) : F) ^ 2 := by
  have hn0 : (n : F) ≠ 0 := natCast_ne_zero (Nat.ne_of_gt hn)
  have hD0 : ((K - 1 : Nat) : F) ≠ 0 := natCast_ne_zero (by omega)
  simp only [pe, mseExpected, quadWeight]
  have hinner : ∀ i : Fin n,
      sumFin n (fun j => 1 - (x i - y j) ^ 2 / ((K - 1 : Nat) : F) ^ 2) =
      (n : F) - sumFin n (fun j => (x i - y j) ^ 2) / ((K - 1 : Nat) : F) ^ 2 := by
    intro i
    rw [sumFin_sub, sumFin_const, Lean.Grind.Field.div_eq_mul_inv, ← sumFin_mul_right]
    congr 1
    · grind
    · apply sumFin_congr; intro j; grind
  have hterm : sumFin n (fun i => sumFin n (fun j => (x i - y j) ^ 2) / ((K - 1 : Nat) : F) ^ 2) =
      sumFin n (fun i => sumFin n (fun j => (x i - y j) ^ 2)) / ((K - 1 : Nat) : F) ^ 2 := by
    rw [Lean.Grind.Field.div_eq_mul_inv, ← sumFin_mul_right]
    apply sumFin_congr; intro i; rw [Lean.Grind.Field.div_eq_mul_inv]
  rw [sumFin_congr hinner, sumFin_sub, sumFin_const, hterm]
  grind

/-- Descomposición exacta de `mseExpected` en varianzas más diferencia de medias al cuadrado. -/
theorem mseExpected_eq_var_add_var_add_sq_mean_diff {n : Nat} (hn : 0 < n) (x y : Fin n → F) :
    mseExpected x y = var x + var y + (mean x - mean y) ^ 2 := by
  have hn0 : (n : F) ≠ 0 := natCast_ne_zero (Nat.ne_of_gt hn)
  have hsumX := sumFin_sub_mean hn x
  have hsumY := sumFin_sub_mean hn y
  have hexp : ∀ i j : Fin n,
      (x i - y j) ^ 2 =
        (x i - mean x) ^ 2 + (y j - mean y) ^ 2 + (mean x - mean y) ^ 2 +
        2 * (mean x - mean y) * (x i - mean x) -
        2 * (mean x - mean y) * (y j - mean y) -
        2 * (x i - mean x) * (y j - mean y) := by
    intro i j; grind
  have hinner : ∀ i : Fin n,
      sumFin n (fun j => (x i - y j) ^ 2) =
      (n : F) * ((x i - mean x) ^ 2 + (mean x - mean y) ^ 2 + 2 * (mean x - mean y) * (x i - mean x)) +
      sumFin n (fun j => (y j - mean y) ^ 2) := by
    intro i
    have h1 : ∀ j : Fin n,
        (x i - y j) ^ 2 =
          ((x i - mean x) ^ 2 + (mean x - mean y) ^ 2 + 2 * (mean x - mean y) * (x i - mean x)) +
          (y j - mean y) ^ 2 -
          (2 * (mean x - mean y) + 2 * (x i - mean x)) * (y j - mean y) := by
      intro j; grind
    rw [sumFin_congr h1, sumFin_sub, sumFin_add, sumFin_const, sumFin_mul_left, hsumY]
    grind
  have houter :
      sumFin n (fun i => sumFin n (fun j => (x i - y j) ^ 2)) =
      (n : F) * sumFin n (fun i => (x i - mean x) ^ 2) +
      (n : F) * sumFin n (fun j => (y j - mean y) ^ 2) +
      (n : F) * (n : F) * (mean x - mean y) ^ 2 := by
    rw [sumFin_congr hinner, sumFin_add, sumFin_const, sumFin_mul_left, sumFin_add, sumFin_add,
        sumFin_const, sumFin_mul_left, hsumX]
    grind
  simp only [mseExpected, var]
  rw [houter]
  grind

/-- Descomposición exacta `mse = var x + var y + (mean x - mean y)^2 - 2 cov(x, y)`. -/
theorem mse_eq_mseExpected_sub_two_cov {n : Nat} (hn : 0 < n) (x y : Fin n → F) :
    mse x y = var x + var y + (mean x - mean y) ^ 2 - 2 * cov x y := by
  have hn0 : (n : F) ≠ 0 := natCast_ne_zero (Nat.ne_of_gt hn)
  have hexp : ∀ i : Fin n,
      (x i - y i) ^ 2 =
        (x i - mean x) ^ 2 + (y i - mean y) ^ 2 + (mean x - mean y) ^ 2 -
        2 * ((x i - mean x) * (y i - mean y)) +
        2 * (mean x - mean y) * (x i - mean x) -
        2 * (mean x - mean y) * (y i - mean y) := by
    intro i; grind
  have hsum :
      sumFin n (fun i => (x i - y i) ^ 2) =
      sumFin n (fun i => (x i - mean x) ^ 2) +
      sumFin n (fun i => (y i - mean y) ^ 2) +
      (n : F) * (mean x - mean y) ^ 2 -
      2 * sumFin n (fun i => (x i - mean x) * (y i - mean y)) := by
    rw [sumFin_congr hexp, sumFin_sub, sumFin_add, sumFin_sub, sumFin_add, sumFin_add,
        sumFin_const, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left,
        sumFin_sub_mean hn x, sumFin_sub_mean hn y]
    grind
  simp only [mse, var, cov]
  rw [hsum]
  grind

/-- Forma reducida `κ_w = 1 - MSE / MSE_e`. -/
theorem kappaQuad_eq_one_sub_mse_div (K : Nat) {n : Nat} (hn : 0 < n) (hK : 2 ≤ K)
    (x y : Fin n → F) (hmse : mseExpected x y ≠ 0) :
    kappaQuad K x y = 1 - mse x y / mseExpected x y := by
  have hD0 : ((K - 1 : Nat) : F) ≠ 0 := natCast_ne_zero (by omega)
  simp only [kappaQuad]
  rw [po_eq_one_sub_mse K hn hK, pe_eq_one_sub_mseExpected K hn hK]
  grind

/--
**Teorema de Cancelación del Factor de Escala:**
Si `n > 0`, `K₁, K₂ ≥ 2` y `mseExpected x y ≠ 0`, entonces `κ_w` es idéntico en escala `K₁` y `K₂`.
-/
theorem kappaQuad_scale_invariant (K₁ K₂ : Nat) {n : Nat} (hn : 0 < n)
    (hK₁ : 2 ≤ K₁) (hK₂ : 2 ≤ K₂) (x y : Fin n → F) (hmse : mseExpected x y ≠ 0) :
    kappaQuad K₁ x y = kappaQuad K₂ x y := by
  rw [kappaQuad_eq_one_sub_mse_div K₁ hn hK₁ x y hmse,
      kappaQuad_eq_one_sub_mse_div K₂ hn hK₂ x y hmse]

/--
**Equivalencia Fleiss–Cohen = Coeficiente de Concordancia de Lin (CCC):**
`κ_w` coincide algebraicamente de forma exacta con `linCCC`.
-/
theorem kappaQuad_eq_linCCC (K : Nat) {n : Nat} (hn : 0 < n) (hK : 2 ≤ K)
    (x y : Fin n → F) (hmse : mseExpected x y ≠ 0) :
    kappaQuad K x y = linCCC x y := by
  rw [kappaQuad_eq_one_sub_mse_div K hn hK x y hmse]
  have h1 := mseExpected_eq_var_add_var_add_sq_mean_diff hn x y
  have h2 := mse_eq_mseExpected_sub_two_cov hn x y
  simp only [linCCC]
  rw [h1] at hmse ⊢
  rw [h2]
  grind

/-- Simetría: `κ_w(x, y) = κ_w(y, x)`. -/
theorem kappaQuad_symm (K : Nat) {n : Nat} (x y : Fin n → F) :
    kappaQuad K x y = kappaQuad K y x := by
  simp only [kappaQuad, po, pe, quadWeight]
  have hpo : sumFin n (fun i => 1 - (x i - y i) ^ 2 / ((K - 1 : Nat) : F) ^ 2) =
      sumFin n (fun i => 1 - (y i - x i) ^ 2 / ((K - 1 : Nat) : F) ^ 2) := by
    apply sumFin_congr; intro i; grind
  have hpe : sumFin n (fun i => sumFin n (fun j => 1 - (x i - y j) ^ 2 / ((K - 1 : Nat) : F) ^ 2)) =
      sumFin n (fun i => sumFin n (fun j => 1 - (y i - x j) ^ 2 / ((K - 1 : Nat) : F) ^ 2)) := by
    rw [sumFin_comm]
    apply sumFin_congr; intro i
    apply sumFin_congr; intro j
    grind
  rw [hpo, hpe]

/-- Invarianza afín: `κ_w(a x + b, a y + b) = κ_w(x, y)` para todo `a ≠ 0`, `b`. -/
theorem kappaQuad_affine_invariant (K : Nat) {n : Nat} (hn : 0 < n) (hK : 2 ≤ K)
    (x y : Fin n → F) (hmse : mseExpected x y ≠ 0) (a b : F) (ha : a ≠ 0) :
    kappaQuad K (fun i => a * x i + b) (fun i => a * y i + b) = kappaQuad K x y := by
  have hn0 : (n : F) ≠ 0 := natCast_ne_zero (Nat.ne_of_gt hn)
  have hmse_scaled :
      mseExpected (fun i => a * x i + b) (fun i => a * y i + b) = a ^ 2 * mseExpected x y := by
    simp only [mseExpected]
    have hinner : ∀ i : Fin n,
        sumFin n (fun j => ((a * x i + b) - (a * y j + b)) ^ 2) =
        a ^ 2 * sumFin n (fun j => (x i - y j) ^ 2) := by
      intro i
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro j; grind
    rw [sumFin_congr hinner, sumFin_mul_left]
    grind
  have hmse_ne : mseExpected (fun i => a * x i + b) (fun i => a * y i + b) ≠ 0 := by
    rw [hmse_scaled]
    have ha2 : a ^ 2 ≠ 0 := fun h => ha (sq_eq_zero_iff.mp h)
    intro h0
    rcases Lean.Grind.Field.of_mul_eq_zero h0 with h1 | h2
    · exact ha2 h1
    · exact hmse h2
  have hm_scaled :
      mse (fun i => a * x i + b) (fun i => a * y i + b) = a ^ 2 * mse x y := by
    simp only [mse]
    have hs : sumFin n (fun i => ((a * x i + b) - (a * y i + b)) ^ 2) =
        a ^ 2 * sumFin n (fun i => (x i - y i) ^ 2) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro i; grind
    rw [hs]
    grind
  rw [kappaQuad_eq_one_sub_mse_div K hn hK _ _ hmse_ne,
      kappaQuad_eq_one_sub_mse_div K hn hK x y hmse,
      hm_scaled, hmse_scaled]
  have ha2 : a ^ 2 ≠ 0 := fun h => ha (sq_eq_zero_iff.mp h)
  grind

/-- No negatividad de `mse`. -/
theorem mse_nonneg {n : Nat} (x y : Fin n → F) : 0 ≤ mse x y := by
  simp only [mse]
  exact div_nonneg (sumFin_sq_nonneg _) (natCast_nonneg n)

/-- No negatividad de `mseExpected`. -/
theorem mseExpected_nonneg {n : Nat} (x y : Fin n → F) : 0 ≤ mseExpected x y := by
  simp only [mseExpected]
  exact div_nonneg (sumFin_nonneg (fun _ => sumFin_sq_nonneg _))
    (mul_nonneg (natCast_nonneg n) (natCast_nonneg n))

/-- Cota superior: `κ_w ≤ 1` cuando `mseExpected > 0`. -/
theorem kappaQuad_le_one (K : Nat) {n : Nat} (hn : 0 < n) (hK : 2 ≤ K)
    (x y : Fin n → F) (hmse : 0 < mseExpected x y) :
    kappaQuad K x y ≤ 1 := by
  rw [kappaQuad_eq_one_sub_mse_div K hn hK x y (ne_of_pos hmse)]
  have hm : 0 ≤ mse x y := mse_nonneg x y
  have hdiv : 0 ≤ mse x y / mseExpected x y := div_nonneg hm (Lean.Grind.Preorder.le_of_lt hmse)
  grind

/-- Cota inferior: `-1 ≤ κ_w` cuando `mseExpected > 0` (identidad de suma de cuadrados). -/
theorem neg_one_le_kappaQuad (K : Nat) {n : Nat} (hn : 0 < n) (hK : 2 ≤ K)
    (x y : Fin n → F) (hmse : 0 < mseExpected x y) :
    -1 ≤ kappaQuad K x y := by
  have hn0 : (n : F) ≠ 0 := natCast_ne_zero (Nat.ne_of_gt hn)
  have h2m : mse x y ≤ 2 * mseExpected x y := by
    have hdiff : 2 * mseExpected x y - mse x y =
        sumFin n (fun i => ((x i - mean x) + (y i - mean y)) ^ 2) / (n : F) +
          (mean x - mean y) ^ 2 := by
      rw [mseExpected_eq_var_add_var_add_sq_mean_diff hn, mse_eq_mseExpected_sub_two_cov hn]
      simp only [var, cov]
      have hsq : sumFin n (fun i => ((x i - mean x) + (y i - mean y)) ^ 2) =
          sumFin n (fun i => (x i - mean x) ^ 2) +
          sumFin n (fun i => (y i - mean y) ^ 2) +
          2 * sumFin n (fun i => (x i - mean x) * (y i - mean y)) := by
        have hid : ∀ i : Fin n,
            ((x i - mean x) + (y i - mean y)) ^ 2 =
            (x i - mean x) ^ 2 + (y i - mean y) ^ 2 + 2 * ((x i - mean x) * (y i - mean y)) := by
          intro i; grind
        rw [sumFin_congr hid, sumFin_add, sumFin_add, sumFin_mul_left]
      rw [hsq]
      grind
    have hnn : 0 ≤ 2 * mseExpected x y - mse x y := by
      rw [hdiff]
      exact add_nonneg (div_nonneg (sumFin_sq_nonneg _) (natCast_nonneg n)) (sq_nonneg _)
    grind
  rw [kappaQuad_eq_one_sub_mse_div K hn hK x y (ne_of_pos hmse)]
  have hle : mse x y / mseExpected x y ≤ 2 := by
    rw [div_le_iff hmse]
    grind
  grind

/-- Acuerdo perfecto: `κ_w = 1 ↔ ∀ i, x i = y i`. -/
theorem kappaQuad_eq_one_iff (K : Nat) {n : Nat} (hn : 0 < n) (hK : 2 ≤ K)
    (x y : Fin n → F) (hmse : 0 < mseExpected x y) :
    kappaQuad K x y = 1 ↔ ∀ i, x i = y i := by
  have hn0 : (n : F) ≠ 0 := natCast_ne_zero (Nat.ne_of_gt hn)
  rw [kappaQuad_eq_one_sub_mse_div K hn hK x y (ne_of_pos hmse)]
  constructor
  · intro h i
    have hdiv : mse x y / mseExpected x y = 0 := by grind
    have hm0 : mse x y = 0 := by
      have hne : mseExpected x y ≠ 0 := ne_of_pos hmse
      have := congrArg (· * mseExpected x y) hdiv
      grind
    simp only [mse] at hm0
    have hsum0 : sumFin n (fun j => (x j - y j) ^ 2) = 0 := by
      have := congrArg (· * (n : F)) hm0
      grind
    have hdiff := (sumFin_sq_eq_zero_iff (fun j => x j - y j)).mp hsum0 i
    grind
  · intro h
    have hsum0 : sumFin n (fun j => (x j - y j) ^ 2) = 0 :=
      (sumFin_sq_eq_zero_iff (fun j => x j - y j)).mpr (fun j => by rw [h j]; grind)
    have hm0 : mse x y = 0 := by simp only [mse, hsum0]; grind
    rw [hm0]
    grind

/-- Caracterización exacta del caso degenerado: `mseExpected x y = 0 ↔ ambos vectores constantes e iguales`. -/
theorem mseExpected_eq_zero_iff {n : Nat} (hn : 0 < n) (x y : Fin n → F) :
    mseExpected x y = 0 ↔ ∃ c : F, (∀ i, x i = c) ∧ (∀ i, y i = c) := by
  have hn0 : (n : F) ≠ 0 := natCast_ne_zero (Nat.ne_of_gt hn)
  rw [mseExpected_eq_var_add_var_add_sq_mean_diff hn]
  have hvx : 0 ≤ var x := div_nonneg (sumFin_sq_nonneg _) (natCast_nonneg n)
  have hvy : 0 ≤ var y := div_nonneg (sumFin_sq_nonneg _) (natCast_nonneg n)
  have hsq : 0 ≤ (mean x - mean y) ^ 2 := sq_nonneg _
  constructor
  · intro h
    have hvx0 : var x = 0 := by grind
    have hvy0 : var y = 0 := by grind
    have hsq0 : (mean x - mean y) ^ 2 = 0 := by grind
    have hm_eq : mean x = mean y := by
      have := sq_eq_zero_iff.mp hsq0
      grind
    have hsx : sumFin n (fun i => (x i - mean x) ^ 2) = 0 := by
      simp only [var] at hvx0
      have := congrArg (· * (n : F)) hvx0
      grind
    have hsy : sumFin n (fun i => (y i - mean y) ^ 2) = 0 := by
      simp only [var] at hvy0
      have := congrArg (· * (n : F)) hvy0
      grind
    refine ⟨mean x, ?_, ?_⟩
    · intro i
      have := (sumFin_sq_eq_zero_iff (fun j => x j - mean x)).mp hsx i
      grind
    · intro i
      have := (sumFin_sq_eq_zero_iff (fun j => y j - mean y)).mp hsy i
      grind
  · rintro ⟨c, hx, hy⟩
    have hmx : mean x = c := by
      simp only [mean]
      rw [sumFin_congr (fun i => hx i), sumFin_const]
      grind
    have hmy : mean y = c := by
      simp only [mean]
      rw [sumFin_congr (fun i => hy i), sumFin_const]
      grind
    have hvx0 : var x = 0 := by
      simp only [var, hmx]
      rw [sumFin_congr (fun i => by rw [hx i]), sumFin_const]
      grind
    have hvy0 : var y = 0 := by
      simp only [var, hmy]
      rw [sumFin_congr (fun i => by rw [hy i]), sumFin_const]
      grind
    rw [hvx0, hvy0, hmx, hmy]
    grind

/-- Caracterización exacta de `p_e = 1`: ocurre si y solo si ambos evaluadores son constantes e iguales. -/
theorem pe_eq_one_iff (K : Nat) {n : Nat} (hn : 0 < n) (hK : 2 ≤ K) (x y : Fin n → F) :
    pe K x y = 1 ↔ ∃ c : F, (∀ i, x i = c) ∧ (∀ i, y i = c) := by
  have hD0 : ((K - 1 : Nat) : F) ≠ 0 := natCast_ne_zero (by omega)
  have hD2 : ((K - 1 : Nat) : F) ^ 2 ≠ 0 := fun h => hD0 (sq_eq_zero_iff.mp h)
  rw [pe_eq_one_sub_mseExpected K hn hK, ← mseExpected_eq_zero_iff hn x y]
  constructor
  · intro h
    have hdiv : mseExpected x y / ((K - 1 : Nat) : F) ^ 2 = 0 := by grind
    have := congrArg (· * ((K - 1 : Nat) : F) ^ 2) hdiv
    grind
  · intro h
    rw [h]
    grind

end WeightedKappaProofs

section SklearnCounterexample

/-- Vector de 4 coordenadas sobre `Rat`. -/
def vec4 (a b c d : Rat) : Fin 4 → Rat
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

/--
Contraejemplo formal del dictamen psicométrico (capítulo 2.4):
Con calificaciones dispersas `[0, 1, 2, 8]` vs `[0, 2, 1, 8]`, `κ_w` con escala fija `K = 11` vale
`151 / 155 ≈ 0.97419`. Si se comprimen las categorías observadas a rangos ordinales `[0, 1, 2, 3]`
vs `[0, 2, 1, 3]` (como hace `sklearn.metrics.cohen_kappa_score` sin `labels`), `κ_w` colapsa a `4 / 5 = 0.80`.
-/
theorem sklearn_compression_changes_kappa :
    let x : Fin 4 → Rat := vec4 0 1 2 8
    let y : Fin 4 → Rat := vec4 0 2 1 8
    let x' : Fin 4 → Rat := vec4 0 1 2 3
    let y' : Fin 4 → Rat := vec4 0 2 1 3
    kappaQuad 11 x y = (151 : Rat) / 155 ∧
    kappaQuad 4 x' y' = (4 : Rat) / 5 ∧
    kappaQuad 11 x y ≠ kappaQuad 4 x' y' := by
  intro x y x' y'
  have hmse1 : mseExpected x y ≠ 0 := by
    simp [mseExpected, sumFin, vec4, x, y, natCast_succ, natCast_zero]
    grind
  have hmse2 : mseExpected x' y' ≠ 0 := by
    simp [mseExpected, sumFin, vec4, x', y', natCast_succ, natCast_zero]
    grind
  have hk1 : kappaQuad 11 x y = (151 : Rat) / 155 := by
    rw [kappaQuad_eq_one_sub_mse_div 11 (by decide) (by decide) x y hmse1]
    simp [mse, mseExpected, sumFin, vec4, x, y, natCast_succ, natCast_zero]
    grind
  have hk2 : kappaQuad 4 x' y' = (4 : Rat) / 5 := by
    rw [kappaQuad_eq_one_sub_mse_div 4 (by decide) (by decide) x' y' hmse2]
    simp [mse, mseExpected, sumFin, vec4, x', y', natCast_succ, natCast_zero]
    grind
  refine ⟨hk1, hk2, ?_⟩
  rw [hk1, hk2]
  grind

end SklearnCounterexample

end PsychometricsProofs

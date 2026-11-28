import LakatosEMS.Common

/-!
# LakatosEMS.Precalculus: Ciclo Lakatosiano 4 — Indeterminación 0/0 y Límites Exactos

Módulo mapeado a Cuadro 12.1 (Precálculo, Tema 4):
1. Conjetura ingenua: simplificar incondicionalmente `(x² - a²) / (x - a) = x + a`.
2. Monstruo formal en `Rat`: el agujero `x = a = 1`, donde `(1² - 1²) / (1 - 1) = 0 ≠ 2`.
3. Lemas culpables: condición perforada `x ≠ a` y cota arquimediana para `1 / (n + 1)`.
4. Teoremas refinados: límite `ε-δ` exacto `HasLimitAt ... a (2*a)` y límite discreto de
   sucesión sobre cualquier `ArchimedeanField F`.
-/

namespace LakatosEMS.Precalculus

open PsychometricsProofs
open LakatosEMS
open Std
open Lean.Grind

attribute [local instance] Lean.Grind.Semiring.natCast

section Definitions

variable {F : Type} [OrderedField F]

/-- Límite `ε-δ` en vecindad perforada de `a`. -/
def HasLimitAt (f : F → F) (a L : F) : Prop :=
  ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
    ∀ x : F, x ≠ a → absF (x - a) < δ → absF (f x - L) < ε

/-- Límite de sucesión discreta `s : Nat → F`. -/
def TendstoSeq (s : Nat → F) (L : F) : Prop :=
  ∀ ε : F, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absF (s n - L) < ε

/-- Conjetura ingenua: igualdad racional incondicional incluso en `x = a`. -/
def NaiveRationalIdentity (F : Type) [OrderedField F] : Prop :=
  ∀ x a : F, (x ^ 2 - a ^ 2) / (x - a) = x + a

end Definitions

section Counterexamples

/-- Monstruo formal en `Rat`: en `x = a = 1`, `0 / 0 = 0 ≠ 2`. -/
theorem indeterminate_zero_div_zero_rat :
    (((1 : Rat) ^ 2 - 1 ^ 2) / ((1 : Rat) - 1)) = 0 ∧
    (1 : Rat) + 1 = 2 ∧
    (((1 : Rat) ^ 2 - 1 ^ 2) / ((1 : Rat) - 1)) ≠ (1 : Rat) + 1 := by
  have h0 : ((1 : Rat) ^ 2 - 1 ^ 2) / ((1 : Rat) - 1) = 0 := by
    rw [show (1 : Rat) ^ 2 - 1 ^ 2 = 0 by grind, show (1 : Rat) - 1 = 0 by grind]
    rw [Lean.Grind.Field.div_eq_mul_inv]
    grind
  refine ⟨h0, by grind, ?_⟩
  rw [h0]
  grind

/-- Refutación formal de la identidad racional incondicional. -/
theorem not_naive_rational_identity_rat : ¬ NaiveRationalIdentity Rat := by
  intro h
  have heq := h 1 1
  exact indeterminate_zero_div_zero_rat.2.2 heq

end Counterexamples

section LemmasAndRefinedTheorems

variable {F : Type} [OrderedField F]

/-- Incorporación del lema culpable `x ≠ a`: simplificación exacta fuera del agujero. -/
theorem diff_squares_div_of_ne {x a : F} (hne : x ≠ a) :
    (x ^ 2 - a ^ 2) / (x - a) = x + a := by
  have hxa : x - a ≠ 0 := by grind
  grind

/-- Lema arquimediano: `1 / (n + 1)` se vuelve arbitrariamente pequeño. -/
theorem inv_nat_succ_lt_of_archimedean [ArchimedeanField F] {ε : F} (hε : 0 < ε) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → (1 : F) / ((n + 1 : Nat) : F) < ε := by
  obtain ⟨N, hN⟩ := ArchimedeanField.archimedean ((1 : F) / ε)
  refine ⟨N, ?_⟩
  intro n hNn
  have hN_cast : OfNat.ofNat (α := F) N = (N : F) := ofNat_eq_natCast N
  rw [hN_cast] at hN
  have hn1 : N < n + 1 := Nat.lt_succ_of_le hNn
  have hlt : (N : F) < ((n + 1 : Nat) : F) := natCast_lt_of_lt hn1
  have h1 : (1 : F) / ε < ((n + 1 : Nat) : F) := Lean.Grind.Preorder.lt_trans hN hlt
  have hn_pos : (0 : F) < ((n + 1 : Nat) : F) := natCast_pos (Nat.succ_pos n)
  have hmul : (1 : F) < ((n + 1 : Nat) : F) * ε := (div_lt_iff hε).mp h1
  rw [div_lt_iff hn_pos]
  simpa [Lean.Grind.CommSemiring.mul_comm] using hmul

/--
**Teorema refinado `ε-δ`:**
En vecindad perforada de `a`, `(x² - a²)/(x - a)` tiene límite exacto `2a`.
-/
theorem limit_diff_squares_ratio (a : F) :
    HasLimitAt (fun x => (x ^ 2 - a ^ 2) / (x - a)) a (2 * a) := by
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro x hne hdx
  dsimp only
  rw [diff_squares_div_of_ne hne]
  have hid : x + a - 2 * a = x - a := by grind
  rw [hid]
  exact hdx

/-- Límite discreto `1 / (n + 1) → 0` en todo campo arquimediano. -/
theorem tendsto_inv_nat_zero [ArchimedeanField F] :
    TendstoSeq (fun n => (1 : F) / ((n + 1 : Nat) : F)) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := inv_nat_succ_lt_of_archimedean (F := F) hε
  refine ⟨N, ?_⟩
  intro n hn
  have hn_pos : (0 : F) < ((n + 1 : Nat) : F) := natCast_pos (Nat.succ_pos n)
  have hpos : (0 : F) ≤ (1 : F) / ((n + 1 : Nat) : F) - 0 := by
    have hd : (0 : F) < (1 : F) / ((n + 1 : Nat) : F) :=
      div_pos Lean.Grind.OrderedRing.zero_lt_one hn_pos
    grind
  rw [absF_eq_self_of_nonneg hpos]
  have hlt := hN n hn
  grind

/-- Puente secuencial: `HasLimitAt f a L` + `s n → a` (`s n ≠ a`) implica `f (s n) → L`. -/
theorem seq_limit_comp_of_hasLimitAt {f : F → F} {s : Nat → F} {a L : F}
    (hf : HasLimitAt f a L) (hs : TendstoSeq s a) (hne : ∀ n : Nat, s n ≠ a) :
    TendstoSeq (fun n => f (s n)) L := by
  intro ε hε
  obtain ⟨δ, hδ, hlim⟩ := hf ε hε
  obtain ⟨N, hN⟩ := hs δ hδ
  refine ⟨N, ?_⟩
  intro n hn
  exact hlim (s n) (hne n) (hN n hn)

/-- Convergencia discreta exacta de `(x_n² - a²) / (x_n - a) → 2a` para `x_n = a + 1/(n+1)`. -/
theorem discrete_rational_limit_archimedean [ArchimedeanField F] (a : F) :
    TendstoSeq
      (fun n =>
        let x := a + (1 : F) / ((n + 1 : Nat) : F)
        (x ^ 2 - a ^ 2) / (x - a))
      (2 * a) := by
  have hs : TendstoSeq (fun n => a + (1 : F) / ((n + 1 : Nat) : F)) a := by
    intro ε hε
    obtain ⟨N, hN⟩ := tendsto_inv_nat_zero (F := F) ε hε
    refine ⟨N, ?_⟩
    intro n hn
    have hsub : (a + (1 : F) / ((n + 1 : Nat) : F)) - a =
        (1 : F) / ((n + 1 : Nat) : F) - 0 := by grind
    rw [hsub]
    exact hN n hn
  have hne : ∀ n : Nat, a + (1 : F) / ((n + 1 : Nat) : F) ≠ a := by
    intro n heq
    have h0 : (1 : F) / ((n + 1 : Nat) : F) = 0 := by grind
    have hn_pos : (0 : F) < ((n + 1 : Nat) : F) := natCast_pos (Nat.succ_pos n)
    have hpos : (0 : F) < (1 : F) / ((n + 1 : Nat) : F) :=
      div_pos Lean.Grind.OrderedRing.zero_lt_one hn_pos
    exact ne_of_pos hpos h0
  exact seq_limit_comp_of_hasLimitAt (limit_diff_squares_ratio a) hs hne

end LemmasAndRefinedTheorems

end LakatosEMS.Precalculus

import Init.Grind.Ordered.Field
import Init.Grind.Ordered.Rat
import Init.Data.Rat.Lemmas

/-!
# FieldOrder: Campos linealmente ordenados, propiedad arquimediana y sumas finitas

Módulo base sin dependencias externas (Lean 4 puro) para formalizar estadística muestral
finita y modelos psicométricos sobre cualquier campo linealmente ordenado `F` (con `Rat`
como instancia concreta verificable).
-/

namespace PsychometricsProofs

open Std
open Lean.Grind

/--
Campo linealmente ordenado compatible con el motor `grind` de Lean 4.
-/
class OrderedField (F : Type) extends
    Lean.Grind.Field F, LE F, LT F, Std.LawfulOrderLT F,
    Std.IsLinearOrder F, Lean.Grind.OrderedRing F

instance [Lean.Grind.Field F] [LE F] [LT F] [Std.LawfulOrderLT F]
    [Std.IsLinearOrder F] [Lean.Grind.OrderedRing F] : OrderedField F where

/--
Campo linealmente ordenado arquimediano: todo elemento es superado por algún natural.
-/
class ArchimedeanField (F : Type) [OrderedField F] : Prop where
  archimedean : ∀ x : F, ∃ N : Nat, x < OfNat.ofNat (α := F) N

attribute [local instance] Lean.Grind.Semiring.natCast

section OrderedFieldLemmas

variable {F : Type} [OrderedField F]

theorem ofNat_eq_natCast (n : Nat) : (OfNat.ofNat n : F) = (n : F) :=
  Lean.Grind.Semiring.ofNat_eq_natCast n

theorem natCast_zero : ((0 : Nat) : F) = 0 :=
  Lean.Grind.Semiring.natCast_zero

theorem natCast_one : ((1 : Nat) : F) = 1 :=
  Lean.Grind.Semiring.natCast_one

theorem natCast_succ (n : Nat) : ((n + 1 : Nat) : F) = (n : F) + 1 :=
  Lean.Grind.Semiring.natCast_succ n

theorem natCast_add (a b : Nat) : ((a + b : Nat) : F) = (a : F) + (b : F) :=
  Lean.Grind.Semiring.natCast_add a b

theorem natCast_mul (a b : Nat) : ((a * b : Nat) : F) = (a : F) * (b : F) :=
  Lean.Grind.Semiring.natCast_mul a b

theorem natCast_nonneg (n : Nat) : (0 : F) ≤ (n : F) :=
  Lean.Grind.OrderedRing.natCast_nonneg

theorem natCast_pos {n : Nat} (hn : 0 < n) : (0 : F) < (n : F) :=
  Lean.Grind.OrderedRing.pos_natCast_of_pos n hn

theorem natCast_ne_zero {n : Nat} (hn : n ≠ 0) : (n : F) ≠ 0 := by
  exact Lean.Grind.Preorder.ne_of_gt (natCast_pos (Nat.pos_of_ne_zero hn))

theorem natCast_lt_of_lt {a b : Nat} (h : a < b) : (a : F) < (b : F) :=
  Lean.Grind.OrderedRing.natCast_lt_natCast_of_lt a b h

theorem natCast_le_of_le {a b : Nat} (h : a ≤ b) : (a : F) ≤ (b : F) :=
  Lean.Grind.OrderedRing.natCast_le_natCast_of_le a b h

theorem ofNat_pos {n : Nat} (hn : 0 < n) :
    (0 : F) < OfNat.ofNat (α := F) n := by
  rw [ofNat_eq_natCast (F := F) n]; exact natCast_pos (F := F) hn

theorem ofNat_ne_zero {n : Nat} (hn : n ≠ 0) :
    OfNat.ofNat (α := F) n ≠ 0 := by
  rw [ofNat_eq_natCast (F := F) n]; exact natCast_ne_zero (F := F) hn

theorem sq_nonneg (a : F) : (0 : F) ≤ a ^ 2 :=
  Lean.Grind.OrderedRing.sq_nonneg

theorem mul_self_nonneg (a : F) : (0 : F) ≤ a * a := by
  simpa [Lean.Grind.Semiring.pow_two] using sq_nonneg a

theorem sq_pos {a : F} (ha : a ≠ 0) : (0 : F) < a ^ 2 :=
  Lean.Grind.OrderedRing.sq_pos ha

theorem sq_eq_zero_iff {a : F} : a ^ 2 = 0 ↔ a = 0 := by
  constructor
  · intro h
    rw [Lean.Grind.Semiring.pow_two] at h
    rcases Lean.Grind.Field.of_mul_eq_zero h with h0 | h0 <;> exact h0
  · intro h
    subst h
    grind

theorem add_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  grind

theorem add_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  grind

theorem add_pos_of_pos_of_nonneg {a b : F} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  grind

theorem add_pos_of_nonneg_of_pos {a b : F} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  grind

theorem mul_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Lean.Grind.OrderedRing.mul_pos ha hb

theorem mul_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Lean.Grind.OrderedRing.mul_nonneg ha hb

theorem inv_pos {a : F} (ha : 0 < a) : 0 < a⁻¹ :=
  Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr ha

theorem inv_nonneg {a : F} (ha : 0 ≤ a) : 0 ≤ a⁻¹ :=
  Lean.Grind.Field.IsOrdered.inv_nonneg_iff.mpr ha

theorem div_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Lean.Grind.Field.div_eq_mul_inv]
  exact mul_pos ha (inv_pos hb)

theorem div_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  rw [Lean.Grind.Field.div_eq_mul_inv]
  exact mul_nonneg ha (inv_nonneg hb)

theorem div_le_iff {a b c : F} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  rw [Lean.Grind.Field.div_eq_mul_inv]
  have h := (Lean.Grind.Field.IsOrdered.le_mul_inv_iff_mul_le a c (inv_pos hb)).symm
  simpa [Lean.Grind.Field.inv_inv] using h

theorem le_div_iff {a b c : F} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  rw [Lean.Grind.Field.div_eq_mul_inv]
  exact Lean.Grind.Field.IsOrdered.le_mul_inv_iff_mul_le a b hc

theorem div_lt_iff {a b c : F} (hb : 0 < b) : a / b < c ↔ a < c * b := by
  rw [Lean.Grind.Field.div_eq_mul_inv]
  exact Lean.Grind.Field.IsOrdered.mul_inv_lt_iff_lt_mul a c hb

theorem lt_div_iff {a b c : F} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  rw [Lean.Grind.Field.div_eq_mul_inv]
  exact Lean.Grind.Field.IsOrdered.lt_mul_inv_iff_mul_lt a b hc

theorem div_le_div_of_nonneg_right {a b c : F} (hab : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c := by
  rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]
  exact Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hab (inv_nonneg hc)

theorem div_lt_div_of_pos_right {a b c : F} (hab : a < b) (hc : 0 < c) : a / c < b / c := by
  rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]
  exact Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hab (inv_pos hc)

theorem div_lt_div_of_pos_left {a b c : F} (ha : 0 < a) (hb : 0 < b) (hbc : b < c) :
    a / c < a / b := by
  have hc : 0 < c := Lean.Grind.Preorder.lt_trans hb hbc
  rw [lt_div_iff hb]
  have h1 : (a / c) * b = (a * b) / c := by grind
  rw [h1, div_lt_iff hc]
  have h2 : a * b < a * c := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hbc ha
  simpa [Lean.Grind.CommSemiring.mul_comm] using h2

theorem two_pos : (0 : F) < 2 := by
  have h1 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  grind

theorem two_ne_zero : (2 : F) ≠ 0 :=
  Lean.Grind.Preorder.ne_of_gt two_pos

theorem ne_of_pos {a : F} (ha : 0 < a) : a ≠ 0 :=
  Lean.Grind.Preorder.ne_of_gt ha

end OrderedFieldLemmas

instance : ArchimedeanField Rat where
  archimedean x := by
    refine ⟨x.num.natAbs + 1, ?_⟩
    rw [ofNat_eq_natCast]
    have hnat : ((x.num.natAbs + 1 : Nat) : Rat) = (↑(x.num.natAbs + 1 : Nat) : Rat) := rfl
    rw [Rat.lt_iff]
    have hden_pos : 1 ≤ x.den := Nat.pos_of_ne_zero x.den_nz
    have hden_cast : (↑(x.num.natAbs + 1 : Nat) : Rat).num = ((x.num.natAbs + 1 : Nat) : Int) := rfl
    have hden_one : (↑(x.num.natAbs + 1 : Nat) : Rat).den = 1 := rfl
    rw [hden_cast, hden_one]
    have hle1 : x.num ≤ (x.num.natAbs : Int) := Int.le_natAbs
    have hlt2 : (x.num.natAbs : Int) < ((x.num.natAbs + 1 : Nat) : Int) := by omega
    have hle3 : ((x.num.natAbs + 1 : Nat) : Int) ≤ ((x.num.natAbs + 1 : Nat) : Int) * (x.den : Int) := by
      have hp : (0 : Int) ≤ ((x.num.natAbs + 1 : Nat) : Int) := by omega
      have hd : (1 : Int) ≤ (x.den : Int) := Int.ofNat_le.mpr hden_pos
      simpa using Int.mul_le_mul_of_nonneg_left hd hp
    omega

section SumFin

variable {F : Type} [OrderedField F]

/-- Suma finita de una función `f : Fin n → F`. -/
def sumFin : (n : Nat) → (Fin n → F) → F
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

@[simp]
theorem sumFin_zero (f : Fin 0 → F) : sumFin 0 f = 0 := rfl

theorem sumFin_succ (n : Nat) (f : Fin (n + 1) → F) :
    sumFin (n + 1) f = sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩ := rfl

theorem sumFin_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumFin_add (n : Nat) (f g : Fin n → F) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin_zero]; grind
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem sumFin_sub (n : Nat) (f g : Fin n → F) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => simp [sumFin_zero]; grind
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem sumFin_neg (n : Nat) (f : Fin n → F) :
    sumFin n (fun i => -f i) = -sumFin n f := by
  induction n with
  | zero => simp [sumFin_zero]; grind
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem sumFin_const (n : Nat) (c : F) :
    sumFin n (fun _ => c) = (n : F) * c := by
  induction n with
  | zero => simp [sumFin_zero, natCast_zero]; grind
  | succ n ih =>
    simp only [sumFin_succ, ih, natCast_succ]
    grind

theorem sumFin_mul_left (n : Nat) (c : F) (f : Fin n → F) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin_zero]; grind
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem sumFin_mul_right (n : Nat) (f : Fin n → F) (c : F) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin_zero]; grind
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem sumFin_comm (m n : Nat) (f : Fin m → Fin n → F) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
      sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin_zero]
    symm
    rw [sumFin_const]
    grind
  | succ m ih =>
    simp only [sumFin_succ]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← sumFin_add]

theorem sumFin_nonneg {n : Nat} {f : Fin n → F} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin n f := by
  induction n with
  | zero => simp [sumFin_zero]
  | succ n ih =>
    simp only [sumFin_succ]
    exact add_nonneg (ih (fun i => hf i.castSucc)) (hf ⟨n, Nat.lt_succ_self n⟩)

theorem sumFin_eq_zero_iff {n : Nat} {f : Fin n → F} (hf : ∀ i, 0 ≤ f i) :
    sumFin n f = 0 ↔ ∀ i, f i = 0 := by
  induction n with
  | zero =>
    simp only [sumFin_zero, true_iff]
    intro i; exact Fin.elim0 i
  | succ n ih =>
    constructor
    · intro hsum i
      simp only [sumFin_succ] at hsum
      have h1 : 0 ≤ sumFin n (fun j => f j.castSucc) := sumFin_nonneg (fun j => hf j.castSucc)
      have h2 : 0 ≤ f ⟨n, Nat.lt_succ_self n⟩ := hf ⟨n, Nat.lt_succ_self n⟩
      have hprev : sumFin n (fun j => f j.castSucc) = 0 := by grind
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = 0 := by grind
      have hall := (ih (fun j => hf j.castSucc)).mp hprev
      rcases i with ⟨idx, hidx⟩
      by_cases hlt : idx < n
      · exact hall ⟨idx, hlt⟩
      · have heq : idx = n := by omega
        subst heq
        exact hlast
    · intro h
      simp only [sumFin_succ]
      have hprev := (ih (fun j => hf j.castSucc)).mpr (fun j => h j.castSucc)
      rw [hprev, h ⟨n, Nat.lt_succ_self n⟩]
      grind

theorem sumFin_sq_nonneg {n : Nat} (f : Fin n → F) :
    0 ≤ sumFin n (fun i => (f i) ^ 2) :=
  sumFin_nonneg (fun i => sq_nonneg (f i))

theorem sumFin_sq_eq_zero_iff {n : Nat} (f : Fin n → F) :
    sumFin n (fun i => (f i) ^ 2) = 0 ↔ ∀ i, f i = 0 := by
  rw [sumFin_eq_zero_iff (fun i => sq_nonneg (f i))]
  constructor
  · intro h i; exact sq_eq_zero_iff.mp (h i)
  · intro h i; rw [h i]; grind

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → F} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  have hdiff : 0 ≤ sumFin n (fun i => g i - f i) :=
    sumFin_nonneg (fun i => by have := h i; grind)
  rw [sumFin_sub] at hdiff
  grind

/-- Conteo de ocurrencias de `a : Fin K` bajo `g : Fin n → Fin K`. -/
def countEq {n K : Nat} (g : Fin n → Fin K) (a : Fin K) : Nat :=
  match n with
  | 0 => 0
  | n + 1 =>
    countEq (fun i : Fin n => g i.castSucc) a +
      if g ⟨n, Nat.lt_succ_self n⟩ = a then 1 else 0

/-- Conteo de ocurrencias del par `(a, b)` en `(x, y)`. -/
def countPair {n K : Nat} (x y : Fin n → Fin K) (a b : Fin K) : Nat :=
  match n with
  | 0 => 0
  | n + 1 =>
    countPair (fun i : Fin n => x i.castSucc) (fun i : Fin n => y i.castSucc) a b +
      if x ⟨n, Nat.lt_succ_self n⟩ = a ∧ y ⟨n, Nat.lt_succ_self n⟩ = b then 1 else 0

theorem sumFin_indicator (K : Nat) (a0 : Fin K) (h : Fin K → F) :
    sumFin K (fun a => (if a0 = a then (1 : F) else 0) * h a) = h a0 := by
  induction K with
  | zero => exact Fin.elim0 a0
  | succ K ih =>
    simp only [sumFin_succ]
    rcases a0 with ⟨idx, hidx⟩
    by_cases hlt : idx < K
    · have hne : (⟨idx, hidx⟩ : Fin (K + 1)) ≠ ⟨K, Nat.lt_succ_self K⟩ := by
        intro heq
        have := congrArg Fin.val heq
        simp at this
        omega
      have ih' := ih ⟨idx, hlt⟩ (fun a => h a.castSucc)
      have hcast : ∀ a : Fin K,
          ((if (⟨idx, hidx⟩ : Fin (K + 1)) = a.castSucc then (1 : F) else 0) * h a.castSucc) =
          ((if (⟨idx, hlt⟩ : Fin K) = a then (1 : F) else 0) * h a.castSucc) := by
        intro a
        have : (⟨idx, hidx⟩ : Fin (K + 1)) = a.castSucc ↔ (⟨idx, hlt⟩ : Fin K) = a := by
          constructor <;> intro eq <;> ext <;> simpa using congrArg Fin.val eq
        simp [this]
      rw [sumFin_congr hcast, ih']
      simp [hne]
      grind
    · have heq : idx = K := by omega
      subst idx
      have hzero : ∀ a : Fin K,
          ((if (⟨K, hidx⟩ : Fin (K + 1)) = a.castSucc then (1 : F) else 0) * h a.castSucc) = 0 := by
        intro a
        have hne : (⟨K, hidx⟩ : Fin (K + 1)) ≠ a.castSucc := by
          intro eq
          have := congrArg Fin.val eq
          simp at this
          omega
        simp [hne]
        grind
      rw [sumFin_congr hzero, sumFin_congr (fun _ => rfl), sumFin_const]
      simp
      grind

theorem sumFin_fiber {n K : Nat} (g : Fin n → Fin K) (h : Fin K → F) :
    sumFin n (fun i => h (g i)) = sumFin K (fun a => (countEq g a : F) * h a) := by
  induction n with
  | zero =>
    simp only [sumFin_zero]
    symm
    have hz : ∀ a : Fin K, ((countEq g a : F) * h a) = 0 := by
      intro a; simp [countEq, natCast_zero]; grind
    rw [sumFin_congr hz, sumFin_const]
    grind
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (fun i => g i.castSucc)]
    have hsplit : ∀ a : Fin K,
        (countEq g a : F) * h a =
        (countEq (fun i : Fin n => g i.castSucc) a : F) * h a +
          (if g ⟨n, Nat.lt_succ_self n⟩ = a then (1 : F) else 0) * h a := by
      intro a
      simp only [countEq, natCast_add]
      by_cases heq : g ⟨n, Nat.lt_succ_self n⟩ = a
      · simp [heq, natCast_one]; grind
      · simp [heq, natCast_zero]; grind
    rw [sumFin_congr hsplit, sumFin_add, sumFin_indicator]

theorem sumFin_pair_fiber {n K : Nat} (x y : Fin n → Fin K) (h : Fin K → Fin K → F) :
    sumFin n (fun i => h (x i) (y i)) =
      sumFin K (fun a => sumFin K (fun b => (countPair x y a b : F) * h a b)) := by
  induction n with
  | zero =>
    simp only [sumFin_zero]
    symm
    have hz : ∀ a b : Fin K, (countPair x y a b : F) * h a b = 0 := by
      intro a b; simp [countPair, natCast_zero]; grind
    have hz1 : ∀ a : Fin K, sumFin K (fun b => (countPair x y a b : F) * h a b) = 0 := by
      intro a; rw [sumFin_congr (hz a), sumFin_const]; grind
    rw [sumFin_congr hz1, sumFin_const]
    grind
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (fun i => x i.castSucc) (fun i => y i.castSucc)]
    have hsplit : ∀ a b : Fin K,
        (countPair x y a b : F) * h a b =
        (countPair (fun i : Fin n => x i.castSucc) (fun i : Fin n => y i.castSucc) a b : F) * h a b +
          (if x ⟨n, Nat.lt_succ_self n⟩ = a then (1 : F) else 0) *
            ((if y ⟨n, Nat.lt_succ_self n⟩ = b then (1 : F) else 0) * h a b) := by
      intro a b
      simp only [countPair, natCast_add]
      by_cases hx : x ⟨n, Nat.lt_succ_self n⟩ = a <;>
        by_cases hy : y ⟨n, Nat.lt_succ_self n⟩ = b <;>
        simp [hx, hy, natCast_one, natCast_zero] <;> grind
    have houter : ∀ a : Fin K,
        sumFin K (fun b => (countPair x y a b : F) * h a b) =
        sumFin K (fun b =>
          (countPair (fun i : Fin n => x i.castSucc) (fun i : Fin n => y i.castSucc) a b : F) * h a b) +
          (if x ⟨n, Nat.lt_succ_self n⟩ = a then (1 : F) else 0) * h a (y ⟨n, Nat.lt_succ_self n⟩) := by
      intro a
      rw [sumFin_congr (hsplit a), sumFin_add, sumFin_mul_left,
        sumFin_indicator K (y ⟨n, Nat.lt_succ_self n⟩) (fun b => h a b)]
    rw [sumFin_congr houter, sumFin_add,
      sumFin_indicator K (x ⟨n, Nat.lt_succ_self n⟩) (fun a => h a (y ⟨n, Nat.lt_succ_self n⟩))]

theorem sumFin_countPair_right {n K : Nat} (x y : Fin n → Fin K) (a : Fin K) :
    sumFin K (fun b => (countPair x y a b : F)) = (countEq x a : F) := by
  induction n with
  | zero =>
    simp only [countEq, natCast_zero]
    have hz : ∀ b : Fin K, (countPair x y a b : F) = 0 := by
      intro b; simp [countPair, natCast_zero]
    rw [sumFin_congr hz, sumFin_const]; grind
  | succ n ih =>
    have hsplit : ∀ b : Fin K,
        (countPair x y a b : F) =
        (countPair (fun i : Fin n => x i.castSucc) (fun i : Fin n => y i.castSucc) a b : F) +
          (if x ⟨n, Nat.lt_succ_self n⟩ = a then (1 : F) else 0) *
            ((if y ⟨n, Nat.lt_succ_self n⟩ = b then (1 : F) else 0) * (1 : F)) := by
      intro b
      simp only [countPair, natCast_add]
      by_cases hx : x ⟨n, Nat.lt_succ_self n⟩ = a <;>
        by_cases hy : y ⟨n, Nat.lt_succ_self n⟩ = b <;>
        simp [hx, hy, natCast_one, natCast_zero] <;> grind
    rw [sumFin_congr hsplit, sumFin_add,
      ih (fun i => x i.castSucc) (fun i => y i.castSucc),
      sumFin_mul_left, sumFin_indicator K (y ⟨n, Nat.lt_succ_self n⟩) (fun _ => (1 : F))]
    simp only [countEq, natCast_add]
    by_cases hx : x ⟨n, Nat.lt_succ_self n⟩ = a
    · simp [hx, natCast_one]; grind
    · simp [hx, natCast_zero]; grind

theorem sumFin_countPair_left {n K : Nat} (x y : Fin n → Fin K) (b : Fin K) :
    sumFin K (fun a => (countPair x y a b : F)) = (countEq y b : F) := by
  induction n with
  | zero =>
    simp only [countEq, natCast_zero]
    have hz : ∀ a : Fin K, (countPair x y a b : F) = 0 := by
      intro a; simp [countPair, natCast_zero]
    rw [sumFin_congr hz, sumFin_const]; grind
  | succ n ih =>
    have hsplit : ∀ a : Fin K,
        (countPair x y a b : F) =
        (countPair (fun i : Fin n => x i.castSucc) (fun i : Fin n => y i.castSucc) a b : F) +
          (if x ⟨n, Nat.lt_succ_self n⟩ = a then (1 : F) else 0) *
            (if y ⟨n, Nat.lt_succ_self n⟩ = b then (1 : F) else 0) := by
      intro a
      simp only [countPair, natCast_add]
      by_cases hx : x ⟨n, Nat.lt_succ_self n⟩ = a <;>
        by_cases hy : y ⟨n, Nat.lt_succ_self n⟩ = b <;>
        simp [hx, hy, natCast_one, natCast_zero] <;> grind
    rw [sumFin_congr hsplit, sumFin_add,
      ih (fun i => x i.castSucc) (fun i => y i.castSucc),
      sumFin_indicator K (x ⟨n, Nat.lt_succ_self n⟩)
        (fun _ => if y ⟨n, Nat.lt_succ_self n⟩ = b then (1 : F) else 0)]
    simp only [countEq, natCast_add]
    by_cases hy : y ⟨n, Nat.lt_succ_self n⟩ = b
    · simp [hy, natCast_one]
    · simp [hy, natCast_zero]

end SumFin

end PsychometricsProofs

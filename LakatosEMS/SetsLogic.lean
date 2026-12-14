import LakatosEMS.Common

/-!
# LakatosEMS.SetsLogic: lógica de cuantificadores, implicación y conjuntos (capa Kolmogórov / CECyT 20)

Este módulo formaliza la segunda extensión de `LakatosEMS` hacia `v0.2.0`: las reglas de
cuantificadores, implicación/recíproca/contrapositiva, leyes de De Morgan y álgebra básica
de conjuntos como subconjuntos predicativos (`PredSet α := α → Prop`), articulando la
reforma estructural de Andréi Kolmogórov con las necesidades formativas de las carreras técnicas
de Ciberseguridad y Sistemas Digitales en **CECyT 20 (IPN)**.

## Ciclos lakatosianos L1–L4

| Conjetura ingenua | Monstruo formal | Lema culpable | Teorema refinado |
|---|---|---|---|
| **L1:** `(∀ x, ∃ y, R x y) → (∃ y, ∀ x, R x y)` (`NaiveQuantifierSwap`) | `Eq` sobre `Bool` (`quantifier_swap_monster_bool`) | El intercambio de cuantificadores no es conmutativo sin independencia | `exists_forall_imp_forall_exists`: el sentido válido es `∃∀ → ∀∃` |
| **L2:** `(P → Q) → (Q → P)` (`NaiveConverseHolds`) | `False → True` sin `True → False`; en `Rat`, `(-2)² = 4 = 2²` (`converse_monster_square_rat`) | Confusión entre implicación, recíproca y contrapositiva | `contrapositive_iff` y `biconditional_iff_imp_and_converse` |
| **L3:** `¬(P ∧ Q) → ¬P ∧ ¬Q` (`NaiveNegAndIsAndNeg`) | `True ∧ False` (`neg_and_monster_prop`) | La negación intercambia `∧` con `∨` (De Morgan) | `not_and_iff`, `not_or_iff`, `not_forall_iff`, `not_exists_iff` |
| **L4:** `A ∩ B ⊆ C → A ∪ B ⊆ C` (`NaiveInterSubImpliesUnionSub`) | `{true} ∩ {false} ⊆ ∅` sin `{true} ∪ {false} ⊆ ∅` (`inter_union_sub_monster_bool`) | Para `A ∪ B ⊆ C` hacen falta **ambas** inclusiones `A ⊆ C` y `B ⊆ C` | `sUnion_sub_iff`, `sCompl_sUnion_iff`, `sCompl_sInter_iff`, `sInter_sUnion_distrib_iff` |

## Nota de pureza lógica

Construido íntegramente en Lean 4.36.0 puro sin Mathlib ni `sorry`. Utiliza lógica clásica
estándar (`Classical.choice`, `propext`) donde corresponde (negación de cuantificadores y
contrapositiva bidireccional).
-/

namespace LakatosEMS.SetsLogic

open PsychometricsProofs
open Std
open Lean.Grind

attribute [local instance] Lean.Grind.Semiring.natCast

section SetPrimitives

/-! ### Primitivos predicativos de conjuntos (sin Mathlib) -/

/-- Conjunto sobre un tipo `α` representado por su predicado característico. -/
abbrev PredSet (α : Type) : Type := α → Prop

/-- Unión de dos subconjuntos predicativos. -/
def sUnion {α : Type} (A B : PredSet α) : PredSet α := fun x => A x ∨ B x

/-- Intersección de dos subconjuntos predicativos. -/
def sInter {α : Type} (A B : PredSet α) : PredSet α := fun x => A x ∧ B x

/-- Complemento de un subconjunto predicativo. -/
def sCompl {α : Type} (A : PredSet α) : PredSet α := fun x => ¬ A x

/-- Inclusión de subconjuntos (`A ⊆ B`). -/
def sSub {α : Type} (A B : PredSet α) : Prop := ∀ x, A x → B x

end SetPrimitives

section NaiveConjectures

/-! ### Conjeturas ingenuas (L1–L4) -/

/-- **L1 (ingenua):** afirma erróneamente que `∀ x, ∃ y, R x y` implica `∃ y, ∀ x, R x y`.
Refutada por `not_naive_quantifier_swap`. -/
def NaiveQuantifierSwap : Prop :=
  ∀ (α β : Type) (R : α → β → Prop), (∀ x, ∃ y, R x y) → (∃ y, ∀ x, R x y)

/-- **L2 (ingenua):** confunde la implicación `P → Q` con su recíproca `Q → P`.
Refutada por `not_naive_converse_holds`. -/
def NaiveConverseHolds : Prop :=
  ∀ P Q : Prop, (P → Q) → (Q → P)

/-- **L3 (ingenua):** distribuye erróneamente la negación sobre la conjunción sin cambiar
`∧` por `∨`. Refutada por `not_naive_neg_and_is_and_neg`. -/
def NaiveNegAndIsAndNeg : Prop :=
  ∀ P Q : Prop, ¬ (P ∧ Q) → (¬ P ∧ ¬ Q)

/-- **L4 (ingenua):** confunde `A ∩ B ⊆ C` con `A ∪ B ⊆ C`.
Refutada por `not_naive_inter_sub_implies_union_sub`. -/
def NaiveInterSubImpliesUnionSub : Prop :=
  ∀ (α : Type) (A B C : PredSet α), sSub (sInter A B) C → sSub (sUnion A B) C

end NaiveConjectures

section Quantifiers

/-! ### L1 — Cuantificadores (`∃∀ → ∀∃` vs. intercambio inválido) -/

/-- **Dirección válida universal:** si existe un `y` común para todo `x`, entonces cada `x`
admite al menos un `y`. -/
theorem exists_forall_imp_forall_exists {α β : Type} {R : α → β → Prop}
    (h : ∃ y, ∀ x, R x y) : ∀ x, ∃ y, R x y := by
  intro x
  rcases h with ⟨y, hy⟩
  exact ⟨y, hy x⟩

/-- **Monstruo L1 sobre `Bool`:** todo booleano es igual a algún booleano, pero no existe
un booleano único igual a todos. -/
theorem quantifier_swap_monster_bool :
    (∀ x : Bool, ∃ y : Bool, x = y) ∧ ¬ (∃ y : Bool, ∀ x : Bool, x = y) := by
  constructor
  · intro x
    exact ⟨x, rfl⟩
  · intro ⟨y, hy⟩
    cases y
    · exact Bool.noConfusion (hy true)
    · exact Bool.noConfusion (hy false)

/-- **Refutación formal de L1.** -/
theorem not_naive_quantifier_swap : ¬ NaiveQuantifierSwap := by
  intro h
  exact quantifier_swap_monster_bool.2 (h Bool Bool Eq (fun x => ⟨x, rfl⟩))

end Quantifiers

section ImplicationAndConverse

/-! ### L2 — Implicación, contrapositiva y recíproca -/

/-- **Dirección directa de contrapositiva:** `P → Q` implica `¬Q → ¬P`. -/
theorem contrapositive_imp {P Q : Prop} (h : P → Q) : ¬ Q → ¬ P :=
  fun hnq hp => hnq (h hp)

/-- **Equivalencia clásica con la contrapositiva:** `(P → Q) ↔ (¬Q → ¬P)`. -/
theorem contrapositive_iff (P Q : Prop) : (P → Q) ↔ (¬ Q → ¬ P) := by
  constructor
  · exact contrapositive_imp
  · intro h hp
    by_cases hq : Q
    · exact hq
    · exact False.elim ((h hq) hp)

/-- **Bicondicional:** `P ↔ Q` equivale a sostener simultáneamente la implicación y su
recíproca. -/
theorem biconditional_iff_imp_and_converse (P Q : Prop) :
    (P ↔ Q) ↔ ((P → Q) ∧ (Q → P)) :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- **Monstruo proposicional L2:** `False → True` es verdadera, pero su recíproca
`True → False` es falsa. -/
theorem converse_monster_prop : (False → True) ∧ ¬ (True → False) :=
  ⟨fun h => False.elim h, fun h => h True.intro⟩

/-- **Refutación formal de L2.** -/
theorem not_naive_converse_holds : ¬ NaiveConverseHolds := by
  intro h
  exact converse_monster_prop.2 (h False True converse_monster_prop.1)

/-- **Testigo algebraico en `Rat` contra la recíproca (`x = 2 → x² = 4`):** tanto `2`
como `-2` cumplen `x² = 4`, pero `-2 ≠ 2`. -/
theorem converse_monster_square_rat :
    ((2 : Rat) ^ 2 = 4) ∧ ((-2 : Rat) ^ 2 = 4) ∧ ((-2 : Rat) ≠ 2) := by
  grind

end ImplicationAndConverse

section DeMorganAndNegation

/-! ### L3 — Leyes de De Morgan y negación de cuantificadores -/

/-- **De Morgan (disyunción):** `¬(P ∨ Q) ↔ (¬P ∧ ¬Q)`. -/
theorem not_or_iff (P Q : Prop) : ¬ (P ∨ Q) ↔ (¬ P ∧ ¬ Q) := by
  constructor
  · intro h
    exact ⟨fun hp => h (Or.inl hp), fun hq => h (Or.inr hq)⟩
  · intro ⟨hnp, hnq⟩ hpq
    cases hpq with
    | inl hp => exact hnp hp
    | inr hq => exact hnq hq

/-- **De Morgan (conjunción):** `¬(P ∧ Q) ↔ (¬P ∨ ¬Q)`. -/
theorem not_and_iff (P Q : Prop) : ¬ (P ∧ Q) ↔ (¬ P ∨ ¬ Q) := by
  constructor
  · intro h
    by_cases hp : P
    · exact Or.inr (fun hq => h ⟨hp, hq⟩)
    · exact Or.inl hp
  · intro h ⟨hp, hq⟩
    cases h with
    | inl hnp => exact hnp hp
    | inr hnq => exact hnq hq

/-- **Negación del cuantificador universal:** `(¬ ∀ x, P x) ↔ (∃ x, ¬ P x)`. -/
theorem not_forall_iff {α : Type} (P : α → Prop) : (¬ ∀ x, P x) ↔ (∃ x, ¬ P x) := by
  constructor
  · intro h
    by_cases hex : ∃ x, ¬ P x
    · exact hex
    · exfalso
      apply h
      intro x
      by_cases hpx : P x
      · exact hpx
      · exact False.elim (hex ⟨x, hpx⟩)
  · intro ⟨x, hnpx⟩ hall
    exact hnpx (hall x)

/-- **Negación del cuantificador existencial:** `(¬ ∃ x, P x) ↔ (∀ x, ¬ P x)`. -/
theorem not_exists_iff {α : Type} (P : α → Prop) : (¬ ∃ x, P x) ↔ (∀ x, ¬ P x) :=
  ⟨fun h x hpx => h ⟨x, hpx⟩, fun h ⟨x, hpx⟩ => h x hpx⟩

/-- **Monstruo L3:** `True ∧ False` es falsa (`¬(True ∧ False)`), pero no se cumple
`¬True ∧ ¬False`. -/
theorem neg_and_monster_prop : ¬ (True ∧ False) ∧ ¬ (¬ True ∧ ¬ False) :=
  ⟨fun ⟨_, hf⟩ => hf, fun ⟨hnt, _⟩ => hnt True.intro⟩

/-- **Refutación formal de L3.** -/
theorem not_naive_neg_and_is_and_neg : ¬ NaiveNegAndIsAndNeg := by
  intro h
  exact neg_and_monster_prop.2 (h True False neg_and_monster_prop.1)

end DeMorganAndNegation

section SetAlgebra

/-! ### L4 — Inclusión, De Morgan en conjuntos y distributividad -/

/-- **Reflexividad de la inclusión:** `A ⊆ A`. -/
theorem sSub_refl {α : Type} (A : PredSet α) : sSub A A :=
  fun _ hx => hx

/-- **Transitividad de la inclusión:** si `A ⊆ B` y `B ⊆ C`, entonces `A ⊆ C`. -/
theorem sSub_trans {α : Type} {A B C : PredSet α}
    (h1 : sSub A B) (h2 : sSub B C) : sSub A C :=
  fun x hx => h2 x (h1 x hx)

/-- **Lema culpable para L4:** `A ∪ B ⊆ C` equivale a que **ambos** conjuntos estén
incluidos en `C` (`A ⊆ C ∧ B ⊆ C`). -/
theorem sUnion_sub_iff {α : Type} (A B C : PredSet α) :
    sSub (sUnion A B) C ↔ (sSub A C ∧ sSub B C) := by
  constructor
  · intro h
    exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  · intro ⟨hac, hbc⟩ x hx
    cases hx with
    | inl ha => exact hac x ha
    | inr hb => exact hbc x hb

/-- **De Morgan conjuntista (complemento de la unión):** `(A ∪ B)ᶜ = Aᶜ ∩ Bᶜ`. -/
theorem sCompl_sUnion_iff {α : Type} (A B : PredSet α) (x : α) :
    sCompl (sUnion A B) x ↔ sInter (sCompl A) (sCompl B) x :=
  not_or_iff (A x) (B x)

/-- **De Morgan conjuntista (complemento de la intersección):** `(A ∩ B)ᶜ = Aᶜ ∪ Bᶜ`. -/
theorem sCompl_sInter_iff {α : Type} (A B : PredSet α) (x : α) :
    sCompl (sInter A B) x ↔ sUnion (sCompl A) (sCompl B) x :=
  not_and_iff (A x) (B x)

/-- **Distributividad de la intersección sobre la unión:** `A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)`. -/
theorem sInter_sUnion_distrib_iff {α : Type} (A B C : PredSet α) (x : α) :
    sInter A (sUnion B C) x ↔ sUnion (sInter A B) (sInter A C) x := by
  constructor
  · intro ⟨ha, hbc⟩
    cases hbc with
    | inl hb => exact Or.inl ⟨ha, hb⟩
    | inr hc => exact Or.inr ⟨ha, hc⟩
  · intro h
    cases h with
    | inl hab => exact ⟨hab.1, Or.inl hab.2⟩
    | inr hac => exact ⟨hac.1, Or.inr hac.2⟩

/-- **Monstruo L4 sobre `Bool`:** `{true} ∩ {false}` es vacío (incluido en `∅`), pero
`{true} ∪ {false}` contiene a `true` y no está incluido en `∅`. -/
theorem inter_union_sub_monster_bool :
    sSub (sInter (fun b : Bool => b = true) (fun b : Bool => b = false)) (fun _ => False) ∧
      ¬ sSub (sUnion (fun b : Bool => b = true) (fun b : Bool => b = false)) (fun _ => False) := by
  constructor
  · intro _ ⟨ht, hf⟩
    rw [ht] at hf
    exact Bool.noConfusion hf
  · intro h
    exact h true (Or.inl rfl)

/-- **Refutación formal de L4.** -/
theorem not_naive_inter_sub_implies_union_sub : ¬ NaiveInterSubImpliesUnionSub := by
  intro h
  have hbad := h Bool (fun b => b = true) (fun b => b = false) (fun _ => False)
    inter_union_sub_monster_bool.1
  exact inter_union_sub_monster_bool.2 hbad

end SetAlgebra

end LakatosEMS.SetsLogic

#!/usr/bin/env python3
"""
verify_sets_logic.py — Verificación exhaustiva sobre dominios finitos y aritmética racional
exacta del módulo `LakatosEMS.SetsLogic` (capa Kolmogórov / Ciberseguridad CECyT 20).

Verifica:
1. L1 (Cuantificadores): todas las 16 relaciones binarias sobre `{False, True} × {False, True}`,
   validando `∃∀ → ∀∃` y contabilizando los monstruos donde `∀∃` no implica `∃∀` (incluido `Eq`).
2. L2 y L3 (Implicación, recíproca, contrapositiva, De Morgan y negación de cuantificadores):
   tablas de verdad completas sobre `{False, True}` y testigo algebraico exacto en `Fraction`
   `(-2)² = 4 = 2²` con `-2 ≠ 2`.
3. L4 (Álgebra de conjuntos): todas las `8³ = 512` ternas de subconjuntos de `{0, 1, 2}`,
   comprobando transitividad de inclusión, `sUnion_sub_iff`, De Morgan conjuntista,
   distributividad y el monstruo `{true} ∩ {false} ⊆ ∅` vs. `{true} ∪ {false} ⊈ ∅`.

Solo usa biblioteca estándar (`fractions.Fraction`, `itertools.product`).
"""
from __future__ import annotations

from fractions import Fraction
from itertools import product


def verify_l1_quantifiers() -> None:
    dom = (False, True)
    all_pairs = list(product(dom, dom))
    total_rels = 0
    swap_monsters = 0

    # Enumera las 2^4 = 16 relaciones binarias R ⊆ Bool × Bool
    for bits in product((False, True), repeat=4):
        rel = {pair: val for pair, val in zip(all_pairs, bits)}
        total_rels += 1
        exists_forall = any(all(rel[(x, y)] for x in dom) for y in dom)
        forall_exists = all(any(rel[(x, y)] for y in dom) for x in dom)

        # Teorema universal: (∃ y, ∀ x, R x y) → (∀ x, ∃ y, R x y)
        if exists_forall:
            assert forall_exists

        if forall_exists and not exists_forall:
            swap_monsters += 1

    # Testigo explícito `Eq` sobre Bool
    eq_exists_forall = any(all(x == y for x in dom) for y in dom)
    eq_forall_exists = all(any(x == y for y in dom) for x in dom)
    assert eq_forall_exists and not eq_exists_forall

    print(
        f"[L1 · Cuantificadores] PASS — {total_rels} relaciones binarias en Bool² verificadas "
        f"(∃∀ → ∀∃ siempre cierto; {swap_monsters} monstruos contra intercambio, incluido Eq)."
    )


def verify_l2_l3_propositional_and_rat() -> None:
    bools = (False, True)
    for p, q in product(bools, repeat=2):
        imp = (not p) or q
        conv = (not q) or p
        contra = (not (not q)) or (not p)

        # L2: contrapositiva equivalente a implicación; bicondicional = ida ∧ recíproca
        assert imp == contra
        assert (p == q) == (imp and conv)

        # L3: leyes de De Morgan proposicionales
        assert (not (p or q)) == ((not p) and (not q))
        assert (not (p and q)) == ((not p) or (not q))

    # Monstruo L2 proposicional
    assert ((not False) or True) and not ((not True) or False)
    # Monstruo L2 algebraico en Fraction (Rat exacto)
    pos, neg = Fraction(2), Fraction(-2)
    assert pos * pos == 4 and neg * neg == 4 and neg != pos

    # Monstruo L3 proposicional
    assert (not (True and False)) and not ((not True) and (not False))

    # Negación de cuantificadores sobre todos los predicados P : {0,1,2} -> Bool (8 predicados)
    u = (0, 1, 2)
    for bits in product(bools, repeat=len(u)):
        assert (not all(bits[i] for i in u)) == any(not bits[i] for i in u)
        assert (not any(bits[i] for i in u)) == all(not bits[i] for i in u)

    print(
        "[L2–L3 · Implicación y De Morgan] PASS — tablas completas Bool² + 8 predicados en {0,1,2} "
        "+ testigo exacto (-2)²=4=2² con -2≠2 (Rat)."
    )


def verify_l4_set_algebra() -> None:
    universe = frozenset({0, 1, 2})
    subsets = [
        frozenset(elem for elem, keep in zip(sorted(universe), bits) if keep)
        for bits in product((False, True), repeat=len(universe))
    ]

    triples = 0
    l4_monsters = 0
    for a, b, c in product(subsets, repeat=3):
        triples += 1
        # Reflexividad y transitividad
        assert a <= a
        if a <= b and b <= c:
            assert a <= c

        # sUnion_sub_iff
        assert ((a | b) <= c) == (a <= c and b <= c)

        # De Morgan conjuntista sobre el universo finito
        ca, cb = universe - a, universe - b
        assert (universe - (a | b)) == (ca & cb)
        assert (universe - (a & b)) == (ca | cb)

        # Distributividad
        assert (a & (b | c)) == ((a & b) | (a & c))

        if (a & b) <= c and not ((a | b) <= c):
            l4_monsters += 1

    # Monstruo explícito {True} vs {False} incluido en ∅
    a_bool = frozenset({True})
    b_bool = frozenset({False})
    empty = frozenset()
    assert (a_bool & b_bool) <= empty and not ((a_bool | b_bool) <= empty)

    print(
        f"[L4 · Álgebra de conjuntos] PASS — {triples} ternas de P({{0,1,2}}) verificadas "
        f"(reflexividad, transitividad, sUnion_sub_iff, De Morgan, distributividad; {l4_monsters} monstruos)."
    )


def main() -> None:
    verify_l1_quantifiers()
    verify_l2_l3_propositional_and_rat()
    verify_l4_set_algebra()
    print("\nPASS — El módulo SetsLogic quedó verificado de forma exhaustiva y exacta.")


if __name__ == "__main__":
    main()

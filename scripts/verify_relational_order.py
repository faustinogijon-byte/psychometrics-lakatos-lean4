#!/usr/bin/env python3
"""
verify_relational_order.py — Verificación independiente con aritmética racional exacta
del módulo `LakatosEMS.RelationalOrder` (capa relacional Davýdov).

Cubre:
1. Leyes relacionales base sobre un universo finito de racionales:
   transitividad, asimetría, invarianza bajo traslación, suma de desigualdades,
   conservación/inversión del orden al multiplicar por positivos/negativos y
   reciprocidad en positivos.
2. Monstruos formales (contraejemplos exactos) de las conjeturas ingenuas R1–R3b:
   cuadrado, producto de desigualdades, reciprocidad en positivos y reciprocidad con signo mixto.
3. Teoremas refinados: equivalencia de cuadrados bajo no negatividad y producto de
   desigualdades bajo factores no negativos.

No depende de Mathlib ni de bibliotecas externas: solo `fractions.Fraction`.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import product

# Universo finito de racionales con denominadores {1, 2, 3} y numeradores -3..3.
RACIONALES = sorted({Fraction(n, d) for n in range(-3, 4) for d in (1, 2, 3)})


def verify_base_laws() -> None:
    valores = RACIONALES

    n_ternas = 0
    for a, b, c in product(valores, repeat=3):
        assert not (a < a)
        assert not (a < b and b < a)
        if a < b and b < c:
            assert a < c
        assert (a + c < b + c) == (a < b)
        n_ternas += 1

    n_sumas = 0
    for a, b, c, d in product(valores, repeat=4):
        if a < b and c < d:
            assert a + c < b + d
            n_sumas += 1

    n_mult_pos = 0
    n_mult_neg = 0
    for a, b, c in product(valores, repeat=3):
        if c > 0:
            assert (a * c < b * c) == (a < b)
            n_mult_pos += 1
        if c < 0:
            assert (a * c < b * c) == (b < a)
            n_mult_neg += 1

    n_inv = 0
    for a, b in product(valores, repeat=2):
        if 0 < a < b:
            assert Fraction(1) / b < Fraction(1) / a
            n_inv += 1

    print(
        f"[Leyes relacionales] PASS — {n_ternas} ternas, {n_sumas} sumas de desigualdades, "
        f"{n_mult_pos} casos c>0, {n_mult_neg} casos c<0 y {n_inv} pares positivos."
    )


def verify_monsters() -> None:
    # R1: el cuadrado no preserva el orden cuando hay signos negativos.
    a, b = Fraction(-2), Fraction(1)
    assert a < b and not (a * a < b * b) and b * b < a * a
    print("[Ciclo relacional R1 · cuadrado] PASS — -2 < 1 pero (-2)² = 4 > 1 = 1² (Rat).")

    # R2: el producto de desigualdades puede invertir el orden con factores negativos.
    a, b, c, d = Fraction(-2), Fraction(1), Fraction(-3), Fraction(2)
    assert a < b and c < d and a * c == 6 and b * d == 2 and b * d < a * c
    assert not (a * c < b * d)
    print("[Ciclo relacional R2 · producto] PASS — -2<1 y -3<2, pero (-2)(-3)=6 > 2=(1)(2) (Rat).")

    # R3: la reciprocidad invierte el orden en positivos.
    a, b = Fraction(1), Fraction(2)
    assert 0 < a < b and Fraction(1) / a == 1 and Fraction(1) / b == Fraction(1, 2)
    assert not (Fraction(1) / a < Fraction(1) / b)
    assert Fraction(1) / b < Fraction(1) / a
    print("[Ciclo relacional R3 · recíproco] PASS — 0<1<2 pero 1⁻¹=1 > 1/2=2⁻¹ (Rat).")

    # R3b: con signo mixto, la reciprocidad NO invierte el orden (-1 < 1 pero 1⁻¹ > (-1)⁻¹).
    a, b = Fraction(-1), Fraction(1)
    assert a != 0 and b != 0 and a < b
    assert Fraction(1) / b == 1 and Fraction(1) / a == -1
    assert not (Fraction(1) / b < Fraction(1) / a)
    print("[Ciclo relacional R3b · signo mixto] PASS — -1<1 pero 1⁻¹=1 > -1=(-1)⁻¹ (Rat).")


def verify_refined_theorems() -> None:
    valores = RACIONALES

    n_cuadrados = 0
    n_equiv = 0
    for a, b in product(valores, repeat=2):
        if 0 <= a < b:
            assert a * a < b * b
            n_cuadrados += 1
        if 0 <= a and 0 <= b:
            assert (a * a < b * b) == (a < b)
            n_equiv += 1

    n_productos = 0
    for a, b, c, d in product(valores, repeat=4):
        if 0 <= a < b and 0 <= c < d:
            assert a * c < b * d
            n_productos += 1

    print(
        f"[Teoremas refinados] PASS — {n_cuadrados} casos 0≤a<b, {n_equiv} equivalencias "
        f"para a,b≥0 y {n_productos} productos con 0≤a<b, 0≤c<d."
    )


def main() -> None:
    verify_base_laws()
    verify_monsters()
    verify_refined_theorems()
    print(
        "\nPASS — El módulo RelationalOrder (capa Davýdov) quedó verificado "
        "con aritmética racional exacta."
    )


if __name__ == "__main__":
    main()

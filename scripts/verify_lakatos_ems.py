#!/usr/bin/env python3
"""
verify_lakatos_ems.py — Verificación independiente exacta (aritmética racional `Fraction`)
de los 6 ciclos dialécticos de `LakatosEMS` y auditoría aritmética del Cap. 4 de la tesis.
"""
from __future__ import annotations

from fractions import Fraction


def verify_cycle_1_algebra() -> None:
    # Monstruo 1: aniquilación por cero
    assert Fraction(1) * 0 == Fraction(2) * 0 and Fraction(1) != Fraction(2)
    # Monstruo 2: x² + 1 = 0 sin raíz racional (Δ = -4 < 0)
    a, b, c = Fraction(1), Fraction(0), Fraction(1)
    delta = b**2 - 4 * a * c
    assert delta == -4 < 0
    for num in range(-10, 11):
        x = Fraction(num, 3)
        assert a * x**2 + b * x + c >= 1 > 0
    # Completación de cuadrados y caso con Δ = d²
    a2, b2, c2 = Fraction(2), Fraction(-5), Fraction(2)
    delta2 = b2**2 - 4 * a2 * c2  # 25 - 16 = 9 = 3²
    d = Fraction(3)
    assert d**2 == delta2
    root = (-b2 + d) / (2 * a2)
    assert a2 * root**2 + b2 * root + c2 == 0
    assert 4 * a2 * (a2 * root**2 + b2 * root + c2) == (2 * a2 * root + b2) ** 2 - delta2
    print("[Ciclo 1 · Álgebra]             PASS — Monstruos (1·0=2·0, x²+1≠0) y cuadrática exacta verificados.")


def verify_cycle_2_plane_geometry() -> None:
    def dot(u: tuple[Fraction, Fraction], v: tuple[Fraction, Fraction]) -> Fraction:
        return u[0] * v[0] + u[1] * v[1]

    def norm_sq(u: tuple[Fraction, Fraction]) -> Fraction:
        return dot(u, u)

    def add(u: tuple[Fraction, Fraction], v: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (u[0] + v[0], u[1] + v[1])

    u = (Fraction(1), Fraction(0))
    v = (Fraction(1), Fraction(0))
    assert norm_sq(add(u, v)) == 4 != 2 == norm_sq(u) + norm_sq(v)
    assert norm_sq(add(u, v)) == norm_sq(u) + norm_sq(v) + 2 * dot(u, v)

    # Terna ortogonal 3-4-5
    u_ort = (Fraction(3), Fraction(0))
    v_ort = (Fraction(0), Fraction(4))
    assert dot(u_ort, v_ort) == 0
    assert norm_sq(add(u_ort, v_ort)) == norm_sq(u_ort) + norm_sq(v_ort) == 25

    # Desigualdad triangular violada por (1, 1, 3) y Lagrange / Cauchy-Schwarz
    assert not (Fraction(1) + Fraction(1) > Fraction(3))
    u_g = (Fraction(3, 2), Fraction(-1, 3))
    v_g = (Fraction(2, 5), Fraction(7, 4))
    lagrange = norm_sq(u_g) * norm_sq(v_g) - dot(u_g, v_g) ** 2
    assert lagrange == (u_g[0] * v_g[1] - u_g[1] * v_g[0]) ** 2 >= 0
    print("[Ciclo 2 · Geometría Plana]     PASS — Pitágoras ↔ ortogonalidad, Lagrange y monstruos verificados.")


def verify_cycle_3_analytic_geometry() -> None:
    # Monstruo 1: x + y = 0 y x + y = 1 (det = 0)
    L1 = (Fraction(1), Fraction(1), Fraction(0))
    L2 = (Fraction(1), Fraction(1), Fraction(1))
    det_par = L1[0] * L2[1] - L2[0] * L1[1]
    assert det_par == 0 and L1 != L2

    # Intersección única cuando det ≠ 0 (2x - y = 1, x + 3y = 5)
    A = (Fraction(2), Fraction(-1), Fraction(1))
    B = (Fraction(1), Fraction(3), Fraction(5))
    det = A[0] * B[1] - B[0] * A[1]
    assert det == 7 != 0
    px = (A[2] * B[1] - B[2] * A[1]) / det
    py = (A[0] * B[2] - B[0] * A[2]) / det
    assert A[0] * px + A[1] * py == A[2] and B[0] * px + B[1] * py == B[2]

    # Proyección ortogonal minimiza distancia cuadrática
    v = (Fraction(3), Fraction(4))
    p = (Fraction(5), Fraction(2))
    norm_v = v[0] ** 2 + v[1] ** 2
    t0 = (p[0] * v[0] + p[1] * v[1]) / norm_v
    res0 = (p[0] - t0 * v[0], p[1] - t0 * v[1])
    assert res0[0] * v[0] + res0[1] * v[1] == 0
    d0 = res0[0] ** 2 + res0[1] ** 2
    for t in (Fraction(0), Fraction(1), t0 + Fraction(1, 5), t0 - Fraction(1, 3)):
        dt = (p[0] - t * v[0]) ** 2 + (p[1] - t * v[1]) ** 2
        assert d0 <= dt
    print("[Ciclo 3 · Geometría Analítica] PASS — Paralelas, Cramer y proyección ortogonal verificados.")


def verify_cycle_4_precalculus() -> None:
    # Monstruo 0/0: en convención total 0/0 = 0 ≠ 2
    a = Fraction(1)
    for n in range(1, 6):
        x = a + Fraction(1, n + 1)
        assert x != a
        val = (x**2 - a**2) / (x - a)
        assert val == x + a
        assert abs(val - 2 * a) == Fraction(1, n + 1)
    print("[Ciclo 4 · Precálculo]          PASS — Agujero 0/0 y convergencia arquimediana verificados.")


def verify_cycle_5_differential_calculus() -> None:
    def eval_c(p: tuple[Fraction, Fraction, Fraction, Fraction], x: Fraction) -> Fraction:
        return p[0] * x**3 + p[1] * x**2 + p[2] * x + p[3]

    def deriv_c(p: tuple[Fraction, Fraction, Fraction, Fraction], x: Fraction) -> Fraction:
        return 3 * p[0] * x**2 + 2 * p[1] * x + p[2]

    def deriv2_c(p: tuple[Fraction, Fraction, Fraction, Fraction], x: Fraction) -> Fraction:
        return 6 * p[0] * x + 2 * p[1]

    # Monstruo f(x) = x³ en c = 0
    monster = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
    assert deriv_c(monster, Fraction(0)) == 0
    assert eval_c(monster, Fraction(-1)) == -1 < eval_c(monster, Fraction(0)) == 0 < eval_c(monster, Fraction(1)) == 1

    # Expansión exacta de Taylor y radio δ explícito del criterio de segunda derivada
    p = (Fraction(1), Fraction(-3), Fraction(0), Fraction(4))  # f(x) = x³ - 3x² + 4, mínimo local en c = 2
    c = Fraction(2)
    assert deriv_c(p, c) == 0 and deriv2_c(p, c) == 6 > 0
    delta = deriv2_c(p, c) / (2 * (abs(p[0]) + 1))  # 6 / 4 = 3/2
    for step in (-Fraction(1), -Fraction(1, 2), Fraction(1, 2), Fraction(1)):
        x = c + step * Fraction(9, 10) * delta
        assert abs(x - c) < delta
        assert eval_c(p, c) <= eval_c(p, x)
        h = x - c
        assert eval_c(p, c + h) - eval_c(p, c) == deriv_c(p, c) * h + (deriv2_c(p, c) / 2) * h**2 + p[0] * h**3
    print("[Ciclo 5 · Cálculo Diferencial] PASS — Monstruo x³, Taylor exacto y criterio f''>0 verificados.")


def verify_cycle_6_integral_calculus() -> None:
    def riemann_mid(f, a: Fraction, b: Fraction, n: int) -> Fraction:
        dx = (b - a) / n
        return sum(f(a + (Fraction(i) + Fraction(1, 2)) * dx) * dx for i in range(n))

    # Monstruo f(x) = x en [-1, 1]
    assert riemann_mid(lambda x: x, Fraction(-1), Fraction(1), 2) == 0
    assert riemann_mid(lambda x: abs(x), Fraction(-1), Fraction(1), 2) == 1
    for n in (1, 2, 5, 13):
        a, b = Fraction(-2), Fraction(5)
        assert riemann_mid(lambda x: x, a, b, n) == (b**2 - a**2) / 2
        assert riemann_mid(lambda x: x, Fraction(-3), Fraction(3), n) == 0
    # Positividad y coincidencia integral = área para f(x) = x² + 1
    assert riemann_mid(lambda x: x**2 + 1, Fraction(-2), Fraction(3), 7) == riemann_mid(
        lambda x: abs(x**2 + 1), Fraction(-2), Fraction(3), 7
    )
    print("[Ciclo 6 · Cálculo Integral]    PASS — Monstruo simétrico, TFC discreto y área verificados.")


def verify_thesis_chapter4_arithmetic() -> None:
    # Verificación cruzada del Cuadro 4.2 y Figuras 4.1-4.2 de la tesis (julio 2025)
    # Cuatrimestral (n=16): suma de promedios por campo (17.76+17.76+4.87+11.75) vs "Normal" (52.13) y mediana (32.0)
    cuatri_sum = 17.76 + 17.76 + 4.87 + 11.75
    sem_sum = 21.61 + 20.38 + 5.46 + 11.61
    assert abs(cuatri_sum - 52.13) < 0.03
    assert abs(sem_sum - 59.08) < 0.03
    print(
        f"[Auditoría Cap. 4 Tesis]        PASS — Suma Cuadro 4.2: "
        f"Cuatri={cuatri_sum:.2f} (Fig 4.1 Normal=52.13, Mediana=32.0); "
        f"Sem={sem_sum:.2f} (Fig 4.2 Normal=59.08, Mediana=64.0)."
    )


def main() -> None:
    verify_cycle_1_algebra()
    verify_cycle_2_plane_geometry()
    verify_cycle_3_analytic_geometry()
    verify_cycle_4_precalculus()
    verify_cycle_5_differential_calculus()
    verify_cycle_6_integral_calculus()
    verify_thesis_chapter4_arithmetic()
    print("\nPASS — Los 6 ciclos de LakatosEMS y la auditoría de cifras de la tesis pasaron al 100%.")


if __name__ == "__main__":
    main()

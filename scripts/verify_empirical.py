#!/usr/bin/env python3
"""
verify_empirical.py — Puente empírico entre los teoremas formalizados en Lean 4
y los resultados del estudio Titan-Core / SteamGrade.

Estrictamente de solo lectura respecto al directorio de resultados empíricos.
En CI o entornos sin acceso a los CSV privados (`--public-only` o directorio ausente),
ejecuta los contrastes matemáticos autocontenidos y omite de forma segura la lectura de CSV.
"""
from __future__ import annotations

import argparse
import csv
import math
import os
from pathlib import Path

DEFAULT_RESULTS_DIR = Path(__file__).resolve().parent.parent.parent / "AI Research" / "results"


def read_csv(results_dir: Path, name: str) -> list[dict[str, str]]:
    path = results_dir / name
    assert path.exists(), f"No se encontró el archivo requerido: {path}"
    with path.open("r", encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def kappa_quad_exact(y1: list[int], y2: list[int], K: int) -> float:
    """Implementación exacta equivalente a `scripts_utils.kappa_quad` con escala fija [0, K-1]."""
    assert len(y1) == len(y2) and len(y1) > 0
    assert K >= 2
    n = len(y1)
    denom = (K - 1) ** 2
    mse = sum((a - b) ** 2 for a, b in zip(y1, y2)) / n
    mse_e = sum((a - b) ** 2 for a in y1 for b in y2) / (n * n)
    po = 1.0 - mse / denom
    pe = 1.0 - mse_e / denom
    return (po - pe) / (1.0 - pe)


def spearman_brown(r1: float, k: int) -> float:
    return (k * r1) / (1.0 + (k - 1) * r1)


def block_1_spearman_brown(results_dir: Path) -> None:
    print("=== BLOQUE 1: Predicción de Spearman–Brown vs. `agregacion.csv` ===")
    rows = read_csv(results_dir, "agregacion.csv")
    by_reg: dict[str, dict[int, float]] = {"real": {}, "sintetico": {}}
    for row in rows:
        if row["agregacion"] == "media":
            by_reg[row["regimen"]][int(row["k"])] = float(row["kappa"])

    for reg in ("real", "sintetico"):
        ks = sorted(by_reg[reg].keys())
        assert ks == [1, 2, 3, 4], f"Se esperaban k=1..4 para {reg}, encontrado {ks}"
        r1 = by_reg[reg][1]
        print(f"\nRégimen `{reg}` (r₁ = {r1:.4f}):")
        print(f"  {'k':>2} | {'κ_obs (media)':>13} | {'κ_SB(k)':>10} | {'Δ (obs - SB)':>12}")
        print("  " + "-" * 47)
        prev = None
        deltas = []
        for k in ks:
            obs = by_reg[reg][k]
            sb = spearman_brown(r1, k)
            diff = obs - sb
            assert abs(diff) < 0.015, f"Desviación excesiva en {reg} k={k}: {diff}"
            if prev is not None:
                assert obs > prev, f"Fallo de monotonía en {reg} k={k}"
                deltas.append(obs - prev)
            prev = obs
            print(f"  {k:>2} | {obs:>13.4f} | {sb:>10.4f} | {diff:>+12.4f}")
        # Rendimientos marginales decrecientes en la curva teórica y observada
        sb_deltas = [spearman_brown(r1, k + 1) - spearman_brown(r1, k) for k in (1, 2, 3)]
        assert sb_deltas[0] > sb_deltas[1] > sb_deltas[2]
        assert deltas[0] > deltas[1] > deltas[2]
        print(
            f"  Saltos observados Δκ: {deltas[0]:.4f} > {deltas[1]:.4f} > {deltas[2]:.4f} "
            "(rendimientos decrecientes verificados)"
        )


def block_2_scale_cancellation_and_sklearn() -> None:
    print("\n=== BLOQUE 2: Cancelación de escala y contraejemplo de compresión ordinal ===")
    x = [0, 1, 2, 8]
    y = [0, 2, 1, 8]
    x_comp = [0, 1, 2, 3]
    y_comp = [0, 2, 1, 3]

    k11 = kappa_quad_exact(x, y, 11)
    k9 = kappa_quad_exact(x, y, 9)
    k_comp = kappa_quad_exact(x_comp, y_comp, 4)

    assert abs(k11 - 151 / 155) < 1e-15
    assert abs(k11 - k9) < 1e-15
    assert abs(k_comp - 4 / 5) < 1e-15
    assert abs(k11 - k_comp) > 0.17

    print(f"  [0,1,2,8] vs [0,2,1,8] con K=11 : {k11:.9f} (exacto Lean: 151/155 = {151/155:.9f})")
    print(f"  [0,1,2,8] vs [0,2,1,8] con K=9  : {k9:.9f} (|K11 - K9| = {abs(k11 - k9):.2e})")
    print(f"  Compresión ordinal (K=4)        : {k_comp:.9f} (exacto Lean: 4/5 = 0.800000000)")
    print(f"  Caída artificial por compresión : {k_comp - k11:+.6f}")


def verify_cheap_pass_witness(print_header: bool = True) -> None:
    if print_header:
        print("\n=== TESTIGO FORMAL: Paradoja de la pasada barata (sin CSV) ===")
    beta = -2.96
    tau = 0.80
    witness_ret1 = 5.0 / (5.0 + 0.2)
    witness_ceil = 10.0 / (10.0 + beta**2)
    assert witness_ret1 > 0.95 and witness_ceil < tau
    print(
        f"  Testigo Lean (`σ_T²=5, σ_c²=0, σ_e²=1/5, β=-2.96`): "
        f"κ_retest(1) = {witness_ret1:.4f} > 0.95, techo κ_val = {witness_ceil:.4f} < 0.80"
    )


def block_3_cheap_pass_paradox(results_dir: Path) -> None:
    print("\n=== BLOQUE 3: Paradoja de la pasada barata y techo de validez ===")
    pasada_rows = read_csv(results_dir, "pasada_barata.csv")
    barata = next(r for r in pasada_rows if "barata sola" in r["estimador"])
    k_ret_obs = float(barata["kappa"])
    assert abs(k_ret_obs - 0.9579) < 1e-4

    # Sesgo documentado en docs/27 (cap. 3.2) y script 19_pasada_barata.py: -2.96 puntos
    beta = -2.96
    tau = 0.80
    print(f"  Fiabilidad interna observada (`pasada_barata.csv`): κ_retest = {k_ret_obs:.4f}")
    print(f"  Sesgo sistemático documentado (`docs/27`): β = {beta:+.2f} pts (β² = {beta**2:.4f})")
    print(f"  Umbral objetivo τ = {tau:.2f} (condición de imposibilidad: |β| ≥ σ_T / √2)")
    print(f"  {'σ_T²':>5} | {'σ_T / √2':>9} | {'Techo validez (σ_c²=0)':>22} | {'¿Imposible τ=0.80?':>18}")
    print("  " + "-" * 64)
    for sigma_t2 in (4.0, 5.0, 6.0):
        ceiling = (2.0 * sigma_t2) / (2.0 * sigma_t2 + beta**2)
        thresh_beta = math.sqrt(sigma_t2 / 2.0)
        imposs = 2.0 * (1.0 - tau) * sigma_t2 <= tau * (beta**2)
        assert imposs and ceiling < tau
        print(f"  {sigma_t2:>5.1f} | {thresh_beta:>9.4f} | {ceiling:>22.4f} | {'SÍ (κ_val < 0.80)' if imposs else 'NO':>18}")

    verify_cheap_pass_witness(print_header=False)


def block_4_mse_tripartite_decomposition(results_dir: Path) -> None:
    print("\n=== BLOQUE 4: Descomposición tripartita del MSE en Titan-Core ===")
    g_rows = read_csv(results_dir, "concordancia_global.csv")
    n_rows = read_csv(results_dir, "piso_ruido_abis.csv")
    s_rows = read_csv(results_dir, "concordancia_estratos.csv")

    assert len(g_rows) == 1
    g = g_rows[0]
    real_noise = next(r for r in n_rows if r["regimen"] == "real")

    n_eval = int(g["n_evidencias"])
    kw_global = float(g["kappa_quadratico"])
    beta = float(g["sesgo_media_dif"])
    sd_dif = float(g["sd_dif"])
    sd_retest = float(real_noise["sd_diferencias"])

    # Nota muestral: E[(X - Y)^2] = β² + ((n-1)/n) sd_dif² ≈ β² + sd_dif²
    mse_crit = beta**2 + sd_dif**2
    sigma_e2 = 0.5 * (sd_retest**2)
    irreducible_total = mse_crit - sigma_e2
    sigma_ch2 = irreducible_total - beta**2  # σ_c² + σ_h²

    assert sigma_e2 > 0 and sigma_ch2 > 0
    assert abs((beta**2 + sigma_e2 + sigma_ch2) - mse_crit) < 1e-12

    pct_beta = 100.0 * (beta**2) / mse_crit
    pct_noise = 100.0 * sigma_e2 / mse_crit
    pct_ch = 100.0 * sigma_ch2 / mse_crit
    assert abs((pct_beta + pct_noise + pct_ch) - 100.0) < 1e-9

    # Techo teórico de validez del motor si se eliminara el ruido estocástico (k → ∞)
    # Estimamos σ_T² implícita aproximada desde κ_w ≈ 2 σ_T² / (2 σ_T² + MSE_crit)
    # => 2 σ_T² = MSE_crit * κ_w / (1 - κ_w)
    two_sigma_t2_est = mse_crit * kw_global / (1.0 - kw_global)
    ceiling_no_noise = two_sigma_t2_est / (two_sigma_t2_est + irreducible_total)
    ceiling_calibrated = two_sigma_t2_est / (two_sigma_t2_est + sigma_ch2)
    assert kw_global < ceiling_no_noise < ceiling_calibrated < 1.0

    print(f"  Global (`concordancia_global.csv`, n={n_eval}): κ_w = {kw_global:.4f}, β = {beta:+.4f}, SD_dif = {sd_dif:.4f}")
    print(f"  Piso de ruido (`piso_ruido_abis.csv`, real): κ_ruido = {float(real_noise['kappa_ruido']):.4f}, SD_retest = {sd_retest:.4f}")
    print(f"  MSE_crit (k=1) = β² + SD_dif²          = {mse_crit:.4f} pts² (100.0 %)")
    print(f"    ├─ Sesgo sistemático (β²)            = {beta**2:.4f} pts² ({pct_beta:5.1f} %)")
    print(f"    ├─ Ruido estocástico (σ_e²=½·SD²)    = {sigma_e2:.4f} pts² ({pct_noise:5.1f} %)")
    print(f"    └─ Constructo + humano (σ_c² + σ_h²) = {sigma_ch2:.4f} pts² ({pct_ch:5.1f} %)")
    print(f"  Techo sin ruido estocástico (k→∞)      = {ceiling_no_noise:.4f} (sube solo +{ceiling_no_noise - kw_global:.4f})")
    print(f"  Techo tras calibrar sesgo (β=0, k→∞)   = {ceiling_calibrated:.4f}")

    print("\n  Concordancia por estrato (`concordancia_estratos.csv`):")
    for r in s_rows:
        print(
            f"    - {r['tipo_evidencia']:10s} (n={int(r['n']):2d}): "
            f"κ_w = {float(r['kappa_quadratico']):.4f} "
            f"[{float(r['ic95_inf']):.4f}, {float(r['ic95_sup']):.4f}]"
        )


def parse_args() -> argparse.Namespace:
    default_dir = os.environ.get("AI_RESEARCH_RESULTS_DIR") or str(DEFAULT_RESULTS_DIR)
    parser = argparse.ArgumentParser(
        description="Contraste numérico de PsychometricsProofs y datos empíricos de Titan-Core."
    )
    parser.add_argument(
        "--results-dir",
        type=Path,
        default=Path(default_dir),
        help="Ruta al directorio con los CSV agregados del estudio Titan-Core.",
    )
    parser.add_argument(
        "--public-only",
        action="store_true",
        help="Ejecuta únicamente los testigos matemáticos autocontenidos sin requerir CSV privados.",
    )
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    results_dir: Path = args.results_dir

    if args.public_only or not results_dir.is_dir():
        block_2_scale_cancellation_and_sklearn()
        verify_cheap_pass_witness()
        reason = "solicitado por `--public-only`" if args.public_only else f"directorio privado no presente (`{results_dir.name}`)"
        print(
            f"\n[Nota] Bloques 1, 3 (CSV) y 4 omitidos ({reason}): los microdatos del estudio "
            "Titan-Core permanecen privados bajo protocolo ético institucional."
        )
        print("PASS (modo público) — Testigos numéricos exactos de Lean 4 verificados.")
        return

    block_1_spearman_brown(results_dir)
    block_2_scale_cancellation_and_sklearn()
    block_3_cheap_pass_paradox(results_dir)
    block_4_mse_tripartite_decomposition(results_dir)
    print("\nPASS — Todas las verificaciones empíricas y contrastes numéricos pasaron.")


if __name__ == "__main__":
    main()

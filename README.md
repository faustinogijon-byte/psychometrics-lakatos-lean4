# Proofs — Suite Formal de Psicometría (`PsychometricsProofs`) y Heurística de Lakatos en EMS (`LakatosEMS`)

[![Lean 4 & Verification CI](https://github.com/faustinogijon-byte/psychometrics-lakatos-lean4/actions/workflows/ci.yml/badge.svg)](https://github.com/faustinogijon-byte/psychometrics-lakatos-lean4/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24634790.svg)](https://doi.org/10.5281/zenodo.24634790)
![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-blue)
![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)

> **DOI (Zenodo):** Versión **`v0.2.0`** archivada en [Zenodo](https://zenodo.org/records/25206018) — DOI de versión `v0.2.0`: [`10.5281/zenodo.25206018`](https://zenodo.org/records/25206018) · Concept DOI (todas las versiones): [`10.5281/zenodo.24634790`](https://doi.org/10.5281/zenodo.24634790).
>
> **Estado `v0.2.0` (14 dic 2026):** incorpora `RelationalOrder` (**19 teoremas**), `SetsLogic` (**23 teoremas**) y el micro-oráculo abierto `ptr_ems_oracle.py` (**137 teoremas** auditados en total). El Concept DOI ([`10.5281/zenodo.24634790`](https://doi.org/10.5281/zenodo.24634790)) agrupa todas las versiones; la instantánea previa `v0.1.0` (95 teoremas) permanece archivada en [`10.5281/zenodo.24634791`](https://doi.org/10.5281/zenodo.24634791).

Repositorio autocontenido en **Lean 4.36.0 puro** (sin Mathlib, cero `sorry`, cero axiomas propios) compuesto por dos bibliotecas formalmente verificadas y enlazadas con la investigación docente y psicométrica del **Mtro. Faustino Gijón Hernández** (CECyT 20 «Natalia Serdán Alatriste» — IPN / SteamGrade):

1. **`PsychometricsProofs`**: fundamentos matemáticos de concordancia ($\kappa_w$ cuadrático, CCC de Lin), agregación multi-corrida (Spearman–Brown), separación fiabilidad vs. validez, Teorema de Imposibilidad y descomposición del piso de ruido para **Titan-Core / SteamGrade** (estudio empírico privado vinculado bajo protocolo ético institucional).
2. **`LakatosEMS`**: continuidad formal de la tesis de maestría (*Estilos de enseñanza y propuesta de intervención basada en la heurística de Lakatos para el aprendizaje de las matemáticas en EMS*, Anáhuac Oaxaca, julio 2025) mediante **6 ciclos dialécticos completos** (*Conjetura ingenua → Contraejemplo formal en `Rat` → Lema culpable → Teorema refinado*) mapeados al Cuadro 12.1, más el módulo relacional de la línea Davýdov (`RelationalOrder`) y el módulo de cuantificadores, implicación y conjuntos (`SetsLogic`).

## Estructura del proyecto

| Ruta | Descripción |
|---|---|
| [`lean-toolchain`](lean-toolchain) | Versión fijada del compilador (`leanprover/lean4:v4.36.0`). |
| [`lakefile.toml`](lakefile.toml) | Configuración Lake para `PsychometricsProofs` y `LakatosEMS` (cero dependencias externas). |
| [`LICENSE`](LICENSE) | Licencia abierta MIT. |
| [`CITATION.cff`](CITATION.cff) | Metadatos de citación académica (CFF 1.2.0). |
| [`.zenodo.json`](.zenodo.json) | Metadatos de depósito científico para emisión de DOI en Zenodo. |
| [`.github/workflows/ci.yml`](.github/workflows/ci.yml) | Integración continua: compilación Lean 4.36.0, auditoría de axiomas y scripts de verificación. |
| [`PsychometricsProofs.lean`](PsychometricsProofs.lean) | Exporta `FieldOrder`, `WeightedKappa`, `Aggregation`, `ReliabilityValidity`, `NoiseFloor`. |
| [`PsychometricsProofs/FieldOrder.lean`](PsychometricsProofs/FieldOrder.lean) | `OrderedField`, `ArchimedeanField`, instancia `Rat` y álgebra de sumas finitas `sumFin`. |
| [`PsychometricsProofs/WeightedKappa.lean`](PsychometricsProofs/WeightedKappa.lean) | Puente matricial `K × K` (`scripts_utils.py`), Cancelación de Escala, Lin CCC, cotas `[-1, 1]`, caso `pe = 1` y testigo `sklearn` en `Rat`. |
| [`PsychometricsProofs/Aggregation.lean`](PsychometricsProofs/Aggregation.lean) | Modelo de 3 componentes, Spearman–Brown, ceguera al sesgo `β`, rendimientos decrecientes, inflación por `σ_c²` y límite `k → ∞`. |
| [`PsychometricsProofs/ReliabilityValidity.lean`](PsychometricsProofs/ReliabilityValidity.lean) | Techo duro de validez, Teorema de Imposibilidad, calibración vs. `σ_c²`, atenuación humana y testigo «pasada barata» en `Rat`. |
| [`PsychometricsProofs/NoiseFloor.lean`](PsychometricsProofs/NoiseFloor.lean) | Descomposición tripartita de `MSE_crit` e identificación de `σ_e²` y `σ_c²`. |
| [`PsychometricsProofs/AxiomAudit.lean`](PsychometricsProofs/AxiomAudit.lean) | Auditoría `#print axioms` (41 teoremas). |
| [`LakatosEMS.lean`](LakatosEMS.lean) | Exporta `Common`, los 6 ciclos dialécticos lakatosianos, `RelationalOrder` y `SetsLogic`. |
| [`LakatosEMS/Common.lean`](LakatosEMS/Common.lean) | Valor absoluto `absF` (desigualdad triangular, multiplicatividad) y geometría vectorial `Vec2 F`. |
| [`LakatosEMS/Algebra.lean`](LakatosEMS/Algebra.lean) | Ciclo 1 (Álgebra): cancelación por cero, `x² + 1 ≠ 0`, completación de cuadrados y criterio exacto por discriminante. |
| [`LakatosEMS/PlaneGeometry.lean`](LakatosEMS/PlaneGeometry.lean) | Ciclo 2 (Geometría Plana): Pitágoras ↔ ortogonalidad, Lagrange, Cauchy–Schwarz y desigualdad triangular. |
| [`LakatosEMS/AnalyticGeometry.lean`](LakatosEMS/AnalyticGeometry.lean) | Ciclo 3 (Geometría Analítica): rectas paralelas, recta vertical, Cramer (`det2 ≠ 0`) y proyección ortogonal mínima. |
| [`LakatosEMS/Precalculus.lean`](LakatosEMS/Precalculus.lean) | Ciclo 4 (Precálculo): agujero `0/0`, límite `ε-δ` de `(x² - a²)/(x - a)` y convergencia discreta arquimediana. |
| [`LakatosEMS/DifferentialCalculus.lean`](LakatosEMS/DifferentialCalculus.lean) | Ciclo 5 (Cálculo Diferencial): monstruo `x³`, Taylor cúbico exacto, criterio de segunda derivada (`f'' > 0` / `f'' < 0`). |
| [`LakatosEMS/IntegralCalculus.lean`](LakatosEMS/IntegralCalculus.lean) | Ciclo 6 (Cálculo Integral): integral vs. área en `[-1, 1]`, TFC discreto telescópico, monotonicidad e integración exacta de `id`. |
| [`LakatosEMS/RelationalOrder.lean`](LakatosEMS/RelationalOrder.lean) | Capa relacional (Davýdov): transitividad, monotonía de suma/producto, reciprocidad y monstruos R1–R3b en `Rat`. |
| [`LakatosEMS/SetsLogic.lean`](LakatosEMS/SetsLogic.lean) | Capa lógica y conjuntos (Kolmogórov / CECyT 20): cuantificadores, contrapositiva, De Morgan y álgebra `PredSet` (23 teoremas). |
| [`LakatosEMS/AxiomAudit.lean`](LakatosEMS/AxiomAudit.lean) | Auditoría `#print axioms` (96 teoremas y contraejemplos). |
| [`scripts/audit_lean.py`](scripts/audit_lean.py) | Auditoría automática conjunta (0 `sorry`/`admit`/`axiom`, `lake build`, 137 teoremas). |
| [`scripts/verify_empirical.py`](scripts/verify_empirical.py) | Testigos numéricos exactos (`--public-only`) y contraste de solo lectura cuando están presentes los CSV privados (`--results-dir`). |
| [`scripts/verify_lakatos_ems.py`](scripts/verify_lakatos_ems.py) | Verificación racional exacta (`Fraction`) de los 6 ciclos `LakatosEMS` y auditoría aritmética del Cap. 4 de la tesis. |
| [`scripts/verify_relational_order.py`](scripts/verify_relational_order.py) | Verificación racional exacta de `RelationalOrder`: leyes de orden, monstruos R1–R3b y teoremas refinados. |
| [`scripts/verify_sets_logic.py`](scripts/verify_sets_logic.py) | Verificación exhaustiva en `Bool²`/`P({0,1,2})` y `Fraction` de `SetsLogic` (L1–L4). |
| [`scripts/ptr_ems_oracle.py`](scripts/ptr_ems_oracle.py) | Micro-oráculo determinista abierto (`Fraction`/`Rat`) y motor de reglas `HITL-1..HITL-4` para ítems `PTR-EMS`. |
| [`scripts/test_ptr_ems_oracle.py`](scripts/test_ptr_ems_oracle.py) | Suite automatizada de pruebas unitarias, anti-*gaming*, latencia y trazabilidad Lean 4 (16 pruebas). |
| [`docs/FUNDAMENTOS_MATEMATICOS.md`](docs/FUNDAMENTOS_MATEMATICOS.md) | Documento maestro de `PsychometricsProofs` (LAK 2027 / Red Repensar IPN). |
| [`docs/CONTINUIDAD_TESIS_LAKATOS_2_0.md`](docs/CONTINUIDAD_TESIS_LAKATOS_2_0.md) | Plan maestro «Heurística de Lakatos 2.0» para continuidad de la tesis de maestría hacia Scopus y doctorado. |
| [`docs/PUBLICACION_ZENODO.md`](docs/PUBLICACION_ZENODO.md) | Guía para vincular el repositorio con Zenodo y emitir el DOI citable. |
| [`docs/compilacion_auditoria.txt`](docs/compilacion_auditoria.txt) | Bitácora verificada de compilación, auditoría de axiomas y contrastes numéricos. |

## Reproducción y verificación integral

```bash
git clone https://github.com/faustinogijon-byte/psychometrics-lakatos-lean4.git
cd psychometrics-lakatos-lean4
export PATH="$HOME/.elan/bin:$PATH"

lake build
python3 scripts/audit_lean.py
python3 scripts/verify_lakatos_ems.py
python3 scripts/verify_relational_order.py
python3 scripts/verify_sets_logic.py
python3 scripts/test_ptr_ems_oracle.py
python3 scripts/verify_empirical.py --public-only
```

Si cuentas con el directorio local de resultados agregados privados de Titan-Core, puedes ejecutar la validación empírica completa con:

```bash
python3 scripts/verify_empirical.py --results-dir /ruta/al/directorio/results
```

## Estado de verificación

- **Compilación Lean 4 (`lake build`):** 35 trabajos, 18 archivos `.lean`, 0 errores, 0 advertencias.
- **Auditoría de axiomas (`audit_lean.py`):** **137/137 teoremas verificados** (`PsychometricsProofs`: 41, `LakatosEMS`: 96) con **0 `sorryAx`** y únicamente axiomas estándar `[Classical.choice, Quot.sound, propext]` (o ninguno).
- **Verificaciones numéricas, lógicas y empíricas:** `verify_empirical.py` (modo público y 4 bloques Titan-Core con CSV locales), `verify_lakatos_ems.py` (6 ciclos + auditoría Cap. 4 tesis), `verify_relational_order.py`, `verify_sets_logic.py` y `test_ptr_ems_oracle.py` (16/16 pruebas unitarias y anti-*gaming*) en estado `PASS`.

## Cómo citar

Si utilizas estas formalizaciones en Lean 4 o los scripts de verificación en tu investigación, puedes citar el repositorio mediante [`CITATION.cff`](CITATION.cff) o con la siguiente entrada BibTeX:

```bibtex
@software{gijon_hernandez_2026_psychometrics_lakatos,
  author       = {Gijón Hernández, Faustino},
  title        = {PsychometricsProofs \& LakatosEMS: Machine-Verified Lean 4 Foundations for AI-Grader Psychometrics and Lakatosian Mathematics Education},
  year         = {2026},
  version      = {0.2.0},
  institution  = {CECyT 20 «Natalia Serdán Alatriste», Instituto Politécnico Nacional (IPN)},
  doi          = {10.5281/zenodo.25206018},
  url          = {https://doi.org/10.5281/zenodo.25206018},
  license      = {MIT}
}
```

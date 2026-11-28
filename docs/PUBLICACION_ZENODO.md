# Publicación en Zenodo y Generación de DOI

> **Estado: Activo (DOI emitido el 28 de noviembre de 2026)**
> - **Registro en Zenodo:** https://zenodo.org/records/24634791
> - **DOI de versión (`v0.1.0`):** `10.5281/zenodo.24634791` (https://doi.org/10.5281/zenodo.24634791)
> - **Concept DOI (todas las versiones):** `10.5281/zenodo.24634790` (https://doi.org/10.5281/zenodo.24634790)

Este repositorio incluye [`CITATION.cff`](../CITATION.cff) y [`.zenodo.json`](../.zenodo.json) vinculados con Zenodo mediante GitHub para archivar automáticamente cada *release* y emitir su **DOI citable**.

> **Importante:** Zenodo **únicamente** acuña el DOI para los *releases* publicados **después** de activar el interruptor del repositorio en tu cuenta de Zenodo. Por ello, activa primero el interruptor en Zenodo y crea el *release* `v0.1.0` inmediatamente después.

## Pasos para generar el DOI

1. **Inicia sesión en Zenodo con GitHub:**
   Abre [https://zenodo.org/account/settings/github/](https://zenodo.org/account/settings/github/) e inicia sesión usando tu cuenta de GitHub (`faustinogijon-byte`).
2. **Activa el repositorio:**
   Localiza `faustinogijon-byte/psychometrics-lakatos-lean4` en la lista (si no aparece, haz clic en **Sync now**) y activa el interruptor (*ON*).
3. **Crea el primer *release* (`v0.1.0`) en GitHub:**
   Desde la terminal en la raíz del proyecto (o desde la interfaz web de GitHub en *Releases → Draft a new release*):
   ```bash
   gh release create v0.1.0 \
     --title "v0.1.0 — PsychometricsProofs (41 teoremas) & LakatosEMS (54 teoremas)" \
     --notes "Primera publicación formal en Lean 4.36.0 puro (sin Mathlib, 0 sorry, 95/95 teoremas auditados por axiomas)."
   ```
4. **Actualiza el DOI en el repositorio:**
   En cuanto Zenodo procese el *release*, mostrará el DOI asignado (y el *badge* Markdown `https://zenodo.org/badge/DOI/...`). Copia el DOI asignado y actualízalo en:
   - [`README.md`](../README.md) (reemplaza la nota de DOI pendiente por el *badge* oficial de Zenodo), y
   - [`CITATION.cff`](../CITATION.cff) (añade el campo `doi: "10.5281/zenodo.XXXXXXX"`).

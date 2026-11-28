# Fundamentos Matemáticos y Verificación Formal en Lean 4: Psicometría de Evaluadores Estocásticos (Titan-Core / SteamGrade)

**Autor:** Mtro. Faustino Gijón Hernández — CECyT 20 «Natalia Serdán Alatriste», Instituto Politécnico Nacional / SteamGrade  
**Fecha:** 27 de noviembre de 2026  
**Repositorio formal:** [`psychometrics-lakatos-lean4`](https://github.com/faustinogijon-byte/psychometrics-lakatos-lean4) (`PsychometricsProofs`)  
**Estudio empírico vinculado:** Titan-Core / SteamGrade (datos privados bajo protocolo ético institucional; LAK 2027 & 5.º Coloquio Red Repensar IPN)  
**Verificación formal:** Lean 4.36.0 puro (sin Mathlib, 0 `sorry`, 0 axiomas propios)

---

## 1. Propósito y Contexto Científico

En la investigación empírica sobre el motor **Titan-Core** (SteamGrade, basado en Google Gemini / Vertex AI) aplicada a evidencias escritas de Física en el CECyT 20 «Natalia Serdán Alatriste» del IPN, surgieron cuatro resultados críticos que gobiernan tanto el análisis estadístico como las decisiones de producto y gobernanza docente:

1. **Invarianza de escala del kappa ponderado cuadrático ($\kappa_w$):** La variación dinámica del rango $K = \max + 1$ frente a $K = 11$ fijo produce diferencia exactamente $0$ en la fórmula de Fleiss–Cohen, mientras que la compresión ordinal de `scikit-learn` (sin `labels`) sí distorsiona gravemente $\kappa_w$.
2. **Ley de agregación *test-retest*:** Al promediar $k$ corridas estocásticas independientes del motor, la concordancia interna crece exactamente conforme a la fórmula profética de Spearman–Brown, con rendimientos marginales estrictamente decrecientes.
3. **Separación irreductible entre fiabilidad y validez:** Lograr $\kappa_{\text{retest}} \ge 0.80$ (o incluso $> 0.95$, como en la «pasada barata») **no garantiza** validez frente al criterio docente ($\kappa_{\text{val}}$). Existe un techo duro de validez y un régimen de imposibilidad donde ningún $k$ alcanza el umbral $\tau$.
4. **Fundamento formal del *Human-in-the-Loop*:** Incluso eliminando por completo tanto el ruido estocástico ($k \to \infty$) como el sesgo aditivo ($\beta \mapsto 0$), el error sistemático de constructo ($\sigma_c^2$, dominante en evidencias conceptuales y prácticas) impide alcanzar validez perfecta.

Este documento formaliza y **demuestra con verificación por máquina en Lean 4** (kernel de Lean 4.36.0) toda la estructura matemática subyacente, con puente explícito hacia los scripts y CSV reales de `AI Research`.

---

## 2. Arquitectura y Auditoría Anti-*Specification Gaming*

Un riesgo conocido al formalizar ciencias aplicadas o psicometría con modelos de lenguaje es el *specification gaming*: demostrar teoremas triviales o desconectados del código real mediante definiciones artificiales o hipótesis vacuas. Para prevenirlo de raíz, esta suite aplica cuatro salvaguardas estructurales:

1. **Puente 1-a-1 con el código Python (`scripts_utils.py`):**
   - La función `kappa_quad(y1, y2, K)` de `AI Research/scripts/scripts_utils.py` calcula `o[a, b]`, las marginales `p1`, `p2`, `po = sum(w * o) / n` y `pe = sum(w * outer(p1, p2))`.
   - En `PsychometricsProofs/WeightedKappa.lean`, se definen exactamente `confMat`, `marginal`, `poMatrix`, `peMatrix` y `kappaMatrix` sobre `Fin K`, y se demuestra formalmente (`poMatrix_eq_po`, `peMatrix_eq_pe`, `kappaMatrix_eq_kappaQuad`) que son **idénticas** a las formulaciones algebraicas por sumas muestrales sobre un campo linealmente ordenado arbitrario `F`.
2. **Testigos constructivos exactos sobre `Rat`:**
   - Todos los teoremas se demuestran sobre un `OrderedField F` genérico (y `ArchimedeanField F` para los límites $k \to \infty$), instanciado concretamente en `Rat` (`instance : ArchimedeanField Rat`).
   - Los dos fenómenos críticos del estudio se certifican además mediante testigos numéricos exactos sin axiomas extra: `sklearn_compression_changes_kappa` y `cheap_pass_paradox_witness`.
3. **Cero dependencias externas y auditoría de axiomas (`AxiomAudit.lean`):**
   - No se importa Mathlib ni librerías de terceros.
   - `scripts/audit_lean.py` escanea el código fuente (excluyendo comentarios/cadenas) contra `sorry`, `admit`, `axiom`, `unsafe` e `implemented_by`, compila con `lake build` (0 advertencias) y verifica que los 41 teoremas auditados dependan únicamente de los axiomas estándar del núcleo de Lean 4 (`propext`, `Classical.choice`, `Quot.sound`) o de ninguno.
4. **Cero hipótesis vacuas:**
   - Todo teorema existencial o condicional está respaldado por testigos explícitos (`Rat`) o derivado de las condiciones de positividad reales (`ValidModel m`: $\sigma_T^2 > 0$, $\sigma_c^2 \ge 0$, $\sigma_e^2 \ge 0$).

---

## 3. Definiciones Formales

### Definición 1 — Campo Linealmente Ordenado y Arquimediano (`FieldOrder.lean`)
Un tipo `F` instancia `OrderedField F` si posee estructura de campo (`Lean.Grind.Field F`) con orden lineal compatible (`LE`, `LT`, `Std.LawfulOrderLT`, `Std.IsLinearOrder`, `Lean.Grind.OrderedRing`). Es `ArchimedeanField F` si además $\forall x \in F,\ \exists N \in \mathbb{N},\ x < N$. El tipo racional exacto `Rat` satisface `ArchimedeanField Rat`.

### Definición 2 — Estadísticos Muestrales y Kappa Ponderado Cuadrático (`WeightedKappa.lean`)
Para $n > 0$, $K \ge 2$ y vectores $x, y : \mathrm{Fin}\ n \to F$:
$$\bar{x} = \frac{1}{n}\sum_{i=0}^{n-1} x_i, \qquad \mathrm{Var}(x) = \frac{1}{n}\sum_{i=0}^{n-1} (x_i - \bar{x})^2, \qquad \mathrm{Cov}(x,y) = \frac{1}{n}\sum_{i=0}^{n-1} (x_i - \bar{x})(y_i - \bar{y}),$$
$$\mathrm{MSE}(x,y) = \frac{1}{n}\sum_{i=0}^{n-1} (x_i - y_i)^2, \qquad \mathrm{MSE}_e(x,y) = \frac{1}{n^2}\sum_{i=0}^{n-1}\sum_{j=0}^{n-1} (x_i - y_j)^2,$$
$$w_K(u,v) = 1 - \frac{(u - v)^2}{(K - 1)^2}, \qquad \kappa_w(K; x, y) = \frac{p_o(K;x,y) - p_e(K;x,y)}{1 - p_e(K;x,y)}.$$
Análogamente, el Coeficiente de Concordancia de Lin es:
$$\mathrm{CCC}(x, y) = \frac{2\,\mathrm{Cov}(x,y)}{\mathrm{Var}(x) + \mathrm{Var}(y) + (\bar{x} - \bar{y})^2}.$$

### Definición 3 — Modelo de Medición de 3 Componentes (`Aggregation.lean`)
Representamos un evaluador LLM mediante `RaterModel F` $= (\sigma_T^2, \sigma_c^2, \sigma_e^2, \beta)$ correspondiente a la descomposición aditiva por corrida $r$:
$$X^{(r)} = T + \beta + C + E^{(r)},$$
donde:
- $T$: puntaje verdadero ($\mathrm{Var}(T) = \sigma_T^2 > 0$);
- $\beta \in F$: sesgo aditivo constante de severidad/lenidad;
- $C$: error sistemático de constructo invariante entre corridas ($\mathrm{Var}(C) = \sigma_c^2 \ge 0$, p. ej. sensibilidad del LLM a la retórica o longitud en evidencias conceptuales);
- $E^{(r)}$: piso de ruido estocástico i.i.d. por corrida ($\mathrm{Var}(E^{(r)}) = \sigma_e^2 \ge 0$).

### Definición 4 — Fiabilidad *Test-Retest* y Validez de Criterio (`Aggregation.lean`, `ReliabilityValidity.lean`)
Para el promedio de $k \ge 1$ corridas independientes $\bar{X}_k$:
- **Fiabilidad interna (*test-retest* entre dos agregados disjuntos de $k$ corridas):**
  $$\kappa_{\text{retest}}(m, k) = \frac{\sigma_T^2 + \sigma_c^2}{\sigma_T^2 + \sigma_c^2 + \sigma_e^2 / k}.$$
- **Validez de criterio frente al estándar humano libre de ruido ($Y = T$):**
  $$\kappa_{\text{val}}(m, k) = \frac{2\sigma_T^2}{2\sigma_T^2 + \sigma_c^2 + \beta^2 + \sigma_e^2 / k}, \qquad \mathrm{Techo}(m) = \frac{2\sigma_T^2}{2\sigma_T^2 + \sigma_c^2 + \beta^2}.$$
- **Validez observada frente a un evaluador humano con ruido intrarráter $\sigma_h^2 \ge 0$:**
  $$\kappa_{\text{val}}^{\text{hum}}(m, \sigma_h^2, k) = \frac{2\sigma_T^2}{2\sigma_T^2 + \sigma_c^2 + \beta^2 + \sigma_h^2 + \sigma_e^2 / k}.$$

### Definición 5 — Descomposición de MSE Observable (`NoiseFloor.lean`)
$$\mathrm{MSE}_{\text{crit}}(m, k) = \beta^2 + \sigma_c^2 + \frac{\sigma_e^2}{k}, \qquad \mathrm{MSE}_{\text{retest}}(m, k) = \frac{2\sigma_e^2}{k}.$$

---

## 4. Catálogo Completo de Teoremas Verificados en Lean 4

### 4.1 Módulo `WeightedKappa` (`PsychometricsProofs/WeightedKappa.lean`)

| Teorema | Identificador Lean 4 | Enunciado matemático resumido | Significado en el estudio |
|---|---|---|---|
| **Puente matricial** | `poMatrix_eq_po`, `peMatrix_eq_pe`, `kappaMatrix_eq_kappaQuad` | La fórmula de matriz de confusión $K \times K$ y marginales coincide exactamente con `kappaQuad`. | Elimina toda brecha entre `scripts_utils.py` y los teoremas formales. |
| **Identidades $p_o, p_e$** | `po_eq_one_sub_mse`, `pe_eq_one_sub_mseExpected` | $p_o = 1 - \frac{\mathrm{MSE}}{(K-1)^2}$, $p_e = 1 - \frac{\mathrm{MSE}_e}{(K-1)^2}$. | Traduce pesos cuadráticos a errores cuadráticos medios. |
| **Descomposición ANOVA** | `mseExpected_eq_var_add_var_add_sq_mean_diff`, `mse_eq_mseExpected_sub_two_cov` | $\mathrm{MSE}_e = \mathrm{Var}(x)+\mathrm{Var}(y)+(\bar{x}-\bar{y})^2$; $\mathrm{MSE} = \mathrm{MSE}_e - 2\,\mathrm{Cov}(x,y)$. | Base de la equivalencia con Lin (1989) y el modelo de 3 componentes. |
| **Forma reducida** | `kappaQuad_eq_one_sub_mse_div` | Si $\mathrm{MSE}_e \ne 0$, $\kappa_w = 1 - \mathrm{MSE}/\mathrm{MSE}_e$. | Muestra la cancelación explícita de $(K-1)^2$. |
| **Cancelación de escala** | `kappaQuad_scale_invariant` | $\forall K_1, K_2 \ge 2,\ \kappa_w(K_1; x, y) = \kappa_w(K_2; x, y)$ si $\mathrm{MSE}_e \ne 0$. | Demuestra formalmente el Hallazgo #1 de `docs/27` (`Δ = 0.0000`). |
| **Equivalencia Lin CCC** | `kappaQuad_eq_linCCC` | $\kappa_w(K; x, y) = \frac{2\,\mathrm{Cov}(x,y)}{\mathrm{Var}(x)+\mathrm{Var}(y)+(\bar{x}-\bar{y})^2}$. | Justifica evaluar $\kappa_w$ por momentos en el modelo aditivo continuo. |
| **Invarianza afín y simetría** | `kappaQuad_affine_invariant`, `kappaQuad_symm` | $\kappa_w(a x + b, a y + b) = \kappa_w(x, y)$ ($a \ne 0$); $\kappa_w(x,y)=\kappa_w(y,x)$. | Garantiza invariancia al escalar $0\text{–}10 \leftrightarrow 0\text{–}100\%$. |
| **Cotas y acuerdo perfecto** | `kappaQuad_le_one`, `neg_one_le_kappaQuad`, `kappaQuad_eq_one_iff` | $-1 \le \kappa_w \le 1$; $\kappa_w = 1 \iff \forall i,\ x_i = y_i$. | Valida rango acotado sin Cauchy–Schwarz mediante suma de cuadrados. |
| **Caso degenerado $p_e=1$** | `mseExpected_eq_zero_iff`, `pe_eq_one_iff` | $p_e = 1 \iff \exists c,\ (\forall i,\ x_i = c) \land (\forall i,\ y_i = c)$. | Caracteriza exactamente cuándo ocurre división por cero en `kappa_quad`. |
| **Contraejemplo `sklearn`** | `sklearn_compression_changes_kappa` | Para $[0,1,2,8]$ vs $[0,2,1,8]$: $\kappa_{11} = 151/155$, comprimido $\kappa_4 = 4/5$. | Prueba que omitir `labels` en `sklearn` colapsa artificialmente $\kappa_w$. |

### 4.2 Módulo `Aggregation` (`PsychometricsProofs/Aggregation.lean`)

| Teorema | Identificador Lean 4 | Enunciado matemático resumido | Significado en el estudio |
|---|---|---|---|
| **Spearman–Brown exacta** | `kappaRetest_eq_spearmanBrown` | $\kappa_{\text{retest}}(m, k) = \frac{k\,r_1}{1 + (k-1)r_1}$ con $r_1 = \kappa_{\text{retest}}(m, 1)$. | Explica por qué promediar corridas sigue la ley clásica de Spearman–Brown. |
| **Ceguera al sesgo** | `kappaRetest_independent_of_beta` | $\kappa_{\text{retest}}(\{m \text{ con } \beta'\}, k) = \kappa_{\text{retest}}(m, k)$. | $\kappa_{\text{retest}}$ es **completamente ciego** a sesgos severos de calificación. |
| **Cotas y monotonía** | `kappaRetest_bounds`, `kappaRetest_lt_one`, `kappaRetest_strictMono` | $0 < \kappa_{\text{retest}} \le 1$; estrictamente creciente en $k$ si $\sigma_e^2 > 0$. | Agregar corridas siempre aumenta la repetibilidad interna. |
| **Rendimientos decrecientes** | `kappaRetest_diminishing_returns` | $\Delta\kappa(k+1 \to k+2) < \Delta\kappa(k \to k+1)$. | Fundamenta costo-beneficio ($k=2$ compra la mayor ganancia marginal). |
| **Inflación por error de constructo** | `kappaRetest_inflated_by_construct_error` | Si $\sigma_{c1}^2 < \sigma_{c2}^2$ y $\sigma_e^2 > 0$, $\kappa_{\text{retest}}(m_1, k) < \kappa_{\text{retest}}(m_2, k)$. | **Paradoja clave:** un sesgo compartido repetible $\sigma_c^2$ *infla* la fiabilidad interna. |
| **Umbral y límite $k\to\infty$** | `kappaRetest_ge_threshold_iff`, `kappaRetest_tendsto_one` | $\kappa_{\text{retest}}(m, k) \ge \tau \iff k r_1 (1-\tau) \ge \tau(1-r_1)$; $\lim_{k\to\infty} \kappa_{\text{retest}} = 1$. | Siempre es posible superar cualquier $\tau < 1$ en *test-retest* pagando más $k$. |

### 4.3 Módulo `ReliabilityValidity` (`PsychometricsProofs/ReliabilityValidity.lean`)

| Teorema | Identificador Lean 4 | Enunciado matemático resumido | Significado en el estudio |
|---|---|---|---|
| **Techo duro de validez** | `kappaVal_le_ceiling`, `kappaVal_lt_ceiling`, `validityCeiling_lt_one` | $\kappa_{\text{val}}(m, k) \le \frac{2\sigma_T^2}{2\sigma_T^2 + \sigma_c^2 + \beta^2} < 1$ si $\sigma_c^2 + \beta^2 > 0$. | La agregación solo anula $\sigma_e^2 / k$; jamás corrige $\sigma_c^2$ ni $\beta^2$. |
| **Monotonía acotada** | `kappaVal_strictMono`, `kappaVal_tendsto_ceiling` | Crece con $k$, pero converge a $\mathrm{Techo}(m) < 1$. | Pone límite exacto a lo que puede comprarse con cómputo en inferencia. |
| **Cruce fiabilidad > validez** | `retest_gt_val_iff`, `retest_eventually_exceeds_val` | Si $\sigma_c^2 > 0 \lor \beta \ne 0$, $\exists K_0\ \forall k \ge K_0,\ \kappa_{\text{retest}}(m,k) > \kappa_{\text{val}}(m,k)$. | Explica la ilusión métrica: a mayor $k$, más se sobreestima la calidad real vía *retest*. |
| **Teorema de Imposibilidad** | `aggregation_impossibility` | Si $\sigma_e^2 > 0$ y $\tau(\sigma_c^2 + \beta^2) \ge 2(1-\tau)\sigma_T^2$, entonces $\forall k \ge 1,\ \kappa_{\text{val}}(m, k) < \tau$. | **Imposible** alcanzar $\tau$ agregando corridas cuando la distorsión supera el umbral crítico. |
| **Calibración vs. Constructo** | `bias_calibration_strictly_improves`, `calibrated_ceiling_still_bounded_by_construct` | Fijar $\beta \mapsto 0$ mejora $\kappa_{\text{val}}$, pero si $\sigma_c^2 > 0$, queda $< \frac{2\sigma_T^2}{2\sigma_T^2 + \sigma_c^2} < 1$. | Fundamenta la necesidad estructural de *Human-in-the-Loop* en evidencias conceptuales/prácticas. |
| **Atenuación humana** | `human_intrarater_attenuation_ceiling` | $\kappa_{\text{val}}^{\text{hum}}(m, \sigma_h^2, k) \le \frac{2\sigma_T^2}{2\sigma_T^2 + \sigma_h^2}$. | Cuantifica cuánto del desacuerdo proviene del propio ruido intrarráter humano $\sigma_h^2$. |
| **Testigo «pasada barata»** | `cheap_pass_paradox_witness` | Para $\sigma_T^2=5, \sigma_c^2=0, \sigma_e^2=1/5, \beta=-2.96$: $\kappa_{\text{retest}}(1) > 0.95$ y $\forall k,\ \kappa_{\text{val}}(k) < 0.80$. | Certifica sobre `Rat` el colapso de validez de `19_pasada_barata.py`. |

### 4.4 Módulo `NoiseFloor` (`PsychometricsProofs/NoiseFloor.lean`)

| Teorema | Identificador Lean 4 | Enunciado matemático resumido | Significado en el estudio |
|---|---|---|---|
| **Piso de ruido desde retest** | `sigmaE2_from_mseRetest` | $\sigma_e^2 = \frac{k}{2}\,\mathrm{MSE}_{\text{retest}}(m, k)$. | Permite estimar $\sigma_e^2$ sin conocer el estándar de oro humano. |
| **Error irreducible** | `irreducible_error_identity`, `construct_error_isolation` | $\mathrm{MSE}_{\text{crit}}(k) - \frac{1}{2}\mathrm{MSE}_{\text{retest}}(k) = \beta^2 + \sigma_c^2$. | Descompone empíricamente el error en sesgo, ruido estocástico y constructo. |
| **Puentes a $\kappa$** | `kappaVal_from_mse`, `kappaRetest_from_mseRetest` | Expresa $\kappa_{\text{val}}$ y $\kappa_{\text{retest}}$ directamente en función de los MSE medibles. | Cierra el vínculo analítico entre psicometría clásica y cuadrática. |

---

## 5. Contraste Empírico con Datos Reales de Titan-Core (`verify_empirical.py`)

Al ejecutar `python3 scripts/verify_empirical.py` en el entorno de investigación con acceso a los resultados agregados congelados del estudio Titan-Core (mientras que en CI o entornos externos `--public-only` valida los testigos matemáticos autocontenidos), todos los `assert` pasan y se obtienen los siguientes resultados cuantitativos:

### 5.1 Curva de Agregación: Predicción de Spearman–Brown vs. `agregacion.csv`

| Régimen | $k$ | $\kappa_{\text{obs}}$ (media) | $\kappa_{\text{SB}}(k)$ | $\Delta = \kappa_{\text{obs}} - \kappa_{\text{SB}}$ | Salto observado $\Delta\kappa$ |
|---|---:|---:|---:|---:|---:|
| `real` ($r_1 = 0.7501$, $n=20$) | 1 | `0.7501` | `0.7501` | `+0.0000` | — |
| `real` | 2 | `0.8535` | `0.8572` | `-0.0037` | `+0.1034` |
| `real` | 3 | `0.8979` | `0.9000` | `-0.0021` | `+0.0444` |
| `real` | 4 | `0.9140` | `0.9231` | `-0.0091` | `+0.0161` |
| `sintetico` ($r_1 = 0.8919$, $n=20$) | 1 | `0.8919` | `0.8919` | `+0.0000` | — |
| `sintetico` | 2 | `0.9350` | `0.9429` | `-0.0079` | `+0.0431` |
| `sintetico` | 3 | `0.9563` | `0.9612` | `-0.0049` | `+0.0213` |
| `sintetico` | 4 | `0.9674` | `0.9706` | `-0.0032` | `+0.0111` |

La predicción cerrada derivada del modelo de 3 componentes (`kappaRetest_eq_spearmanBrown`) ajusta los datos experimentales reales con residual menor a `0.01` en todo el rango $k=1\dots 4$, y confirma exactamente la ley de rendimientos decrecientes (`0.1034 > 0.0444 > 0.0161`).

### 5.2 Paradoja de la «Pasada Barata» (`pasada_barata.csv` + `docs/27`)

La corrida de puntaje económico («barata sola») exhibe $\kappa_{\text{retest}} = 0.9579$, pero un sesgo sistemático de $\beta = -2.96$ puntos ($\beta^2 = 8.7616\ \text{pts}^2$). Para valores realistas de varianza verdadera ($\sigma_T^2 \in \{4, 5, 6\}\ \text{pts}^2$ en escala $0\text{–}10$), se satisface holgadamente la hipótesis del **Teorema de Imposibilidad** ($\tau = 0.80 \implies |\beta| \ge \sigma_T/\sqrt{2}$):

| $\sigma_T^2$ ($\text{pts}^2$) | Umbral crítico $\sigma_T / \sqrt{2}$ | Techo máximo de validez ($\sigma_c^2 = 0$) | ¿Imposible $\kappa_{\text{val}} \ge 0.80$? |
|---:|---:|---:|---|
| `4.0` | `1.4142` | `0.4773` | **Sí** ($\forall k,\ \kappa_{\text{val}} < 0.80$) |
| `5.0` | `1.5811` | `0.5330` | **Sí** ($\forall k,\ \kappa_{\text{val}} < 0.80$) |
| `6.0` | `1.7321` | `0.5780` | **Sí** ($\forall k,\ \kappa_{\text{val}} < 0.80$) |

### 5.3 Descomposición Tripartita del Error de Titan-Core (`concordancia_global.csv` + `piso_ruido_abis.csv`)

Con los resultados globales ($n = 149$: $\kappa_w = 0.6723$, $\beta = +0.6856\ \text{pts}$, $\mathrm{SD}_{\text{dif}} = 2.1159\ \text{pts}$) y el piso de ruido real ($\mathrm{SD}_{\text{retest}} = 1.5900\ \text{pts}$, $\kappa_{\text{ruido}} = 0.7509$):

| Componente de error cuadrático medio | Valor ($\text{pts}^2$) | Proporción del $\mathrm{MSE}_{\text{crit}}$ | Implicación operativa |
|---|---:|---:|---|
| **$\mathrm{MSE}_{\text{crit}}$ total ($k=1$)** | `4.9471` | `100.0 %` | Error cuadrático total motor vs. docente |
| Sesgo sistemático ($\beta^2$) | `0.4700` | `9.5 %` | Corregible por calibración lineal / *prompt* |
| Ruido estocástico ($\sigma_e^2 = \frac{1}{2}\mathrm{SD}_{\text{retest}}^2$) | `1.2641` | `25.6 %` | Reducible a $\sigma_e^2/k$ mediante agregación |
| **Constructo + ruido humano ($\sigma_c^2 + \sigma_h^2$)** | **`3.2130`** | **`64.9 %`** | **Irreducible por agregación o calibración de media** |

Bajo la estimación de varianza verdadera implícita ($\kappa_w = 0.6723 \implies 2\sigma_T^2 \approx 10.149\ \text{pts}^2$), **anular por completo el ruido estocástico ($k \to \infty$) apenas elevaría la validez global de `0.6723` a `0.7337` (`+0.0614`), e incluso calibrando $\beta \mapsto 0$ el techo sería `0.7595`**. Este techo cuantitativo concuerda directamente con la brecha por estrato observada en `concordancia_estratos.csv`:
- **Numérica ($n = 64$):** $\kappa_w = 0.8532\ [0.7777,\ 0.8973]$ (constructo algorítmico alineado).
- **Conceptual ($n = 47$):** $\kappa_w = 0.3398\ [0.1376,\ 0.5482]$ (fuerte desalineación de constructo $\sigma_c^2$).
- **Práctica ($n = 38$):** $\kappa_w = 0.2125\ [0.0024,\ 0.5278]$ (máxima divergencia de constructo $\sigma_c^2$).

---

## 6. Reproducibilidad e Integración Académica (LAK 2027 y Red Repensar)

### Comandos de verificación independiente
```bash
export PATH="$HOME/.elan/bin:$PATH"
git clone https://github.com/faustinogijon-byte/psychometrics-lakatos-lean4.git
cd psychometrics-lakatos-lean4
lake build
lake env lean PsychometricsProofs/AxiomAudit.lean
python3 scripts/audit_lean.py
python3 scripts/verify_empirical.py --public-only
```

### Cómo integrar este módulo en tus manuscritos
- **Paper LAK 2027:** Puede incluirse como **Apéndice Formal A (*Machine-Checked Psychometric Proofs in Lean 4*)**, destacando el *Teorema de Imposibilidad* (`aggregation_impossibility`), la ley exacta de Spearman–Brown en evaluadores estocásticos y el diagnóstico tripartito de Titan-Core (`64.9 %` de varianza irreducible por constructo/ruido humano).
- **Coloquio Red Repensar IPN:** Refuerza la tesis central de **soberanía docente** (*Human-in-the-Loop*): no es solo una postura ética o pedagógica, sino una **necesidad matemática demostrada por máquina** derivada de la existencia de $\sigma_c^2 > 0$.

### Extensiones futuras sugeridas
1. Formalizar modelos politómicos ordinales (GRM / GPCM) y verificar en Lean 4 las cotas de cuadratura Gauss–Hermite corregidas ($\theta_k = \sqrt{2}\,x_k$, resolviendo formalmente el Hallazgo #4 de `docs/27`).
2. Extender `FieldOrder` con un puente opcional a `Mathlib` si se requiere análisis real continuo ($\mathbb{R}$) para distribuciones normales latentes en IRT.

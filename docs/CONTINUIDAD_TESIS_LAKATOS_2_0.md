# Plan Maestro de Continuidad de Investigación: «Heurística de Lakatos 2.0» (Lean 4 + IA Socrática + Evaluación Psicométrica Verificada en EMS)

**Autor:** Mtro. Faustino Gijón Hernández — CECyT 20 «Natalia Serdán Alatriste», Instituto Politécnico Nacional (Puebla) / SteamGrade  
**Obra de partida:** *Estilos de enseñanza y propuesta de intervención basada en la heurística de Lakatos para el aprendizaje de las matemáticas en Educación Media Superior en Oaxaca* (Tesis de Maestría en Educación, Universidad Anáhuac Oaxaca, julio 2025)  
**Fecha de actualización:** 27 de noviembre de 2026  
**Suite formal asociada:** [`LakatosEMS`](../LakatosEMS.lean) + [`PsychometricsProofs`](../PsychometricsProofs.lean) (Lean 4.36.0 puro; 95 teoremas en la versión `v0.1.0` y 137 en el árbol de desarrollo actual)

> **Actualización del 14 de diciembre de 2026 (`v0.2.0`):** se incorporaron [`LakatosEMS/RelationalOrder.lean`](../LakatosEMS/RelationalOrder.lean) (19 teoremas), [`LakatosEMS/SetsLogic.lean`](../LakatosEMS/SetsLogic.lean) (23 teoremas sobre cuantificadores, implicación/recíproca/contrapositiva, De Morgan y conjuntos `PredSet`), sus verificadores en `scripts/` y el micro-oráculo determinista abierto [`scripts/ptr_ems_oracle.py`](../scripts/ptr_ems_oracle.py) (con suite [`scripts/test_ptr_ems_oracle.py`](../scripts/test_ptr_ems_oracle.py)). Este documento conserva el catálogo de los seis ciclos de la tesis; ambos módulos son extensiones independientes de la nueva línea Davýdov–Lakatos–Lean 4.

---

## 1. Auditoría Constructiva de la Tesis (Julio 2025) y Actualización al Estado del Arte (2026)

Tu tesis de maestría identificó un problema estructural vigente en la Educación Media Superior (EMS) mexicana y propuso una ruta poco explorada en el bachillerato nacional: **enseñar la demostración y el razonamiento matemático mediante el ciclo heurístico de Imre Lakatos (1976)** —conjetura, intento de prueba, búsqueda de contraejemplos, análisis de lemas culpables y refinamiento— en lugar de la exposición axiomática cerrada («definición → teorema → demostración»).

Para llevar ese trabajo de una **Propuesta de Intervención Educativa (PIE) de maestría** a **artículos arbitrados Scopus (Q1–Q3) y una eventual línea doctoral**, conviene capitalizar cuatro hallazgos y actualizaciones críticas:

### 1.1 Actualización del diagnóstico macro con PISA 2025 (publicado el 8 de septiembre de 2026)
En tu tesis usaste PISA 2022 (México: `395 pts`, OCDE: `472`, `66 %` por debajo del Nivel 2). Los resultados de **PISA 2025** confirman que el rezago no solo persistió sino que se profundizó:
- **México:** **`388 puntos`** en matemáticas (`−7 pts` respecto a 2022), frente a un promedio OCDE de **`463 puntos`** (`−75 pts` de brecha).
- **Competencia básica:** alrededor del **`70 %`** del estudiantado mexicano evaluado quedó por debajo del Nivel 2 (solo `~30 %` alcanzó Nivel 2 o superior, frente a `~65 %` en la OCDE).
- **Brecha de género:** los hombres superaron a las mujeres por **`16 puntos`** en matemáticas (frente a `13` en la OCDE).

Esto refuerza la urgencia del objeto de estudio de tu tesis y la conecta directamente con el **Marco Curricular Común de la Educación Media Superior (MCCEMS 2024–2026)**, cuyo recurso sociocognitivo de *Pensamiento Matemático* (I–VI y Temas Selectos) exige explícitamente transitar de la intuición y conjetura hacia la argumentación y demostración, evaluando el proceso de razonamiento mediante rúbricas y bitácoras de conjeturas por encima del resultado numérico aislado.

### 1.2 Aclaración estadística fina del Capítulo 4 (para revisión por pares)
Al auditar aritméticamente las cifras del Capítulo 4 de tu tesis (muestra $n = 42$: 16 cuatrimestral, 26 semestral; 50 reactivos tipo PLANEA EMS en escala $0\text{–}100$), `verify_lakatos_ems.py` confirmó un detalle estadístico importante entre el texto y las figuras:
- **En el texto (Sección 4.1):** se reportan `32,0 (SD = 15,5)` para cuatrimestral y `64,0 (SD = 18,2)` para semestral — cifras que en las Figuras 4.1 y 4.2 aparecen etiquetadas como **«Valor medio»** (en realidad, **la mediana** de las distribuciones bimodales mostradas en los histogramas), mientras que la etiqueta **«Normal»** muestra **`52,13/100`** (cuatrimestral) y **`59,08/100`** (semestral).
- **Cotejo con el Cuadro 4.2:** la suma de los promedios por campo temático en el Cuadro 4.2 da exactamente **`17.76 + 17.76 + 4.87 + 11.75 = 52.14`** (cuatrimestral) y **`21.61 + 20.38 + 5.46 + 11.61 = 59.06`** (semestral), coincidiendo con las medias aritméticas (`52.13` y `59.08`) de las gráficas.
- **Implicación metodológica para publicación:** las distribuciones de las Figuras 4.1 y 4.2 son claramente **bimodales / no normales** (especialmente la cohorte cuatrimestral, con un grupo en `14–32` y otro en `72–92`). En un artículo científico, este hallazgo se vuelve una **fortaleza**: reportar **tanto media (`52.13` vs. `59.08`) como mediana (`32.0` vs. `64.0`)**, aplicar pruebas no paramétricas (**U de Mann–Whitney**, $r$ biserial de rangos y bootstrap BCa) en lugar de asumir normalidad, y discutir la **polarización bimodal** como evidencia de brechas acumuladas de preparación previa.

### 1.3 Evolución conceptual: de «Estilos de Aprendizaje/Enseñanza» a *Enseñanza Adaptativa + MKT + Normas Sociomatemáticas*
La investigación en psicología cognitiva y educación matemática (2023–2026) ha refutado de forma abrumadora la hipótesis de emparejamiento por **«estilos de aprendizaje»** (*meshing hypothesis*: enseñar visualmente a alumnos «visuales»), catalogándola como neuromito que restringe la flexibilidad representacional en matemáticas. **Sin embargo, el núcleo práctico de tu Cap. 6.2 ya intuía esto** cuando escribías: *«El objetivo no es la congruencia estricta, sino la adaptabilidad y la riqueza metodológica»* (p. 29).

Para blindar el marco teórico frente a árbitros internacionales (*RELIME*, *ZDM*, *PNA*), la continuidad debe renombrar y reconceptualizar ese eje como:
1. **Enseñanza Adaptativa (*Adaptive Teaching*):** adaptar andamiajes y representaciones (numérica, algebraica, gráfica, formal) en tiempo real con base en **evaluación formativa y detección de errores conceptuales**, no en tipologías fijas del alumno.
2. **Conocimiento Matemático para la Enseñanza (*MKT*, Ball et al., 2008):** la capacidad docente para interpretar *por qué* falla una prueba o procedimiento y proponer contraejemplos pertinentes al vuelo.
3. **Normas Sociomatemáticas (Yackel & Cobb, 1996):** ya citadas en tu tesis, convertidas en el puente operativo para que el aula trate el error y el contraejemplo como motor epistémico legítimo.

### 1.4 Respuesta tecnológica a los obstáculos reales de implementación (Cap. 13.3–13.5)
Tu tesis documentó con honestidad que, al llevar la Guía Didáctica a dos docentes durante dos semestres (48 h, 24 temas), los dos principales obstáculos fueron:
1. **La presión del tiempo curricular** para cubrir 24 temas con discusiones abiertas.
2. **La resistencia inicial de los estudiantes** acostumbrados a un rol pasivo y la necesidad de que los docentes desaprendieran prácticas expositivas, además de que los resultados cuantitativos en pruebas estandarizadas mostraron mejora modesta frente a la mejora cualitativa en argumentación.

Entre 2025 y 2026 apareció una pieza tecnológica que no existía madura cuando diseñaste el PIE en 2021–2025: **asistentes de pruebas formales (Lean 4) acoplados a modelos de lenguaje (LLMs) socráticos**, y tú ya construiste la infraestructura productiva en tu propio taller (`SteamGrade`, `SteamGrade Oral`, `Secuencias App`, `Planeaciones`, `Proofs`).

---

## 2. Arquitectura «Lakatos 2.0»: Integración con tu Ecosistema Real

La gran oportunidad de continuidad consiste en fusionar **tres líneas que hoy tienes separadas**: tu tesis sobre **Lakatos**, tu plataforma **SteamGrade / Oral**, y tus nuevas pruebas formales en **Lean 4 (`Proofs/`)**:

| Componente | Rol lakatosiano en el aula / investigación | Activo ya existente en tu taller |
|---|---|---|
| **1. Árbitro lógico incorruptible** | Verifica si la prueba refinada se deduce sin huecos (`0 sorry`) o si un contraejemplo concreto en `ℚ` refuta la conjetura ingenua. | [`LakatosEMS`](../LakatosEMS.lean) en Lean 4.36.0 puro (6 ciclos, 54 teoremas; + 19 teoremas `RelationalOrder` + 23 teoremas `SetsLogic`) y micro-oráculo [`scripts/ptr_ems_oracle.py`](../scripts/ptr_ems_oracle.py). |
| **2. Secuenciación curricular** | Dosifica las 4 fases (Apertura, Desarrollo lakatosiano, Cierre, Reflexión) en el calendario oficial IPN 2026–2027 sin desbordar el tiempo de clase. | `Secuencias App` (`secuencias_ipn.surge.sh`) + formatos Plan 27-1 en `Planeaciones/`. |
| **3. Análisis de pruebas escritas y caza del lema culpable** | Detecta pasos erróneos con el tipo de reactivo **`seleccion_en_texto`** (tocar el paso donde falla una demostración), evalúa **`THOUGHT_EXPERIMENT`** y entrega andamiaje socrático vygotskiano (`andamiaje`, niveles SOLO/Bloom, `tipo_error`) sin revelar la respuesta. | `SteamGrade` / Titan-Core (`Subject.MATHEMATICS`, `Subject.PHILOSOPHY`, `formulas.js` KaTeX, `reactivos-v4.js`, `calificador-ia.js`). |
| **4. Simulador de aula dialéctica oral** | Conduce diálogos orales/escritos (*Defensa de autoría* + repreguntas `¿Por qué?`, `¿Me das un ejemplo?` / contraejemplo) y evalúa con el **«Consejo Titan»** (3 roles: *riguroso*, *pedagógico*, *auditor de evidencia*) con verificación literal de citas. | `SteamGrade Oral` (`oral/src/prompts.mjs`, `oral/src/consejo.mjs`, desplegado en Cloud Run). |
| **5. Gobernanza psicométrica** | Garantiza por teorema formal que la evaluación automatizada de demostraciones no sustituya el juicio docente (*Human-in-the-Loop*) cuando predomina el error de constructo $\sigma_c^2$. | [`PsychometricsProofs`](../PsychometricsProofs.lean) (41 teoremas) + `AI Research/`. |

> **Idea central para la literatura internacional:** En 2024–2026, la comunidad matemática descubrió que interactuar con Lean 4 y agentes LLM sigue una dinámica profundamente lakatosiana (*conjetura → error de tipo / contraejemplo del compilador → ajuste de definición / incorporación de lemas*). Tú puedes ser de los primeros investigadores en Iberoamérica en llevar ese paradigma **a Educación Media Superior** de forma empírica, usando Lean 4 como *oráculo de refutación formal* para el docente/diseñador y `SteamGrade` (`seleccion_en_texto` + `SteamGrade Oral`) como interfaz accesible para estudiantes de bachillerato sin exigirles programar en Lean desde el día 1.

---

## 3. Catálogo de los 6 Ciclos Lakatosianos Formalizados (`LakatosEMS`) — Guía Didáctica 2.0

A continuación se documentan los **6 ciclos completos** implementados y verificados en Lean 4.36.0 dentro de [`LakatosEMS/`](../LakatosEMS/), mapeados directamente al **Cuadro 12.1** de tu tesis (pp. 40 y 56), listos para usarse en aula y en `SteamGrade`.

### Ciclo 1 · Álgebra / Aritmética (Cuadro 12.1, Temas 3 y 4)
- **Módulo Lean 4:** [`LakatosEMS/Algebra.lean`](../LakatosEMS/Algebra.lean)
- **Conjetura ingenua:** *«Si $ac = bc$, entonces $a = b$»* (`NaiveCancellation`) y *«Toda ecuación cuadrática $ax^2 + bx + c = 0$ ($a \ne 0$) tiene solución»* (`NaiveQuadraticSolvable`).
- **Monstruos formales (`Rat`):** `cancel_monster_rat` ($1 \cdot 0 = 2 \cdot 0$ con $1 \ne 2$); `quadratic_monster_rat` ($x^2 + 1 = 0$ sin raíz en $\mathbb{Q}$ ni en ningún `OrderedField`).
- **Lema culpable:** Supuesto oculto de invertibilidad ($c \ne 0$) y signo/cuadratura del discriminante revelado al completar el cuadrado: $4a(ax^2 + bx + c) = (2ax + b)^2 - \Delta$ (`completing_the_square`).
- **Teoremas refinados demostrados:** `mul_right_cancel_of_ne_zero`, `no_root_of_neg_discriminant`, y `quadratic_has_root_iff` ($\exists x,\ ax^2+bx+c=0 \iff \exists d,\ d^2 = b^2 - 4ac$).
- **Actividad `SteamGrade` (`seleccion_en_texto`):** Se presenta una «demostración» de que $1 = 2$ pasando de $(x-1)(x+1) = x(x-1)$ a $x+1 = x$ evaluado en $x=1$; el estudiante debe tocar exactamente el paso ilegal de cancelación y justificar el lema culpable ($c = x-1 = 0$).
- **Sondeo `SteamGrade Oral` («Consejo Titan»):** *«¿Por qué tu regla de despeje funcionó para $2x = 6$ pero falló al dividir entre $(x-1)$? ¿Qué condición debes añadir al dominio antes de cancelar?»*

### Ciclo 2 · Geometría Plana (Cuadro 12.1, Tema 2)
- **Módulo Lean 4:** [`LakatosEMS/PlaneGeometry.lean`](../LakatosEMS/PlaneGeometry.lean)
- **Conjetura ingenua:** *«En todo triángulo o suma vectorial vale $\|u + v\|^2 = \|u\|^2 + \|v\|^2$»* (`NaivePythagoras`) y *«Tres longitudes positivas cualesquiera forman un triángulo»* (`NaiveTriangleSides`).
- **Monstruos formales (`Rat`):** `pythagoras_monster_rat` ($u = v = (1,0) \in \mathbb{Q}^2$ da $4 \ne 2$); `triangle_monster_rat` (terna $(1, 1, 3)$, donde $1 + 1 \ngtr 3$).
- **Lemas culpables:** El término cruzado $2\langle u, v\rangle$ en la ley de cosenos algebraica (`normSq_add_eq`) y la identidad de Lagrange (`lagrange_identity`).
- **Teoremas refinados demostrados:** `pythagoras_iff_orthogonal` ($\|u+v\|^2 = \|u\|^2 + \|v\|^2 \iff \langle u,v\rangle = 0$), `cauchy_schwarz_sq`, `triangle_ineq_sq` y `metric_triangle_ineq`.
- **Actividad `SteamGrade` + GeoGebra:** Exploración en GeoGebra variando el ángulo entre $u$ y $v$, seguida de reactivo donde el alumno identifica el término $2\langle u, v\rangle$ como el responsable del fallo cuando $\theta \ne 90^\circ$.
- **Sondeo `SteamGrade Oral`:** *«Dame un ejemplo concreto de dos vectores no nulos donde $\|u+v\|^2 < \|u\|^2 + \|v\|^2$. ¿Qué significa geométricamente que el término cruzado sea negativo?»*

### Ciclo 3 · Geometría Analítica (Cuadro 12.1, Temas 1, 2 y 3)
- **Módulo Lean 4:** [`LakatosEMS/AnalyticGeometry.lean`](../LakatosEMS/AnalyticGeometry.lean)
- **Conjetura ingenua:** *«Dos rectas distintas en el plano siempre se cruzan en un punto»* (`NaiveLineIntersection`) y *«Toda recta tiene ecuación $y = mx + b$»*.
- **Monstruos formales (`Rat`):** `parallel_lines_monster_rat` ($x + y = 0$ y $x + y = 1$ no degeneradas y distintas, sin intersección) y `vertical_line_not_slope_intercept_rat` (la recta vertical $x = 1$).
- **Lema culpable:** El determinante $D = a_1 b_2 - a_2 b_1$ en la eliminación de Cramer (`cramer_elimination`) y el residuo ortogonal en proyecciones (`proj_residual_orthogonal`).
- **Teoremas refinados demostrados:** `line_intersection_unique_of_det_ne_zero`, `slope_ne_implies_det_ne_zero` y `orthogonal_projection_minimizes_distSq` (la proyección $t_0 = \langle p, v\rangle / \|v\|^2$ minimiza la distancia cuadrática punto-recta).
- **Actividad `SteamGrade`:** Comparar un sistema incompatible ($D=0$, rectas paralelas) con uno compatible determinado ($D \ne 0$), localizando en una prueba de sustitución el paso donde se divide entre $a_1 b_2 - a_2 b_1$.
- **Sondeo `SteamGrade Oral`:** *«¿Por qué la forma general $ax + by = c$ representa rectas que la forma $y = mx + b$ excluye? ¿Qué pasa geométricamente cuando $\det = 0$?»*

### Ciclo 4 · Precálculo (Cuadro 12.1, Tema 4)
- **Módulo Lean 4:** [`LakatosEMS/Precalculus.lean`](../LakatosEMS/Precalculus.lean)
- **Conjetura ingenua:** *«La identidad $\frac{x^2 - a^2}{x - a} = x + a$ vale para todo $x, a$»* (`NaiveRationalIdentity`).
- **Monstruo formal (`Rat`):** `indeterminate_zero_div_zero_rat` (en el agujero $x = a = 1$, $(1^2-1^2)/(1-1)$ no evalúa a $2$; en aritmética total de Lean da $0 \ne 2$).
- **Lemas culpables:** Restricción a vecindad perforada $x \ne a$ (`diff_squares_div_of_ne`) y propiedad arquimediana para controlar aproximaciones $1/(n+1)$ (`inv_nat_succ_lt_of_archimedean`).
- **Teoremas refinados demostrados:** `limit_diff_squares_ratio` (límite $\varepsilon\text{-}\delta$ exacto igual a $2a$ en `OrderedField F`), `tendsto_inv_nat_zero`, `seq_limit_comp_of_hasLimitAt` y `discrete_rational_limit_archimedean`.
- **Actividad `SteamGrade`:** Analizar por qué evaluar directamente en $x = a$ destruye la igualdad, distinguiendo entre el valor de la función $f(a)$ (no definido / agujero) y el comportamiento en $(a-\delta, a+\delta)\setminus\{a\}$.
- **Sondeo `SteamGrade Oral`:** *«Si dos funciones coinciden en todos los puntos excepto en $x = 1$, ¿por qué tienen el mismo límite en $x = 1$ aunque tengan distinto valor o dominio?»*

### Ciclo 5 · Cálculo Diferencial (Cuadro 12.1, Temas 1 y 3)
- **Módulo Lean 4:** [`LakatosEMS/DifferentialCalculus.lean`](../LakatosEMS/DifferentialCalculus.lean)
- **Conjetura ingenua:** *«Si $f'(c) = 0$, entonces $c$ es máximo o mínimo local»* (`NaiveCriticalExtremum` — inversión falaz del teorema de Fermat).
- **Monstruo formal (`Rat`):** `cubicMonster := x^3` en $c = 0$, certificado tanto discretamente (`cubic_monster_discrete_witness_rat`: $f(-1) = -1 < f(0) = 0 < f(1) = 1$) como en todo entorno $(-\delta, \delta)$ (`cubic_monster_not_extremum_rat`).
- **Lema culpable:** La expansión exacta de Taylor cúbico `cubic_taylor_shift`: $f(c+h) - f(c) = f'(c)h + \frac{f''(c)}{2}h^2 + a_3 h^3$, donde si $f'(c)=f''(c)=0$ y $a_3 \ne 0$, el término impar $a_3 h^3$ cambia de signo (`cubic_inflection_no_extremum`).
- **Teoremas refinados demostrados:** `quadratic_strict_convex_global_min`, `cubic_second_deriv_local_min` (con radio explícito $\delta = \frac{f''(c)}{2(|a_3|+1)}$) y `cubic_second_deriv_local_max`.
- **Actividad `SteamGrade`:** El alumno recibe la cadena «$f'(0) = 0 \implies x=0$ es mínimo de $x^3$» y debe señalar la implicación invertida errónea y proponer un contraejemplo dentro de cualquier intervalo $(-\delta, \delta)$.
- **Sondeo `SteamGrade Oral`:** *«¿Qué condición adicional sobre $f''(c)$ garantiza un mínimo local en una cúbica, y por qué en una cuadrática con $f''(c) > 0$ el mínimo pasa a ser global?»*

### Ciclo 6 · Cálculo Integral (Cuadro 12.1, Tema 1)
- **Módulo Lean 4:** [`LakatosEMS/IntegralCalculus.lean`](../LakatosEMS/IntegralCalculus.lean)
- **Conjetura ingenua:** *«La integral definida (suma de Riemann) es siempre igual al área geométrica»* (`NaiveIntegralEqualsArea`).
- **Monstruo formal (`Rat`):** `symmetric_integral_monster_rat`: $f(x) = x$ sobre $[-1, 1]$ con $n = 2$ da suma de Riemann `0` frente a área geométrica `1` (y `riemannMid_id_symmetric_zero` prueba la cancelación exacta para todo $n \ge 1$).
- **Lemas culpables:** La pérdida de no negatividad $0 \le f(x)$ invalida $|f(x)| = f(x)$, mientras que la suma telescópica (`sumFin_telescope`) mide cambio neto con signo $G(n) - G(0)$.
- **Teoremas refinados demostrados:** `riemannMid_nonneg`, `riemannMid_eq_geomArea_of_nonneg` (coincidencia exacta bajo $\forall x \in [a,b],\ 0 \le f(x)$), `riemannMid_mono` y `riemannMid_id_exact` ($\mathrm{riemannMid}(\mathrm{id}, a, b, n) = \frac{b^2 - a^2}{2}$ para todo $n \ge 1$).
- **Actividad `SteamGrade`:** Comparar en tabla de rectángulos $[-1, 1]$ para $f(x)=x$ y $g(x)=|x|$, detectando en qué subintervalo se viola la hipótesis de positividad.
- **Sondeo `SteamGrade Oral`:** *«¿Por qué la integral de $x$ en $[-r, r]$ vale exactamente $0$ sin importar cuántos rectángulos $n \ge 1$ uses? ¿Qué debes cambiar en el integrando si quieres el área geométrica?»*

---

## 4. Diseño de Investigación Fase II (Cuasi-Experimento / DBR en CECyT 20 IPN, 2027)

Para responder a las recomendaciones del Cap. 14.3 de tu tesis (*estudio longitudinal/comparativo del impacto del enfoque lakatosiano, validación en otros contextos institucionales y estudio de apropiación docente*), proponemos un diseño de **Investigación Basada en Diseño (DBR)** + **cuasi-experimento mixto pre-post con grupo de comparación** en el CECyT 20 «Natalia Serdán Alatriste» (IPN) durante 2027:

### 4.1 Preguntas de investigación Fase II
- **RQ1 (Comprensión de demostraciones):** ¿En qué medida la intervención *Lakatos 2.0* (secuencias de 4 fases + `SteamGrade seleccion_en_texto` + defensas orales con contraejemplos) mejora los puntajes multidimensionales de **comprensión de demostraciones** frente a la instrucción expositiva habitual?
- **RQ2 (Argumentación Toulmin–Lakatos):** ¿Cómo evoluciona la calidad de las **garantías (*warrants*), refutaciones (*rebuttals*) y refinamientos de dominio** en la argumentación escrita y oral del estudiantado a lo largo de los ciclos?
- **RQ3 (Gobernanza IA y validez psicométrica):** ¿Qué concordancia ($\kappa_w$ con escala fija, $\mathrm{ICC}$, Bland–Altman) alcanza Titan-Core / Consejo Titan al calificar argumentos lakatosianos bajo la rúbrica 4×5 frente al docente experto, y qué proporción de la varianza corresponde a error de constructo $\sigma_c^2$?

### 4.2 Instrumentos validados (evolución de la Fase I)
1. **Prueba de Comprensión de Demostraciones adaptada a EMS (marco de Mejia-Ramos et al., 2012):** en lugar de solo preguntar «demuestra X», evalúa las 5 dimensiones validadas en la literatura (2022–2026):
   1. Significado de términos y enunciados (nivel local);
   2. Estatus lógico y encadenamiento de pasos;
   3. Identificación de la estructura/método de prueba (p. ej. contraejemplo vs. prueba directa);
   4. Resumen de la idea central / lema culpable;
   5. Aplicación y transferencia a ejemplos/casos frontera.
2. **Rúbrica Analítica Toulmin–Lakatos (4 criterios × 5 niveles, escala 0–10 compatibilizada con `PsychometricsProofs`):**
   - **C1 · Conjetura y Datos:** claridad de la hipótesis inicial y exploración de casos particulares.
   - **C2 · Prueba y Garantía (*Warrant/Backing*):** encadenamiento lógico explícito sin saltos ni cancelaciones ilegales.
   - **C3 · Contraejemplo y Refutación (*Rebuttal*):** capacidad de construir o identificar un «monstruo» válido y localizar el lema culpable.
   - **C4 · Refinamiento y Metacognición:** reformulación precisa de las condiciones de dominio/hipótesis y reflexión sobre el método.
3. **Blindaje psicométrico y ético:**
   - Reutilizar el protocolo ético de consentimiento informado y anonimización de `AI Research/docs/07_Consideraciones_Eticas.md` y `08_Plantilla_Consentimiento.md`.
   - Aplicar los teoremas de [`PsychometricsProofs`](../PsychometricsProofs.lean): dado que la argumentación lakatosiana es **evidencia conceptual abierta** (donde en Titan-Core ya mediste $\kappa_w = 0.3398$ frente a $\kappa_w = 0.8532$ en lo numérico), **ninguna calificación automatizada de argumento lakatosiano puede usarse de forma sumativa sin supervisión humana** (*Human-in-the-Loop* por necesidad matemática demostrada en `calibrated_ceiling_still_bounded_by_construct`).

---

## 5. Hoja de Ruta Editorial y Proyección Doctoral (2026–2028)

La continuidad de tu tesis puede estructurarse en **tres publicaciones escalonadas** en revistas indizadas reales (Scopus / ZDM / SciELO), respetando las políticas editoriales vigentes 2025–2026 sobre transparencia y autoría en el uso de IA:

| Producto | Enfoque y contenido central | Revistas / Foros objetivo | Ventana |
|---|---|---|---|
| **Artículo 1 · Conceptual + Validación Formal** | *Heurística de Lakatos 2.0 en EMS: del ciclo dialéctico aula-docente a la verificación formal en Lean 4* (marco MCCEMS, actualización PISA 2025, reconceptualización MKT/Enseñanza Adaptativa y catálogo de los 6 ciclos `LakatosEMS` verificados). | **RELIME** (modalidad continua, Scopus/SciELO) o **PNA** (Univ. Granada, Scopus). | 2027-1 |
| **Artículo 2 · Empírico DBR en IPN** | Estudio cuasi-experimental/DBR en CECyT 20 IPN con pre-post de comprensión de demostraciones (Mejia-Ramos) + análisis de argumentación Toulmin–Lakatos con `SteamGrade` y `SteamGrade Oral` («Consejo Titan»). | **Educación Matemática** (SMMIDEM, Scopus/ZDM) o **ZDM – Mathematics Education** (Springer). | 2027-2 / 2028-1 |
| **Artículo 3 · Analítica del Aprendizaje & IA** | Síntesis de `PsychometricsProofs` + `LakatosEMS`: qué ocurre cuando un LLM evalúa pruebas lakatosianas abiertas (piso de ruido, `κ_w`, Teorema de Imposibilidad y diseño de oráculos formales + defensa oral). | **LAK / AIED / IEEE TLT** (complementando tu envío LAK 2027 de `AI Research`). | 2027–2028 |

> **Nota ética editorial (2025–2026):** Tanto *RELIME* como *Educación Matemática* y *Springer (ZDM)* exigen declaración explícita de herramientas de IA usadas en la investigación o redacción; en tu caso, el uso de Lean 4 (`LakatosEMS` y `PsychometricsProofs`) como verificador determinista independiente y la política de *Human-in-the-Loop* se convierten en un estándar ejemplar de transparencia científica.

### Proyección hacia Doctorado
Este programa completo —(1) diagnóstico situado en Oaxaca/IPN, (2) marco epistemológico de Lakatos actualizado con MKT/normas sociomatemáticas, (3) artefacto formal verificado en Lean 4 sin dependencia externa, (4) plataforma tecnológica operativa en producción (`SteamGrade` + `Oral`), y (5) validación psicométrica rigurosa— constituye un **anteproyecto doctoral maduro** altamente competitivo para programas de **Matemática Educativa** (p. ej., Cinvestav-IPN o CICATA-IPN) o **Innovación Educativa**.

#!/usr/bin/env python3
"""
ptr_ems_oracle.py — Micro-oráculo simbólico determinista (aritmética racional exacta)
y motor de reglas Human-in-the-Loop (HITL-1..HITL-4) para ítems `PTR-EMS` del «Modo Lakatos–Davýdov».

Pertenece al núcleo científico abierto (licencia MIT, cero dependencias externas).
Separa estrictamente la validez matemática determinista (con error de constructo σ_c² = 0)
de la retroalimentación en lenguaje natural generada por un LLM.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from dataclasses import asdict, dataclass
from fractions import Fraction
from typing import Any


def parse_exact_rat(value: Any) -> Fraction:
    """Convierte un valor entero, racional o cadena exacta en `fractions.Fraction`.

    Rechaza explícitamente booleanos, `NaN`, `inf` y entradas malformadas para impedir
    artefactos de punto flotante IEEE-754 en la evaluación determinista.
    """
    if isinstance(value, bool):
        raise ValueError("No se acepta un booleano como número racional exacto.")
    if isinstance(value, Fraction):
        return value
    if isinstance(value, int):
        return Fraction(value)
    if isinstance(value, float):
        if not math.isfinite(value):
            raise ValueError(f"Valor flotante no finito rechazado: {value!r}")
        # Usa representación decimal literal para evitar imprecisiones binarias como 0.1 -> 3602879701896397/36028797018963968
        return Fraction(str(value))
    if isinstance(value, str):
        cleaned = value.strip()
        if not cleaned:
            raise ValueError("Cadena vacía no representa un racional válido.")
        low = cleaned.lower()
        if low in {"nan", "+nan", "-nan", "inf", "+inf", "-inf", "infinity", "+infinity", "-infinity"}:
            raise ValueError(f"Valor simbólico no finito rechazado: {cleaned!r}")
        try:
            return Fraction(cleaned)
        except (ValueError, ZeroDivisionError) as exc:
            raise ValueError(f"Expresión racional inválida {cleaned!r}: {exc}") from exc
    raise ValueError(f"Tipo no soportado para racional exacto: {type(value).__name__}")


@dataclass(frozen=True)
class LeanBinding:
    module: str
    naive_def: str | None
    monster_theorem: str | None
    refutation_theorem: str | None
    refined_theorems: tuple[str, ...]


@dataclass(frozen=True)
class ItemSpec:
    item_id: str
    title: str
    lean_binding: LeanBinding
    canonical_monster: dict[str, Any]
    guilty_lemma_es: str


ITEMS_CATALOG: dict[str, ItemSpec] = {
    "PTR-00": ItemSpec(
        item_id="PTR-00",
        title="Transitividad del orden estricto (base Davýdov sin números)",
        lean_binding=LeanBinding(
            module="LakatosEMS.RelationalOrder",
            naive_def=None,
            monster_theorem=None,
            refutation_theorem=None,
            refined_theorems=("rel_gt_trans", "rel_lt_asymm", "rel_mul_pos_iff", "rel_mul_neg_iff"),
        ),
        canonical_monster={"note": "Invariante estructural sin contraejemplo en OrderedField F."},
        guilty_lemma_es="La relación A > B ∧ B > C → A > C es invariante en todo campo ordenado.",
    ),
    "PTR-R1": ItemSpec(
        item_id="PTR-R1",
        title="Preservación del orden bajo el cuadrado (a < b → a² < b²)",
        lean_binding=LeanBinding(
            module="LakatosEMS.RelationalOrder",
            naive_def="NaiveSquarePreservesOrder",
            monster_theorem="square_order_monster_rat",
            refutation_theorem="not_naive_square_preserves_order_rat",
            refined_theorems=("square_lt_square_of_nonneg", "square_lt_square_iff_of_nonneg"),
        ),
        canonical_monster={"a": "-2", "b": "1"},
        guilty_lemma_es="Falta exigir no negatividad (0 ≤ a; y 0 ≤ b para equivalencia).",
    ),
    "PTR-R2": ItemSpec(
        item_id="PTR-R2",
        title="Producto de dos desigualdades (a < b ∧ c < d → ac < bd)",
        lean_binding=LeanBinding(
            module="LakatosEMS.RelationalOrder",
            naive_def="NaiveMulPreservesOrder",
            monster_theorem="mul_order_monster_rat",
            refutation_theorem="not_naive_mul_preserves_order_rat",
            refined_theorems=("rel_mul_lt_mul_of_nonneg",),
        ),
        canonical_monster={"a": "-2", "b": "1", "c": "-3", "d": "2"},
        guilty_lemma_es="Falta exigir no negatividad de los factores menores (0 ≤ a y 0 ≤ c).",
    ),
    "PTR-R3": ItemSpec(
        item_id="PTR-R3",
        title="Reciprocidad en positivos (0 < a < b → a⁻¹ < b⁻¹)",
        lean_binding=LeanBinding(
            module="LakatosEMS.RelationalOrder",
            naive_def="NaiveInvPreservesOrder",
            monster_theorem="inv_order_monster_rat",
            refutation_theorem="not_naive_inv_preserves_order_rat",
            refined_theorems=("rel_inv_lt_inv_of_pos",),
        ),
        canonical_monster={"a": "1", "b": "2"},
        guilty_lemma_es="La reciprocidad sobre positivos invierte la desigualdad: b⁻¹ < a⁻¹.",
    ),
    "PTR-R3b": ItemSpec(
        item_id="PTR-R3b",
        title="Reciprocidad con signos mixtos (a ≠ 0 ∧ b ≠ 0 ∧ a < b → b⁻¹ < a⁻¹)",
        lean_binding=LeanBinding(
            module="LakatosEMS.RelationalOrder",
            naive_def="NaiveInvReversesAllNonzero",
            monster_theorem="inv_mixed_sign_monster_rat",
            refutation_theorem="not_naive_inv_reverses_all_nonzero_rat",
            refined_theorems=("rel_inv_lt_inv_of_pos",),
        ),
        canonical_monster={"a": "-1", "b": "1"},
        guilty_lemma_es="La inversión b⁻¹ < a⁻¹ requiere mismo signo / positividad (0 < a < b).",
    ),
    "PTR-L1": ItemSpec(
        item_id="PTR-L1",
        title="Intercambio de cuantificadores ((∀x, ∃y, R x y) → (∃y, ∀x, R x y))",
        lean_binding=LeanBinding(
            module="LakatosEMS.SetsLogic",
            naive_def="NaiveQuantifierSwap",
            monster_theorem="quantifier_swap_monster_bool",
            refutation_theorem="not_naive_quantifier_swap",
            refined_theorems=("exists_forall_imp_forall_exists",),
        ),
        canonical_monster={"domain": ["False", "True"], "relation": [[True, False], [False, True]]},
        guilty_lemma_es="La implicación válida universal es (∃y, ∀x, R x y) → (∀x, ∃y, R x y).",
    ),
    "PTR-L2": ItemSpec(
        item_id="PTR-L2",
        title="Confusión entre implicación y recíproca ((P → Q) → (Q → P))",
        lean_binding=LeanBinding(
            module="LakatosEMS.SetsLogic",
            naive_def="NaiveConverseHolds",
            monster_theorem="converse_monster_square_rat",
            refutation_theorem="not_naive_converse_holds",
            refined_theorems=("contrapositive_iff", "biconditional_iff_imp_and_converse"),
        ),
        canonical_monster={"x": "-2", "target_square": "4"},
        guilty_lemma_es="P → Q equivale a su contrapositiva ¬Q → ¬P, no a su recíproca Q → P.",
    ),
    "PTR-L3": ItemSpec(
        item_id="PTR-L3",
        title="Negación ingenua de la conjunción (¬(P ∧ Q) → ¬P ∧ ¬Q)",
        lean_binding=LeanBinding(
            module="LakatosEMS.SetsLogic",
            naive_def="NaiveNegAndIsAndNeg",
            monster_theorem="neg_and_monster_prop",
            refutation_theorem="not_naive_neg_and_is_and_neg",
            refined_theorems=("not_and_iff", "not_or_iff", "not_forall_iff", "not_exists_iff"),
        ),
        canonical_monster={"P": True, "Q": False},
        guilty_lemma_es="Por De Morgan, ¬(P ∧ Q) equivale a ¬P ∨ ¬Q (disyunción, no conjunción).",
    ),
    "PTR-L4": ItemSpec(
        item_id="PTR-L4",
        title="Inclusión de intersección vs. unión (A ∩ B ⊆ C → A ∪ B ⊆ C)",
        lean_binding=LeanBinding(
            module="LakatosEMS.SetsLogic",
            naive_def="NaiveInterSubImpliesUnionSub",
            monster_theorem="inter_union_sub_monster_bool",
            refutation_theorem="not_naive_inter_sub_implies_union_sub",
            refined_theorems=("sUnion_sub_iff", "sCompl_sUnion_iff", "sCompl_sInter_iff"),
        ),
        canonical_monster={"A": [True], "B": [False], "C": []},
        guilty_lemma_es="Para A ∪ B ⊆ C se requieren ambas inclusiones: A ⊆ C y B ⊆ C.",
    ),
}


@dataclass(frozen=True)
class OracleVerdict:
    item_id: str
    lean_module: str
    lean_monster_theorem: str | None
    input_valid: bool
    satisfies_hypotheses: bool
    violates_conclusion: bool
    is_valid_monster: bool
    is_boundary_case: bool
    reason_es: str
    error: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def _fail_verdict(spec: ItemSpec, err: str) -> OracleVerdict:
    return OracleVerdict(
        item_id=spec.item_id,
        lean_module=spec.lean_binding.module,
        lean_monster_theorem=spec.lean_binding.monster_theorem,
        input_valid=False,
        satisfies_hypotheses=False,
        violates_conclusion=False,
        is_valid_monster=False,
        is_boundary_case=False,
        reason_es=err,
        error=err,
    )


def verify_witness(item_id: str, witness: dict[str, Any]) -> OracleVerdict:
    """Verifica deterministamente un testigo propuesto por estudiante/docente."""
    if item_id not in ITEMS_CATALOG:
        raise KeyError(f"Ítem desconocido: {item_id!r}")
    spec = ITEMS_CATALOG[item_id]
    if not isinstance(witness, dict):
        return _fail_verdict(spec, "El testigo debe ser un objeto/diccionario.")

    try:
        if item_id == "PTR-00":
            for key in ("A", "B", "C"):
                if key not in witness:
                    return _fail_verdict(spec, f"Falta el campo requerido '{key}'.")
            a, b, c = parse_exact_rat(witness["A"]), parse_exact_rat(witness["B"]), parse_exact_rat(witness["C"])
            hyp = (a > b) and (b > c)
            viol = not (a > c)
            if not hyp:
                return OracleVerdict(
                    item_id, spec.lean_binding.module, None, True, False, False, False, False,
                    f"No cumple las hipótesis A > B y B > C con A={a}, B={b}, C={c}.",
                )
            return OracleVerdict(
                item_id, spec.lean_binding.module, None, True, True, viol, False, False,
                f"Transitividad verificada: {a} > {b} > {c} implica necesariamente {a} > {c} (no admite monstruo).",
            )

        if item_id == "PTR-R1":
            for key in ("a", "b"):
                if key not in witness:
                    return _fail_verdict(spec, f"Falta el campo requerido '{key}'.")
            a, b = parse_exact_rat(witness["a"]), parse_exact_rat(witness["b"])
            hyp = a < b
            viol = not (a * a < b * b)
            boundary = a == 0 or b == 0
            if not hyp:
                return OracleVerdict(
                    item_id, spec.lean_binding.module, spec.lean_binding.monster_theorem,
                    True, False, False, False, boundary,
                    f"Testigo inválido para R1: no cumple la hipótesis a < b pues {a} >= {b}.",
                )
            if viol:
                return OracleVerdict(
                    item_id, spec.lean_binding.module, spec.lean_binding.monster_theorem,
                    True, True, True, True, boundary,
                    f"Monstruo válido para R1: {a} < {b}, pero ({a})² = {a*a} >= ({b})² = {b*b}.",
                )
            return OracleVerdict(
                item_id, spec.lean_binding.module, spec.lean_binding.monster_theorem,
                True, True, False, False, boundary,
                f"No refuta R1: {a} < {b} y ({a})² = {a*a} < ({b})² = {b*b}. Prueba valores con a < 0.",
            )

        if item_id == "PTR-R2":
            for key in ("a", "b", "c", "d"):
                if key not in witness:
                    return _fail_verdict(spec, f"Falta el campo requerido '{key}'.")
            a = parse_exact_rat(witness["a"])
            b = parse_exact_rat(witness["b"])
            c = parse_exact_rat(witness["c"])
            d = parse_exact_rat(witness["d"])
            hyp = (a < b) and (c < d)
            viol = not (a * c < b * d)
            boundary = a == 0 or c == 0
            if not hyp:
                return OracleVerdict(
                    item_id, spec.lean_binding.module, spec.lean_binding.monster_theorem,
                    True, False, False, False, boundary,
                    f"Testigo inválido para R2: no cumple simultáneamente {a} < {b} y {c} < {d}.",
                )
            if viol:
                return OracleVerdict(
                    item_id, spec.lean_binding.module, spec.lean_binding.monster_theorem,
                    True, True, True, True, boundary,
                    f"Monstruo válido para R2: {a} < {b} y {c} < {d}, pero ({a})({c}) = {a*c} >= ({b})({d}) = {b*d}.",
                )
            return OracleVerdict(
                item_id, spec.lean_binding.module, spec.lean_binding.monster_theorem,
                True, True, False, False, boundary,
                f"No refuta R2: ({a})({c}) = {a*c} < ({b})({d}) = {b*d}.",
            )

        if item_id in {"PTR-R3", "PTR-R3b"}:
            for key in ("a", "b"):
                if key not in witness:
                    return _fail_verdict(spec, f"Falta el campo requerido '{key}'.")
            a, b = parse_exact_rat(witness["a"]), parse_exact_rat(witness["b"])
            if a == 0 or b == 0:
                return _fail_verdict(spec, "División por cero prohibida: a y b deben ser distintos de 0.")
            inv_a, inv_b = Fraction(1) / a, Fraction(1) / b
            if item_id == "PTR-R3":
                hyp = (0 < a) and (0 < b) and (a < b)
                viol = not (inv_a < inv_b)
                if not hyp:
                    return OracleVerdict(
                        item_id, spec.lean_binding.module, spec.lean_binding.monster_theorem,
                        True, False, False, False, False,
                        f"Testigo inválido para R3: requiere 0 < a < b, pero se recibió a={a}, b={b}.",
                    )
                return OracleVerdict(
                    item_id, spec.lean_binding.module, spec.lean_binding.monster_theorem,
                    True, True, viol, viol, False,
                    f"Monstruo válido para R3: 0 < {a} < {b}, pero {a}⁻¹ = {inv_a} >= {b}⁻¹ = {inv_b}."
                    if viol else f"No refuta R3 con a={a}, b={b}.",
                )
            # PTR-R3b: a ≠ 0 ∧ b ≠ 0 ∧ a < b -> b⁻¹ < a⁻¹
            hyp = a < b
            viol = not (inv_b < inv_a)
            if not hyp:
                return OracleVerdict(
                    item_id, spec.lean_binding.module, spec.lean_binding.monster_theorem,
                    True, False, False, False, False,
                    f"Testigo inválido para R3b: no cumple a < b con a={a}, b={b}.",
                )
            if viol:
                return OracleVerdict(
                    item_id, spec.lean_binding.module, spec.lean_binding.monster_theorem,
                    True, True, True, True, False,
                    f"Monstruo de signo mixto válido para R3b: {a} < {b}, pero {b}⁻¹ = {inv_b} >= {a}⁻¹ = {inv_a}.",
                )
            return OracleVerdict(
                item_id, spec.lean_binding.module, spec.lean_binding.monster_theorem,
                True, True, False, False, False,
                f"No refuta R3b: con signos iguales ({a}, {b}), {b}⁻¹ = {inv_b} < {a}⁻¹ = {inv_a}. Prueba un negativo y un positivo.",
            )

        if item_id == "PTR-L1":
            dom = witness.get("domain")
            rel = witness.get("relation")
            if not isinstance(dom, list) or not dom or not isinstance(rel, list) or len(rel) != len(dom):
                return _fail_verdict(spec, "Se requiere 'domain' (lista no vacía) y matriz booleana cuadrada 'relation'.")
            n = len(dom)
            if any(not isinstance(row, list) or len(row) != n or any(not isinstance(v, bool) for v in row) for row in rel):
                return _fail_verdict(spec, "'relation' debe ser una matriz n×n de booleanos.")
            forall_exists = all(any(rel[i][j] for j in range(n)) for i in range(n))
            exists_forall = any(all(rel[i][j] for i in range(n)) for j in range(n))
            viol = forall_exists and not exists_forall
            return OracleVerdict(
                item_id, spec.lean_binding.module, spec.lean_binding.monster_theorem,
                True, forall_exists, viol, viol, False,
                "Monstruo válido para L1: ∀x∃y R(x,y) se cumple, pero ∃y∀x R(x,y) falla."
                if viol else (
                    "No refuta L1: en esta relación sí existe un y común para todo x."
                    if forall_exists else "No cumple la hipótesis ∀x∃y R(x,y)."
                ),
            )

        if item_id == "PTR-L2":
            # Modo proposicional (P, Q) o testigo algebraico (x^2 = 4 con x != 2)
            if "P" in witness and "Q" in witness:
                p, q = witness["P"], witness["Q"]
                if not (isinstance(p, bool) and isinstance(q, bool)):
                    return _fail_verdict(spec, "P y Q deben ser booleanos.")
                hyp = (not p) or q
                viol = not ((not q) or p)
                return OracleVerdict(
                    item_id, spec.lean_binding.module, spec.lean_binding.monster_theorem,
                    True, hyp, viol, hyp and viol, False,
                    f"Monstruo proposicional L2: ({p}→{q}) es verdadero, pero la recíproca ({q}→{p}) es falsa."
                    if (hyp and viol) else "No refuta L2 con esa valuación.",
                )
            if "x" in witness:
                x = parse_exact_rat(witness["x"])
                target = parse_exact_rat(witness.get("target_square", 4))
                hyp = (x * x) == target
                # x != sqrt(target) asumiendo x negativo frente a raíz principal no negativa o x != reference
                ref = parse_exact_rat(witness.get("reference_root", 2))
                hyp_ref = (ref * ref) == target
                viol = hyp and hyp_ref and (x != ref)
                return OracleVerdict(
                    item_id, spec.lean_binding.module, spec.lean_binding.monster_theorem,
                    True, hyp and hyp_ref, viol, viol, False,
                    f"Monstruo algebraico L2: ({x})² = {target} = ({ref})², pero {x} ≠ {ref}."
                    if viol else f"No refuta L2 con x={x}, referencia={ref}, objetivo={target}.",
                )
            return _fail_verdict(spec, "Se requiere ('P', 'Q') booleanos o testigo algebraico 'x'.")

        if item_id == "PTR-L3":
            if "P" not in witness or "Q" not in witness:
                return _fail_verdict(spec, "Faltan los campos booleanos 'P' y 'Q'.")
            p, q = witness["P"], witness["Q"]
            if not (isinstance(p, bool) and isinstance(q, bool)):
                return _fail_verdict(spec, "P y Q deben ser booleanos.")
            hyp = not (p and q)
            viol = not ((not p) and (not q))
            return OracleVerdict(
                item_id, spec.lean_binding.module, spec.lean_binding.monster_theorem,
                True, hyp, viol, hyp and viol, False,
                f"Monstruo L3 válido: ¬({p} ∧ {q}) es verdadero, pero (¬{p} ∧ ¬{q}) es falso."
                if (hyp and viol) else "La valuación no refuta ¬(P∧Q) → ¬P∧¬Q.",
            )

        if item_id == "PTR-L4":
            for key in ("A", "B", "C"):
                if not isinstance(witness.get(key), list):
                    return _fail_verdict(spec, f"'{key}' debe ser una lista de elementos.")
            set_a = set(witness["A"])
            set_b = set(witness["B"])
            set_c = set(witness["C"])
            hyp = (set_a & set_b) <= set_c
            viol = not ((set_a | set_b) <= set_c)
            return OracleVerdict(
                item_id, spec.lean_binding.module, spec.lean_binding.monster_theorem,
                True, hyp, viol, hyp and viol, False,
                "Monstruo L4 válido: A ∩ B ⊆ C se cumple, pero A ∪ B ⊈ C."
                if (hyp and viol) else (
                    "No refuta L4: A ∪ B sí está contenido en C."
                    if hyp else "No cumple la hipótesis A ∩ B ⊆ C."
                ),
            )
    except ValueError as exc:
        return _fail_verdict(spec, str(exc))

    return _fail_verdict(spec, f"Ítem no soportado: {item_id}")


@dataclass(frozen=True)
class HitlDecision:
    route_to_human: bool
    flags: tuple[str, ...]
    recommended_k: int
    final_stage: int | None
    impossibility_triggered: bool
    audit_selected: bool
    rationale_es: str

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def _deterministic_audit_selected(submission_id: str, audit_rate: Fraction) -> bool:
    if not submission_id or audit_rate <= 0:
        return False
    if audit_rate >= 1:
        return True
    digest = hashlib.sha256(submission_id.encode("utf-8")).digest()
    bucket = int.from_bytes(digest[:4], "big")
    # Comparación exacta en enteros sin flotantes: bucket / 2^32 < num / den
    return bucket * audit_rate.denominator < audit_rate.numerator * (1 << 32)


def evaluate_hitl_decision(
    item_id: str,
    oracle_verdict: OracleVerdict | None,
    llm_stages: list[int],
    has_guilty_lemma: bool,
    calibration_beta: Fraction | None = None,
    calibration_sigma_t2: Fraction | None = None,
    submission_id: str = "",
    audit_rate: Fraction = Fraction(3, 20),
) -> HitlDecision:
    """Evalúa las 4 reglas matemáticas HITL derivadas de `PsychometricsProofs`."""
    if item_id not in ITEMS_CATALOG:
        raise KeyError(f"Ítem desconocido: {item_id!r}")
    if not llm_stages:
        raise ValueError("Se requiere al menos 1 corrida de estadio LLM (0..3).")
    for st in llm_stages:
        if isinstance(st, bool) or not isinstance(st, int) or st < 0 or st > 3:
            raise ValueError(f"Estadio LLM fuera de escala nativa 0..3 (prohibida compresión/extensión): {st!r}")

    flags: list[str] = []
    reasons: list[str] = []
    route_to_human = False
    impossibility = False

    # HITL-1: Spearman–Brown y rendimientos decrecientes (k=2 base, k=3 ante discrepancia, tope k=4)
    k = len(llm_stages)
    spread = max(llm_stages) - min(llm_stages)
    recommended_k = k
    if k > 4:
        flags.append("DIMINISHING_RETURNS_CAP")
        recommended_k = 4
        reasons.append(f"Se recibieron {k} corridas; `kappaRetest_diminishing_returns` desaconseja superar k=4.")
    if spread >= 1:
        if k == 2:
            recommended_k = 3
            flags.append("ESCALATE_K3")
            reasons.append("Discrepancia >= 1 estadio con k=2; escalar a k=3 según HITL-1.")
        elif spread >= 2 or k >= 3:
            flags.append("LLM_DISAGREEMENT")
            route_to_human = True
            reasons.append(f"Dispersión persistente entre corridas LLM ({llm_stages}); requiere revisión docente.")

    # HITL-2: Teorema de Imposibilidad (`aggregation_impossibility`: |β| >= σ_T / sqrt(2) <=> 2*β² >= σ_T²)
    if calibration_beta is not None and calibration_sigma_t2 is not None:
        if calibration_sigma_t2 <= 0:
            raise ValueError("La varianza verdadera σ_T² debe ser positiva.")
        beta_exact = parse_exact_rat(calibration_beta)
        sig2_exact = parse_exact_rat(calibration_sigma_t2)
        if 2 * (beta_exact * beta_exact) >= sig2_exact:
            impossibility = True
            route_to_human = True
            flags.append("BLOCK_AUTONOMOUS_GRADING")
            reasons.append(
                f"Teorema de Imposibilidad activo: 2*β² = {2*beta_exact*beta_exact} >= σ_T² = {sig2_exact}; "
                "ninguna agregación k alcanza κ_val >= 0.80 sin calibración."
            )

    # Estadio preliminar por mediana entera conservadora (sin comprimir escala)
    sorted_st = sorted(llm_stages)
    prelim_stage = sorted_st[(len(sorted_st) - 1) // 2]

    # HITL-3: Aislamiento de error de constructo σ_c² y detección de Specification Gaming
    spec = ITEMS_CATALOG[item_id]
    expects_monster = spec.lean_binding.monster_theorem is not None
    if oracle_verdict is not None and expects_monster:
        if prelim_stage >= 2 and not oracle_verdict.is_valid_monster:
            route_to_human = True
            flags.append("GAMING_RISK")
            reasons.append(
                "Contradicción Oráculo Rat vs. LLM: LLM asignó Estadio >= 2 pero el contraejemplo no refuta el ítem."
            )
        elif prelim_stage <= 1 and oracle_verdict.is_valid_monster:
            route_to_human = True
            flags.append("CONSTRUCT_CONFLICT")
            reasons.append(
                "Contradicción Oráculo Rat vs. LLM: el estudiante exhibió un monstruo válido pero LLM asignó Estadio <= 1."
            )

    if prelim_stage >= 3 and not has_guilty_lemma:
        route_to_human = True
        if "GAMING_RISK" not in flags:
            flags.append("GAMING_RISK")
        reasons.append(
            "Posible specification gaming: Estadio 3 asignado sin aislar explícitamente el lema culpable (σ_c²)."
        )

    # HITL-4: Muestreo aleatorio de auditoría (15 % por defecto) y atenuación humana
    audit_selected = False
    if not route_to_human and _deterministic_audit_selected(submission_id, audit_rate):
        audit_selected = True
        route_to_human = True
        flags.append("AUDIT_SAMPLE")
        reasons.append("Seleccionado en muestra aleatoria del 15 % para calibración continua HITL-4.")

    final_stage = None if route_to_human and not audit_selected else prelim_stage
    if not reasons:
        reasons.append("Consenso determinista y psicométrico consistente; aprobado sin intervención humana.")

    return HitlDecision(
        route_to_human=route_to_human,
        flags=tuple(flags),
        recommended_k=recommended_k,
        final_stage=final_stage,
        impossibility_triggered=impossibility,
        audit_selected=audit_selected,
        rationale_es=" ".join(reasons),
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Micro-oráculo determinista PTR-EMS (Lakatos–Davýdov).")
    parser.add_argument("--item", required=True, choices=sorted(ITEMS_CATALOG), help="Identificador del ítem PTR.")
    parser.add_argument("--witness", required=True, help="JSON con el testigo a verificar.")
    args = parser.parse_args()

    witness = json.loads(args.witness)
    verdict = verify_witness(args.item, witness)
    print(json.dumps(verdict.to_dict(), ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()

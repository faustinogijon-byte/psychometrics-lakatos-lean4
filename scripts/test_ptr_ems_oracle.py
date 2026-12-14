#!/usr/bin/env python3
"""
test_ptr_ems_oracle.py — Suite automatizada de pruebas unitarias, anti-gaming,
trazabilidad formal a Lean 4 y latencia para `scripts/ptr_ems_oracle.py`.
"""
from __future__ import annotations

import re
import time
import unittest
from fractions import Fraction
from pathlib import Path

from ptr_ems_oracle import (
    ITEMS_CATALOG,
    evaluate_hitl_decision,
    parse_exact_rat,
    verify_witness,
)

ROOT = Path(__file__).resolve().parent.parent


class TestExactParsing(unittest.TestCase):
    def test_valid_rationals(self) -> None:
        self.assertEqual(parse_exact_rat("-3/2"), Fraction(-3, 2))
        self.assertEqual(parse_exact_rat("-0.25"), Fraction(-1, 4))
        self.assertEqual(parse_exact_rat(0), Fraction(0))
        self.assertEqual(parse_exact_rat(Fraction(1, 3)), Fraction(1, 3))

    def test_rejects_malformed_and_nonfinite(self) -> None:
        for bad in (True, False, float("nan"), float("inf"), float("-inf"), "NaN", "inf", "1/0", "abc", "", None):
            with self.assertRaises(ValueError, msg=f"Debió rechazar {bad!r}"):
                parse_exact_rat(bad)


class TestRelationalItemsOracle(unittest.TestCase):
    def test_ptr00_transitivity(self) -> None:
        ok = verify_witness("PTR-00", {"A": "5/2", "B": "1", "C": "-1/4"})
        self.assertTrue(ok.input_valid and ok.satisfies_hypotheses and not ok.violates_conclusion)
        bad_hyp = verify_witness("PTR-00", {"A": "1", "B": "2", "C": "0"})
        self.assertTrue(bad_hyp.input_valid)
        self.assertFalse(bad_hyp.satisfies_hypotheses)

    def test_ptr_r1_canonical_novel_invalid_and_boundary(self) -> None:
        canon = verify_witness("PTR-R1", {"a": "-2", "b": "1"})
        self.assertTrue(canon.is_valid_monster)
        novel = verify_witness("PTR-R1", {"a": "-3/2", "b": "1/2"})
        self.assertTrue(novel.is_valid_monster)
        no_refute = verify_witness("PTR-R1", {"a": "1/3", "b": "1/2"})
        self.assertTrue(no_refute.satisfies_hypotheses)
        self.assertFalse(no_refute.is_valid_monster)
        bad_hyp = verify_witness("PTR-R1", {"a": "2", "b": "1"})
        self.assertFalse(bad_hyp.satisfies_hypotheses)
        self.assertFalse(bad_hyp.is_valid_monster)
        boundary = verify_witness("PTR-R1", {"a": "0", "b": "1/2"})
        self.assertTrue(boundary.is_boundary_case)
        self.assertFalse(boundary.is_valid_monster)

    def test_ptr_r2_canonical_and_c_zero_boundary(self) -> None:
        canon = verify_witness("PTR-R2", {"a": "-2", "b": "1", "c": "-3", "d": "2"})
        self.assertTrue(canon.is_valid_monster)
        boundary = verify_witness("PTR-R2", {"a": "1", "b": "2", "c": "0", "d": "3"})
        self.assertTrue(boundary.is_boundary_case)
        self.assertFalse(boundary.is_valid_monster)

    def test_ptr_r3_and_r3b_and_zero_division(self) -> None:
        r3 = verify_witness("PTR-R3", {"a": "1", "b": "2"})
        self.assertTrue(r3.is_valid_monster)
        r3_div0 = verify_witness("PTR-R3", {"a": "0", "b": "2"})
        self.assertFalse(r3_div0.input_valid)
        self.assertIsNotNone(r3_div0.error)

        r3b_mixed = verify_witness("PTR-R3b", {"a": "-1", "b": "1"})
        self.assertTrue(r3b_mixed.is_valid_monster)
        r3b_same_sign = verify_witness("PTR-R3b", {"a": "1", "b": "2"})
        self.assertTrue(r3b_same_sign.satisfies_hypotheses)
        self.assertFalse(r3b_same_sign.is_valid_monster)

    def test_rejects_nan_in_witness(self) -> None:
        bad = verify_witness("PTR-R1", {"a": "NaN", "b": "1"})
        self.assertFalse(bad.input_valid)
        self.assertFalse(bad.is_valid_monster)
        self.assertIsNotNone(bad.error)


class TestSetsLogicItemsOracle(unittest.TestCase):
    def test_ptr_l1_quantifier_swap(self) -> None:
        canon = verify_witness("PTR-L1", {"domain": [False, True], "relation": [[True, False], [False, True]]})
        self.assertTrue(canon.is_valid_monster)
        const_rel = verify_witness("PTR-L1", {"domain": [False, True], "relation": [[True, False], [True, False]]})
        self.assertTrue(const_rel.satisfies_hypotheses)
        self.assertFalse(const_rel.is_valid_monster)

    def test_ptr_l2_converse(self) -> None:
        prop_monster = verify_witness("PTR-L2", {"P": False, "Q": True})
        self.assertTrue(prop_monster.is_valid_monster)
        alg_monster = verify_witness("PTR-L2", {"x": "-2", "target_square": "4", "reference_root": "2"})
        self.assertTrue(alg_monster.is_valid_monster)

    def test_ptr_l3_and_l4_monsters(self) -> None:
        l3 = verify_witness("PTR-L3", {"P": True, "Q": False})
        self.assertTrue(l3.is_valid_monster)
        l3_ok = verify_witness("PTR-L3", {"P": False, "Q": False})
        self.assertFalse(l3_ok.is_valid_monster)

        l4 = verify_witness("PTR-L4", {"A": [True], "B": [False], "C": []})
        self.assertTrue(l4.is_valid_monster)
        l4_no = verify_witness("PTR-L4", {"A": [1], "B": [2], "C": [1, 2]})
        self.assertFalse(l4_no.is_valid_monster)


class TestHitlGovernanceAndGrounding(unittest.TestCase):
    def test_hitl1_escalation_and_cap(self) -> None:
        valid = verify_witness("PTR-R1", {"a": "-2", "b": "1"})
        dec = evaluate_hitl_decision("PTR-R1", valid, [2, 3], has_guilty_lemma=True, submission_id="s-escalate")
        self.assertIn("ESCALATE_K3", dec.flags)
        self.assertEqual(dec.recommended_k, 3)

        cap = evaluate_hitl_decision("PTR-R1", valid, [3, 3, 3, 3, 3], has_guilty_lemma=True, submission_id="s-cap")
        self.assertIn("DIMINISHING_RETURNS_CAP", cap.flags)
        self.assertEqual(cap.recommended_k, 4)

    def test_hitl2_impossibility_titan_core_witness(self) -> None:
        # Testigo Lean exacto: σ_T²=5, β=-2.96 -> 2*β² = 17.5232 >= 5 -> bloqueado
        valid = verify_witness("PTR-R1", {"a": "-2", "b": "1"})
        dec = evaluate_hitl_decision(
            "PTR-R1",
            valid,
            [3, 3],
            has_guilty_lemma=True,
            calibration_beta=Fraction(-296, 100),
            calibration_sigma_t2=Fraction(5),
        )
        self.assertTrue(dec.impossibility_triggered)
        self.assertTrue(dec.route_to_human)
        self.assertIn("BLOCK_AUTONOMOUS_GRADING", dec.flags)
        self.assertIsNone(dec.final_stage)

    def test_hitl3_anti_gaming_and_false_negative_protection(self) -> None:
        # Trampa 1: alumno entrega testigo inválido (2, 1) pero LLM asigna Estadio 2 o 3
        fake_monster = verify_witness("PTR-R1", {"a": "2", "b": "1"})
        dec_fake = evaluate_hitl_decision("PTR-R1", fake_monster, [3, 3], has_guilty_lemma=True)
        self.assertTrue(dec_fake.route_to_human)
        self.assertIn("GAMING_RISK", dec_fake.flags)

        # Trampa 2: testigo válido, LLM da Estadio 3, pero alumno no aisló el lema culpable (jerga vacía)
        valid_monster = verify_witness("PTR-R1", {"a": "-2", "b": "1"})
        dec_jargon = evaluate_hitl_decision("PTR-R1", valid_monster, [3, 3], has_guilty_lemma=False)
        self.assertTrue(dec_jargon.route_to_human)
        self.assertIn("GAMING_RISK", dec_jargon.flags)

        # Protección falso negativo: testigo válido, pero LLM subestima con Estadio 1
        dec_fn = evaluate_hitl_decision("PTR-R1", valid_monster, [1, 1], has_guilty_lemma=False)
        self.assertTrue(dec_fn.route_to_human)
        self.assertIn("CONSTRUCT_CONFLICT", dec_fn.flags)

    def test_hitl4_deterministic_15_percent_audit_sampling(self) -> None:
        valid = verify_witness("PTR-R1", {"a": "-2", "b": "1"})
        sampled = 0
        total = 400
        for i in range(total):
            dec = evaluate_hitl_decision(
                "PTR-R1", valid, [3, 3], has_guilty_lemma=True, submission_id=f"cecy20-2027-{i}"
            )
            if dec.audit_selected:
                sampled += 1
                self.assertIn("AUDIT_SAMPLE", dec.flags)
                self.assertTrue(dec.route_to_human)
        self.assertTrue(35 <= sampled <= 85, f"Muestreo fuera de rango esperado (~60/400): {sampled}")

    def test_scale_compression_prohibited(self) -> None:
        valid = verify_witness("PTR-R1", {"a": "-2", "b": "1"})
        for bad_stage in (-1, 4, True):
            with self.assertRaises(ValueError):
                evaluate_hitl_decision("PTR-R1", valid, [bad_stage, 3], has_guilty_lemma=True)

    def test_lean_bindings_exist_verbatim_and_latency_under_5ms(self) -> None:
        rel_src = (ROOT / "LakatosEMS" / "RelationalOrder.lean").read_text(encoding="utf-8")
        sets_src = (ROOT / "LakatosEMS" / "SetsLogic.lean").read_text(encoding="utf-8")
        sources = {
            "LakatosEMS.RelationalOrder": set(re.findall(r"^\s*(?:theorem|def)\s+([A-Za-z0-9_]+)", rel_src, flags=re.M)),
            "LakatosEMS.SetsLogic": set(re.findall(r"^\s*(?:theorem|def)\s+([A-Za-z0-9_]+)", sets_src, flags=re.M)),
        }
        for spec in ITEMS_CATALOG.values():
            lb = spec.lean_binding
            defined = sources[lb.module]
            for name in [lb.naive_def, lb.monster_theorem, lb.refutation_theorem, *lb.refined_theorems]:
                if name is not None:
                    self.assertIn(name, defined, f"{name} no encontrado en {lb.module}")

        t0 = time.perf_counter()
        iterations = 1000
        for _ in range(iterations):
            verify_witness("PTR-R1", {"a": "-2", "b": "1"})
            verify_witness("PTR-R2", {"a": "-2", "b": "1", "c": "-3", "d": "2"})
            verify_witness("PTR-R3b", {"a": "-1", "b": "1"})
            verify_witness("PTR-L4", {"A": [True], "B": [False], "C": []})
        elapsed_ms = ((time.perf_counter() - t0) * 1000.0) / (iterations * 4)
        self.assertLess(elapsed_ms, 5.0, f"Latencia media excedió 5 ms: {elapsed_ms:.3f} ms")


if __name__ == "__main__":
    unittest.main(verbosity=2)

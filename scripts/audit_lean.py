#!/usr/bin/env python3
"""
audit_lean.py — Auditoría automatizada de pureza lógica y axiomas para `PsychometricsProofs` y `LakatosEMS`.

Verifica:
1. Ausencia total de `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by` en todos los `.lean`
   de `PsychometricsProofs/` y `LakatosEMS/` (excluyendo comentarios `--`, `/- ... -/` y strings).
2. Compilación limpia de todo el proyecto mediante `lake build` (0 errores, 0 advertencias).
3. Auditoría de axiomas mediante `lake env lean` sobre `PsychometricsProofs/AxiomAudit.lean`
   y `LakatosEMS/AxiomAudit.lean`:
   - Cero ocurrencias de `sorryAx`.
   - Todos los teoremas auditados dependen exclusivamente de `{propext, Classical.choice, Quot.sound}`
     o de ningún axioma.
"""
from __future__ import annotations

import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIB_DIRS = [ROOT / "PsychometricsProofs", ROOT / "LakatosEMS"]
AXIOM_FILES = [
    ROOT / "PsychometricsProofs" / "AxiomAudit.lean",
    ROOT / "LakatosEMS" / "AxiomAudit.lean",
]

FORBIDDEN_PATTERNS = [
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b"), "axiom"),
    (re.compile(r"\bunsafe\b"), "unsafe"),
    (re.compile(r"\bimplemented_by\b"), "implemented_by"),
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_lean_comments_and_strings(text: str) -> str:
    """Elimina comentarios `--`, comentarios anidados `/- ... -/` y literales string."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
        elif ch == '"':
            in_string = True
            i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def check_forbidden_tokens() -> int:
    lean_files = sorted(
        list((ROOT / "PsychometricsProofs").glob("*.lean"))
        + list((ROOT / "LakatosEMS").glob("*.lean"))
        + [ROOT / "PsychometricsProofs.lean", ROOT / "LakatosEMS.lean"]
    )
    assert lean_files, "No se encontraron archivos .lean."

    violations: list[str] = []
    for path in lean_files:
        raw = path.read_text(encoding="utf-8")
        cleaned = strip_lean_comments_and_strings(raw)
        for pattern, label in FORBIDDEN_PATTERNS:
            for m in pattern.finditer(cleaned):
                line_no = cleaned[: m.start()].count("\n") + 1
                violations.append(f"{path.relative_to(ROOT)}:{line_no}: token prohibido `{label}`")

    assert not violations, "Se detectaron constructos prohibidos:\n" + "\n".join(violations)
    print(f"[1/3] Escaneo sintáctico limpio: {len(lean_files)} archivos .lean, 0 sorry/admit/axiom/unsafe.")
    return len(lean_files)


def run_cmd(cmd: list[str], env: dict[str, str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=ROOT,
        env=env,
        text=True,
        capture_output=True,
        check=False,
    )


def audit_axiom_file(axiom_file: Path, env: dict[str, str]) -> int:
    proc = run_cmd(["lake", "env", "lean", str(axiom_file)], env)
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise SystemExit(f"FALLO en `{axiom_file.relative_to(ROOT)}` (código {proc.returncode})")

    axiom_out = proc.stdout + proc.stderr
    assert "sorryAx" not in axiom_out, f"Se detectó `sorryAx` en {axiom_file}:\n{axiom_out}"

    records: list[str] = []
    for line in axiom_out.splitlines():
        if line.startswith("'"):
            records.append(line.strip())
        elif records and (line.startswith(" ") or line.startswith("\t")):
            records[-1] += " " + line.strip()

    expected_count = sum(
        1
        for line in axiom_file.read_text(encoding="utf-8").splitlines()
        if line.strip().startswith("#print axioms ")
    )
    assert len(records) == expected_count, (
        f"{axiom_file.name}: se esperaban {expected_count} reportes de axiomas, se recibieron {len(records)}."
    )

    for rec in records:
        if "does not depend on any axioms" in rec:
            continue
        m = re.match(r"^'([^']+)'\s+depends on axioms:\s+\[([^\]]+)\]$", rec)
        assert m is not None, f"Formato inesperado en reporte de axiomas: {rec}"
        thm_name = m.group(1)
        axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
        unexpected = axioms - ALLOWED_AXIOMS
        assert not unexpected, f"Teorema {thm_name} usa axiomas no estándar: {unexpected}"

    return len(records)


def main() -> None:
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"

    n_files = check_forbidden_tokens()

    build_proc = run_cmd(["lake", "build"], env)
    if build_proc.returncode != 0:
        print(build_proc.stdout)
        print(build_proc.stderr, file=sys.stderr)
        raise SystemExit(f"FALLO en `lake build` (código {build_proc.returncode})")
    combined_build = build_proc.stdout + build_proc.stderr
    assert "warning:" not in combined_build.lower(), f"Advertencias en lake build:\n{combined_build}"
    assert "sorry" not in combined_build.lower(), f"Mención a sorry en lake build:\n{combined_build}"
    print("[2/3] Compilación `lake build` (PsychometricsProofs + LakatosEMS): 0 errores, 0 advertencias.")

    total_thms = 0
    per_lib = []
    for af in AXIOM_FILES:
        cnt = audit_axiom_file(af, env)
        total_thms += cnt
        per_lib.append(f"{af.parent.name}: {cnt}")

    print(
        f"[3/3] Auditoría de axiomas: {total_thms}/{total_thms} teoremas verificados "
        f"({', '.join(per_lib)}); 0 sorryAx; solo axiomas estándar {sorted(ALLOWED_AXIOMS)}."
    )
    print(f"PASS — Auditoría formal completa ({n_files} archivos .lean, {total_thms} teoremas).")


if __name__ == "__main__":
    main()

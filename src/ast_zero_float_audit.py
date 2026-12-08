#!/usr/bin/env python3
"""AST zero-float audit for all verification source and test modules.

Rejects any floating-point literal, float() call, or floating-point math/numeric
import across src/ and tests/.
"""
from __future__ import annotations

import ast
import pathlib
import sys

FORBIDDEN_IMPORTS = {"numpy", "scipy", "mpmath", "cmath", "statistics"}
FORBIDDEN_CALLS = {"float", "evalf", "N"}
FORBIDDEN_MATH_ATTRS = {
    "sqrt", "log", "log10", "log2", "exp", "sin", "cos", "tan",
    "sinh", "cosh", "tanh", "asinh", "acosh", "atanh", "pow", "fabs",
}


def audit_file(path: pathlib.Path) -> list[str]:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    errors: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            errors.append(f"{path}:{node.lineno}: forbidden float literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if top in FORBIDDEN_IMPORTS:
                    errors.append(f"{path}:{node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod in FORBIDDEN_IMPORTS:
                errors.append(f"{path}:{node.lineno}: forbidden import from {node.module}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                errors.append(f"{path}:{node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute):
                if node.func.attr in FORBIDDEN_CALLS:
                    errors.append(f"{path}:{node.lineno}: forbidden method .{node.func.attr}()")
                if (
                    isinstance(node.func.value, ast.Name)
                    and node.func.value.id == "math"
                    and node.func.attr in FORBIDDEN_MATH_ATTRS
                ):
                    errors.append(f"{path}:{node.lineno}: forbidden math.{node.func.attr}()")
    return errors


def run_audit(repo_root: pathlib.Path | None = None) -> tuple[int, list[str]]:
    base = repo_root or pathlib.Path(__file__).resolve().parent.parent
    files = sorted((base / "src").glob("*.py")) + sorted((base / "tests").glob("*.py"))
    all_errors: list[str] = []
    for f in files:
        all_errors.extend(audit_file(f))
    return len(files), all_errors


if __name__ == "__main__":
    n_files, errs = run_audit()
    if errs:
        for e in errs:
            print("FAIL:", e, file=sys.stderr)
        sys.exit(1)
    print(f"AST zero-float audit PASSED across {n_files} Python files (0 float literals, 0 float calls).")

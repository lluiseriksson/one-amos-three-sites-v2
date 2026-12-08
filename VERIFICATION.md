# Verification Summary (`ARR-2026-6DP8SDRZ678H9AY9`, v2)

## 1. Standalone Zero-Mathlib Lean 4.36.0 Kernel
- File: `lean/OneAmosThreeSites.lean` (34 audited theorems)
- Axiom oracle: `lean/AuditAxioms.lean`
- Flags: `-DwarningAsError=true`
- Results: `0 sorry`, `0 warnings`, `0 native_decide`, all 34 declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.

## 2. AST Zero-Float Exact Python/SymPy Suite
- AST audit: `python src/ast_zero_float_audit.py` -> 0 float literals, 0 float calls across `src/` and `tests/`.
- Exact suites: `python src/exact_verify.py` -> 7/7 suites passed (11/11 SymPy identities residual 0; 2 Pythagorean witnesses; 3 continuous 4-corner rectangles + refutation of v1's `(100, 0.01)` diagnostic bound; 289 zero-gap monotone rational boxes on `(0, 14]`; 65 v1 grid points + Remark 5.1 remainder soundness; 30 Site 3 2D LGT points; 240 finite partial-sum checks on positive and negative rational arguments).
- Pytest: `pytest -W error -v` -> 8/8 tests passing.

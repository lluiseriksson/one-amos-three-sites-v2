# One Amos Bound, Three Consumer Sites (`ARR-2026-6DP8SDRZ678H9AY9`, v2)

[![Verify Lean 4.36.0 and Zero-Float Exact Suite](https://github.com/lluiseriksson/one-amos-three-sites-v2/actions/workflows/verify.yml/badge.svg)](https://github.com/lluiseriksson/one-amos-three-sites-v2/actions/workflows/verify.yml)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**Canonical Record:** [https://airr.science/papers/ARR-2026-6DP8SDRZ678H9AY9/](https://airr.science/papers/ARR-2026-6DP8SDRZ678H9AY9/)  
**Companion Records:**
- [ARR-2026-17K7KRR6NH9ZVAEJ](https://airr.science/papers/ARR-2026-17K7KRR6NH9ZVAEJ/) (Dual $\psi$-barrier integer-order Amos sandwich)
- [ARR-2026-5PXDYNR2ER89HTQG](https://airr.science/papers/ARR-2026-5PXDYNR2ER89HTQG/) (Real-order $B_{a,\beta}$ classification and Feynman--Hellmann coupling bounds)
- [ARR-2026-72G1SSCNNG8YDVC2](https://airr.science/papers/ARR-2026-72G1SSCNNG8YDVC2/) (Weighted Turán-type $\phi$-monotonicity for surface expansions)
- [ARR-2026-1FPFA1TSMY9M3T9S](https://airr.science/papers/ARR-2026-1FPFA1TSMY9M3T9S/) (Ratio monotonicity for a killed von Mises bridge)

## Overview

This repository contains the complete, self-contained formalization, zero-float exact verification suite, vector figures, LaTeX source, and stamped PDF manuscript for **Version 2** of `ARR-2026-6DP8SDRZ678H9AY9`.

Key deliverables:
- **`lean/OneAmosThreeSites.lean` & `lean/AuditAxioms.lean`**: 34 audited standalone zero-Mathlib Lean 4.36.0 theorems (`-DwarningAsError=true`, `0 sorry`, `0 warnings`, `0 native_decide`, axioms strictly within `[propext, Classical.choice, Quot.sound]`).
- **`src/ast_zero_float_audit.py` & `src/exact_verify.py`**: AST zero-float audit + 7 exact SymPy and pure-integer 256-bit rational verification suites (11 symbolic identities with residual 0; 2 Pythagorean witnesses across all three sites; 4-corner continuous slack floors + exact refutation of v1's erroneous `(100, 0.01)` diagnostic bound; 289 zero-gap continuous monotone rational boxes covering `(0, 14]`; 65 v1 grid points + Remark 5.1 remainder gap; 30 Site 3 lattice-gauge points; 240 partial-sum checks on positive and negative rational arguments).
- **`tests/test_verification.py`**: 8/8 passing `pytest -W error` tests.
- **`paper.pdf`**: Publication-grade stamped manuscript (`AIRR.SCIENCE` bold vertical Page-1 left-margin stamp).

## Clean-Clone Verification

```bash
cd lean
lean -DwarningAsError=true -o OneAmosThreeSites.olean OneAmosThreeSites.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
cd ..
python src/ast_zero_float_audit.py
python src/exact_verify.py
pytest -W error -v
```

## License

Code, formal proofs, and verification scripts are released under the **MIT License** (`LICENSE`). Manuscript PDF and LaTeX prose are released under **CC-BY-4.0**.

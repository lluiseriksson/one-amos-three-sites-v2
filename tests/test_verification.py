"""Pytest suite for ARR-2026-6DP8SDRZ678H9AY9 (v2) — runs cleanly under `pytest -W error`."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_audit() -> None:
    n_files, errs = ast_zero_float_audit.run_audit(ROOT)
    assert n_files >= 3
    assert errs == [], f"Zero-float violations: {errs}"


def test_symbolic_identities() -> None:
    res = exact_verify.verify_symbolic_identities()
    assert len(res) == 11
    assert all(v == 0 for v in res.values())


def test_pythagorean_witnesses() -> None:
    assert exact_verify.verify_pythagorean_witnesses() == 2


def test_four_corner_floors_and_v1_refutation() -> None:
    floors = exact_verify.verify_four_corner_floors()
    assert set(floors.keys()) == {"bulk", "wide", "diagnostic"}
    assert all(v > 0 for v in floors.values())


def test_continuous_monotone_boxes() -> None:
    n_boxes = exact_verify.verify_continuous_monotone_boxes()
    assert n_boxes >= 250


def test_v1_grid_and_remark51_remainder() -> None:
    n_pts, floor_val = exact_verify.verify_v1_grid_and_remainder()
    assert n_pts == 65
    assert floor_val > 0


def test_site3_lattice_gauge() -> None:
    assert exact_verify.verify_site3_lattice_gauge() == 30


def test_partial_sum_identities() -> None:
    assert exact_verify.verify_partial_sum_identities() == 240

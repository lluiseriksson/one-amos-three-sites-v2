#!/usr/bin/env python3
"""Zero-float exact symbolic (SymPy) and pure-integer rational verification suite
for ARR-2026-6DP8SDRZ678H9AY9 (v2): One Amos Bound, Three Consumer Sites.

All arithmetic is strictly exact: Python int, fractions.Fraction, and sympy.Rational.
No floating-point numbers or floating-point library calls appear anywhere in this module.
"""
from __future__ import annotations

from fractions import Fraction
import math
import sympy as sp


# ---------------------------------------------------------------------------
# Pure-integer 256-bit outward-rounded exact rational enclosures
# ---------------------------------------------------------------------------

def sqrt_rat_interval(val: Fraction, bits: int = 256) -> tuple[Fraction, Fraction]:
    """Return exact rational [lo, hi] with lo^2 <= val <= hi^2 and hi - lo <= 2^-bits."""
    if val < 0:
        raise ValueError("sqrt argument must be non-negative")
    scaled = (val.numerator << (2 * bits)) // val.denominator
    lo_i = math.isqrt(scaled)
    if lo_i * lo_i * val.denominator == (val.numerator << (2 * bits)):
        hi_i = lo_i
    else:
        hi_i = lo_i + 1
    lo = Fraction(lo_i, 1 << bits)
    hi = Fraction(hi_i, 1 << bits)
    assert lo * lo <= val <= hi * hi
    return lo, hi


def besselI_rat_interval(n: int, x: Fraction, bits: int = 256) -> tuple[Fraction, Fraction, int]:
    """Pure-integer outward-rounded rational enclosure [lo, hi] of I_n(x) for n in N, x > 0.

    Uses the corrected remainder majorant t_K <= R_K <= t_K / (1 - q_K) whenever q_K < 1/2
    (formalized in Lean theorem `remainder_majorant_soundness`).
    """
    if n < 0 or x <= 0:
        raise ValueError("Require integer n >= 0 and rational x > 0")
    p = x.numerator
    q = x.denominator
    num = p ** n
    den = ((2 * q) ** n) * math.factorial(n)
    shift = max(bits, den.bit_length() - num.bit_length() + 256)
    lo_sum = 0
    hi_sum = 0
    k = 0
    p2 = p * p
    q4 = 4 * q * q
    while True:
        q_num = p2
        q_den = q4 * (k + 1) * (n + k + 1)
        t_lo = (num << shift) // den
        t_hi = ((num << shift) + den - 1) // den
        if 2 * q_num < q_den and lo_sum > 0 and (t_hi << 120) < lo_sum:
            rem_num = num * q_den
            rem_den = den * (q_den - q_num)
            r_lo = t_lo
            r_hi = ((rem_num << shift) + rem_den - 1) // rem_den
            lo_sum += r_lo
            hi_sum += r_hi
            return Fraction(lo_sum, 1 << shift), Fraction(hi_sum, 1 << shift), k
        lo_sum += t_lo
        hi_sum += t_hi
        num *= p2
        den *= q4 * (k + 1) * (n + k + 1)
        k += 1


def rho_rat_interval(n: int, x: Fraction, bits: int = 256) -> tuple[Fraction, Fraction]:
    """Exact rational enclosure [rho_lo, rho_hi] of rho_n(x) = I_{n+1}(x) / I_n(x)."""
    i0_lo, i0_hi, _ = besselI_rat_interval(n, x, bits)
    i1_lo, i1_hi, _ = besselI_rat_interval(n + 1, x, bits)
    return i1_lo / i0_hi, i1_hi / i0_lo


def amos_barriers_rat(nu: Fraction, x: Fraction, bits: int = 256) -> dict[str, tuple[Fraction, Fraction]]:
    """Exact rational enclosures for V_nu, L_nu^*, U_nu^*, A_nu, and slack envelope f_lb = A - U^*."""
    a = nu + Fraction(1, 2)
    sA_lo, sA_hi = sqrt_rat_interval(a * a + x * x, bits)
    sU_lo, sU_hi = sqrt_rat_interval(a * (a + 1) + x * x, bits)
    sL_lo, sL_hi = sqrt_rat_interval((a + 1) * (a + 1) + x * x, bits)
    sV_lo, sV_hi = sqrt_rat_interval((a + Fraction(1, 2)) * (a + Fraction(1, 2)) + x * x, bits)
    A = (x / (a + sA_hi), x / (a + sA_lo))
    Ustar = (x / (a + sU_hi), x / (a + sU_lo))
    Lstar = (x / (a + sL_hi), x / (a + sL_lo))
    V = (x / (a + Fraction(1, 2) + sV_hi), x / (a + Fraction(1, 2) + sV_lo))
    f_lo = (a * x) / ((a + sA_hi) * (a + sU_hi) * (sA_hi + sU_hi))
    f_hi = (a * x) / ((a + sA_lo) * (a + sU_lo) * (sA_lo + sU_lo))
    return {"V": V, "Lstar": Lstar, "Ustar": Ustar, "A": A, "f_env": (f_lo, f_hi)}


# ---------------------------------------------------------------------------
# Suite 1: Exact Symbolic Identities (SymPy)
# ---------------------------------------------------------------------------

def verify_symbolic_identities() -> dict[str, int]:
    nu, m, b, x, u, r, a = sp.symbols("nu m b x u r a", positive=True)
    S0 = sp.sqrt(a**2 + x**2)
    S1 = sp.sqrt(a * (a + 1) + x**2)
    S2 = sp.sqrt((a + 1)**2 + x**2)
    A = x / (a + S0)
    Ustar = x / (a + S1)
    Lstar = x / (a + S2)

    checks: dict[str, sp.Expr] = {}
    # 1. Exact calibration identity
    checks["amos_calibration"] = sp.simplify(1 / A - A - 2 * a / x)
    # 2. Rationalized slack identity
    sigma_a = (1 / r - r) - 2 * a / x
    checks["slack_rationalized"] = sp.simplify(sigma_a - (A - r) * (1 + 1 / (r * A)))
    # 3. Site 1 exact positive-quadratic identity
    invR0 = u + 2 * m / b
    R2 = 1 / u - 2 * (m + 1) / b
    phi_m = ((m - 1) * invR0**2 + (m + 1) * u**2) / m
    phi_mp1 = (m / u**2 + (m + 2) * R2**2) / (m + 1)
    sigma_m = (1 / u - u) - (2 * m + 1) / b
    checks["phi_step_quadratic"] = sp.simplify(
        (phi_mp1 - phi_m) - (2 * sigma_m**2 + 4 * (u + (m - 1) / b) * sigma_m + 2 * (2 * m + 1) / b**2)
    )
    # 4. Site 1 telescoping sum identity
    j, M = sp.symbols("j M", integer=True)
    checks["phi_telescoping"] = sp.simplify(
        sp.summation(2 * (2 * j + 1), (j, m, M - 1)) - 2 * (M**2 - m**2)
    )
    # 5. Site 2 unit-step & log-derivative identity
    r1 = 1 / r - 2 * (nu + 1) / x
    sigma_nu = (1 / r - r) - (2 * nu + 1) / x
    checks["unit_step_slack"] = sp.simplify(((r1 + (nu + 1) / x) - (r + nu / x)) - sigma_nu)
    # 6. Site 3 Riccati-slack unification
    checks["riccati_slack"] = sp.simplify((1 - ((2 * nu + 1) / x) * r - r**2) - r * sigma_nu)
    # 7. Riccati defect for U_nu^*
    checks["riccati_defect_Ustar"] = sp.simplify(
        (sp.diff(Ustar, x) - (1 - (2 * a / x) * Ustar - Ustar**2))
        - (a * (a + 1)) / (S1 * (a + S1)**2)
    )
    # 8. Riccati defect for L_nu^*
    checks["riccati_defect_Lstar"] = sp.simplify(
        (sp.diff(Lstar, x) - (1 - (2 * a / x) * Lstar - Lstar**2))
        + ((a + 1) * (S2 - (a + 1))) / (S2 * (a + S2)**2)
    )
    # 9. Global slack lower envelope A - U^*
    checks["slack_lower_envelope"] = sp.simplify(
        (A - Ustar) - (a * x) / ((a + S0) * (a + S1) * (S0 + S1))
    )
    # 10. Zero-calculus small-x slack identity A - x/(2a+1)
    checks["small_x_slack"] = sp.simplify(
        (A - x / (2 * a + 1)) - (x * ((2 * a + 1) - x**2)) / ((2 * a + 1) * (a + S0) * (a + 1 + S0))
    )
    # 11. Four-corner log-derivative g_a(x) = 1 - x * d/dx log f_a(x)
    f_env = (a * x) / ((a + S0) * (a + S1) * (S0 + S1))
    g_target = x**2 / (S0 * (a + S0)) + x**2 / (S1 * (a + S1)) + x**2 / (S0 * S1)
    checks["unimodal_x_logderiv"] = sp.simplify((1 - x * sp.diff(sp.log(f_env), x)) - g_target)

    for name, res in checks.items():
        if res != 0:
            raise AssertionError(f"Symbolic identity {name} failed with residual {res}")
    return {k: 0 for k in checks}


# ---------------------------------------------------------------------------
# Suite 2: Concrete Pythagorean Rational Witnesses (All Three Sites)
# ---------------------------------------------------------------------------

def verify_pythagorean_witnesses() -> int:
    witnesses = [
        (1, Fraction(2), Fraction(2, 5), Fraction(5, 2), Fraction(1, 2), Fraction(3, 5), Fraction(159, 50), Fraction(6, 25)),
        (3, Fraction(12), Fraction(7, 10), Fraction(25, 2), Fraction(3, 4), Fraction(61, 420), Fraction(7088, 11025), Fraction(61, 600)),
    ]
    for nu, x, r, s_exp, A_exp, sig_exp, dphi_exp, chi_exp in witnesses:
        a = Fraction(2 * nu + 1, 2)
        assert s_exp * s_exp == a * a + x * x
        A = x / (a + s_exp)
        assert A == A_exp and r < A
        sig = (1 / r - r) - Fraction(2 * nu + 1) / x
        assert sig == sig_exp and sig > 0
        invR0 = r + Fraction(2 * nu) / x
        R2 = 1 / r - Fraction(2 * (nu + 1)) / x
        phi_m = ((nu - 1) * invR0 * invR0 + (nu + 1) * r * r) / nu
        phi_mp1 = (nu / (r * r) + (nu + 2) * R2 * R2) / (nu + 1)
        assert phi_mp1 - phi_m == dphi_exp
        assert phi_mp1 - phi_m == 2 * sig * sig + 4 * (r + Fraction(nu - 1) / x) * sig + 2 * Fraction(2 * nu + 1) / (x * x)
        L_m = r + Fraction(nu) / x
        L_mp1 = R2 + Fraction(nu + 1) / x
        assert L_mp1 - L_m == sig
        chi = 1 - (Fraction(2 * nu + 1) / x) * r - r * r
        assert chi == r * sig == chi_exp
    return len(witnesses)


# ---------------------------------------------------------------------------
# Suite 3: Four-Corner Global Slack Floor & Refutation of v1 Diagnostic Bound
# ---------------------------------------------------------------------------

def verify_four_corner_floors() -> dict[str, Fraction]:
    rects = {
        "bulk": ([0, 20], [Fraction(1, 4), Fraction(14)]),
        "wide": ([0, 5], [Fraction(20), Fraction(300)]),
        "diagnostic": ([1, 100], [Fraction(1, 100), Fraction(300)]),
    }
    floors: dict[str, Fraction] = {}
    for name, (nus, xs) in rects.items():
        min_f = None
        for n in nus:
            for xv in xs:
                bar = amos_barriers_rat(Fraction(n), xv)
                rho_lo, rho_hi = rho_rat_interval(n, xv)
                A_lo, A_hi = bar["A"]
                U_lo, U_hi = bar["Ustar"]
                L_lo, L_hi = bar["Lstar"]
                V_lo, V_hi = bar["V"]
                f_lo, _ = bar["f_env"]
                # Strict five-term chain
                assert V_hi < L_lo and L_hi < rho_lo and rho_hi < U_lo and U_hi < A_lo
                # True slack exceeds analytic envelope f_lo
                assert A_lo - rho_hi > f_lo > 0
                if min_f is None or f_lo < min_f:
                    min_f = f_lo
        assert min_f is not None and min_f > 0
        floors[name] = min_f

    # Explicit refutation of v1 diagnostic lower bound 2.5e-7 at (nu=100, x=1/100)
    bar100 = amos_barriers_rat(Fraction(100), Fraction(1, 100))
    rho100_lo, rho100_hi = rho_rat_interval(100, Fraction(1, 100))
    slack100_lo = bar100["A"][0] - rho100_hi
    slack100_hi = bar100["A"][1] - rho100_lo
    assert Fraction(24629, 10**11) < slack100_lo <= slack100_hi < Fraction(24630, 10**11)
    assert slack100_hi < Fraction(25, 10**8)  # strictly below v1's erroneous 2.5e-7!
    return floors


# ---------------------------------------------------------------------------
# Suite 4: Zero-Gap Continuous Monotone-Box Certification over (0, 14]
# ---------------------------------------------------------------------------

def verify_continuous_monotone_boxes() -> int:
    """Certify the entire continuous strip x in (0, 14] for physical orders n=0,1,2,3,4,5
    with zero gaps:
      - x in (0, x_start]: closed analytically by rho_n(x) < x/(2n+2) < A(n,x) since x_start^2 < 2n+2.
      - x in [x_start, 14]: partitioned into contiguous rational boxes [x_L, x_R] where
        A_lo(n, x_L) > rho_hi(n, x_R), certifying every real x in [x_L, x_R] by monotonicity.
    """
    total_boxes = 0
    for n in range(6):
        # Choose rational start x_start with x_start^2 < 2n + 2 (closed analytically by Theorem 25+30)
        x_start = Fraction(1) if n == 0 else Fraction(math.isqrt(2 * n + 1))
        assert x_start * x_start < 2 * n + 2
        # Adaptive dyadic stack covering [x_start, 14]
        stack: list[tuple[Fraction, Fraction]] = []
        step = Fraction(1, 4)
        cur = x_start
        while cur < Fraction(14):
            nxt = min(cur + step, Fraction(14))
            stack.append((cur, nxt))
            cur = nxt
        cache_A: dict[Fraction, Fraction] = {}
        cache_rho: dict[Fraction, Fraction] = {}
        certified_width = Fraction(0)
        while stack:
            xL, xR = stack.pop()
            if xL not in cache_A:
                cache_A[xL] = amos_barriers_rat(Fraction(n), xL, bits=192)["A"][0]
            if xR not in cache_rho:
                cache_rho[xR] = rho_rat_interval(n, xR, bits=192)[1]
            if cache_A[xL] > cache_rho[xR]:
                total_boxes += 1
                certified_width += (xR - xL)
            else:
                mid = (xL + xR) / 2
                assert xR - xL > Fraction(1, 1024), f"Box failed to close at n={n}, [{xL}, {xR}]"
                stack.append((mid, xR))
                stack.append((xL, mid))
        assert certified_width == Fraction(14) - x_start
    return total_boxes


# ---------------------------------------------------------------------------
# Suite 5: v1 Grid Reproduction (Wide 30 pts + Bulk Checkpoints) & Remark 5.1
# ---------------------------------------------------------------------------

def verify_v1_grid_and_remainder() -> tuple[int, Fraction]:
    checked = 0
    min_slack_lo: Fraction | None = None
    # Full 30-point wide grid from v1: {0..5} x {20, 50, 100, 200, 300}
    for n in range(6):
        for xv in [Fraction(20), Fraction(50), Fraction(100), Fraction(200), Fraction(300)]:
            bar = amos_barriers_rat(Fraction(n), xv)
            _, rho_hi = rho_rat_interval(n, xv)
            slack_lo = bar["A"][0] - rho_hi
            assert slack_lo > 0
            if min_slack_lo is None or slack_lo < min_slack_lo:
                min_slack_lo = slack_lo
            checked += 1
    # Check v1 reported floor at (0, 300): 2.782430724e-6
    assert min_slack_lo is not None
    assert Fraction(278243072, 10**14) < min_slack_lo < Fraction(278243073, 10**14)
    # Bulk sample checkpoints across {0,1,2,5,10,15,20} x {1/4, 3/4, 2, 7, 14}
    for n in [0, 1, 2, 5, 10, 15, 20]:
        for xv in [Fraction(1, 4), Fraction(3, 4), Fraction(2), Fraction(7), Fraction(14)]:
            bar = amos_barriers_rat(Fraction(n), xv)
            _, rho_hi = rho_rat_interval(n, xv)
            assert bar["A"][0] > rho_hi
            checked += 1
    # Remark 5.1 remainder gap identity t0/(1-q) - t0*q/(1-q) == t0
    for t0, q in [(Fraction(1, 10**30), Fraction(1, 5)), (Fraction(7, 10**18), Fraction(3, 7))]:
        assert t0 / (1 - q) - (t0 * q) / (1 - q) == t0
    return checked, min_slack_lo


# ---------------------------------------------------------------------------
# Suite 6: Site 3 — 2D U(1) & SU(2) Plaquette, Susceptibility & String Tension
# ---------------------------------------------------------------------------

def verify_site3_lattice_gauge() -> int:
    count = 0
    for n in range(5):
        for beta in [Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(4), Fraction(10)]:
            bar = amos_barriers_rat(Fraction(n), beta)
            rho_lo, rho_hi = rho_rat_interval(n, beta)
            rho1_lo, rho1_hi = rho_rat_interval(n + 1, beta)
            # 1. Five-term barrier chain V < L* < rho < U* < A
            assert bar["V"][1] < bar["Lstar"][0]
            assert bar["Lstar"][1] < rho_lo
            assert rho_hi < bar["Ustar"][0]
            assert bar["Ustar"][1] < bar["A"][0]
            # 2. Positive calibration slack and plaquette susceptibility chi = rho * sigma > 0
            sig_lo = (1 / rho_hi - rho_hi) - Fraction(2 * n + 1) / beta
            assert sig_lo > 0
            assert rho_lo * sig_lo > 0
            # 3. Site 2 / Site 3 exact unit-step & representation convexity 1 < rho_n/rho_{n+1} < 1 + 1/(beta*rho_{n+1})
            assert rho_lo > rho1_hi
            assert rho_hi - rho1_lo < Fraction(1) / beta
            ratio_lo = rho_lo / rho1_hi
            ratio_hi = rho_hi / rho1_lo
            assert ratio_lo > 1
            assert ratio_hi < 1 + Fraction(1) / (beta * rho1_lo)
            count += 1
    return count


# ---------------------------------------------------------------------------
# Suite 7: Finite Partial-Sum Recurrence, Derivative & Ratio-Upper Identities
# ---------------------------------------------------------------------------

def verify_partial_sum_identities() -> int:
    def term(n: int, k: int, x: Fraction) -> Fraction:
        return ((x / 2) ** (n + 2 * k)) / (math.factorial(k) * math.factorial(n + k))

    def psum(n: int, K: int, x: Fraction) -> Fraction:
        return sum((term(n, k, x) for k in range(K)), Fraction(0))

    def psum_deriv(n: int, K: int, x: Fraction) -> Fraction:
        return sum((Fraction(n + 2 * k) / x * term(n, k, x) for k in range(K)), Fraction(0))

    checked = 0
    for n in range(6):
        for K in range(1, 9):
            # Recurrence & derivative hold for BOTH positive and negative x != 0
            for x in [Fraction(-3, 2), Fraction(-1, 2), Fraction(1, 2), Fraction(3, 2), Fraction(7, 3)]:
                assert psum(n, K + 1, x) - psum(n + 2, K, x) == Fraction(2 * (n + 1)) / x * psum(n + 1, K + 1, x)
                assert psum_deriv(n, K + 1, x) - Fraction(n) / x * psum(n, K + 1, x) == psum(n + 1, K, x)
                checked += 1
            # Global series ratio bound for x > 0
            for x in [Fraction(1, 2), Fraction(3, 2), Fraction(7, 3)]:
                lhs = psum(n + 1, K + 1, x)
                rhs = (x / (2 * (n + 1))) * psum(n, K + 1, x)
                assert lhs < rhs if K >= 1 else lhs == rhs
    return checked


if __name__ == "__main__":
    s1 = verify_symbolic_identities()
    s2 = verify_pythagorean_witnesses()
    s3 = verify_four_corner_floors()
    s4 = verify_continuous_monotone_boxes()
    s5_n, s5_floor = verify_v1_grid_and_remainder()
    s6 = verify_site3_lattice_gauge()
    s7 = verify_partial_sum_identities()
    print(f"Suite 1 (SymPy identities): {len(s1)}/11 exact 0 residual")
    print(f"Suite 2 (Pythagorean witnesses): {s2} witnesses verified across all 3 sites")
    print(f"Suite 3 (Four-corner continuous floors + v1 (100,0.01) refutation): {len(s3)} rectangles verified")
    print(f"Suite 4 (Zero-gap continuous monotone boxes on (0,14]): {s4} boxes certified")
    print(f"Suite 5 (v1 grid + Remark 5.1 remainder): {s5_n} points certified")
    print(f"Suite 6 (Site 3 2D LGT string-tension/plaquette): {s6} points certified")
    print(f"Suite 7 (Finite partial-sum recurrence/deriv/ratio, +/- x): {s7} checks passed")
    print("ALL 7 EXACT ZERO-FLOAT SUITES PASSED.")

#!/usr/bin/env python3
"""Independent complex contour-integral and proof-stream controls for cubic-kreiss-power-bounds.

Audits the C++ outward-interval verifier (`verify.cpp`) against an independent
Python implementation of the rational contour-interpolant predicate
`HasPolyDivContourBound` from `TruthMines/CubicKreissPowerBounds/CubicBounds.lean`:

  (R / (2 * pi * (R - 1))) * int_0^{2*pi} |N(R e^{i theta}) / D(R e^{i theta})| d theta

explicitly checking both the root-interpolation condition `N(b_j) = b_j^k * D(b_j)`
for `j = 1, 2, 3` (equivalent to `(X - b_1)(X - b_2)(X - b_3) | (X^k * D - N)` for
distinct roots) and direct contour quadrature across all witness families
(full-power Takenaka-Malmquist, even-power squared half-degree Takenaka-Malmquist,
odd-power principal-sqrt squared Takenaka-Malmquist, Newton-Blaschke, and
Szego-Poisson), plus fail-closed rejection of tampered `TMCKP001` proof streams.
"""

from __future__ import annotations

import cmath
from fractions import Fraction
import itertools
import math
import struct
import subprocess
import sys
from typing import Callable


def require(cond: bool, message: str) -> None:
    if not cond:
        raise RuntimeError(message)


def quad_contour_norm(
    b_roots: tuple[complex, complex, complex],
    k: int,
    radius: float,
    eval_n: Callable[[complex], complex],
    eval_d: Callable[[complex], complex],
    n_quad: int = 1024,
) -> float:
    """Verify root interpolation N(b_j) = b_j^k D(b_j) and evaluate normalized L1 contour integral."""
    for bj in b_roots:
        lhs = eval_n(bj)
        rhs = (bj**k) * eval_d(bj)
        scale = max(1.0, abs(lhs), abs(rhs))
        require(
            abs(lhs - rhs) <= 1e-9 * scale,
            f"Interpolant fails (X - b_j) | (X^k D - N): |N(b_j) - b_j^k D(b_j)| = {abs(lhs - rhs)}",
        )
    total = 0.0
    two_pi = 2.0 * math.pi
    for m in range(n_quad):
        theta = two_pi * (m + 0.5) / float(n_quad)
        z = cmath.rect(radius, theta)
        dz = eval_d(z)
        require(abs(dz) > 1e-12, "Denominator vanished on contour")
        total += abs(eval_n(z) / dz)
    return (radius / (radius - 1.0)) * (total / float(n_quad))


def poly_interp_3(
    pts: tuple[complex, complex, complex],
    vals: tuple[complex, complex, complex],
) -> Callable[[complex], complex]:
    p1, p2, p3 = pts
    v1, v2, v3 = vals
    d12 = (v2 - v1) / (p2 - p1)
    d13 = (v3 - v1) / (p3 - p1)
    d123 = (d13 - d12) / (p3 - p2)
    return lambda z: v1 + d12 * (z - p1) + d123 * (z - p1) * (z - p2)


def best_independent_poly_div_contour(b1: complex, b2: complex, b3: complex, k: int) -> float:
    """Minimum true HasPolyDivContourBound L1 integral over all exact rational witness families."""
    roots = (b1, b2, b3)
    best = float("inf")
    alphas = (0.25, 0.5, 0.6, 0.75, 0.8, 1.0, 1.2, 1.5, 2.0, 3.0)

    for alpha in alphas:
        r = 1.0 + alpha / float(k)
        r2 = r * r

        # Family A: Direct Takenaka-Malmquist (scaled by k^3 so |D(z)| = O(1) for all k)
        kf = float(k)

        def d_tm(z: complex, r2_v: float = r2, k_v: float = kf) -> complex:
            return (
                (k_v * (r2_v - b1.conjugate() * z))
                * (k_v * (r2_v - b2.conjugate() * z))
                * (k_v * (r2_v - b3.conjugate() * z))
            )

        n_tm = poly_interp_3(roots, tuple((bj**k) * d_tm(bj) for bj in roots))  # type: ignore[arg-type]
        best = min(best, quad_contour_norm(roots, k, r, n_tm, d_tm))

        # Family B: Even-k squared half-power TM (N = N_{k/2}^2, D = D_tm^2)
        if k % 2 == 0:
            n_half = poly_interp_3(roots, tuple((bj ** (k // 2)) * d_tm(bj) for bj in roots))  # type: ignore[arg-type]
            best = min(
                best,
                quad_contour_norm(
                    roots,
                    k,
                    r,
                    lambda z, nh=n_half: nh(z) * nh(z),
                    lambda z, dt=d_tm: dt(z) * dt(z),
                ),
            )
        else:
            # Odd-k principal-branch square-root squared TM: w_j^2 = b_j^k
            ws = tuple(cmath.sqrt(bj**k) for bj in roots)
            n_sqrt = poly_interp_3(roots, tuple(wj * d_tm(bj) for wj, bj in zip(ws, roots)))  # type: ignore[arg-type]
            best = min(
                best,
                quad_contour_norm(
                    roots,
                    k,
                    r,
                    lambda z, ns=n_sqrt: ns(z) * ns(z),
                    lambda z, dt=d_tm: dt(z) * dt(z),
                ),
            )

        # Family C: Szego-Poisson kernel-squared Lagrange interpolant
        #   D_sz(z) = prod_j (R^2 - conj(b_j) z)^2
        def d_sz(z: complex, dt: Callable[[complex], complex] = d_tm) -> complex:
            v = dt(z)
            return v * v

        def n_sz(z: complex, r2_v: float = r2, k_v: float = kf) -> complex:
            acc = 0j
            for j in range(3):
                bj = roots[j]
                other = [roots[l] for l in range(3) if l != j]
                lag = ((z - other[0]) / (bj - other[0])) * ((z - other[1]) / (bj - other[1]))
                own_sq = (k_v * (r2_v - bj.conjugate() * z)) / (k_v * (r2_v - abs(bj) ** 2))
                other_d = (k_v * (r2_v - other[0].conjugate() * z)) * (k_v * (r2_v - other[1].conjugate() * z))
                acc += (bj**k) * lag * (own_sq * own_sq) * (other_d * other_d) * ((k_v * (r2_v - abs(bj) ** 2)) ** 2)
            return acc

        best = min(best, quad_contour_norm(roots, k, r, n_sz, d_sz))

        # Family D: Newton-Blaschke across permutations (scaled by k^6 matching d_sz)
        for p0, p1, p2 in itertools.permutations(roots):
            f0 = p0**k
            f01 = (p1**k - f0) / (p1 - p0)
            s0 = kf * (r2 - abs(p0) ** 2)
            s1 = kf * (r2 - abs(p1) ** 2)
            s2 = kf * (r2 - abs(p2) ** 2)

            def n_nb_exact(
                z: complex,
                q0: complex = p0,
                q1: complex = p1,
                q2: complex = p2,
                c0: complex = f0,
                t0: float = s0,
                t1: float = s1,
                t2: float = s2,
                r2_v: float = r2,
                k_v: float = kf,
            ) -> complex:
                d0 = k_v * (r2_v - q0.conjugate() * z)
                d1 = k_v * (r2_v - q1.conjugate() * z)
                d2 = k_v * (r2_v - q2.conjugate() * z)
                b0_at_1 = (t0 / (k_v * (r2_v - q0.conjugate() * q1))) ** 2
                b0_at_2 = (t0 / (k_v * (r2_v - q0.conjugate() * q2))) ** 2
                b1_at_2 = (t1 / (k_v * (r2_v - q1.conjugate() * q2))) ** 2
                rem1 = ((q1**k) - c0 * b0_at_1) / (q1 - q0)
                rem2 = (((q2**k) - c0 * b0_at_2) - rem1 * (q2 - q0) * b1_at_2) / ((q2 - q0) * (q2 - q1))
                return (
                    c0 * (t0**2) * (d1**2) * (d2**2)
                    + rem1 * (z - q0) * (t1**2) * (d0**2) * (d2**2)
                    + rem2 * (z - q0) * (z - q1) * (t2**2) * (d0**2) * (d1**2)
                )

            best = min(best, quad_contour_norm(roots, k, r, n_nb_exact, d_sz, n_quad=512))

    return best


def query_cpp_point(
    verify_bin: str,
    exact_k: int,
    k0: int,
    coords: tuple[tuple[int, int], tuple[int, int], tuple[int, int], tuple[int, int], tuple[int, int]],
) -> tuple[str, float]:
    argv = [verify_bin, "--query-point", str(exact_k), str(k0)]
    for num, den in coords:
        argv.extend([str(num), str(den)])
    proc = subprocess.run(argv, capture_output=True, text=True, check=False, timeout=30)
    require(proc.returncode == 0, f"--query-point failed ({proc.returncode}): {proc.stderr}")
    out = proc.stdout.strip()
    if out == "INFEASIBLE":
        return ("INFEASIBLE", 0.0)
    parts = out.split()
    require(
        len(parts) >= 4 and parts[0] == "BOUND_SCALED" and parts[2] == "SCALE",
        f"Unexpected --query-point output: {out!r}",
    )
    scaled = int(parts[1])
    scale = int(parts[3])
    return (out, float(scaled) / float(scale))


def build_minimal_infeasible_stream(magic: bytes, t_num: int, t_den: int, blocks: list[tuple[int, int]]) -> bytes:
    buf = bytearray()
    buf.extend(magic)
    buf.extend(struct.pack("<III", t_num, t_den, len(blocks)))
    for k_lo, k_hi in blocks:
        buf.extend(struct.pack("<II", k_lo, k_hi))
        buf.append(0x00)
    return bytes(buf)


def run_stream_check(verify_bin: str, payload: bytes, extra_args: list[str]) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(
        [verify_bin, "-", *extra_args],
        input=payload,
        capture_output=True,
        check=False,
        timeout=30,
    )


def main() -> int:
    require(len(sys.argv) == 2, "Usage: controls.py <path-to-verify-binary>")
    verify_bin = sys.argv[1]

    test_points = [
        ("triple-near-coalescence-k3", 3, 1536, ((1, 2), (1, 10), (1, 5), (1, 5), (-3, 10))),
        ("even-power-cluster-k4", 4, 1536, ((1, 1), (1, 4), (1, 2), (2, 1), (3, 2))),
        ("separated-saddle-unit4-tm-k7", 1000, 1536, ((1, 2), (1, 100), (17, 4), (-1, 5), (5837, 500))),
        ("medium-power-k50", 50, 1536, ((3, 2), (1, 5), (3, 10), (-2, 5), (7, 10))),
        ("high-power-k2000", 2000, 1536, ((3, 2), (1, 5), (3, 10), (-2, 5), (1, 2))),
    ]

    for label, k, k0, coords in test_points:
        raw_out, cpp_ub = query_cpp_point(verify_bin, k, k0, coords)
        require(raw_out != "INFEASIBLE", f"{label}: unexpectedly reported INFEASIBLE")
        require(cpp_ub <= 6.749, f"{label}: C++ bound {cpp_ub:.6f} exceeds 6749/1000")

        x1 = float(Fraction(*coords[0]))
        dx2 = float(Fraction(*coords[1]))
        dy2 = float(Fraction(*coords[2]))
        dx3 = float(Fraction(*coords[3]))
        dy3 = float(Fraction(*coords[4]))
        b1 = complex(1.0 - x1 / k, 0.0)
        b2 = complex(1.0 - (x1 + dx2) / k, dy2 / k)
        b3 = complex(1.0 - (x1 + dx3) / k, dy3 / k)
        true_min_l1 = best_independent_poly_div_contour(b1, b2, b3, k)
        require(
            true_min_l1 <= cpp_ub + 1e-5,
            f"{label}: unsound C++ upper bound {cpp_ub:.6f} < min valid contour L1 integral {true_min_l1:.6f}",
        )

    # Separated-root saddle check: unweighted TM Cauchy-Schwarz is ~6.7648 > 6.75,
    # whereas verify.cpp resolves it below 6.20 via witness family 11 (4th-root-of-unity weighted TM):
    saddle_out, saddle_ub = query_cpp_point(
        verify_bin, 1000, 1536, ((1, 2), (1, 100), (17, 4), (-1, 5), (5837, 500))
    )
    require(saddle_ub < 6.20, f"Expected unit-weight TM saddle bound < 6.20, got {saddle_ub:.6f} ({saddle_out})")

    # Asymptotic 1/k-slice query (exact_k = 0, K0 = 1536 covering all k >= 1536):
    slice_out, slice_ub = query_cpp_point(
        verify_bin, 0, 1536, ((3, 2), (1, 5), (3, 10), (-2, 5), (1, 2))
    )
    require(slice_out != "INFEASIBLE", "1/k-slice query unexpectedly INFEASIBLE")
    require(slice_ub <= 6.749, f"1/k-slice bound {slice_ub:.6f} exceeds 6749/1000")
    true_asymp = best_independent_poly_div_contour(
        complex(1.0 - 1.5 / 2000.0, 0.0),
        complex(1.0 - 1.7 / 2000.0, 0.3 / 2000.0),
        complex(1.0 - 1.1 / 2000.0, 0.5 / 2000.0),
        2000,
    )
    require(
        true_asymp <= slice_ub + 1e-5,
        f"1/k-slice bound {slice_ub:.6f} < k=2000 instance contour integral {true_asymp:.6f}",
    )

    # Infeasible domain pruning check (x1 = 10 at k = 3 => r1 = 1 - 10/3 < 0 => INFEASIBLE):
    inf_out, _ = query_cpp_point(verify_bin, 3, 1536, ((10, 1), (0, 1), (0, 1), (0, 1), (0, 1)))
    require(inf_out == "INFEASIBLE", f"Expected INFEASIBLE for r1 < 0, got {inf_out!r}")

    # Fail-closed tampered binary stream negative controls:
    bad_magic = build_minimal_infeasible_stream(b"BADMAGIC", 6749, 1000, [(3, 0)])
    require(run_stream_check(verify_bin, bad_magic, ["6749", "1000"]).returncode != 0, "Bad magic accepted")

    bad_rat = build_minimal_infeasible_stream(b"TMCKP001", 6999, 1000, [(3, 0)])
    require(run_stream_check(verify_bin, bad_rat, ["6749", "1000"]).returncode != 0, "Bad rational accepted")

    bad_sched = build_minimal_infeasible_stream(b"TMCKP001", 6749, 1000, [(4, 0)])
    require(run_stream_check(verify_bin, bad_sched, ["6749", "1000"]).returncode != 0, "k=4 start accepted")

    false_infeas = build_minimal_infeasible_stream(b"TMCKP001", 6749, 1000, [(3, 0)])
    require(run_stream_check(verify_bin, false_infeas, ["6749", "1000"]).returncode != 0, "False 0x00 accepted")

    r_trunc = run_stream_check(verify_bin, b"TMCKP001\x5d\x1a\x00\x00", ["6749", "1000"])
    require(r_trunc.returncode != 0, "Truncated stream accepted")

    print("cubic-kreiss contour and tampered-stream controls passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

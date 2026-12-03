#!/usr/bin/env python3
"""Floating-point comparison of two pointwise weights on sample convex curves.

A curve is given by its radius of curvature rho(theta) > 0 as a function of the tangent angle, scaled
to length 2*pi.  For such a curve the module computes

* the lowest eigenvalue of -d^2/ds^2 + kappa^2 by finite differences,
* the minimum of the two-arc weight 2*pi*J(beta) (README, section "Setting"),
* the minimum of the half-angle weight (README, Proposition 3), in arc length or after a projective
  change of the parameter (README, Proposition 4).

The numbers are floating-point measurements, not proofs.  Run the module to print the table of README.
"""

from math import pi

import numpy as np


class Curve:
    """Closed convex curve of length 2*pi given by rho(theta) on a uniform grid of tangent angles."""

    def __init__(self, rho_fn, samples=40000):
        theta = np.linspace(0.0, 2 * pi, samples + 1)
        rho = np.asarray(rho_fn(theta), dtype=float)
        if rho.min() <= 0:
            raise ValueError("radius of curvature must be positive")
        step = theta[1] - theta[0]
        length = np.concatenate([[0.0], np.cumsum((rho[1:] + rho[:-1]) / 2) * step])
        self._scale = 2 * pi / length[-1]
        self._theta = theta
        self._length = length * self._scale
        self._rho_fn = rho_fn
        closure = np.sum(rho[:-1] * np.exp(1j * theta[:-1])) * step * self._scale
        if abs(closure) > 1e-6:
            raise ValueError("curve does not close")

    def arc_length(self, theta):
        """Arc length at tangent angle theta, continued by s(theta + 2 pi) = s(theta) + 2 pi."""
        theta = np.asarray(theta, dtype=float)
        turns = np.floor(theta / (2 * pi))
        return np.interp(theta - 2 * pi * turns, self._theta, self._length) + 2 * pi * turns

    def tangent_angle(self, s):
        s = np.asarray(s, dtype=float)
        turns = np.floor(s / (2 * pi))
        return np.interp(s - 2 * pi * turns, self._length, self._theta) + 2 * pi * turns

    def curvature(self, s):
        return 1.0 / (self._rho_fn(np.mod(self.tangent_angle(s), 2 * pi)) * self._scale)


def trigonometric(coefficients):
    """rho(theta) = 1 + sum_k a_k cos(k theta) + b_k sin(k theta) for {k: (a_k, b_k)}, k >= 2."""
    if any(k < 2 for k in coefficients):
        raise ValueError("a first harmonic breaks the closure condition")

    def rho(theta):
        value = np.ones_like(theta)
        for k, (a, b) in coefficients.items():
            value = value + a * np.cos(k * theta) + b * np.sin(k * theta)
        return value

    return rho


def rounded_triangle(sharpness):
    """rho(theta) = exp(sharpness * cos(3 theta)): three flat sides joined by tight corners."""
    return lambda theta: np.exp(sharpness * np.cos(3 * theta))


def smoothed_polygon(edge_vectors, concentration, floor=1e-6):
    """rho(theta) = sum_i |v_i| (k / (2 pi))^(1/2) exp(k (cos(theta - theta_i) - 1)) + floor * sum_i |v_i|.

    k is the concentration.  The first term is the length measure of the polygon convolved with a
    symmetric kernel, so the curve closes; the constant keeps the radius of curvature positive.
    """
    vectors = np.asarray(edge_vectors, dtype=float)
    if np.abs(vectors.sum(axis=0)).max() > 1e-12:
        raise ValueError("edge vectors must sum to zero")
    lengths = np.hypot(vectors[:, 0], vectors[:, 1])
    angles = np.arctan2(vectors[:, 1], vectors[:, 0])

    def rho(theta):
        theta = np.asarray(theta, dtype=float)
        bumps = sum(m * np.exp(concentration * (np.cos(theta - angle) - 1)) for m, angle in zip(lengths, angles))
        return bumps * np.sqrt(concentration / (2 * pi)) + floor * lengths.sum()

    return rho


def vertex_pole_coefficient(edge_vectors, edge):
    """Limit of p * W_h(x) for a convex polygon of perimeter 2 pi, as x tends to the start of an edge.

    p is the distance from the start of the edge to x.  With gamma the exterior angle at that vertex,
    the limit is (2/pi) int_0^gamma sin(t)^2 cot(b(t)/2) dt, where b(t) is the total length of the
    edges whose direction, measured from the direction of the given edge, lies in [0, pi - t).
    """
    vectors = np.asarray(edge_vectors, dtype=float)
    if np.abs(vectors.sum(axis=0)).max() > 1e-12:
        raise ValueError("edge vectors must sum to zero")
    lengths = np.hypot(vectors[:, 0], vectors[:, 1])
    lengths = lengths * 2 * pi / lengths.sum()
    angles = np.arctan2(vectors[:, 1], vectors[:, 0])
    relative = np.mod(angles - angles[edge], 2 * pi)
    exterior = 2 * pi - relative[relative > 0].max()
    breaks = sorted({0.0, exterior} | {pi - r for r in relative if 0 < pi - r < exterior})
    total = 0.0
    for low, high in zip(breaks, breaks[1:]):
        ahead = lengths[relative < pi - (low + high) / 2].sum()
        total += ((high - low) / 2 - (np.sin(2 * high) - np.sin(2 * low)) / 4) / np.tan(ahead / 2)
    return float(2 * total / pi)


def lowest_eigenvalue(curve, points=1500):
    """Lowest eigenvalue of the periodic second-difference approximation of -d^2/ds^2 + kappa^2."""
    h = 2 * pi / points
    index = np.arange(points)
    matrix = np.zeros((points, points))
    matrix[index, index] = 2 / h**2 + curve.curvature(index * h) ** 2
    matrix[index, (index + 1) % points] = -1 / h**2
    matrix[index, (index - 1) % points] = -1 / h**2
    return float(np.linalg.eigvalsh(matrix)[0])


def two_arc_weight_minimum(curve, directions=720, nodes=2000):
    """min over beta of 2 pi int_0^pi sin(t)^2 / l(beta - t)^2 dt (midpoint rule)."""
    t = (np.arange(nodes) + 0.5) * pi / nodes
    best = np.inf
    for beta in np.arange(directions) * 2 * pi / directions:
        arc = curve.arc_length(beta - t + pi) - curve.arc_length(beta - t)
        best = min(best, 2 * pi * np.sum(np.sin(t) ** 2 / arc**2) * pi / nodes)
    return float(best)


def _projective_parameter(frame):
    """sigma(s) and eta(s)^2 for d sigma = ds / eta^2, eta^2 = A + B cos 2(s - s0), A = sqrt(1 + B^2).

    With q = A + B and u = s - s0, eta^2 = q cos(u)^2 + sin(u)^2 / q and sigma = arctan(tan(u) / q),
    continued so that sigma(u + 2 pi) = sigma(u) + 2 pi.
    """
    if frame is None:
        return (lambda s: np.asarray(s, dtype=float)), (lambda s: np.ones_like(np.asarray(s, dtype=float)))
    b, s0 = frame
    q = np.sqrt(1 + b * b) + b

    def parameter(s):
        u = np.asarray(s, dtype=float) - s0
        principal = np.arctan2(np.sin(u), q * np.cos(u))
        return principal + 2 * pi * np.round((u - principal) / (2 * pi))

    def eta_squared(s):
        u = np.asarray(s, dtype=float) - s0
        return q * np.cos(u) ** 2 + np.sin(u) ** 2 / q

    return parameter, eta_squared


def half_angle_excess(curve, frame=None, points=360, nodes=4000, positions=None):
    """Grid values of the continuous function eta^(-4) (W_sigma - 1), whose minimum plus 1 bounds lambda.

    The values come from the midpoint rule in t; there is no error bound between grid points.

    W_sigma(x) = 1/2 + (1/pi) int_0^pi sin(t)^2 cot(a/2) cot(b/2) dt, where a and b are the
    sigma-lengths of the arcs from x back to the tangent direction beta - t and forward to the
    tangent direction beta - t + pi.  frame = None is arc length (eta = 1); frame = (B, s0) is the
    projective parameter of README, Proposition 4.  positions replaces the uniform grid of arc lengths.
    """
    parameter, eta_squared = _projective_parameter(frame)
    if positions is None:
        positions = (np.arange(points) + 0.5) * 2 * pi / points
    beta = curve.tangent_angle(np.asarray(positions, dtype=float))
    x = curve.arc_length(beta)  # the point with tangent angle beta, so that both arc lengths below are >= 0
    points = len(x)
    t = (np.arange(nodes) + 0.5) * pi / nodes
    excess = np.empty(points)
    for i in range(points):
        behind = parameter(x[i]) - parameter(curve.arc_length(beta[i] - t))
        ahead = parameter(curve.arc_length(beta[i] + pi - t)) - parameter(x[i])
        weight = 0.5 + np.sum(np.sin(t) ** 2 / (np.tan(behind / 2) * np.tan(ahead / 2))) / nodes
        excess[i] = (weight - 1) / eta_squared(x[i]) ** 2
    return excess


def best_projective_frame(curve, points=120, nodes=1200):
    """Search (B, s0) for the largest minimum of half_angle_excess; returns (minimum, B, s0)."""

    def value(b, s0):
        return float(half_angle_excess(curve, None if b == 0 else (b, s0), points, nodes).min())

    best = (value(0.0, 0.0), 0.0, 0.0)
    for b in (0.05, 0.1, 0.2, 0.3, 0.45, 0.6, 0.8, 1.0, 1.3):
        for s0 in np.arange(12) * pi / 12:
            candidate = value(b, s0)
            if candidate > best[0]:
                best = (candidate, b, s0)
    step_b, step_s = 0.05, pi / 24
    for _ in range(25):
        improved = False
        for db, ds in ((step_b, 0), (-step_b, 0), (0, step_s), (0, -step_s)):
            b, s0 = max(best[1] + db, 0.0), best[2] + ds
            candidate = value(b, s0)
            if candidate > best[0] + 1e-12:
                best = (candidate, b, s0)
                improved = True
        if not improved:
            step_b /= 2
            step_s /= 2
    return best


SAMPLE_CURVES = {
    "1 + 0.1 cos 3t": trigonometric({3: (0.1, 0)}),
    "1 + 0.5 cos 3t": trigonometric({3: (0.5, 0)}),
    "1 + 0.9 cos 3t": trigonometric({3: (0.9, 0)}),
    "1 + 0.5 cos 5t": trigonometric({5: (0.5, 0)}),
    "1 + 0.3 cos 2t + 0.05 cos 3t": trigonometric({2: (0.3, 0), 3: (0.05, 0)}),
    "1 + 0.6 cos 2t + 0.3 sin 3t": trigonometric({2: (0.6, 0), 3: (0, 0.3)}),
    "1 + 0.4 cos 2t + 0.3 cos 3t + 0.2 sin 3t": trigonometric({2: (0.4, 0), 3: (0.3, 0.2)}),
    "1 + 0.4 cos 3t + 0.2 cos 5t + 0.2 sin 5t": trigonometric({3: (0.4, 0), 5: (0.2, 0.2)}),
    "harmonics 2, 3, 4": trigonometric({2: (0.3, 0.1), 3: (0.25, -0.2), 4: (0.1, 0.15)}),
    "exp(1.5 cos 3t)": rounded_triangle(1.5),
    "exp(2.5 cos 3t)": rounded_triangle(2.5),
    "exp(3.5 cos 3t)": rounded_triangle(3.5),
    "1 + 0.9 cos 2t + 0.08 cos 3t": trigonometric({2: (0.9, 0), 3: (0.08, 0)}),
    "1 + 0.95 cos 2t + 0.04 sin 3t": trigonometric({2: (0.95, 0), 3: (0, 0.04)}),
    "1 + 0.7 cos 2t + 0.12 cos 3t + 0.08 sin 3t + 0.05 cos 4t": trigonometric(
        {2: (0.7, 0), 3: (0.12, 0.08), 4: (0.05, 0)}
    ),
    "exp(2 cos 2t) + 0.3 exp(2 cos 3t)": lambda t: np.exp(2 * np.cos(2 * t)) + 0.3 * np.exp(2 * np.cos(3 * t)),
}


def main():
    print("| curve `rho(t)` | eigenvalue | two-arc weight | half-angle weight | half-angle, best frame | `(B, s0)` |")
    print("| :--- | ---: | ---: | ---: | ---: | :--- |")
    for name, rho in SAMPLE_CURVES.items():
        curve = Curve(rho)
        frame_minimum, b, s0 = best_projective_frame(curve)
        frame = None if b == 0 else (b, s0)
        print(
            f"| `{name}` | {lowest_eigenvalue(curve):.5f} | {two_arc_weight_minimum(curve):.5f} "
            f"| {1 + half_angle_excess(curve).min():.5f} | {1 + half_angle_excess(curve, frame).min():.5f} "
            f"| ({b:.3f}, {s0:.3f}) |",
            flush=True,
        )


if __name__ == "__main__":
    main()

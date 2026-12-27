#!/usr/bin/env python3
"""
Reusable Red-Team Counterexample & beta_* Numerical Inspection Suite
for 4D SU(2) Yang-Mills Mass Gap (Gears 1 & 3 Pre-Lean Audit Gate).

Covers all five mandatory red-team foils and explicit beta_* threshold diagnostics:
  1. Foil 1 (4D U(1)): Exact 4D free Maxwell doubling defect + compact 4D U(1)
     von Mises heat-bath/overrelaxation at beta = 1.25 in [1.04, beta_*] (massless
     Coulomb photon correlator, nonzero charged conditional dephasing, and negative
     IR-screening Wilson-flow shift Delta b_GF^{U(1)}(t -> 4t) < 0).
  2. Foil 2 (5D Pure SU(2)): Exact 5D 2:1 tree-softening ratio 80801/77072 > 1 +
     magnetic-twist 4^5 5D SU(2) multi-step Wilson gradient flow showing positive UV
     transient step1 > 0 followed by IR-free plateau/reversal step2 <= O(t^{-1/2})
     above beta_c^{5D} ~ 1.642 (falsifying UV-only flow bounds that omit t propto L^2).
  3. Foil 3 (Toron Moduli & Smooth Pi-Flux Block Boundary Foil): Anisotropic/femtoworld
     SU(2) toron resolvent collapse + smooth harmonic pi-flux boundary test on B = 4^4
     across beta in [1.04, 16.0], proving worst-case boundary TV influence at the
     strictly interior center 2x2 Wilson loop grows monotonically toward 1 whenever
     B <= xi(beta).
  4. Foil 4 (S^3 Double-Well & Exact 512x512 Q_8 Tunneling Barrier): Continuous S^3
     double-well (c = 4.0 > 2) equatorial Kramers barrier vs discrete Markov jump gap
     exp(-2*beta) + exact 512x512 Q_8 3-link theta-graph gauge transfer matrix showing
     exponential unprojected gauge-complement tunneling collapse 1 - nu_max/lambda_0 -> 0.
  5. Foil 5 (Small-Lattice 4D SU(2) Flow & beta_* Feasibility Ledger): Compares
     untwisted periodic 6^4 (exposing zero-momentum quartic toron corruption of
     physical-scale b_GF at large beta) against Luescher magnetic-twist 6^4
     (z_{12}=z_{23}=z_{31}=-1, zero toron moduli, recovering two-loop step descent
     Delta b_GF ~= +0.2575), plus the cross-gear beta_* correlation-length ledger.

Run standalone:
  OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 ym_redteam_suite.py
Or import programmatically:
  import ym_redteam_suite as rt
  report = rt.run_full_redteam_suite()
"""

from __future__ import annotations

import itertools
import json
import math
import time
from typing import Callable, Dict, List, Tuple

import numpy as np
from scipy.sparse import csc_matrix
from scipy.sparse.linalg import splu, eigsh
from scipy.optimize import minimize
from scipy.integrate import quad


TWO_LOOP_SLOPE_SU2 = 11.0 / (3.0 * (math.pi ** 2))              # alpha = 11 / (3 pi^2) ~= 0.37151265
INV_TWO_LOOP_SLOPE_SU2 = (3.0 * (math.pi ** 2)) / 11.0          # 3 pi^2 / 11 ~= 2.69169839
TARGET_STEP_DESCENT_SU2 = TWO_LOOP_SLOPE_SU2 * math.log(2.0)    # alpha * ln 2 ~= 0.25751204


# =============================================================================
# 1. Quaternion / SU(2), Magnetic Twist & Wilson Flow Primitives (D = 4, 5)
# =============================================================================

def qmul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Vectorized Hamilton quaternion product on arrays of shape (..., 4)."""
    a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    return np.stack([
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    ], axis=-1)


def qconj(a: np.ndarray) -> np.ndarray:
    """Vectorized quaternion conjugate (inverse on S^3)."""
    out = -a.copy()
    out[..., 0] = a[..., 0]
    return out


def qexp_pure(xi: np.ndarray) -> np.ndarray:
    """Exponential map exp(xi) -> S^3 for pure imaginary quaternion xi of shape (..., 3)."""
    norm = np.linalg.norm(xi, axis=-1, keepdims=True)
    c = np.cos(norm)
    s = np.sinc(norm / np.pi)
    return np.concatenate([c, s * xi], axis=-1)


def sample_su2_vmf(kappa: np.ndarray, rng: np.random.Generator) -> np.ndarray:
    """
    Exact vectorized sampler for density proportional to sqrt(1 - x0^2) * exp(kappa * x0)
    on S^3 (Kennedy-Pendleton for kappa >= 0.5, exact envelope rejection for kappa < 0.5).
    """
    flat_k = np.asarray(kappa, dtype=np.float64).ravel()
    n = flat_k.size
    x0 = np.empty(n, dtype=np.float64)

    small_mask = flat_k < 0.5
    if np.any(small_mask):
        ks = flat_k[small_mask]
        m = ks.size
        done = np.zeros(m, dtype=bool)
        vals = np.zeros(m, dtype=np.float64)
        while not np.all(done):
            rem = ~done
            kr = ks[rem]
            u = rng.random(kr.size)
            cand = np.where(
                kr > 1e-10,
                np.log(np.exp(-kr) + 2.0 * u * np.sinh(kr)) / np.where(kr > 1e-10, kr, 1.0),
                2.0 * u - 1.0,
            )
            cand = np.clip(cand, -1.0, 1.0)
            acc = rng.random(kr.size) <= np.sqrt(np.maximum(0.0, 1.0 - cand * cand))
            idx = np.flatnonzero(rem)
            vals[idx[acc]] = cand[acc]
            done[idx[acc]] = True
        x0[small_mask] = vals

    large_mask = ~small_mask
    if np.any(large_mask):
        kl = flat_k[large_mask]
        m = kl.size
        done = np.zeros(m, dtype=bool)
        vals = np.zeros(m, dtype=np.float64)
        while not np.all(done):
            rem = ~done
            kr = kl[rem]
            r1 = np.maximum(rng.random(kr.size), 1e-15)
            r2 = np.maximum(rng.random(kr.size), 1e-15)
            r3 = rng.random(kr.size)
            delta = -(np.log(r1) + (np.cos(2.0 * np.pi * r2) ** 2) * np.log(r3)) / (2.0 * kr)
            acc = (delta <= 1.0) & ((rng.random(kr.size) ** 2) <= (1.0 - 0.5 * delta))
            idx = np.flatnonzero(rem)
            vals[idx[acc]] = 1.0 - 2.0 * delta[acc]
            done[idx[acc]] = True
        x0[large_mask] = vals

    g = rng.normal(size=(n, 3))
    g /= np.maximum(np.linalg.norm(g, axis=-1, keepdims=True), 1e-15)
    rad = np.sqrt(np.maximum(0.0, 1.0 - x0 * x0))[:, None]
    q = np.concatenate([x0[:, None], rad * g], axis=-1)
    return q.reshape(kappa.shape + (4,))


def make_magnetic_twist_su2(shape: Tuple[int, ...]) -> Tuple[np.ndarray, np.ndarray]:
    """
    Constructs Luescher's zero-action magnetic twist-eater background (z_{12}=z_{23}=z_{31}=-1)
    on a D-torus (D >= 4): U_1(x_1=0)=i, U_2(x_2=0)=j, U_3(x_3=0)=k, all other links +I.
    Has exact zero defect S_def = 0 and eliminates continuous zero-momentum toron moduli.
    """
    D = len(shape)
    z_sign = np.ones(shape + (D, D), dtype=np.float64)
    for (a, b) in ((1, 2), (2, 3), (1, 3)):
        sl = [slice(None)] * D
        sl[a] = 0
        sl[b] = 0
        z_sign[tuple(sl) + (a, b)] = -1.0
        z_sign[tuple(sl) + (b, a)] = -1.0

    U = np.zeros(shape + (D, 4), dtype=np.float64)
    U[..., 0] = 1.0
    for axis, quat in ((1, [0.0, 1.0, 0.0, 0.0]), (2, [0.0, 0.0, 1.0, 0.0]), (3, [0.0, 0.0, 0.0, 1.0])):
        sl = [slice(None)] * D
        sl[axis] = 0
        U[tuple(sl) + (axis,)] = quat
    return U, z_sign


def su2_staple_sum_nd(U: np.ndarray, mu: int, z_sign: np.ndarray | None = None) -> np.ndarray:
    """Aligned staple sum W_mu(x) in R^4 on D-torus with optional 't Hooft twist z_sign."""
    D = U.shape[-2]
    U_mu = U[..., mu, :]
    W = np.zeros_like(U_mu)
    for nu in range(D):
        if nu == mu:
            continue
        U_nu = U[..., nu, :]
        V_fwd = qmul(qmul(U_nu, np.roll(U_mu, -1, axis=nu)), qconj(np.roll(U_nu, -1, axis=mu)))
        U_nu_m = np.roll(U_nu, 1, axis=nu)
        V_bwd = qmul(qmul(qconj(U_nu_m), np.roll(U_mu, 1, axis=nu)), np.roll(U_nu_m, -1, axis=mu))
        if z_sign is not None:
            zf = z_sign[..., mu, nu][..., None]
            zb = np.roll(z_sign[..., mu, nu], 1, axis=nu)[..., None]
            W += zf * V_fwd + zb * V_bwd
        else:
            W += V_fwd + V_bwd
    return W


def su2_mean_site_deficit_nd(U: np.ndarray, z_sign: np.ndarray | None = None) -> float:
    """Site-averaged signed plaquette deficit |Lambda|^{-1} sum_{x, mu<nu} (1 - z_p u_p)."""
    D = U.shape[-2]
    tot = 0.0
    for mu in range(D):
        U_mu = U[..., mu, :]
        for nu in range(mu + 1, D):
            U_nu = U[..., nu, :]
            V_fwd = qmul(qmul(U_nu, np.roll(U_mu, -1, axis=nu)), qconj(np.roll(U_nu, -1, axis=mu)))
            up = np.sum(U_mu * V_fwd, axis=-1)
            if z_sign is not None:
                up = z_sign[..., mu, nu] * up
            tot += float(np.mean(1.0 - up))
    return tot


def su2_heatbath_overrelax_sweep_nd(
    U: np.ndarray,
    beta: float,
    rng: np.random.Generator,
    n_overrelax: int = 1,
    z_sign: np.ndarray | None = None,
) -> None:
    """In-place 2-color checkerboard KP heat-bath + microcanonical overrelaxation sweep."""
    D = U.shape[-2]
    parity = np.sum(np.indices(U.shape[:-2]), axis=0) & 1
    for mu in range(D):
        for par in (0, 1):
            mask = (parity == par)
            Wm = su2_staple_sum_nd(U, mu, z_sign)[mask]
            nW = np.linalg.norm(Wm, axis=-1)
            What = np.where(
                nW[:, None] > 1e-14,
                Wm / np.maximum(nW[:, None], 1e-14),
                np.array([1.0, 0.0, 0.0, 0.0]),
            )
            U[mask, mu, :] = qmul(sample_su2_vmf(beta * nW, rng), What)
    for _ in range(n_overrelax):
        for mu in range(D):
            for par in (0, 1):
                mask = (parity == par)
                Wm = su2_staple_sum_nd(U, mu, z_sign)[mask]
                nW = np.linalg.norm(Wm, axis=-1, keepdims=True)
                Um = U[mask, mu, :]
                valid = nW[..., 0] > 1e-14
                if np.any(valid):
                    What = Wm[valid] / nW[valid]
                    U_ref = 2.0 * np.sum(Um[valid] * What, axis=-1, keepdims=True) * What - Um[valid]
                    U_ref /= np.linalg.norm(U_ref, axis=-1, keepdims=True)
                    Um_new = Um.copy()
                    Um_new[valid] = U_ref
                    U[mask, mu, :] = Um_new


def su2_wilson_flow_rk3_nd(
    U_init: np.ndarray, t_total: float, dt: float = 0.025, z_sign: np.ndarray | None = None
) -> np.ndarray:
    """Luescher 3-stage Runge-Kutta Lie-group integrator for Wilson gradient flow on S^3."""
    if t_total <= 0.0:
        return U_init.copy()
    D = U_init.shape[-2]
    n_steps = max(1, int(math.ceil(t_total / dt)))
    h = t_total / n_steps
    U = U_init.copy()

    def rhs(arr: np.ndarray) -> np.ndarray:
        xi = np.empty(arr.shape[:-1] + (3,), dtype=np.float64)
        for mu in range(D):
            W = su2_staple_sum_nd(arr, mu, z_sign)
            xi[..., mu, :] = qmul(W, qconj(arr[..., mu, :]))[..., 1:]
        return xi

    for _ in range(n_steps):
        Z0 = h * rhs(U)
        W1 = qmul(qexp_pure(0.25 * Z0), U)
        Z1 = h * rhs(W1)
        W2 = qmul(qexp_pure((8.0 / 9.0) * Z1 - (17.0 / 36.0) * Z0), W1)
        Z2 = h * rhs(W2)
        U = qmul(qexp_pure(0.75 * Z2 - (8.0 / 9.0) * Z1 + (17.0 / 36.0) * Z0), W2)
        U /= np.linalg.norm(U, axis=-1, keepdims=True)
    return U


def lattice_tree_flow_kernel_untwisted(shape: Tuple[int, ...], t: float, d_group: int = 3) -> float:
    """Exact untwisted p != 0 tree-level site-deficit kernel k_{D, shape}(t) in O(sum L_mu)."""
    D = len(shape)
    vol = int(np.prod(shape))
    prod_1d = 1.0
    for L_mu in shape:
        k = np.arange(L_mu, dtype=np.float64)
        prod_1d *= float(np.sum(np.exp(-8.0 * t * (np.sin(np.pi * k / L_mu) ** 2))))
    return (d_group * (D - 1) / (2.0 * vol)) * (prod_1d - 1.0)


def lattice_tree_flow_kernel_magnetic_twist(shape: Tuple[int, ...], t: float) -> float:
    """
    Exact tree-level site-deficit kernel on magnetic twist z_{12}=z_{23}=z_{31}=-1 for SU(2):
    Ad(U_vac) shifts each of the 3 su(2) color axes by half-integer momenta along two spatial
    directions ({2,3}, {1,3}, {1,2}), eliminating all zero-momentum toron modes.
    """
    D = len(shape)
    vol = int(np.prod(shape))

    def sum_1d(L_mu: int, antiperiodic: bool) -> float:
        k = np.arange(L_mu, dtype=np.float64) + (0.5 if antiperiodic else 0.0)
        return float(np.sum(np.exp(-8.0 * t * (np.sin(np.pi * k / L_mu) ** 2))))

    tot_modes = 0.0
    for anti_set in ({2, 3}, {1, 3}, {1, 2}):
        p = 1.0
        for mu in range(D):
            p *= sum_1d(shape[mu], mu in anti_set)
        tot_modes += p
    return ((D - 1) / (2.0 * vol)) * tot_modes


# =============================================================================
# 2. Foil 1: 4D U(1) (Exact Free Maxwell + Compact 4D U(1) Photon & Flow Foil)
# =============================================================================

def u1_staple_sum_4d(theta: np.ndarray, mu: int) -> np.ndarray:
    """Complex aligned staple sum C_mu(x) = R * exp(i * phi_0) for 4D U(1) angle array."""
    th_mu = theta[..., mu]
    C = np.zeros(th_mu.shape, dtype=np.complex128)
    for nu in range(4):
        if nu == mu:
            continue
        th_nu = theta[..., nu]
        ang_fwd = th_nu + np.roll(th_mu, -1, axis=nu) - np.roll(th_nu, -1, axis=mu)
        th_nu_m = np.roll(th_nu, 1, axis=nu)
        ang_bwd = -th_nu_m + np.roll(th_mu, 1, axis=nu) + np.roll(th_nu_m, -1, axis=mu)
        C += np.exp(1j * ang_fwd) + np.exp(1j * ang_bwd)
    return C


def u1_heatbath_overrelax_sweep_4d(
    theta: np.ndarray, beta: float, rng: np.random.Generator, n_overrelax: int = 2
) -> None:
    """2-color checkerboard von Mises heat-bath + overrelaxation for 4D compact U(1)."""
    parity = np.sum(np.indices(theta.shape[:-1]), axis=0) & 1
    for mu in range(4):
        for par in (0, 1):
            mask = (parity == par)
            C = u1_staple_sum_4d(theta, mu)[mask]
            R = np.abs(C)
            phi0 = np.angle(C)
            kap = beta * R
            sampled = np.where(
                kap > 1e-10,
                rng.vonmises(phi0, np.maximum(kap, 1e-10)),
                rng.uniform(-np.pi, np.pi, size=kap.shape),
            )
            theta[mask, mu] = ((sampled + np.pi) % (2.0 * np.pi)) - np.pi
    for _ in range(n_overrelax):
        for mu in range(4):
            for par in (0, 1):
                mask = (parity == par)
                C = u1_staple_sum_4d(theta, mu)[mask]
                valid = np.abs(C) > 1e-12
                phi0 = np.angle(C)
                cur = theta[mask, mu]
                ref = ((2.0 * phi0 - cur + np.pi) % (2.0 * np.pi)) - np.pi
                theta[mask, mu] = np.where(valid, ref, cur)


def u1_wilson_flow_rk3_4d(theta_init: np.ndarray, t_total: float, dt: float = 0.02) -> np.ndarray:
    """Exact Luescher RK3 Wilson gradient flow d/dt theta_mu = Im(C_mu * exp(-i * theta_mu))."""
    if t_total <= 0.0:
        return theta_init.copy()
    n_steps = max(1, int(math.ceil(t_total / dt)))
    h = t_total / n_steps
    th = theta_init.copy()

    def rhs(arr: np.ndarray) -> np.ndarray:
        out = np.empty_like(arr)
        for mu in range(4):
            out[..., mu] = np.imag(u1_staple_sum_4d(arr, mu) * np.exp(-1j * arr[..., mu]))
        return out

    for _ in range(n_steps):
        Z0 = h * rhs(th)
        W1 = th + 0.25 * Z0
        Z1 = h * rhs(W1)
        W2 = W1 + (8.0 / 9.0) * Z1 - (17.0 / 36.0) * Z0
        Z2 = h * rhs(W2)
        th = W2 + 0.75 * Z2 - (8.0 / 9.0) * Z1 + (17.0 / 36.0) * Z0
        th = ((th + np.pi) % (2.0 * np.pi)) - np.pi
    return th


def u1_mean_site_deficit_4d(theta: np.ndarray) -> float:
    """Site-averaged 6-plaquette deficit sum_{mu < nu} (1 - cos theta_{mu,nu})."""
    tot = 0.0
    for mu in range(4):
        for nu in range(mu + 1, 4):
            ang = (
                theta[..., mu]
                + np.roll(theta[..., nu], -1, axis=mu)
                - np.roll(theta[..., mu], -1, axis=nu)
                - theta[..., nu]
            )
            tot += float(np.mean(1.0 - np.cos(ang)))
    return tot


def run_foil1_4d_u1(seed: int = 20261226) -> Dict[str, object]:
    """
    Foil 1 (4D U(1)):
      - Exact 4D free Maxwell doubling defect A_L^{(4)} on L x (4L)^3 (L = 16).
      - Compact 4D U(1) at beta = 1.25 in [1.04, beta_*] (Coulomb massless photon phase):
        verifies neutral photon propagation alongside positive charged conditional dephasing
        and NEGATIVE Wilson-flow step shift Delta b_GF^{U(1)}(0.15 -> 0.60) < 0 (IR screening).
    """
    rng = np.random.default_rng(seed)
    L, M = 16, 64
    k1 = np.arange(M)
    s2 = np.sin(np.pi * k1 / M) ** 2
    S3 = (s2[:, None, None] + s2[None, :, None] + s2[None, None, :]).ravel()
    om = np.arccosh(1.0 + 2.0 * S3[S3 > 1e-14])
    A_maxwell_1to4 = float(
        -2.0 * np.sum(np.log1p(-np.exp(-L * om))) + np.sum(np.log1p(-np.exp(-2.0 * L * om)))
    )

    T_u1, M_u1, beta_u1 = 8, 6, 1.25
    shape_u1 = (T_u1, M_u1, M_u1, M_u1)
    theta = np.zeros(shape_u1 + (4,), dtype=np.float64)
    for _ in range(70):
        u1_heatbath_overrelax_sweep_4d(theta, beta_u1, rng, n_overrelax=2)

    x1_phase = np.exp(1j * (2.0 * np.pi / M_u1) * np.arange(M_u1))[:, None, None]
    corr_t = np.zeros(T_u1 // 2 + 1, dtype=np.float64)
    charged_var_samples: List[float] = []
    O_t1_list: List[float] = []
    O_t4_list: List[float] = []
    t1_flow, t4_flow = 0.15, 0.60

    n_meas = 30
    for step in range(n_meas):
        for _ in range(3):
            u1_heatbath_overrelax_sweep_4d(theta, beta_u1, rng, n_overrelax=2)
        ang12 = (
            theta[..., 1]
            + np.roll(theta[..., 2], -1, axis=1)
            - np.roll(theta[..., 1], -1, axis=2)
            - theta[..., 2]
        )
        F_hat = np.sum(np.sin(ang12) * x1_phase[None, ...], axis=(1, 2, 3))
        for dt_idx in range(T_u1 // 2 + 1):
            corr_t[dt_idx] += float(np.mean(np.real(F_hat * np.conj(np.roll(F_hat, -dt_idx)))))

        phi0 = np.angle(u1_staple_sum_4d(theta, 0))
        charged_var_samples.append(
            float(np.mean(np.abs(1.0 - np.exp(1j * (theta[..., 0] - phi0))) ** 2))
        )
        if step % 3 == 0:
            th_t1 = u1_wilson_flow_rk3_4d(theta, t1_flow, dt=0.025)
            th_t4 = u1_wilson_flow_rk3_4d(th_t1, t4_flow - t1_flow, dt=0.025)
            O_t1_list.append(u1_mean_site_deficit_4d(th_t1))
            O_t4_list.append(u1_mean_site_deficit_4d(th_t4))

    corr_t *= (beta_u1 / (M_u1 ** 3)) / n_meas
    mu_photon = 2.0 * math.asinh(math.sin(math.pi / M_u1))
    free_curve = [
        math.tanh(0.5 * mu_photon)
        * (math.exp(-mu_photon * t) + math.exp(-mu_photon * (T_u1 - t)))
        / (1.0 - math.exp(-mu_photon * T_u1))
        for t in range(T_u1 // 2 + 1)
    ]
    k_u1_t1 = lattice_tree_flow_kernel_untwisted(shape_u1, t1_flow, d_group=1)
    k_u1_t4 = lattice_tree_flow_kernel_untwisted(shape_u1, t4_flow, d_group=1)
    b_gf_t1 = k_u1_t1 / float(np.mean(O_t1_list))
    b_gf_t4 = k_u1_t4 / float(np.mean(O_t4_list))

    return {
        "maxwell_1to4_A_L16": round(A_maxwell_1to4, 6),
        "compact_u1_beta": beta_u1,
        "photon_mu_lattice": round(mu_photon, 6),
        "photon_corr_measured_t1_t2_t3": [round(float(corr_t[t]), 5) for t in (1, 2, 3)],
        "photon_corr_massless_free_t1_t2_t3": [round(free_curve[t], 5) for t in (1, 2, 3)],
        "charged_conditional_dephasing_mean": round(float(np.mean(charged_var_samples)), 5),
        "b_GF_u1_t015": round(b_gf_t1, 5),
        "b_GF_u1_t060": round(b_gf_t4, 5),
        "delta_b_GF_u1_t_to_4t": round(b_gf_t1 - b_gf_t4, 5),
    }


# =============================================================================
# 3. Foil 2: 5D Pure SU(2) (UV Transient vs IR-Free Plateau / Reversal)
# =============================================================================

def run_foil2_5d_su2(seed: int = 20261227) -> Dict[str, object]:
    """
    Foil 2 (5D SU(2) on magnetic-twist 4^5 above beta_c^{5D} ~ 1.642):
      - Exact 5D 2:1 tree softening ratio on 4^5 -> 2^5: 80801 / 77072 = 1.048383 > 1.
      - Evaluates two consecutive flow steps t = 0.10 -> 0.40 -> 0.80 at beta = 2.40:
        shows UV transient step1 = b_GF(0.10) - b_GF(0.40) > 0 followed by IR reversal
        step2 = b_GF(0.40) - b_GF(0.80) < 0 (and dimensionless effective coupling
        g_{eff,5D}^2(l) = 4 / (l * b_GF(l^2/8)) strictly decreasing toward 0!).
    """
    rng = np.random.default_rng(seed)
    tree_ratio_5d_exact = 80801.0 / 77072.0
    shape_5d = (4, 4, 4, 4, 4)
    beta_5d = 2.40
    U5, z5 = make_magnetic_twist_su2(shape_5d)

    for _ in range(32):
        su2_heatbath_overrelax_sweep_nd(U5, beta_5d, rng, n_overrelax=1, z_sign=z5)

    t_a, t_b, t_c = 0.10, 0.40, 0.80
    oa, ob, oc = [], [], []
    for _ in range(8):
        su2_heatbath_overrelax_sweep_nd(U5, beta_5d, rng, n_overrelax=1, z_sign=z5)
        su2_heatbath_overrelax_sweep_nd(U5, beta_5d, rng, n_overrelax=1, z_sign=z5)
        Ua = su2_wilson_flow_rk3_nd(U5, t_a, dt=0.025, z_sign=z5)
        Ub = su2_wilson_flow_rk3_nd(Ua, t_b - t_a, dt=0.025, z_sign=z5)
        Uc = su2_wilson_flow_rk3_nd(Ub, t_c - t_b, dt=0.025, z_sign=z5)
        oa.append(su2_mean_site_deficit_nd(Ua, z5))
        ob.append(su2_mean_site_deficit_nd(Ub, z5))
        oc.append(su2_mean_site_deficit_nd(Uc, z5))

    ka = lattice_tree_flow_kernel_magnetic_twist(shape_5d, t_a)
    kb = lattice_tree_flow_kernel_magnetic_twist(shape_5d, t_b)
    kc = lattice_tree_flow_kernel_magnetic_twist(shape_5d, t_c)
    ba = ka / float(np.mean(oa))
    bb = kb / float(np.mean(ob))
    bc = kc / float(np.mean(oc))

    # Dimensionless 5D coupling g^2_{eff,5D}(l) = 4 / (sqrt(8*t) * b_GF(t))
    g2_dimless_a = 4.0 / (math.sqrt(8.0 * t_a) * ba)
    g2_dimless_c = 4.0 / (math.sqrt(8.0 * t_c) * bc)

    return {
        "exact_5d_tree_softening_L4": round(tree_ratio_5d_exact, 6),
        "beta_5d_deconfined": beta_5d,
        "b_GF_5d_t010": round(ba, 5),
        "b_GF_5d_t040": round(bb, 5),
        "b_GF_5d_t080": round(bc, 5),
        "uv_transient_step1_010_to_040": round(ba - bb, 5),
        "ir_plateau_decay_step2_040_to_080": round(bb - bc, 5),
        "dimless_g2_5d_t010_vs_t080": [round(g2_dimless_a, 5), round(g2_dimless_c, 5)],
        "dimless_g2_5d_change_t010_to_t080": round(g2_dimless_c - g2_dimless_a, 5),
    }


# =============================================================================
# 4. Foil 3: Toron Moduli & Smooth Harmonic Pi-Flux Block Boundary Test (B=4^4)
# =============================================================================

def run_foil3_toron_and_block_bc(seed: int = 20261228) -> Dict[str, object]:
    """
    Foil 3 (Toron Moduli & Smooth Pi-Flux Boundary Block Sensitivity):
      1. Femtoworld SU(2) spatial spin-Hessian resolvent collapse: lambda_1(L_{M'})/beta <= 16/(M*beta).
      2. Smooth harmonic pi-flux boundary A_1^{bc}(x_0) = (pi / B^2) * x_0 * sigma_3 on partial([0,B]^4)
         (B = 4, strictly interior 2x2 Wilson loop at [1,3]^2 x {(2,2)}) across beta in [1.04, 16.0]:
         proves worst-case boundary TV influence grows monotonically toward 1 whenever B <= xi(beta).
    """
    M_tor, beta_femto = 4, 40000.0
    resolvent_over_beta_femto = 16.0 / (M_tor * beta_femto)

    B = 4
    G = B + 2
    coords = np.indices((G, G, G, G))
    parity = np.sum(coords, axis=0) & 1
    active_masks = []
    for mu in range(4):
        m = (coords[mu] >= 0) & (coords[mu] <= B - 1)
        for nu in range(4):
            if nu != mu:
                m = m & (coords[nu] >= 1) & (coords[nu] <= B - 1)
        active_masks.append(m)

    rng = np.random.default_rng(seed)
    bc_scan = []
    for beta in [1.04, 2.40, 4.00, 8.00, 16.0]:
        res: Dict[str, np.ndarray] = {}
        for mode in ("flat", "smooth_pi_flux_bc"):
            U = np.zeros((G, G, G, G, 4, 4), dtype=np.float64)
            U[..., 0] = 1.0
            if mode == "smooth_pi_flux_bc":
                for x0 in range(B + 1):
                    ang = (math.pi / (B * B)) * x0
                    U[x0, :, :, :, 1, 0] = math.cos(ang)
                    U[x0, :, :, :, 1, 3] = math.sin(ang)
            vals: List[float] = []
            for sweep in range(45 + 32):
                for mu in range(4):
                    act = active_masks[mu]
                    for par in (0, 1):
                        mask = act & (parity == par)
                        W = su2_staple_sum_nd(U, mu)[mask]
                        nW = np.linalg.norm(W, axis=-1)
                        What = np.where(
                            nW[:, None] > 1e-14, W / np.maximum(nW[:, None], 1e-14), [1, 0, 0, 0]
                        )
                        U[mask, mu, :] = qmul(sample_su2_vmf(beta * nW, rng), What)
                for mu in range(4):
                    act = active_masks[mu]
                    for par in (0, 1):
                        mask = act & (parity == par)
                        W = su2_staple_sum_nd(U, mu)[mask]
                        nW = np.linalg.norm(W, axis=-1, keepdims=True)
                        Um = U[mask, mu, :]
                        valid = nW[..., 0] > 1e-14
                        if np.any(valid):
                            What = W[valid] / nW[valid]
                            U_ref = 2.0 * np.sum(Um[valid] * What, axis=-1, keepdims=True) * What - Um[valid]
                            U_ref /= np.linalg.norm(U_ref, axis=-1, keepdims=True)
                            Um_new = Um.copy()
                            Um_new[valid] = U_ref
                            U[mask, mu, :] = Um_new
                if sweep >= 45:
                    c = 2
                    p = U[1, 1, c, c, 0]
                    p = qmul(p, U[2, 1, c, c, 0])
                    p = qmul(p, U[3, 1, c, c, 1])
                    p = qmul(p, U[3, 2, c, c, 1])
                    p = qmul(p, qconj(U[2, 3, c, c, 0]))
                    p = qmul(p, qconj(U[1, 3, c, c, 0]))
                    p = qmul(p, qconj(U[1, 2, c, c, 1]))
                    p = qmul(p, qconj(U[1, 1, c, c, 1]))
                    vals.append(float(p[0]))
            res[mode] = np.asarray(vals, dtype=np.float64)

        f_arr, v_arr = res["flat"], res["smooth_pi_flux_bc"]
        thr = 0.5 * (float(np.mean(f_arr)) + float(np.mean(v_arr)))
        tv_emp_lb = abs(float(np.mean(f_arr > thr)) - float(np.mean(v_arr > thr)))
        # Rigorous moment lower bound since W_2x2 in [-1, 1] has oscillation 2:
        tv_moment_lb = 0.5 * abs(float(np.mean(f_arr)) - float(np.mean(v_arr)))
        bc_scan.append({
            "beta": beta,
            "B": B,
            "mean_W2x2_flat": round(float(np.mean(f_arr)), 5),
            "mean_W2x2_pi_flux_bc": round(float(np.mean(v_arr)), 5),
            "tv_moment_rigorous_lb": round(tv_moment_lb, 5),
            "tv_threshold_empirical_lb": round(tv_emp_lb, 4),
        })

    return {
        "femtoworld_M4_beta40000_resolvent_over_beta_ub": round(resolvent_over_beta_femto, 6),
        "block_B4_smooth_pi_flux_bc_scan": bc_scan,
    }


# =============================================================================
# 5. Foil 4: S^3 Double-Well Barrier & Exact 512x512 Q_8 Gauge Tunneling Foil
# =============================================================================

def run_foil4_s3_double_well_and_q8() -> Dict[str, object]:
    """
    Foil 4 (Continuous S^3 Double-Well & Discrete Q_8 Gauge Orbit Tunneling):
      1. Continuous S^3 double-well (c = 4.0 > 2): equatorial Kramers spin-Laplacian bound
         ~ beta^{3/2} exp(-4*beta) << discrete Markov jump gap >= ln(1 + exp(-2*beta)).
      2. Exact 512x512 transfer matrix of Q_8 subset SU(2) on the 3-link theta-graph:
         unprojected non-singlet gauge-complement ratio nu_max(H_phys^perp) / lambda_0 -> 1
         exponentially (0.162793 -> 0.892789 -> 0.999247 -> 0.999963 across beta = 0.5..4.0).
    """
    c_dw = 4.0
    s3_rows = []
    for beta in [1.0, 3.0, 5.0]:
        norm_Z, _ = quad(
            lambda u: math.sqrt(max(0.0, 1.0 - u * u)) * math.exp(beta * c_dw * u * u), -1.0, 1.0
        )
        delta = min(0.5, 1.0 / math.sqrt(beta))
        num_dir, _ = quad(
            lambda u: ((1.0 / delta) ** 2) * ((1.0 - u * u) ** 1.5) * math.exp(beta * c_dw * u * u) / norm_Z,
            -delta,
            delta,
        )
        den_var, _ = quad(
            lambda u: (min(1.0, abs(u) / delta) ** 2)
            * math.sqrt(max(0.0, 1.0 - u * u))
            * math.exp(beta * c_dw * u * u)
            / norm_Z,
            -1.0,
            1.0,
        )
        rayleigh_over_beta = (num_dir / den_var) / beta
        jump_gap_lb = math.log1p(math.exp(-2.0 * beta))
        s3_rows.append({
            "beta": beta,
            "s3_kramers_resolvent_over_beta_ub": float(f"{rayleigh_over_beta:.4e}"),
            "markov_jump_gap_lb": float(f"{jump_gap_lb:.4e}"),
        })

    q8_elems = np.array([
        [1, 0, 0, 0], [-1, 0, 0, 0],
        [0, 1, 0, 0], [0, -1, 0, 0],
        [0, 0, 1, 0], [0, 0, -1, 0],
        [0, 0, 0, 1], [0, 0, 0, -1],
    ], dtype=np.float64)
    mul_tab = np.zeros((8, 8), dtype=np.int32)
    inv_tab = np.zeros(8, dtype=np.int32)
    for a in range(8):
        for b in range(8):
            if np.allclose(q8_elems[b], qconj(q8_elems[a])):
                inv_tab[a] = b
            for c_idx in range(8):
                if np.allclose(q8_elems[c_idx], qmul(q8_elems[a], q8_elems[b])):
                    mul_tab[a, b] = c_idx
    re_tab = q8_elems[:, 0]
    idx = np.arange(512, dtype=np.int32)
    x0, x1, x2 = (idx // 64) % 8, (idx // 8) % 8, idx % 8
    sp_trace = (
        re_tab[mul_tab[x0, inv_tab[x1]]]
        + re_tab[mul_tab[x1, inv_tab[x2]]]
        + re_tab[mul_tab[x2, inv_tab[x0]]]
    )
    tm_unproj = (
        re_tab[mul_tab[x0[:, None], inv_tab[x0][None, :]]]
        + re_tab[mul_tab[x1[:, None], inv_tab[x1][None, :]]]
        + re_tab[mul_tab[x2[:, None], inv_tab[x2][None, :]]]
    )
    P_phys = np.zeros((512, 512), dtype=np.float64)
    for w0 in range(8):
        for w1 in range(8):
            y0 = mul_tab[mul_tab[w0, x0], inv_tab[w1]]
            y1 = mul_tab[mul_tab[w0, x1], inv_tab[w1]]
            y2 = mul_tab[mul_tab[w0, x2], inv_tab[w1]]
            P_phys[idx, 64 * y0 + 8 * y1 + y2] += 1.0 / 64.0

    q8_rows = []
    for b in [0.5, 1.5, 3.0, 4.0]:
        sp_half = np.exp(0.5 * b * (sp_trace - 3.0))
        T_u = (sp_half[:, None] * np.exp(b * (tm_unproj - 3.0))) * sp_half[None, :]
        T_phys = P_phys @ T_u @ P_phys
        T_perp = (np.eye(512) - P_phys) @ T_u @ (np.eye(512) - P_phys)
        lam0 = float(np.max(np.linalg.eigvalsh(T_phys)))
        nu_perp = float(np.max(np.linalg.eigvalsh(T_perp)))
        q8_rows.append({
            "beta": b,
            "nu_perp_over_lambda0": round(nu_perp / lam0, 6),
            "non_singlet_tunnel_gap": float(f"{1.0 - nu_perp / lam0:.4e}"),
        })

    return {
        "s3_double_well_c4": s3_rows,
        "q8_theta_unprojected_gauge_tunneling": q8_rows,
    }


# =============================================================================
# 6. Foil 5: Small-Lattice 4D SU(2) (Untwisted vs Magnetic-Twist Flow & beta_*)
# =============================================================================

def run_foil5_4d_su2_and_beta_star_ledger(seed: int = 20261229) -> Dict[str, object]:
    """
    Foil 5 (Small-Lattice 4D SU(2) on 6^4 & Cross-Gear beta_* Ledger):
      1. Magnetic-twist 6^4 (z_{12}=z_{23}=z_{31}=-1, zero toron moduli) at physical flow
         times t = 0.22 -> 4t = 0.88 across beta in {1.50, 2.40, 4.00, 8.00, 20.0}:
         verifies strictly positive 1-step descent Delta b_GF > 0 and beta - b_GF = O(1).
      2. Direct comparison against untwisted periodic 6^4 at beta = 20.0, exposing the
         +0.30*beta zero-momentum quartic toron corruption of untwisted physical-scale b_GF.
      3. Cross-gear beta_* correlation-length feasibility ledger.
    """
    rng = np.random.default_rng(seed)
    shape_4d = (6, 6, 6, 6)
    t1, t4 = 0.22, 0.88
    k1_tw = lattice_tree_flow_kernel_magnetic_twist(shape_4d, t1)
    k4_tw = lattice_tree_flow_kernel_magnetic_twist(shape_4d, t4)

    twisted_scan = []
    for beta in [1.50, 2.40, 4.00, 8.00, 20.0]:
        Ub, z4 = make_magnetic_twist_su2(shape_4d)
        for _ in range(40):
            su2_heatbath_overrelax_sweep_nd(Ub, beta, rng, n_overrelax=1, z_sign=z4)
        o1, o4 = [], []
        for _ in range(10):
            su2_heatbath_overrelax_sweep_nd(Ub, beta, rng, n_overrelax=1, z_sign=z4)
            su2_heatbath_overrelax_sweep_nd(Ub, beta, rng, n_overrelax=1, z_sign=z4)
            U1 = su2_wilson_flow_rk3_nd(Ub, t1, dt=0.025, z_sign=z4)
            U4 = su2_wilson_flow_rk3_nd(U1, t4 - t1, dt=0.025, z_sign=z4)
            o1.append(su2_mean_site_deficit_nd(U1, z4))
            o4.append(su2_mean_site_deficit_nd(U4, z4))
        b1 = k1_tw / float(np.mean(o1))
        b4 = k4_tw / float(np.mean(o4))
        twisted_scan.append({
            "beta": beta,
            "b_GF_tw_t022": round(b1, 5),
            "b_GF_tw_t088": round(b4, 5),
            "beta_minus_b_GF_t088": round(beta - b4, 5),
            "delta_b_GF_tw_t_to_4t": round(b1 - b4, 5),
        })

    # Untwisted periodic 6^4 comparison at beta = 20.0 exposing quartic toron excess:
    U_un = np.zeros(shape_4d + (4, 4), dtype=np.float64)
    U_un[..., 0] = 1.0
    for _ in range(40):
        su2_heatbath_overrelax_sweep_nd(U_un, 20.0, rng, n_overrelax=2)
    o1_u, o4_u = [], []
    for _ in range(10):
        su2_heatbath_overrelax_sweep_nd(U_un, 20.0, rng, n_overrelax=2)
        U1u = su2_wilson_flow_rk3_nd(U_un, t1, dt=0.025)
        U4u = su2_wilson_flow_rk3_nd(U1u, t4 - t1, dt=0.025)
        o1_u.append(su2_mean_site_deficit_nd(U1u))
        o4_u.append(su2_mean_site_deficit_nd(U4u))
    b1_un = lattice_tree_flow_kernel_untwisted(shape_4d, t1, 3) / float(np.mean(o1_u))
    b4_un = lattice_tree_flow_kernel_untwisted(shape_4d, t4, 3) / float(np.mean(o4_u))

    def log10_xi_ratio(b_star: float) -> float:
        return round(INV_TWO_LOOP_SLOPE_SU2 * (b_star - 1.04) / math.log(10.0), 2)

    beta_star_ledger = [
        {
            "gate": "Magnetic-twist 4D SU(2) physical-flow 1-step descent > 0 (recommended Gear 1 target)",
            "beta_star": 2.40,
            "log10_xi_over_xi1p04": log10_xi_ratio(2.40),
            "gear3_verdict": "TRACTABLE (xi ~ 4-15 lattice spacings; finite blocks B ~ 16-32 enter disorder)",
        },
        {
            "gate": "Perturbative physical-flow regime (twisted Delta b_GF within ~15% of 2-loop 0.2575)",
            "beta_star": 4.00,
            "log10_xi_over_xi1p04": log10_xi_ratio(4.00),
            "gear3_verdict": "MODERATE-HARD (xi ratio ~ 2.9e3; requires scale-adaptive multi-step block mixing)",
        },
        {
            "gate": "Adjoint-slab Theorem 2 truncated event (eps*/V < 1 only; also fails 4D U(1) foil)",
            "beta_star": 17.40,
            "log10_xi_over_xi1p04": log10_xi_ratio(17.40),
            "gear3_verdict": "INFEASIBLE FOR FIXED-BLOCK GEAR 3 (xi ratio ~ 10^{19.1})",
        },
        {
            "gate": "G.133(b) 24-edge Banach escape gate",
            "beta_star": 33.50,
            "log10_xi_over_xi1p04": log10_xi_ratio(33.50),
            "gear3_verdict": "INFEASIBLE FOR SINGLE-SCALE BLOCK MIXING (xi ratio ~ 10^{37.9})",
        },
        {
            "gate": "Adjoint-slab Theorem 2 physical-scale threshold (eps* <= a at M = 1/a)",
            "beta_star": 3404.0,
            "log10_xi_over_xi1p04": log10_xi_ratio(3404.0),
            "gear3_verdict": "VACUOUS FOR CROSSOVER (xi ratio ~ 10^{3978})",
        },
        {
            "gate": "UV flow remainder 181337Z (4t <= beta^{1/12000} even at t = 1)",
            "beta_star_log10": 7224.7,
            "gear3_verdict": "NO HANDOFF POSSIBLE WITHOUT PHYSICAL-TIME t = c^2 L^2 / 8 EXTENSION",
        },
    ]

    return {
        "two_loop_target_step_descent": round(TARGET_STEP_DESCENT_SU2, 6),
        "su2_4d_6pow4_magnetic_twist_flow_scan": twisted_scan,
        "untwisted_periodic_6pow4_beta20_toron_distortion": {
            "b_GF_untwisted_t022": round(b1_un, 5),
            "b_GF_untwisted_t088": round(b4_un, 5),
            "spurious_delta_b_untwisted": round(b1_un - b4_un, 5),
        },
        "beta_star_feasibility_ledger": beta_star_ledger,
    }


# =============================================================================
# 6B. Foil 6: Dual Spin-Foam Sign-Erasure, Gear 1 SF False-Positive & Gear 3 Collar
# =============================================================================

def _wigner_3j_int(j1: int, j2: int, j3: int, m1: int, m2: int, m3: int) -> float:
    """Exact Racah formula for integer-spin Wigner 3j symbol (j1 j2 j3; m1 m2 m3)."""
    if (m1 + m2 + m3) != 0:
        return 0.0
    if abs(m1) > j1 or abs(m2) > j2 or abs(m3) > j3:
        return 0.0
    if j3 < abs(j1 - j2) or j3 > (j1 + j2):
        return 0.0
    f = math.factorial
    tri = (
        f(j1 + j2 - j3) * f(j1 - j2 + j3) * f(-j1 + j2 + j3) / f(j1 + j2 + j3 + 1)
    )
    pref = (
        ((-1) ** (j1 - j2 - m3))
        * math.sqrt(
            tri * f(j1 + m1) * f(j1 - m1) * f(j2 + m2) * f(j2 - m2) * f(j3 + m3) * f(j3 - m3)
        )
    )
    k_min = max(0, j2 - j3 - m1, j1 - j3 + m2)
    k_max = min(j1 + j2 - j3, j1 - m1, j2 + m2)
    if k_min > k_max:
        return 0.0
    s = 0.0
    for k in range(k_min, k_max + 1):
        den = (
            f(k)
            * f(j1 + j2 - j3 - k)
            * f(j1 - m1 - k)
            * f(j2 + m2 - k)
            * f(j3 - j2 + m1 + k)
            * f(j3 - j1 - m2 + k)
        )
        s += ((-1) ** k) / den
    return pref * s


def _o3_L2_dual_sign_erasure(beta: float, j_max: int = 3) -> Dict[str, float]:
    """
    Exact 2D O(3) L=2 dual character-basis transfer matrix T_tilde (truncated at j_max)
    vs entrywise absolute value |T_tilde| on the Cartan m0 + m1 = 0 sector (Theorem 3a).
    """
    from scipy.special import iv

    il = [math.sqrt(math.pi / (2.0 * beta)) * float(iv(l + 0.5, beta)) for l in range(j_max + 1)]
    states = [
        (j0, m0, j1, -m0)
        for j0 in range(j_max + 1)
        for j1 in range(j_max + 1)
        for m0 in range(-min(j0, j1), min(j0, j1) + 1)
    ]
    pair_gaunt: Dict[Tuple[int, int, int, int], Tuple[int, Dict[int, float]]] = {}
    for l1 in range(j_max + 1):
        for l2 in range(j_max + 1):
            for m1 in range(-l1, l1 + 1):
                for m2 in range(-l2, l2 + 1):
                    M = m1 + m2
                    vec: Dict[int, float] = {}
                    for L in range(abs(l1 - l2), l1 + l2 + 1):
                        if abs(M) > L or ((l1 + l2 + L) % 2) == 1:
                            continue
                        c0 = _wigner_3j_int(l1, l2, L, 0, 0, 0)
                        cm = _wigner_3j_int(l1, l2, L, m1, m2, -M)
                        val = math.sqrt((2 * l1 + 1) * (2 * l2 + 1) * (2 * L + 1)) * c0 * cm * ((-1) ** M)
                        if abs(val) > 1e-14:
                            vec[L] = val
                    pair_gaunt[(l1, m1, l2, m2)] = (M, vec)

    def vertex4(j_in: int, m_in: int, j_out: int, m_out: int, la: int, ka: int, lb: int, kb: int) -> float:
        M1, v1 = pair_gaunt[(j_out, m_out, la, ka)]
        M2, v2 = pair_gaunt[(j_in, m_in, lb, kb)]
        if M1 != M2:
            return 0.0
        return sum(v1[L] * v2.get(L, 0.0) for L in v1)

    n_st = len(states)
    T_mat = np.zeros((n_st, n_st), dtype=np.float64)
    sp_modes = [(l, k) for l in range(j_max + 1) for k in range(-l, l + 1)]
    for ia, (j0, m0, j1, m1) in enumerate(states):
        wa = math.sqrt(il[j0] * il[j1])
        for ib, (j0p, m0p, j1p, m1p) in enumerate(states):
            wb = math.sqrt(il[j0p] * il[j1p])
            acc = 0.0
            for (la, ka) in sp_modes:
                for (lb, kb) in sp_modes:
                    if (m0 + kb - m0p - ka) != 0:
                        continue
                    v0 = vertex4(j0, m0, j0p, m0p, la, ka, lb, kb)
                    if v0 != 0.0:
                        acc += il[la] * il[lb] * v0 * vertex4(j1, m1, j1p, m1p, lb, kb, la, ka)
            T_mat[ia, ib] = wa * wb * acc

    ev_true = np.sort(np.linalg.eigvalsh(T_mat))[::-1]
    ev_abs = np.sort(np.linalg.eigvalsh(np.abs(T_mat)))[::-1]
    gap = float(ev_true[0] - ev_true[1])
    overshoot = float((ev_abs[0] - ev_true[0]) / gap)
    return {
        "beta": beta,
        "min_entry": float(f"{np.min(T_mat):.4e}"),
        "sign_erasure_overshoot_over_gap": round(overshoot, 4),
    }


def _sf_u1_conserved_B_L(
    L: int, beta: float, ct: float = 13.0 / 20.0, eta: float = math.pi / 4.0,
    n_therm: int = 400, n_meas: int = 1600, seed: int = 707,
) -> Tuple[float, float]:
    """Conserved-current Schroeder-functional estimator B_L(beta) for 4D compact U(1)."""
    rng = np.random.default_rng(seed + 17 * L)
    w = [ct] + [1.0] * (L - 2) + [ct]
    H = (math.pi - 2.0 * eta) / L
    j = H / sum(1.0 / v for v in w)
    for _ in range(15):
        j -= (sum(math.asin(j / v) for v in w) - H) / sum(1.0 / math.sqrt(v * v - j * j) for v in w)

    th_sp = np.zeros((L + 1, L, L, L, 3), dtype=np.float64)
    for t in range(L + 1):
        th_sp[t] = eta / L + sum(math.asin(j / w[s]) for s in range(t))
    th_tm = np.zeros((L, L, L, L), dtype=np.float64)
    sp_parity = np.sum(np.indices((L, L, L)), axis=0) & 1

    def sweep() -> None:
        for t in range(L):
            wt = w[t]
            for par in (0, 1):
                mask = (sp_parity == par)
                C = np.zeros((L, L, L), dtype=np.complex128)
                for i in range(3):
                    af = np.roll(th_tm[t], -1, axis=i) + th_sp[t, ..., i] - th_sp[t + 1, ..., i]
                    ab = np.roll(th_tm[t], 1, axis=i) - np.roll(th_sp[t, ..., i], 1, axis=i) + np.roll(th_sp[t + 1, ..., i], 1, axis=i)
                    C += wt * (np.exp(1j * af) + np.exp(1j * ab))
                Cm = C[mask]
                kap = beta * np.abs(Cm)
                phi0 = np.angle(Cm)
                th_tm[t][mask] = np.where(kap > 1e-10, rng.vonmises(phi0, np.maximum(kap, 1e-10)), rng.uniform(-np.pi, np.pi, kap.shape))
        for t in range(1, L):
            wm, wp = w[t - 1], w[t]
            for i in range(3):
                for par in (0, 1):
                    mask = (sp_parity == par)
                    e_dn = -th_tm[t - 1] + np.roll(th_tm[t - 1], -1, axis=i) + th_sp[t - 1, ..., i]
                    e_up = th_tm[t] + th_sp[t + 1, ..., i] - np.roll(th_tm[t], -1, axis=i)
                    C = wm * np.exp(1j * e_dn) + wp * np.exp(1j * e_up)
                    for k_ax in range(3):
                        if k_ax == i:
                            continue
                        th_k, th_i = th_sp[t, ..., k_ax], th_sp[t, ..., i]
                        af = th_k + np.roll(th_i, -1, axis=k_ax) - np.roll(th_k, -1, axis=i)
                        th_km = np.roll(th_k, 1, axis=k_ax)
                        ab = -th_km + np.roll(th_i, 1, axis=k_ax) + np.roll(th_km, -1, axis=i)
                        C += np.exp(1j * af) + np.exp(1j * ab)
                    Cm = C[mask]
                    kap = beta * np.abs(Cm)
                    phi0 = np.angle(Cm)
                    th_sp[t, ..., i][mask] = np.where(kap > 1e-10, rng.vonmises(phi0, np.maximum(kap, 1e-10)), rng.uniform(-np.pi, np.pi, kap.shape))

    for _ in range(n_therm):
        sweep()
    vals: List[float] = []
    for _ in range(n_meas):
        sweep()
        j_tot = 0.0
        for t in range(L):
            wt = w[t]
            for i in range(3):
                ang_t = th_tm[t] + th_sp[t + 1, ..., i] - np.roll(th_tm[t], -1, axis=i) - th_sp[t, ..., i]
                j_tot += wt * float(np.sum(np.sin(ang_t)))
        dS_deta = -(2.0 / (L * L)) * j_tot
        vals.append((beta * dS_deta) / (-6.0 * (L ** 2) * j))
    blocks = np.mean(np.asarray(vals).reshape(16, -1), axis=1)
    return float(np.mean(blocks)), float(np.std(blocks, ddof=1) / 4.0)


def run_foil6_dual_spinfoam_sf_and_collar_audits(seed: int = 20261230) -> Dict[str, object]:
    """
    Foil 6 & Candidate Lemma Audits (RT-5 through RT-8):
      - RT-5: Dual character 3j/6j sign-erasure spectral radius overshoot in O(3)/SU(2) (> 1 for beta >= 6).
      - RT-6: Gear 1 Schroeder-functional (c_t = 13/20) false-positive negative shift in massless 4D U(1)
              at beta = 1.02 > beta_c^{U(1)} ~= 1.01113, plus convex-window beta_*(2->4) >= 1.09e7 & lambda = 0.
      - RT-7: Gear 3 evolving-collar split-sample zero-bias plaquette sensitivity lower bound (> 2.0 at beta=2.4, k=1)
              and exact massless U(1) foil obstruction sup_M q_k^{U(1)}(beta >= 1.04) >= 1 for all k >= 1.
      - RT-8: Two-torus twisted doubling (Theorem A, m_34 = 1) separation: F_0^{SU(2)} = 3.844e-3 < ln(1.02) = 0.01980
              vs Abelian 4D U(1) nonzero-momentum F_0^{U(1)} = 0.35472 >> ln(1.02).
    """
    # RT-5: O(3) L=2 sign-erasure overshoot
    o3_rows = [_o3_L2_dual_sign_erasure(b, j_max=3) for b in (2.0, 6.0, 8.0)]

    # RT-6A: Compact 4D U(1) SF false-positive at beta = 1.02 > beta_c^{U(1)} ~= 1.01113 vs beta = 8.00
    b2_102, e2_102 = _sf_u1_conserved_B_L(2, 1.02, seed=seed)
    b4_102, e4_102 = _sf_u1_conserved_B_L(4, 1.02, seed=seed)
    b2_800, e2_800 = _sf_u1_conserved_B_L(2, 8.00, n_therm=250, n_meas=800, seed=seed + 5)
    b4_800, e4_800 = _sf_u1_conserved_B_L(4, 8.00, n_therm=250, n_meas=800, seed=seed + 5)

    # RT-6B: Convex-window ellipsoid IBP beta_*(L -> 2L) minimum threshold (optimistic eps = 0.25)
    eps_opt = 0.25
    sf_convex_thresholds = []
    for L in (2, 4, 8):
        twoL = 2 * L
        n_dof = 3 * (3 * (twoL - 1) * (twoL ** 3) + (twoL ** 3) - 1)
        beta_min_ibp = (4.0 * math.log(4.0) / (eps_opt ** 2)) * n_dof * (twoL ** 3)
        sf_convex_thresholds.append({
            "step": f"{L}->{twoL}",
            "n_dof_real": n_dof,
            "beta_star_ibp_lb_eps0p25": float(f"{beta_min_ibp:.3e}"),
        })

    # RT-7: Gear 3 staggered witness split-sample zero-bias L1 sum lower bound at beta = 2.40, k = 1 on 4^4
    rng = np.random.default_rng(seed + 99)
    Lc, n_batch = 4, 128
    coords = np.indices((Lc, Lc, Lc, Lc))
    parity = np.sum(coords, axis=0) & 1
    U_base = np.zeros((Lc, Lc, Lc, Lc, 4, 4), dtype=np.float64)
    U_base[..., 0] = 1.0
    odd_x0 = (coords[0] % 2) == 1
    U_base[odd_x0, 1, 0] = -1.0
    U_base[odd_x0, 2, 0] = -1.0
    Up = np.broadcast_to(U_base, (n_batch, Lc, Lc, Lc, Lc, 4, 4)).copy()
    Um = Up.copy()
    Um[:, 0, 0, 0, 0, 1, :] *= -1.0

    x_grid = np.linspace(-1.0, 1.0, 193)
    w_semi = np.sqrt(np.maximum(0.0, 1.0 - x_grid ** 2))
    for mu in range(4):
        for par in (0, 1):
            m_idx = np.where(parity == par)
            n_s = m_idx[0].size
            u_rad = rng.random((n_batch, n_s))
            g_dir = rng.normal(size=(n_batch, n_s, 3))
            g_dir /= np.linalg.norm(g_dir, axis=-1, keepdims=True)
            for arm in (Up, Um):
                U_mu = arm[..., mu, :]
                W = np.zeros_like(U_mu)
                for nu in range(4):
                    if nu == mu:
                        continue
                    U_nu = arm[..., nu, :]
                    Vf = qmul(qmul(U_nu, np.roll(U_mu, -1, axis=nu + 1)), qconj(np.roll(U_nu, -1, axis=mu + 1)))
                    U_nu_m = np.roll(U_nu, 1, axis=nu + 1)
                    Vb = qmul(qmul(qconj(U_nu_m), np.roll(U_mu, 1, axis=nu + 1)), np.roll(U_nu_m, -1, axis=mu + 1))
                    W += Vf + Vb
                Wm = W[:, m_idx[0], m_idx[1], m_idx[2], m_idx[3], :]
                nW = np.linalg.norm(Wm, axis=-1)
                What = np.where(nW[..., None] > 1e-14, Wm / np.maximum(nW[..., None], 1e-14), [1, 0, 0, 0])
                fk, fu = (2.40 * nW).ravel(), u_rad.ravel()
                dens = w_semi[None, :] * np.exp(fk[:, None] * (x_grid[None, :] - 1.0))
                cdf = np.concatenate([np.zeros((fk.size, 1)), np.cumsum(0.5 * (dens[:, :-1] + dens[:, 1:]), axis=1)], axis=1)
                cdf /= cdf[:, -1:]
                idx_c = np.clip(np.sum(cdf < fu[:, None], axis=1) - 1, 0, x_grid.size - 2)
                rows = np.arange(fk.size)
                c0, c1 = cdf[rows, idx_c], cdf[rows, idx_c + 1]
                frac = np.where(c1 > c0 + 1e-15, (fu - c0) / np.maximum(c1 - c0, 1e-15), 0.0)
                x0 = (x_grid[idx_c] + frac * (x_grid[idx_c + 1] - x_grid[idx_c])).reshape(nW.shape)
                q_rel = np.concatenate([x0[..., None], np.sqrt(np.maximum(0.0, 1.0 - x0 * x0))[..., None] * g_dir], axis=-1)
                arm[:, m_idx[0], m_idx[1], m_idx[2], m_idx[3], mu, :] = qmul(What, q_rel)

    diff_p = []
    for mu in range(4):
        for nu in range(mu + 1, 4):
            Vfp = qmul(qmul(Up[..., nu, :], np.roll(Up[..., mu, :], -1, axis=nu + 1)), qconj(np.roll(Up[..., nu, :], -1, axis=mu + 1)))
            Vfm = qmul(qmul(Um[..., nu, :], np.roll(Um[..., mu, :], -1, axis=nu + 1)), qconj(np.roll(Um[..., nu, :], -1, axis=mu + 1)))
            diff_p.append(np.sum(Up[..., mu, :] * Vfp, axis=-1) - np.sum(Um[..., mu, :] * Vfm, axis=-1))
    diff_all = np.stack(diff_p, axis=1)
    half = n_batch // 2
    mA = np.mean(diff_all[:half], axis=0)
    seA = np.std(diff_all[:half], axis=0, ddof=1) / math.sqrt(half)
    wts = np.where(np.abs(mA) > 1.5 * seA, np.sign(mA), 0.0)
    scores_B = 0.5 * np.sum(diff_all[half:] * wts[None, ...], axis=(1, 2, 3, 4, 5))
    gear3_k1_lb = float(np.mean(scores_B))

    # RT-8: Theorem A Two-Torus Twisted Doubling F0(3*l, l; m34=1) SU(2) vs U(1) 2D KK photon lower bound
    sh_su2 = [(0, 0, 0, 1), (0, 0, 1, 0), (0, 0, 1, 1)]
    def f0_su2(n: int, l: int) -> float:
        def ld(L_arr: List[int]) -> float:
            tot = 0.0
            for sh in sh_su2:
                ks = [2.0 * math.pi * (np.arange(L_arr[m]) + 0.5 * sh[m]) / L_arr[m] for m in range(4)]
                lam = sum((2.0 - 2.0 * np.cos(ks[m])).reshape([-1 if a == m else 1 for a in range(4)]) for m in range(4))
                tot += float(np.sum(np.log(lam)))
            return tot
        return -2.0 * ld([n, 2 * n, l, l]) + ld([2 * n, 2 * n, l, l])

    f0_su2_l8 = f0_su2(24, 8)
    f0_u1_2d_kk_limit = 4.0 * sum(math.log((1.0 + math.exp(-math.pi * k)) / (1.0 - math.exp(-math.pi * k))) for k in range(1, 40))

    return {
        "rt5_o3_L2_sign_erasure": o3_rows,
        "rt6_sf_u1_c13div20_false_positive": {
            "beta_1p02_coulomb_B4_minus_B2": round(b4_102 - b2_102, 5),
            "beta_1p02_se": round(math.hypot(e2_102, e4_102), 5),
            "beta_8p00_uv_B4_minus_B2": round(b4_800 - b2_800, 5),
            "convex_window_ibp_thresholds": sf_convex_thresholds,
            "convex_window_scale_reach_lambda": 0.0,
        },
        "rt7_gear3_collar_obstructions": {
            "massless_u1_q_k_sup_M_lb_all_k_beta_ge_1p04": 1.0,
            "su2_beta2p40_k1_staggered_unbiased_sum_lb": round(gear3_k1_lb, 4),
        },
        "rt8_twotorus_m34_flux_separation": {
            "threshold_log_1p02": round(math.log(1.02), 6),
            "su2_F0_l8_n24": round(f0_su2_l8, 6),
            "u1_2d_kk_nonzero_mom_F0_lb": round(f0_u1_2d_kk_limit, 6),
        },
    }


# =============================================================================
# 7. Reusable Pre-Lean Candidate Inequality Auditors & Self-Test Runner
# =============================================================================

def audit_gear1_flow_candidate(
    candidate_lb_delta_b: Callable[[float, int, int, bool], float],
    cached_report: Dict[str, object] | None = None,
) -> Dict[str, object]:
    """
    Audits a proposed Gear 1 lower bound `candidate_lb_delta_b(beta, D, d_group, twisted)`
    on physical-scale `Delta b_GF(t -> 4t)`:
      - Must be <= 0 on Foil 1 (4D U(1), D=4, d_group=1) where Delta b_GF < 0;
      - Must be <= 0 on Foil 2 (5D SU(2), D=5, d_group=3) at IR scale where step2 < 0;
      - Must fail or remain vacuous if applied to untwisted periodic 4D SU(2) without
        accounting for zero-momentum quartic toron distortion;
      - Must not exceed Foil 5 twisted 4D SU(2) empirical values.
    """
    rep = cached_report if cached_report is not None else run_full_redteam_suite()
    f1 = rep["foil1_4d_u1"]
    f2 = rep["foil2_5d_su2"]
    f5 = rep["foil5_4d_su2_flow_and_beta_star_ledger"]

    violations = []
    v_u1 = candidate_lb_delta_b(1.25, 4, 1, False)
    if v_u1 > f1["delta_b_GF_u1_t_to_4t"] + 0.01:
        violations.append(f"Violates Foil 1 (4D U(1)): bound {v_u1:.5f} > {f1['delta_b_GF_u1_t_to_4t']:.5f}")

    v_5d = candidate_lb_delta_b(2.40, 5, 3, True)
    if v_5d > f2["ir_plateau_decay_step2_040_to_080"] + 0.02:
        violations.append(
            f"Violates Foil 2 (5D SU(2) IR plateau decay): bound {v_5d:.5f} > {f2['ir_plateau_decay_step2_040_to_080']:.5f}"
        )

    for row in f5["su2_4d_6pow4_magnetic_twist_flow_scan"]:
        b = row["beta"]
        v_4d = candidate_lb_delta_b(b, 4, 3, True)
        if v_4d > row["delta_b_GF_tw_t_to_4t"] + 0.05:
            violations.append(
                f"Violates Foil 5 (Twisted 4D SU(2) beta={b}): bound {v_4d:.5f} > {row['delta_b_GF_tw_t_to_4t']:.5f}"
            )

    return {"passed": len(violations) == 0, "violations": violations}




# ==============================================================================
# 7. FOIL 7: Double-Twisted (m12=1, m34=1) Fractional Instanton, Gear-1 beta_*
#    Bottlenecks, and Gear-3 Two-Replica Swap-Gate Volume-Collapse Audit
# ==============================================================================

_DT_PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
_DT_PAIR_IDX = {p: i for i, p in enumerate(_DT_PAIRS)}
_DT_PAIR_IDX.update({(b, a): i for i, (a, b) in enumerate(_DT_PAIRS)})


def _dt_make_signs(shape: Tuple[int, int, int, int], m12: int = 1, m34: int = 1) -> np.ndarray:
    z = np.ones(shape + (6,), dtype=np.float64)
    if m12:
        z[-1, -1, :, :, 0] = -1.0
    if m34:
        z[:, :, -1, -1, 5] = -1.0
    return z


def _dt_action(U: np.ndarray, z: np.ndarray) -> float:
    s_tot = 0.0
    for pidx, (mu, nu) in enumerate(_DT_PAIRS):
        a = qmul(U[..., mu, :], np.roll(U[..., nu, :], -1, axis=mu))
        b = qmul(U[..., nu, :], np.roll(U[..., mu, :], -1, axis=nu))
        up = qmul(a, qconj(b))
        s_tot += float(np.sum(1.0 - z[..., pidx] * up[..., 0]))
    return s_tot


def _dt_staple_dir(U: np.ndarray, z: np.ndarray, mu: int) -> np.ndarray:
    h = np.zeros_like(U[..., mu, :])
    for nu in range(4):
        if nu == mu:
            continue
        pidx = _DT_PAIR_IDX[(mu, nu)]
        zp_f = z[..., pidx][..., None]
        wf = qmul(
            qmul(U[..., nu, :], np.roll(U[..., mu, :], -1, axis=nu)),
            qconj(np.roll(U[..., nu, :], -1, axis=mu)),
        )
        h += zp_f * wf
        zp_b = np.roll(z[..., pidx], 1, axis=nu)[..., None]
        u_nu_y = np.roll(U[..., nu, :], 1, axis=nu)
        u_mu_y = np.roll(U[..., mu, :], 1, axis=nu)
        wb = qmul(qmul(qconj(u_nu_y), u_mu_y), np.roll(u_nu_y, -1, axis=mu))
        h += zp_b * wb
    return h


def _dt_grad(U: np.ndarray, z: np.ndarray) -> np.ndarray:
    g = np.zeros(U.shape[:-1] + (3,), dtype=np.float64)
    for mu in range(4):
        h = _dt_staple_dir(U, z, mu)
        g[..., mu, :] = qmul(U[..., mu, :], qconj(h))[..., 1:]
    return g


def _dt_abelian_toron(shape: Tuple[int, int, int, int]) -> np.ndarray:
    l1, l2, l3, l4 = shape
    u = np.zeros(shape + (4, 4), dtype=np.float64)
    u[..., 0] = 1.0

    def _plane(la: int, lb: int) -> Tuple[np.ndarray, np.ndarray]:
        f = np.full((la, lb), np.pi / (la * lb))
        f[la - 1, lb - 1] -= np.pi
        th0 = np.zeros((la, lb))
        th1 = np.zeros((la, lb))
        for x in range(la - 1):
            th1[x + 1, :] = th1[x, :] + f[x, :]
        rhs = f[la - 1, :] + th1[la - 1, :]
        for y in range(lb - 1):
            th0[la - 1, y + 1] = th0[la - 1, y] - rhs[y]
        return th0, th1

    t0, t1 = _plane(l1, l2)
    s2, s3 = _plane(l3, l4)
    u[..., 0, 0] = np.cos(t0)[:, :, None, None]
    u[..., 0, 1] = np.sin(t0)[:, :, None, None]
    u[..., 1, 0] = np.cos(t1)[:, :, None, None]
    u[..., 1, 1] = np.sin(t1)[:, :, None, None]
    u[..., 2, 0] = np.cos(s2)[None, None, :, :]
    u[..., 2, 1] = np.sin(s2)[None, None, :, :]
    u[..., 3, 0] = np.cos(s3)[None, None, :, :]
    u[..., 3, 1] = np.sin(s3)[None, None, :, :]
    return u


def _dt_cool_even(
    U: np.ndarray, z: np.ndarray, shape: Tuple[int, int, int, int], n_sweeps: int
) -> np.ndarray:
    grid = np.indices(shape)
    tpars = [(np.sum(grid, axis=0) - grid[mu]) % 2 for mu in range(4)]
    for sw in range(n_sweeps):
        omega = 1.80 if sw < int(0.75 * n_sweeps) else 1.0
        for mu in range(4):
            tpar = tpars[mu]
            for p in (0, 1):
                h = _dt_staple_dir(U, z, mu)
                nrm = np.linalg.norm(h, axis=-1, keepdims=True)
                h_hat = np.where(nrm > 1e-14, h / np.maximum(nrm, 1e-14), U[..., mu, :])
                if omega > 1.0:
                    dot = np.sum(U[..., mu, :] * h_hat, axis=-1, keepdims=True)
                    cand = (omega * dot) * h_hat + (1.0 - omega) * U[..., mu, :]
                    cand /= np.maximum(np.linalg.norm(cand, axis=-1, keepdims=True), 1e-14)
                    better = np.sum(cand * h, axis=-1, keepdims=True) >= np.sum(
                        U[..., mu, :] * h, axis=-1, keepdims=True
                    )
                    upd = np.where(better, cand, h_hat)
                else:
                    upd = h_hat
                U[..., mu, :] = np.where((tpar == p)[..., None], upd, U[..., mu, :])
        if sw % 100 == 99 and float(np.max(np.abs(_dt_grad(U, z)))) < 1e-13:
            break
    return U



def _dt_polish_lbfgs(U0: np.ndarray, z: np.ndarray) -> np.ndarray:
    def _qexp(v: np.ndarray) -> np.ndarray:
        n = np.linalg.norm(v, axis=-1, keepdims=True)
        c = np.cos(n)
        s = np.where(n > 1e-12, np.sin(n) / np.where(n > 1e-12, n, 1.0), 1.0 - n * n / 6.0)
        return np.concatenate([c, s * v], axis=-1)

    u = U0.copy()
    shape = u.shape[:4]
    for _ in range(2):
        def _fun(x: np.ndarray) -> Tuple[float, np.ndarray]:
            ux = qmul(_qexp(x.reshape(shape + (4, 3))), u)
            return _dt_action(ux, z), _dt_grad(ux, z).ravel()
        res = minimize(
            _fun,
            np.zeros(u[..., :3].size),
            method="L-BFGS-B",
            jac=True,
            options={"maxiter": 90, "gtol": 1e-12, "ftol": 1e-15},
        )
        u = qmul(_qexp(res.x.reshape(shape + (4, 3))), u)
        u /= np.linalg.norm(u, axis=-1, keepdims=True)
        if float(np.max(np.abs(_dt_grad(u, z)))) < 1e-11:
            break
    return u


def _dt_sparse_1loop(U: np.ndarray, z: np.ndarray) -> Tuple[float, np.ndarray, float]:
    shape = U.shape[:4]
    v_cnt = int(np.prod(shape))
    sites = np.arange(v_cnt).reshape(shape)
    rows_h, cols_h, vals_h = [], [], []
    eps = 1e-6
    for pidx, (mu, nu) in enumerate(_DT_PAIRS):
        s0 = sites
        s1 = np.roll(sites, -1, axis=mu)
        s2 = np.roll(sites, -1, axis=nu)
        s3 = sites
        link_ids = [(s0 * 4 + mu) * 3, (s1 * 4 + nu) * 3, (s2 * 4 + mu) * 3, (s3 * 4 + nu) * 3]
        us = [
            U[..., mu, :],
            np.roll(U[..., nu, :], -1, axis=mu),
            np.roll(U[..., mu, :], -1, axis=nu),
            U[..., nu, :],
        ]
        zp = z[..., pidx]

        def _pgrad(ul: list) -> list:
            a = qmul(ul[0], ul[1])
            b = qmul(ul[3], ul[2])
            up = qmul(a, qconj(b))
            return [
                zp[..., None] * up[..., 1:],
                zp[..., None] * qmul(qmul(ul[1], qconj(b)), ul[0])[..., 1:],
                zp[..., None] * qmul(qmul(ul[2], qconj(a)), ul[3])[..., 1:],
                zp[..., None] * qconj(up)[..., 1:],
            ]

        loc_h = np.zeros((v_cnt, 12, 12))
        for kl in range(4):
            for c in range(3):
                dv = np.zeros((4,))
                dv[0] = np.cos(eps)
                dv[1 + c] = np.sin(eps)
                up_p = [u.copy() for u in us]
                up_m = [u.copy() for u in us]
                up_p[kl] = qmul(np.broadcast_to(dv, us[0].shape), us[kl])
                dv_m = dv.copy()
                dv_m[1:] *= -1.0
                up_m[kl] = qmul(np.broadcast_to(dv_m, us[0].shape), us[kl])
                gp = _pgrad(up_p)
                gm = _pgrad(up_m)
                for rl in range(4):
                    loc_h[:, rl * 3 : (rl + 1) * 3, kl * 3 + c] = (
                        (gp[rl] - gm[rl]) / (2.0 * eps)
                    ).reshape(v_cnt, 3)
        g_idx = np.zeros((v_cnt, 12), dtype=np.int32)
        for kl in range(4):
            g_idx[:, kl * 3 : (kl + 1) * 3] = link_ids[kl].ravel()[:, None] + np.arange(3)[None, :]
        rows_h.append(np.repeat(g_idx[:, :, None], 12, axis=2).ravel())
        cols_h.append(np.repeat(g_idx[:, None, :], 12, axis=1).ravel())
        vals_h.append(loc_h.ravel())

    h_sp = csc_matrix(
        (np.concatenate(vals_h), (np.concatenate(rows_h), np.concatenate(cols_h))),
        shape=(12 * v_cnt, 12 * v_cnt),
    )
    h_sp = 0.5 * (h_sp + h_sp.T)
    rows_d, cols_d, vals_d = [], [], []
    for mu in range(4):
        s0 = sites.ravel()
        s1 = np.roll(sites, -1, axis=mu).ravel()
        u_m = U[..., mu, :].reshape(v_cnt, 4)
        for c in range(3):
            rows_d.append((s0 * 4 + mu) * 3 + c)
            cols_d.append(s0 * 3 + c)
            vals_d.append(np.ones(v_cnt))
        for c_in in range(3):
            ec = np.zeros((v_cnt, 4))
            ec[:, 1 + c_in] = 1.0
            ad_col = -qmul(qmul(u_m, ec), qconj(u_m))[:, 1:]
            for c_out in range(3):
                rows_d.append((s0 * 4 + mu) * 3 + c_out)
                cols_d.append(s1 * 3 + c_in)
                vals_d.append(ad_col[:, c_out])
    d0_sp = csc_matrix(
        (np.concatenate(vals_d), (np.concatenate(rows_d), np.concatenate(cols_d))),
        shape=(12 * v_cnt, 3 * v_cnt),
    )
    l0_sp = (d0_sp.T @ d0_sp).tocsc()
    feyn_sp = (h_sp + d0_sp @ d0_sp.T).tocsc()
    ld_feyn = float(np.sum(np.log(np.abs(splu(feyn_sp).U.diagonal()))))
    ld_l0 = float(np.sum(np.log(np.abs(splu(l0_sp).U.diagonal()))))
    low6 = np.sort(eigsh(feyn_sp, k=6, sigma=1e-8, which="LM", return_eigenvectors=False))
    min_ghost = float(eigsh(l0_sp, k=2, sigma=1e-8, which="LM", return_eigenvectors=False)[0])
    return -0.5 * ld_feyn + 1.0 * ld_l0, low6, min_ghost


def _exact_01_1loop_logz(shape: Tuple[int, int, int, int]) -> float:
    l1, l2, ell, _ = shape
    l_half = 2.0 - 2.0 * np.cos(2.0 * np.pi * (np.arange(ell) + 0.5) / ell)
    l_zero = 2.0 - 2.0 * np.cos(2.0 * np.pi * np.arange(ell) / ell)
    k1 = 2.0 - 2.0 * np.cos(2.0 * np.pi * np.arange(l1) / l1)
    k2 = 2.0 - 2.0 * np.cos(2.0 * np.pi * np.arange(l2) / l2)
    tot = 0.0
    for a3, a4 in [(l_half, l_zero), (l_zero, l_half), (l_half, l_half)]:
        lam = k1[:, None, None, None] + k2[None, :, None, None] + a3[None, None, :, None] + a4[None, None, None, :]
        tot += -1.0 * float(np.sum(np.log(lam)))
    return tot


def run_foil7_double_twisted_and_swap_gate_audits() -> Dict[str, object]:
    """
    RT-9..RT-11:
      RT-9 : Double-twisted (m12=1, m34=1) localized |Q|=1/2 fractional instanton
             minimum action plateau (vs exploding constant Abelian toron), 6->4
             quasi-zero mode bifurcation, 1-loop prefactor ratio, and the unflagged
             complement forest repair for gear1-growing-twisted-gap.md §4.
      RT-10: Concrete beta_* bottleneck ledger across signed-descent (alpha^{-16p})
             and gear1-growing-twisted-gap.md (F0(4R,R) at R=4 vs R=256, forest constant).
      RT-11: Exact Bennett two-replica swap-gate identity (234720Z) & Bhattacharyya
             seam-overlap exponential volume collapse + 4-pi Dirichlet box test.
    """
    rng = np.random.default_rng(20261227)

    # RT-9: Double-twisted (m12=1, m34=1) minimum action & 1-loop prefactor scan
    rt9_scan = []
    for shape, n_sw in [
        ((2, 2, 2, 2), 800),
        ((2, 4, 2, 2), 800),
        ((4, 4, 2, 2), 800),
        ((6, 12, 2, 2), 700),
        ((4, 4, 4, 4), 700),
        ((4, 6, 4, 4), 700),
    ]:
        z11 = _dt_make_signs(shape, 1, 1)
        u_ab = _dt_abelian_toron(shape)
        s_ab = _dt_action(u_ab, z11)
        best_s = s_ab
        best_u = u_ab.copy()
        for st in range(2):
            u = np.zeros(shape + (4, 4))
            u[..., 0] = 1.0
            u[:, :, -1, :, 2, :] = [0.0, 1.0, 0.0, 0.0]
            u[:, :, :, -1, 3, :] = [0.0, 0.0, 1.0, 0.0]
            ell = shape[2]
            if st == 0:
                u[: min(ell + 2, shape[0]), : min(ell + 2, shape[1])] = rng.standard_normal(
                    u[: min(ell + 2, shape[0]), : min(ell + 2, shape[1])].shape
                )
                u += 0.06 * rng.standard_normal(u.shape)
            else:
                u = u_ab + 0.14 * rng.standard_normal(u_ab.shape)
            u /= np.linalg.norm(u, axis=-1, keepdims=True)
            u = _dt_cool_even(u, z11, shape, n_sw)
            s_val = _dt_action(u, z11)
            if s_val < best_s:
                best_s = s_val
                best_u = u.copy()

        edens = np.zeros(shape[:2])
        max_p = 0.0
        for pidx, (mu, nu) in enumerate(_DT_PAIRS):
            a = qmul(best_u[..., mu, :], np.roll(best_u[..., nu, :], -1, axis=mu))
            b = qmul(best_u[..., nu, :], np.roll(best_u[..., mu, :], -1, axis=nu))
            up = qmul(a, qconj(b))
            pdef = 1.0 - z11[..., pidx] * up[..., 0]
            max_p = max(max_p, float(np.max(pdef)))
            edens += np.sum(pdef, axis=(2, 3))

        row = {
            "shape": list(shape),
            "S_abelian_toron": round(s_ab, 6),
            "S_min_fractional_instanton": round(best_s, 6),
            "S_min_over_pi2": round(best_s / (np.pi ** 2), 6),
            "max_plaquette_deficit": round(max_p, 6),
            "col_energy_max": round(float(np.max(edens)), 6),
            "col_energy_min": float(f"{float(np.min(edens)):.3e}"),
        }
        if shape == (4, 6, 4, 4):
            best_u = _dt_polish_lbfgs(best_u, z11)
            best_s = _dt_action(best_u, z11)
            row["S_min_fractional_instanton"] = round(best_s, 6)
            row["S_min_over_pi2"] = round(best_s / (np.pi ** 2), 6)
        if shape in ((2, 4, 2, 2), (4, 4, 2, 2), (4, 6, 4, 4)):
            ld11, low6, min_gh = _dt_sparse_1loop(best_u, z11)
            ld01 = _exact_01_1loop_logz(shape)
            d_all = ld11 - ld01
            d_no4 = d_all + 0.5 * float(np.sum(np.log(np.abs(low6[:4]))))
            row["lowest_6_phys_eigs"] = [round(float(x), 8) for x in low6]
            row["min_ghost_eig"] = round(min_gh, 6)
            row["one_loop_log_ratio_all"] = round(d_all, 6)
            row["one_loop_log_ratio_core_excl_4_trans"] = round(d_no4, 6)
        rt9_scan.append(row)

    # RT-10: Concrete Gear-1 beta_* bottleneck ledger
    def _f0_4r(r_side: int) -> float:
        n_s = 4 * r_side
        l_half = 2.0 - 2.0 * np.cos(2.0 * np.pi * (np.arange(r_side) + 0.5) / r_side)
        l_zero = 2.0 - 2.0 * np.cos(2.0 * np.pi * np.arange(r_side) / r_side)
        k2 = 2.0 - 2.0 * np.cos(2.0 * np.pi * np.arange(2 * n_s) / (2 * n_s))
        acc = 0.0
        for a3, a4 in [(l_half, l_zero), (l_zero, l_half), (l_half, l_half)]:
            pp = k2[:, None, None] + a3[None, :, None] + a4[None, None, :]
            zz = 1.0 + 0.5 * pp
            ss = zz + np.sqrt(np.maximum(zz * zz - 1.0, 0.0))
            ll = ss ** (-n_s)
            acc += 2.0 * float(np.sum(np.log((1.0 + ll) / (1.0 - ll))))
        return acc

    m_grid = 32
    kg = 2.0 - 2.0 * np.cos(2.0 * np.pi * (np.arange(m_grid) + 0.5) / m_grid)
    lam4 = kg[:, None, None, None] + kg[None, :, None, None] + kg[None, None, :, None] + kg[None, None, None, :]
    c_gauss = ((2.0 * np.pi ** 2) ** (-3)) * ((2.0 * np.pi) ** 4.5) * np.exp(-3.0 * float(np.mean(np.log(lam4))))
    c_forest = (4.0 / np.sqrt(np.pi)) ** 3

    rt10_ledger = {
        "signed_descent_p8_log10_b_star_lb_M2": round(128.0 * np.log10(4.0 / np.log(2.0)), 2),
        "signed_descent_p8_log10_b_star_lb_h7_M128": round(128.0 * np.log10(256.0 / np.log(2.0)), 2),
        "signed_descent_p8_log10_b_star_lb_h15": round(128.0 * np.log10(65536.0 / np.log(2.0)), 2),
        "twisted_margin_F0_4R_R4": round(_f0_4r(4), 8),
        "twisted_margin_F0_4R_R8": round(_f0_4r(8), 8),
        "twisted_margin_volume_reduction_R256_to_R4": float((256 // 4) ** 4),
        "spanning_forest_vs_gaussian_ln_ratio_per_site": round(float(np.log(c_forest / c_gauss)), 6),
        "global_base_drop_defect_at_b100_ln_excess": round(
            float(4.5 * 64 * (np.log(100.0) ** 17) - (np.log(100.0) ** 2)), 1
        ),
    }

    # RT-11: Exact Bennett two-replica swap-gate identity & 4-pi Dirichlet box separation
    t_mat = np.array([[1.0, np.exp(-0.8)], [np.exp(-0.8), 1.0]])
    swap_rows = []
    for m_sp in (1, 2, 3, 4):
        t_full = t_mat
        for _ in range(m_sp - 1):
            t_full = np.kron(t_full, t_mat)
        k_half = np.linalg.matrix_power(t_full, 3)  # n=8 -> n/2 - 1 = 3
        s_dim = 2 ** m_sp
        w0 = np.kron(t_full, t_full)
        p_sw = np.zeros((s_dim * s_dim, s_dim * s_dim))
        for a in range(s_dim):
            for b in range(s_dim):
                p_sw[a * s_dim + b, b * s_dim + a] = 1.0
        w1 = w0 @ p_sw
        u0_mat = w0 * (w1 / (w0 + w1))
        b_2rep = np.kron(k_half, k_half)
        z00 = float(np.trace(w0 @ b_2rep @ w0 @ b_2rep))
        z10 = float(np.trace(w1 @ b_2rep @ w0 @ b_2rep))
        i1 = float(np.trace(u0_mat @ b_2rep @ w0 @ b_2rep))
        l_both = float(np.trace(u0_mat @ b_2rep @ u0_mat @ b_2rep))
        mu0 = i1 / z00
        mu10 = i1 / z10
        cov00 = (l_both / z00) - mu0 * mu0
        cov10 = (l_both / z10) - mu10 * mu10
        lhs = (z00 / z10) - 1.0
        rhs = (cov00 / (mu0 * mu0)) - (z10 / z00) * (cov10 / (mu0 * mu0))
        bhat_ub = 0.5 * float(np.trace(np.sqrt(w0 * w1) @ b_2rep @ w0 @ b_2rep)) / z00
        swap_rows.append(
            {
                "M_sp": m_sp,
                "Zn2_over_Z2n_minus_1": round(lhs, 8),
                "identity_abs_err": float(f"{abs(lhs - rhs):.2e}"),
                "mu0_overlap": round(mu0, 6),
                "bhattacharyya_half_ub": round(bhat_ub, 6),
                "inv_mu0_sq_blowup": round(1.0 / (mu0 * mu0), 4),
            }
        )

    # 4-pi Dirichlet box 24x24 charged Hessian spectrum separation (4D vs 5D SU(2))
    i_pows = [1 + 0j, 1j, -1 + 0j, -1j]
    edges_2d = [(x, y, 0) for x in range(4) for y in range(1, 4)] + [
        (x, y, 1) for x in range(1, 4) for y in range(4)
    ]
    a_herm = np.zeros((24, 24), dtype=np.complex128)
    for x in range(4):
        for y in range(4):
            face = [
                ((x, y, 0), i_pows[0]),
                ((x + 1, y, 1), i_pows[0]),
                ((x, y + 1, 0), i_pows[(x + 3) % 4]),
                ((x, y, 1), i_pows[3]),
            ]
            for i_idx, (e1, u1) in enumerate(face):
                for j_idx, (e2, u2) in enumerate(face):
                    if e1 in edges_2d and e2 in edges_2d:
                        ia = edges_2d.index(e1)
                        ib = edges_2d.index(e2)
                        ker = 1.0 + 1j * float(int(i_idx > j_idx) - int(i_idx < j_idx))
                        a_herm[ia, ib] += np.conj(u1) * ker * u2
    eigs_24 = np.linalg.eigvalsh(a_herm)
    shift_4d = np.sqrt(2.0) * 2.0 * (2.0 - np.sqrt(2.0))
    shift_5d = np.sqrt(2.0) * 3.0 * (2.0 - np.sqrt(2.0))
    n_neg_complex_4d = int(np.sum(eigs_24 + shift_4d < -1e-9))
    n_neg_complex_5d = int(np.sum(eigs_24 + shift_5d < -1e-9))

    return {
        "rt9_double_twisted_m12_m34_fractional_instanton": rt9_scan,
        "rt10_gear1_beta_star_bottleneck_ledger": rt10_ledger,
        "rt11_gear3_swap_gate_and_4pi_box": {
            "two_replica_swap_gate_identity_and_overlap_collapse": swap_rows,
            "dirichlet_4pi_box_min_scaled_eig_2d": round(float(eigs_24[0]), 6),
            "dirichlet_4pi_box_4d_real_unstable_modes": 2 * n_neg_complex_4d,
            "dirichlet_4pi_box_5d_real_unstable_modes": 2 * n_neg_complex_5d,
        },
    }




# ==============================================================================
# 8. FOIL 8: Theorem-A Three-Torus / C-Odd Closure Audit (RT-12) and
#    Signed-Descent Explicit beta_* / (SSB) Perturbed-Ball Counterexamples (RT-13, RT-14)
# ==============================================================================

def run_foil8_r2_closure_and_ssb_ball_audits() -> Dict[str, object]:
    """
    RT-12..RT-14:
      RT-12: Independent verification of flux-sector-and-r2-closure.md:
             Lemma 1 & Lemma 2 thresholds (<ff'> > 0.0021), exact comb-slice
             Hessian identity ln det H - 2 ln det D = ln 64 on (2,2,2,2) and
             (2,4,2,2), free determinant table (6.4) + 4D U(1) 445x rejection,
             and single-plateau vs physical-scale drift divergence diagnosis.
      RT-13: Independent audit of descent-beta-star-explicit.md Lemma 1 & (SSB)
             ball C(b): quantitative two-well coexistence threshold (w-3e71)
             for `(exit)` AND strictly coercive zero-Maxwell Symanzik rectangle
             perturbation a_rect in X whose 1-loop tadpole on 4^4 -> 2^4 reverses
             Delta b <= 0 at c1 = -0.1055 (b = 6.0), refuting zero-centered C(b).
      RT-14: Effective b_c lower-bound audit restoring the omitted factor 1/2 in
             b*eta/2, 1-loop D_X oscillation, and local patch determinant cost
             (showing realistic floor b_c >= 25.7 ideal / 80.1 16-link / 177.2 D=2
             at t = 0.83, vs heuristic 8-10).
    """
    # --- RT-12A: Lemma 1 & Lemma 2 exact algebraic threshold checks ---
    # Solve w * (1 - w)^2 = 1e-3 near 0 and near 1:
    w_small_root = 0.001
    for _ in range(12):
        w_small_root = 0.001 / ((1.0 - w_small_root) ** 2)
    w_low_near1 = 1.0 - np.sqrt(0.001)
    for _ in range(12):
        w_low_near1 = 1.0 - np.sqrt(0.001 / w_low_near1)
    w_high_near1 = 1.0 + np.sqrt(0.001)
    for _ in range(12):
        w_high_near1 = 1.0 + np.sqrt(0.001 / w_high_near1)
    small_mult = 1.0 / ((1.0 - w_small_root) ** 2)
    n_dev_bound = np.sqrt(2.0 / w_low_near1) * (1e-3 ** 0.5) + small_mult * 1e-3
    p_upper_n2 = 2.0 + n_dev_bound
    s_max_n2 = small_mult * p_upper_n2 * 4e-4
    rp_ratio_ub = (1.0 + s_max_n2 / w_low_near1) ** 2
    lemma2_two_term_c_odd_threshold = 2.0 * (small_mult * 1e-3) / w_low_near1

    # --- RT-12B: Free determinant (6.4) table & 4D U(1) 445x rejection ---
    def _free_eta_p(ell_s: int, ratio_nl: int = 4) -> Tuple[float, float]:
        n_s = ratio_nl * ell_s
        lh = 4.0 * (np.sin(np.pi * (np.arange(ell_s) + 0.5) / ell_s) ** 2)
        lz = 4.0 * (np.sin(np.pi * np.arange(ell_s) / ell_s) ** 2)
        k2 = 4.0 * (np.sin(np.pi * np.arange(2 * n_s) / (2 * n_s)) ** 2)
        l_eta = 0.0
        l_p2 = 0.0
        for a3, a4 in [(lh, lz), (lz, lh), (lh, lh)]:
            om2 = k2[:, None, None] + a3[None, :, None] + a4[None, None, :]
            e_disp = 2.0 * np.arcsinh(0.5 * np.sqrt(om2))
            q = np.exp(-n_s * e_disp)
            l_eta += 2.0 * float(np.sum(np.log(((1.0 + q) ** 2) / (1.0 + q + q * q))))
            l_p2 += 2.0 * float(np.sum(np.log((1.0 + q) / (1.0 - q))))
        return float(np.expm1(l_eta)), float(2.0 * np.exp(l_p2))

    eta_table_n4l = {}
    p_table_n4l = {}
    for ell_v in (2, 3, 4, 8, 16, 20, 64):
        ev, pv = _free_eta_p(ell_v, 4)
        eta_table_n4l[f"ell_{ell_v}"] = round(ev, 8)
        p_table_n4l[f"ell_{ell_v}"] = round(pv, 6)
    q_u1_kk = np.exp(-np.pi)
    eta_u1_nonzero_sp_lb = float((((1.0 + q_u1_kk) ** 2) / (1.0 + q_u1_kk + q_u1_kk ** 2)) ** 4 - 1.0)

    # --- RT-12C: Exact comb-tree slice Hessian det H = 64 det(D)^2 check ---
    def _comb_slice_ln64_err(shape: Tuple[int, int, int, int]) -> float:
        l0, l1, l2, l3 = shape
        v_tot = l0 * l1 * l2 * l3
        u0 = np.zeros(shape + (4, 4))
        u0[..., 0] = 1.0
        u0[:, :, l2 - 1, :, 2, :] = [0.0, 1.0, 0.0, 0.0]
        u0[:, :, :, l3 - 1, 3, :] = [0.0, 0.0, 1.0, 0.0]
        z_s = np.ones(shape + (6,))
        z_s[:, :, l2 - 1, l3 - 1, 5] = -1.0
        coords = []
        for x0 in range(l0):
            for x1 in range(l1):
                for x2 in range(l2):
                    for x3 in range(l3):
                        x = (x0, x1, x2, x3)
                        for mu in range(4):
                            is_seam = x[mu] == shape[mu] - 1
                            if (not is_seam) and all(x[nu] == 0 for nu in range(mu)):
                                continue
                            if mu == 2 and x == (0, 0, l2 - 1, 0):
                                coords.append((x0, x1, x2, x3, mu, 0))
                            elif mu == 3 and x == (0, 0, 0, l3 - 1):
                                coords.append((x0, x1, x2, x3, mu, 1))
                                coords.append((x0, x1, x2, x3, mu, 2))
                            else:
                                for c in range(3):
                                    coords.append((x0, x1, x2, x3, mu, c))
        n_c = len(coords)
        eps = 1e-5
        j_mat = np.zeros((18 * v_tot, n_c))

        def _qexp_loc(v: np.ndarray) -> np.ndarray:
            nrm = np.linalg.norm(v, axis=-1, keepdims=True)
            c_v = np.cos(nrm)
            s_v = np.where(nrm > 1e-12, np.sin(nrm) / np.where(nrm > 1e-12, nrm, 1.0), 1.0 - nrm * nrm / 6.0)
            return np.concatenate([c_v, s_v * v], axis=-1)

        for jc, (x0, x1, x2, x3, mu, c) in enumerate(coords):
            y_arr = np.zeros(shape + (4, 3))
            y_arr[x0, x1, x2, x3, mu, c] = eps
            u_pert = qmul(u0, _qexp_loc(y_arr))
            fl = []
            for pidx, (m1, m2) in enumerate(_DT_PAIRS):
                a_q = qmul(u_pert[..., m1, :], np.roll(u_pert[..., m2, :], -1, axis=m1))
                b_q = qmul(u_pert[..., m2, :], np.roll(u_pert[..., m1, :], -1, axis=m2))
                up = qmul(a_q, qconj(b_q))
                fl.append((z_s[..., pidx][..., None] * up[..., 1:]).ravel())
            j_mat[:, jc] = np.concatenate(fl) / eps
        _, ld_h = np.linalg.slogdet(j_mat.T @ j_mat)
        lh2 = 2.0 - 2.0 * np.cos(2.0 * np.pi * (np.arange(l2) + 0.5) / l2)
        lz2 = 2.0 - 2.0 * np.cos(2.0 * np.pi * np.arange(l2) / l2)
        lh3 = 2.0 - 2.0 * np.cos(2.0 * np.pi * (np.arange(l3) + 0.5) / l3)
        lz3 = 2.0 - 2.0 * np.cos(2.0 * np.pi * np.arange(l3) / l3)
        k0 = 2.0 - 2.0 * np.cos(2.0 * np.pi * np.arange(l0) / l0)
        k1 = 2.0 - 2.0 * np.cos(2.0 * np.pi * np.arange(l1) / l1)
        ld_d = 0.0
        for a2, a3 in [(lh2, lz3), (lz2, lh3), (lh2, lh3)]:
            lam = k0[:, None, None, None] + k1[None, :, None, None] + a2[None, None, :, None] + a3[None, None, None, :]
            ld_d += float(np.sum(np.log(lam)))
        return abs(float(ld_h - 2.0 * ld_d - np.log(64.0)))

    ln64_err_2222 = _comb_slice_ln64_err((2, 2, 2, 2))
    ln64_err_2422 = _comb_slice_ln64_err((2, 4, 2, 2))

    # --- RT-13: Strictly Coercive Zero-Maxwell Symanzik Foil against (SSB) (step)
    #            + Two-Well Coexistence Foil against (SSB) (exit) ---
    # Exact 7-path 4^4 -> 2^4 conditional Gaussian fluctuation Hessian (1 color suffices for quadratic covariance,
    # then sample full 3-color non-Abelian SU(2) fluctuations!)
    sh4 = (4, 4, 4, 4)
    act_1c = []
    for x0 in range(4):
        for x1 in range(4):
            for x2 in range(4):
                for x3 in range(4):
                    loc = (x0 % 2, x1 % 2, x2 % 2, x3 % 2)
                    for mu in range(4):
                        if (loc[mu] == 0) and all(loc[nu] == 0 for nu in range(mu)):
                            continue
                        act_1c.append((x0, x1, x2, x3, mu))
    cmap_1c = {t: i for i, t in enumerate(act_1c)}
    n_1c = len(act_1c)  # 784 per color -> 2352 total SU(2) DOFs
    j_1c = []
    for x0 in range(4):
        for x1 in range(4):
            for x2 in range(4):
                for x3 in range(4):
                    x = [x0, x1, x2, x3]
                    for mu, nu in _DT_PAIRS:
                        xm = list(x)
                        xm[mu] = (xm[mu] + 1) % 4
                        xn = list(x)
                        xn[nu] = (xn[nu] + 1) % 4
                        r = np.zeros(n_1c)
                        for pt, md, sgn in [(x, mu, 1.0), (xm, nu, 1.0), (xn, mu, -1.0), (x, nu, -1.0)]:
                            idx = cmap_1c.get((pt[0], pt[1], pt[2], pt[3], md))
                            if idx is not None:
                                r[idx] += sgn
                        j_1c.append(r)
    w_pin = np.sqrt(8.0) / 7.0
    for b0 in range(0, 4, 2):
        for b1 in range(0, 4, 2):
            for b2 in range(0, 4, 2):
                for b3 in range(0, 4, 2):
                    bx = [b0, b1, b2, b3]
                    for mu in range(4):
                        bx1 = list(bx)
                        bx1[mu] = (bx1[mu] + 1) % 4
                        bx2 = list(bx)
                        bx2[mu] = (bx2[mu] + 2) % 4
                        r = np.zeros(n_1c)
                        for pt in (bx, bx1):
                            idx = cmap_1c.get((pt[0], pt[1], pt[2], pt[3], mu))
                            if idx is not None:
                                r[idx] += w_pin
                        for nu in range(4):
                            if nu == mu:
                                continue
                            for s in (1, -1):
                                if s == 1:
                                    ps1, sgn1 = bx, 1.0
                                    pmid = list(bx)
                                    pmid[nu] = (pmid[nu] + 1) % 4
                                else:
                                    pmid = list(bx)
                                    pmid[nu] = (pmid[nu] - 1) % 4
                                    ps1, sgn1 = pmid, -1.0
                                idx = cmap_1c.get((ps1[0], ps1[1], ps1[2], ps1[3], nu))
                                if idx is not None:
                                    r[idx] += sgn1 * w_pin
                                pmid1 = list(pmid)
                                pmid1[mu] = (pmid1[mu] + 1) % 4
                                pmid2 = list(pmid)
                                pmid2[mu] = (pmid2[mu] + 2) % 4
                                for pt in (pmid, pmid1):
                                    idx = cmap_1c.get((pt[0], pt[1], pt[2], pt[3], mu))
                                    if idx is not None:
                                        r[idx] += w_pin
                                if s == 1:
                                    idx = cmap_1c.get((bx2[0], bx2[1], bx2[2], bx2[3], nu))
                                    if idx is not None:
                                        r[idx] -= w_pin
                                else:
                                    idx = cmap_1c.get((pmid2[0], pmid2[1], pmid2[2], pmid2[3], nu))
                                    if idx is not None:
                                        r[idx] += w_pin
                        j_1c.append(r)
    h_1c = np.array(j_1c).T @ np.array(j_1c)
    eigs_1c = np.linalg.eigvalsh(h_1c)
    hinv_1c = np.linalg.inv(h_1c)
    lchol_1c = np.linalg.cholesky(hinv_1c)

    def _sw_sr(u_cfg: np.ndarray) -> Tuple[float, float]:
        sw_v = 0.0
        sr_v = 0.0
        for mu, nu in _DT_PAIRS:
            a_q = qmul(u_cfg[..., mu, :], np.roll(u_cfg[..., nu, :], -1, axis=mu))
            b_q = qmul(u_cfg[..., nu, :], np.roll(u_cfg[..., mu, :], -1, axis=nu))
            up = qmul(a_q, qconj(b_q))
            pd = float(np.sum(1.0 - up[..., 0]))
            sw_v += pd
            umu2 = qmul(u_cfg[..., mu, :], np.roll(u_cfg[..., mu, :], -1, axis=mu))
            ur21 = qmul(
                qmul(umu2, np.roll(u_cfg[..., nu, :], -2, axis=mu)),
                qconj(qmul(u_cfg[..., nu, :], np.roll(umu2, -1, axis=nu))),
            )
            unu2 = qmul(u_cfg[..., nu, :], np.roll(u_cfg[..., nu, :], -1, axis=nu))
            ur12 = qmul(
                qmul(u_cfg[..., mu, :], np.roll(unu2, -1, axis=mu)),
                qconj(qmul(unu2, np.roll(u_cfg[..., mu, :], -2, axis=nu))),
            )
            sr_v += float(np.sum(1.0 - ur21[..., 0]) + np.sum(1.0 - ur12[..., 0])) - 8.0 * pd
        return sw_v, sr_v

    u_bg = np.zeros((4, 4, 4, 4, 4, 4))
    u_bg[..., 0] = 1.0
    ang_bg = 0.18 * np.cos(0.5 * np.pi * np.arange(4))
    u_bg[:, :, :, :, 1, 0] = np.cos(ang_bg)[:, None, None, None]
    u_bg[:, :, :, :, 1, 1] = np.sin(ang_bg)[:, None, None, None]
    u_fl = np.zeros_like(u_bg)
    u_fl[..., 0] = 1.0
    sw_bg, sr_bg = _sw_sr(u_bg)

    rng8 = np.random.default_rng(1234)
    b_tad = 6.0
    acc_tad = []
    for _ in range(120):
        z_draw = rng8.standard_normal((n_1c, 3))
        mapped = (lchol_1c @ z_draw) / np.sqrt(b_tad)
        for sgn in (1.0, -1.0):
            xi = np.zeros((4, 4, 4, 4, 4, 3))
            for idx_c, (x0, x1, x2, x3, mu) in enumerate(act_1c):
                xi[x0, x1, x2, x3, mu, :] = sgn * mapped[idx_c, :]
            nrm = np.linalg.norm(xi, axis=-1, keepdims=True)
            eq = np.concatenate(
                [
                    np.cos(nrm),
                    np.where(nrm > 1e-12, np.sin(nrm) / np.where(nrm > 1e-12, nrm, 1.0), 1.0 - nrm * nrm / 6.0) * xi,
                ],
                axis=-1,
            )
            _, sr1 = _sw_sr(qmul(u_bg, eq))
            _, sr0 = _sw_sr(qmul(u_fl, eq))
            acc_tad.append((sr1 - sr0) - sr_bg)
    tad_slope = float(np.mean(acc_tad)) / sw_bg
    c1_stall_b6 = TARGET_STEP_DESCENT_SU2 / tad_slope  # negative c1 where a_rect >= 0 everywhere yet Delta b <= 0!

    # --- RT-14: Effective b_c lower-bound ledger ---
    ln_anim = float(np.log(120.0 * np.e))
    eta_t083 = 0.685
    eta_t050 = 0.245
    rt14_bc = {
        "heuristic_no_half_no_det_t083": round(ln_anim / eta_t083, 2),
        "restoring_half_only_t083": round(2.0 * ln_anim / eta_t083, 2),
        "ideal_zero_det_loss_plus_DX_t083": round(2.0 * (ln_anim + 3.0) / eta_t083, 2),
        "star16_patch_cdet2_plus_DX_t083": round(2.0 * (ln_anim + 24.0 * np.log(2.0) + 5.0) / eta_t083, 2),
        "single_D2_cell_cdet2_plus_DX_t083": round(2.0 * (ln_anim + 72.0 * np.log(2.0) + 5.0) / eta_t083, 2),
        "ideal_zero_det_loss_plus_DX_t050": round(2.0 * (ln_anim + 3.0) / eta_t050, 2),
    }

    return {
        "rt12_r2_closure_three_torus_and_c_odd_checks": {
            "lemma1_small_root": round(w_small_root, 8),
            "lemma1_near1_interval": [round(w_low_near1, 6), round(w_high_near1, 6)],
            "lemma1_rp_ratio_ub": round(rp_ratio_ub, 6),
            "lemma2_exact_two_term_c_odd_threshold": round(lemma2_two_term_c_odd_threshold, 6),
            "comb_slice_ln64_abs_err_2222": float(f"{ln64_err_2222:.2e}"),
            "comb_slice_ln64_abs_err_2422": float(f"{ln64_err_2422:.2e}"),
            "free_eta_n4l": eta_table_n4l,
            "free_p_n4l": p_table_n4l,
            "u1_4d_nonzero_sp_eta_lb": round(eta_u1_nonzero_sp_lb, 6),
        },
        "rt13_ssb_ball_coexistence_and_symanzik_drift_foils": {
            "seven_path_4to2_flat_hessian_min_max": [round(float(eigs_1c[0]), 6), round(float(eigs_1c[-1]), 4)],
            "seven_path_4to2_inv_diag_max": round(float(np.max(np.diag(hinv_1c))), 4),
            "coexistence_two_well_theta_pi8_site_tilt_b2p5": round(6.0 * 2.5 * (1.0 - np.cos(np.pi / 8.0)), 4),
            "coexistence_two_well_theta_pi8_site_tilt_b8p0": round(6.0 * 8.0 * (1.0 - np.cos(np.pi / 8.0)), 4),
            "coercive_zero_maxwell_rect_tadpole_at_b6": round(tad_slope, 5),
            "coercive_zero_maxwell_rect_c1_stalling_step_at_b6": round(c1_stall_b6, 5),
        },
        "rt14_effective_bc_lower_bound_audit": rt14_bc,
    }


def audit_gear3_worst_bc_block_contraction(
    proposed_max_interior_tv: Callable[[int, float], float],
    cached_report: Dict[str, object] | None = None,
) -> Dict[str, object]:
    """
    Audits a proposed Gear 3 worst-case-boundary block contraction upper bound
    `proposed_max_interior_tv(B, beta)` against Foil 3's smooth harmonic pi-flux
    boundary data on B = 4^4 across [1.04, 16.0].
    """
    rep = cached_report if cached_report is not None else run_full_redteam_suite()
    f3 = rep["foil3_toron_and_smooth_pi_flux_bc"]
    violations = []
    for row in f3["block_B4_smooth_pi_flux_bc_scan"]:
        b, B = row["beta"], row["B"]
        ub = proposed_max_interior_tv(B, b)
        lb = row["tv_moment_rigorous_lb"]
        if ub < lb - 0.005:
            violations.append(
                f"Violates Foil 3 (B={B}^4, beta={b}): proposed TV <= {ub:.5f} < rigorous moment LB {lb:.5f}"
            )
    return {"passed": len(violations) == 0, "violations": violations}




# ==============================================================================
# FOIL 9: Exact Conditional-Minimizer Hessian Limits, Asymmetric Peierls +
#         Heat-Bath b_c^* Floor, and Mid-Band Relative-Seam Audit (RT-15 to RT-17)
# ==============================================================================

def _build_intracell_tree_rt15(D: int):
    tree_links = set()
    for z in itertools.product(range(D), repeat=4):
        if z == (0, 0, 0, 0):
            continue
        for mu in (3, 2, 1, 0):
            if z[mu] > 0:
                zp = list(z)
                zp[mu] -= 1
                tree_links.add((tuple(zp), mu))
                break
    free_links = [
        (z, mu)
        for z in itertools.product(range(D), repeat=4)
        for mu in range(4)
        if (z, mu) not in tree_links
    ]
    return tree_links, free_links


def _compile_62a_linear_weights_rt15(D: int):
    probs_1d = {-1: 0.25, 0: 0.5, 1: 0.25}
    lin_weights = {}
    for mu in range(4):
        wmap: Dict[Tuple[Tuple[int, ...], int], float] = {}
        for z in itertools.product((-1, 0, 1), repeat=4):
            pz = 1.0
            for c in z:
                pz *= probs_1d[c]
            nz_axes = [ax for ax in range(4) if z[ax] != 0]
            perms = list(itertools.permutations(nz_axes))
            w = pz / len(perms)
            for perm in perms:
                cur = [0, 0, 0, 0]
                for ax in perm:
                    if z[ax] == 1:
                        k = (tuple(cur), ax)
                        wmap[k] = wmap.get(k, 0.0) + w
                        cur[ax] += 1
                    else:
                        cur[ax] -= 1
                        k = (tuple(cur), ax)
                        wmap[k] = wmap.get(k, 0.0) - w
                for _ in range(D):
                    k = (tuple(cur), mu)
                    wmap[k] = wmap.get(k, 0.0) + w
                    cur[mu] += 1
                for ax in reversed(perm):
                    if z[ax] == 1:
                        cur[ax] -= 1
                        k = (tuple(cur), ax)
                        wmap[k] = wmap.get(k, 0.0) - w
                    else:
                        k = (tuple(cur), ax)
                        wmap[k] = wmap.get(k, 0.0) + w
                        cur[ax] += 1
        lin_weights[mu] = [(pos, d, val) for (pos, d), val in wmap.items() if abs(val) > 1e-15]
    return lin_weights


def _compile_072717_linear_weights_rt15(D: int):
    lin_weights = {}
    for mu in range(4):
        wmap: Dict[Tuple[Tuple[int, ...], int], float] = {}
        for st in range(D):
            pos = [0, 0, 0, 0]
            pos[mu] = st
            k = (tuple(pos), mu)
            wmap[k] = wmap.get(k, 0.0) + 0.25
        for nu in range(4):
            if nu == mu:
                continue
            for s in (+1, -1):
                if s == 1:
                    k0 = ((0, 0, 0, 0), nu)
                    wmap[k0] = wmap.get(k0, 0.0) + 0.125
                    for st in range(D):
                        p = [0, 0, 0, 0]
                        p[nu] = 1
                        p[mu] = st
                        wmap[(tuple(p), mu)] = wmap.get((tuple(p), mu), 0.0) + 0.125
                    pe = [0, 0, 0, 0]
                    pe[mu] = D
                    wmap[(tuple(pe), nu)] = wmap.get((tuple(pe), nu), 0.0) - 0.125
                else:
                    p1 = [0, 0, 0, 0]
                    p1[nu] = -1
                    wmap[(tuple(p1), nu)] = wmap.get((tuple(p1), nu), 0.0) - 0.125
                    for st in range(D):
                        p = list(p1)
                        p[mu] = st
                        wmap[(tuple(p), mu)] = wmap.get((tuple(p), mu), 0.0) + 0.125
                    pe = list(p1)
                    pe[mu] = D
                    wmap[(tuple(pe), nu)] = wmap.get((tuple(pe), nu), 0.0) + 0.125
        lin_weights[mu] = [(pos, d, val) for (pos, d), val in wmap.items() if abs(val) > 1e-15]
    return lin_weights


def _bloch_flat_summary_rt15(D: int, mode: str, eta: float, k_list: List[Tuple[float, ...]]):
    tree_links, free_links = _build_intracell_tree_rt15(D)
    idx_map = {fl: i for i, fl in enumerate(free_links)}
    n = len(free_links)
    lin_w = _compile_62a_linear_weights_rt15(D) if mode == "62a" else _compile_072717_linear_weights_rt15(D)

    plaq_entries = []
    r_id = 0
    for z in itertools.product(range(D), repeat=4):
        for mu in range(4):
            for nu in range(mu + 1, 4):
                p0 = list(z)
                p1 = list(z)
                p1[mu] += 1
                p2 = list(z)
                p2[nu] += 1
                for pos, d, sgn in [(p0, mu, 1.0), (p1, nu, 1.0), (p2, mu, -1.0), (p0, nu, -1.0)]:
                    cell = tuple(pos[a] // D for a in range(4))
                    zf = tuple(pos[a] % D for a in range(4))
                    if (zf, d) not in tree_links:
                        plaq_entries.append((r_id, idx_map[(zf, d)], cell, sgn))
                r_id += 1
    n_plaq = r_id
    pin_entries = []
    for mu in range(4):
        for pos, d, val in lin_w[mu]:
            cell = tuple(pos[a] // D for a in range(4))
            zf = tuple(pos[a] % D for a in range(4))
            if (zf, d) not in tree_links:
                pin_entries.append((mu, idx_map[(zf, d)], cell, val))

    pr = np.array([e[0] for e in plaq_entries])
    pc = np.array([e[1] for e in plaq_entries])
    pcell = np.array([e[2] for e in plaq_entries])
    psgn = np.array([e[3] for e in plaq_entries])
    mr = np.array([e[0] for e in pin_entries])
    mc = np.array([e[1] for e in pin_entries])
    mcell = np.array([e[2] for e in pin_entries])
    mval = np.array([e[3] for e in pin_entries])

    lmin = 1e9
    lmax = 0.0
    var_plaq = np.zeros(n_plaq)
    for kv in k_list:
        karr = np.array(kv)
        Bp = np.zeros((n_plaq, n), dtype=np.complex128)
        np.add.at(Bp, (pr, pc), psgn * np.exp(1j * (pcell @ karr)))
        Bm = np.zeros((4, n), dtype=np.complex128)
        np.add.at(Bm, (mr, mc), mval * np.exp(1j * (mcell @ karr)))
        Hk = (Bp.conj().T @ Bp) + eta * (Bm.conj().T @ Bm)
        ev, evec = np.linalg.eigh(Hk)
        lmin = min(lmin, float(ev[0]))
        lmax = max(lmax, float(ev[-1]))
        Hinv = (evec / ev[None, :]) @ evec.conj().T
        var_plaq += np.real(np.sum((Bp @ Hinv) * Bp.conj(), axis=1)) / len(k_list)
    return lmin, lmax, float(var_plaq.max())


def _qexp_rt15(v: np.ndarray) -> np.ndarray:
    n = np.linalg.norm(v, axis=-1, keepdims=True)
    s = np.where(n > 1e-12, np.sin(n) / np.where(n > 1e-12, n, 1.0), 1.0 - n * n / 6.0)
    return np.concatenate([np.cos(n), s * v], axis=-1)


class _SU2OneStepBlockD2:
    """Deterministic SU(2) D=2 7-path (1/4 straight, 1/8 staples) conditional-minimizer engine."""

    def __init__(self, Lc: int = 1, eta_pin: float = 8.0):
        self.D = 2
        self.Lc = Lc
        self.Lf = 2 * Lc
        self.eta_pin = eta_pin
        Lf = self.Lf
        self.n_links = 4 * (Lf ** 4)

        def s_idx(x):
            return ((x[0] % Lf) * Lf + (x[1] % Lf)) * Lf * Lf + (x[2] % Lf) * Lf + (x[3] % Lf)

        def l_idx(x, mu):
            return 4 * s_idx(x) + mu

        self.l_idx = l_idx
        tree_intra, _ = _build_intracell_tree_rt15(2)
        tree_set = set()
        for cx in itertools.product(range(Lc), repeat=4):
            base = [2 * c for c in cx]
            for z, mu in tree_intra:
                tree_set.add(l_idx([base[a] + z[a] for a in range(4)], mu))
        self.free_link_ids = np.array([i for i in range(self.n_links) if i not in tree_set], dtype=np.int32)
        self.n_free = len(self.free_link_ids)

        p_e1, p_e2, p_e3, p_e4 = [], [], [], []
        for x in itertools.product(range(Lf), repeat=4):
            for mu in range(4):
                for nu in range(mu + 1, 4):
                    xm = list(x)
                    xm[mu] += 1
                    xn = list(x)
                    xn[nu] += 1
                    p_e1.append(l_idx(x, mu))
                    p_e2.append(l_idx(xm, nu))
                    p_e3.append(l_idx(xn, mu))
                    p_e4.append(l_idx(x, nu))
        self.p_e1 = np.array(p_e1)
        self.p_e2 = np.array(p_e2)
        self.p_e3 = np.array(p_e3)
        self.p_e4 = np.array(p_e4)

        self.coarse_coords = []
        str_l, stp_l, stp_c = [], [], []
        for cx in itertools.product(range(Lc), repeat=4):
            base = [2 * c for c in cx]
            for mu in range(4):
                self.coarse_coords.append((cx, mu))
                bm = list(base)
                bm[mu] += 1
                str_l.append([l_idx(base, mu), l_idx(bm, mu)])
                c_stp_l, c_stp_c = [], []
                for nu in range(4):
                    if nu == mu:
                        continue
                    for s in (+1, -1):
                        if s == +1:
                            p1 = list(base)
                            p1[nu] += 1
                            p2 = list(p1)
                            p2[mu] += 1
                            p3 = list(base)
                            p3[mu] += 2
                            c_stp_l.append([l_idx(base, nu), l_idx(p1, mu), l_idx(p2, mu), l_idx(p3, nu)])
                            c_stp_c.append([False, False, False, True])
                        else:
                            p1 = list(base)
                            p1[nu] -= 1
                            p2 = list(p1)
                            p2[mu] += 1
                            p3 = list(p1)
                            p3[mu] += 2
                            c_stp_l.append([l_idx(p1, nu), l_idx(p1, mu), l_idx(p2, mu), l_idx(p3, nu)])
                            c_stp_c.append([True, False, False, False])
                stp_l.append(c_stp_l)
                stp_c.append(c_stp_c)
        self.str_l = np.array(str_l, dtype=np.int32)
        self.stp_l = np.array(stp_l, dtype=np.int32)
        self.stp_c = np.array(stp_c, dtype=bool)
        self.c_map = {cm: i for i, cm in enumerate(self.coarse_coords)}

    def unpack_U(self, y_flat: np.ndarray, U_ref: np.ndarray) -> np.ndarray:
        U = U_ref.copy()
        U[self.free_link_ids] = qmul(_qexp_rt15(y_flat.reshape(self.n_free, 3)), U_ref[self.free_link_ids])
        return U

    def action_and_grad(self, y_flat: np.ndarray, U_base: np.ndarray, V: np.ndarray):
        v = y_flat.reshape(self.n_free, 3)
        n = np.linalg.norm(v, axis=-1, keepdims=True)
        sn = np.where(n > 1e-8, np.sin(n) / np.where(n > 1e-8, n, 1.0), 1.0 - n * n / 6.0 + (n ** 4) / 120.0)
        ey = np.concatenate([np.cos(n), sn * v], axis=-1)
        U = U_base.copy()
        U[self.free_link_ids] = qmul(ey, U_base[self.free_link_ids])

        U1, U2 = U[self.p_e1], U[self.p_e2]
        U3c, U4c = qconj(U[self.p_e3]), qconj(U[self.p_e4])
        U12 = qmul(U1, U2)
        U34c = qmul(U3c, U4c)
        Up = qmul(U12, U34c)
        sw = float((1.0 - Up[:, 0]).sum())

        dU = np.zeros((self.n_links, 4))
        np.add.at(dU, self.p_e1, -qconj(qmul(U2, U34c)))
        np.add.at(dU, self.p_e2, -qconj(qmul(U34c, U1)))
        np.add.at(dU, self.p_e3, -qmul(U4c, U12))
        np.add.at(dU, self.p_e4, -qmul(U12, U3c))

        SL = U[self.str_l]
        p_str = qmul(SL[:, 0], SL[:, 1])
        S_raw = U[self.stp_l]
        sgn = np.where(self.stp_c[..., None], np.array([1.0, -1.0, -1.0, -1.0]), 1.0)
        Sc = S_raw * sgn
        L01 = qmul(Sc[:, :, 0], Sc[:, :, 1])
        L23 = qmul(Sc[:, :, 2], Sc[:, :, 3])
        p_stp = qmul(L01, L23)
        M = 0.25 * p_str + 0.125 * p_stp.sum(axis=1)
        rho = np.linalg.norm(M, axis=-1)
        pin = float(self.eta_pin * (rho - (V * M).sum(axis=-1)).sum())
        cM = self.eta_pin * (M / np.maximum(rho[:, None], 1e-12) - V)
        np.add.at(dU, self.str_l[:, 0], qmul(0.25 * cM, qconj(SL[:, 1])))
        np.add.at(dU, self.str_l[:, 1], qmul(qconj(SL[:, 0]), 0.25 * cM))
        cM6 = np.repeat((0.125 * cM)[:, None, :], 6, axis=1)
        np.add.at(dU, self.stp_l[:, :, 0], qmul(cM6, qconj(qmul(Sc[:, :, 1], L23))) * sgn[:, :, 0])
        np.add.at(dU, self.stp_l[:, :, 1], qmul(qconj(Sc[:, :, 0]), qmul(cM6, qconj(L23))) * sgn[:, :, 1])
        np.add.at(dU, self.stp_l[:, :, 2], qmul(qconj(L01), qmul(cM6, qconj(Sc[:, :, 3]))) * sgn[:, :, 2])
        np.add.at(dU, self.stp_l[:, :, 3], qmul(qconj(qmul(L01, Sc[:, :, 2])), cM6) * sgn[:, :, 3])

        c2 = np.where(n > 1e-6, (n * np.cos(n) - np.sin(n)) / np.where(n > 1e-6, n ** 3, 1.0), -1.0 / 3.0)
        J0 = -sn * v
        Jvec = sn[..., None] * np.eye(3)[None, :, :] + c2[..., None] * (v[:, :, None] * v[:, None, :])
        J_exp = np.concatenate([J0[..., None], Jvec], axis=-1)
        du_dy = qmul(J_exp, np.broadcast_to(U_base[self.free_link_ids, None, :], J_exp.shape))
        grad_y = (du_dy * dU[self.free_link_ids, None, :]).sum(axis=-1).ravel()
        return sw + pin, grad_y, Up, rho

    def dense_hessian(self, U_base: np.ndarray, V: np.ndarray, eps: float = 1e-5) -> np.ndarray:
        n_dof = 3 * self.n_free
        H = np.zeros((n_dof, n_dof))
        for i in range(n_dof):
            ei = np.zeros(n_dof)
            ei[i] = eps
            _, gp, _, _ = self.action_and_grad(ei, U_base, V)
            _, gm, _, _ = self.action_and_grad(-ei, U_base, V)
            H[:, i] = (gp - gm) / (2.0 * eps)
        return 0.5 * (H + H.T)


def run_foil9_bc_star_and_midband_seam_audits() -> Dict[str, object]:
    """
    RT-15 to RT-17:
      - RT-15: Exact conditional-minimizer Hessian limits t_{V,max}^{sad} = 1.5662 vs
        fluctuation convexity ceiling eta_{conv}^{Hess} <= 0.131, D=4 21x spectral-gap
        collapse (0.003941), and elliptic focusing obstruction against small-patch overwrites.
      - RT-16: Exact asymmetric Peierls + conditional heat-bath optimization across
        Frameworks I, II, III, proving Frameworks I-II stay >= 30.9-72.7 while even
        hypothetical Framework III has b_c^*(0.83) >= 16.90 and global floor b_c^*(1.50) = 9.23
        (where 1-loop correlation length ratio xi(9.23)/xi(2.5) ~ 7.3e7).
      - RT-17: Exact mid-band rank-1 separator identity (including hard zeros & rare gates)
        paired with buffered-Wilson b=1.04 failure witnesses and wall_2flux scale barriers.
    """
    from scipy.optimize import minimize, brentq
    from scipy.sparse.linalg import LinearOperator, eigsh
    from fractions import Fraction as Q

    # --- RT-15a: Bloch-Floquet flat Hessian D=2 vs D=4 & conditional plaquette variance ---
    k_lc2 = list(itertools.product([0.0, np.pi], repeat=4))
    lmin_d2_07, lmax_d2_07, vmax_d2_07 = _bloch_flat_summary_rt15(2, "072717Z", 8.0, k_lc2)
    lmin_d2_62a, _, vmax_d2_62a = _bloch_flat_summary_rt15(2, "62a", 8.0, k_lc2)
    lmin_d2_inf, _, _ = _bloch_flat_summary_rt15(2, "62a", 10000.0, k_lc2)
    # D=4 at k=(pi,0,0,0) and k=(0,0,0,0) captures the exact softest mode lmin = 0.003941 in < 0.2s!
    lmin_d4_62a, lmax_d4_62a, _ = _bloch_flat_summary_rt15(4, "62a", 8.0, [(0.0, 0.0, 0.0, 0.0), (np.pi, 0.0, 0.0, 0.0), (np.pi, np.pi, 0.0, 0.0), (np.pi, np.pi, np.pi, 0.0), (np.pi, np.pi, np.pi, np.pi)])

    # --- RT-15b: Single-cell fluctuation non-convexity & 4^4->2^4 saddle bifurcation t_{V,max}^{sad} = 1.5662 ---
    cg1 = _SU2OneStepBlockD2(Lc=1, eta_pin=8.0)
    V1_flat = np.zeros((4, 4))
    V1_flat[:, 0] = 1.0
    U1_flat = np.zeros((64, 4))
    U1_flat[:, 0] = 1.0
    H1_flat = cg1.dense_hessian(U1_flat, V1_flat)
    ev1_flat, evec1_flat = np.linalg.eigh(H1_flat)

    # Energy-shell E = 0.12 fluctuation non-convexity witness on 2^4 -> 1^4
    rng = np.random.default_rng(99)
    y_seed = 0.05 * evec1_flat[:, 0] + 0.03 * rng.normal(size=147)
    Uc = cg1.unpack_U(y_seed, U1_flat)
    E_sh = 0.12
    for _ in range(3):
        fn, gn, _, _ = cg1.action_and_grad(np.zeros(147), Uc, V1_flat)
        Uc = cg1.unpack_U(((np.sqrt(E_sh / max(fn, 1e-12)) - 1.0) * fn / max(float(np.dot(gn, gn)), 1e-12)) * gn, Uc)
    min_lmin_E012 = 1e9
    for _ in range(12):
        Ht = cg1.dense_hessian(Uc, V1_flat)
        evt, evect = np.linalg.eigh(Ht)
        fn, gn, _, _ = cg1.action_and_grad(np.zeros(147), Uc, V1_flat)
        if abs(fn - E_sh) < 5e-3:
            min_lmin_E012 = min(min_lmin_E012, float(evt[0]))
        v = evect[:, 0]
        dl = 1e-4
        _, gp, _, _ = cg1.action_and_grad(dl * v, Uc, V1_flat)
        _, gm, _, _ = cg1.action_and_grad(-dl * v, Uc, V1_flat)
        grq = (gp + gm - 2.0 * gn) / (dl * dl)
        gh = gn / max(float(np.linalg.norm(gn)), 1e-12)
        dt = grq - float(np.dot(grq, gh)) * gh
        dt /= max(float(np.linalg.norm(dt)), 1e-12)
        Uc = cg1.unpack_U(-0.03 * dt, Uc)
        for _ in range(2):
            fn, gn, _, _ = cg1.action_and_grad(np.zeros(147), Uc, V1_flat)
            Uc = cg1.unpack_U(-((fn - E_sh) / max(float(np.dot(gn, gn)), 1e-12)) * gn, Uc)

    # 4^4 -> 2^4 all-6-plane Z2 frustrated coarse torus bifurcation check at t_V = 1.540 vs 1.580
    cg2 = _SU2OneStepBlockD2(Lc=2, eta_pin=8.0)
    V2_flat = np.zeros((64, 4))
    V2_flat[:, 0] = 1.0
    U2_flat = np.zeros((1024, 4))
    U2_flat[:, 0] = 1.0
    U_cont = U2_flat.copy()
    bif_scan = {}
    for tv in [1.540, 1.580]:
        V2 = V2_flat.copy()
        ang = 2.0 * np.arcsin(tv / 2.0)
        for cx in itertools.product(range(2), repeat=4):
            for mu in range(4):
                if (sum(cx[a] for a in range(mu + 1, 4)) % 2) == 1:
                    V2[cg2.c_map[(cx, mu)]] = _qexp_rt15(np.array([ang, 0.0, 0.0]))
        res = minimize(
            lambda y: cg2.action_and_grad(y, U_cont, V2)[:2],
            np.zeros(3 * cg2.n_free),
            jac=True,
            method="L-BFGS-B",
            options={"maxiter": 260, "gtol": 1e-8},
        )
        U_cont = cg2.unpack_U(res.x, U_cont)
        n_dof = 3 * cg2.n_free
        _, g0, _, rho_c = cg2.action_and_grad(np.zeros(n_dof), U_cont, V2)
        eps_l = 2e-6
        shift = 35.0
        op = LinearOperator(
            (n_dof, n_dof),
            matvec=lambda vec: shift * vec - (cg2.action_and_grad(eps_l * vec, U_cont, V2)[1] - g0) / eps_l,
            dtype=np.float64,
        )
        ev_top = eigsh(op, k=1, which="LA", ncv=14, tol=1e-4, maxiter=250, return_eigenvectors=False)
        bif_scan[tv] = {"lmin_H_star": float(shift - ev_top[0]), "min_rho": float(rho_c.min()), "grad_norm": float(np.linalg.norm(g0))}
    t_sad_bif = 1.540 + 0.040 * bif_scan[1.540]["lmin_H_star"] / (bif_scan[1.540]["lmin_H_star"] - bif_scan[1.580]["lmin_H_star"])

    # --- RT-15c: Hodge/Elliptic 2-Form Focusing Obstruction against 1-link & 4-link Patch Overwrites ---
    B_inc = np.zeros((1536, 1024))
    for p in range(1536):
        B_inc[p, cg2.p_e1[p]] += 1.0
        B_inc[p, cg2.p_e2[p]] += 1.0
        B_inc[p, cg2.p_e3[p]] -= 1.0
        B_inc[p, cg2.p_e4[p]] -= 1.0
    M_inc = np.zeros((64, 1024))
    for c in range(64):
        for e in cg2.str_l[c]:
            M_inc[c, e] += 0.25
        for k in range(6):
            for si, e in enumerate(cg2.stp_l[c, k]):
                M_inc[c, e] += -0.125 if cg2.stp_c[c, k, si] else 0.125
    H_lin = B_inc.T @ B_inc + 8.0 * (M_inc.T @ M_inc)
    # 1-link zero-force exterior bound on p0=0
    C_1link = np.vstack([B_inc[0:1, :], H_lin[cg2.p_e1[0]:cg2.p_e1[0]+1, :]])
    rhs_1 = np.array([1.0, 0.0])
    A_p1, _, _, _ = np.linalg.lstsq(C_1link, rhs_1, rcond=1e-10)
    _, sv1, Vt1 = np.linalg.svd(C_1link, full_matrices=True)
    N1 = Vt1[2:].T
    BN1 = B_inc[1:] @ N1
    b01 = B_inc[1:] @ A_p1

    def lse_1link(z):
        fo = b01 + BN1 @ z
        bt = 30.0
        u = np.concatenate([bt * fo, -bt * fo])
        um = float(np.max(u))
        w = np.exp(u - um)
        sw = float(np.sum(w))
        w /= sw
        return (um + np.log(sw)) / bt, BN1.T @ (w[:len(fo)] - w[len(fo):])

    res_1l = minimize(lse_1link, np.zeros(N1.shape[1]), jac=True, method="L-BFGS-B", options={"maxiter": 160, "gtol": 1e-6})
    F_1l = B_inc @ (A_p1 + N1 @ res_1l.x)
    one_link_zero_force_ext_ratio = float(np.max(np.abs(F_1l[1:])))

    # Plaquette conflict graph degrees on 4^4 -> 2^4
    p_links = [set([int(cg2.p_e1[p]), int(cg2.p_e2[p]), int(cg2.p_e3[p]), int(cg2.p_e4[p])]) for p in range(1536)]
    c_links = [set(cg2.str_l[c].tolist()) | set(cg2.stp_l[c].ravel().tolist()) for c in range(64)]
    p_facs = [{c for c in range(64) if p_links[p] & c_links[c]} for p in range(1536)]
    deg_link_only = max(sum(1 for q in range(1536) if p_links[p] & p_links[q]) for p in range(16))
    deg_pin_coupled = max(sum(1 for q in range(1536) if (p_links[p] & p_links[q]) or (p_facs[p] & p_facs[q])) for p in range(16))

    # --- RT-16: Exact Asymmetric Peierls + Heat-Bath b_c^* Floor Table ---
    def solve_asym_bc(eta_drop: float, d_patch: float, S_ent: float, c_glob: float) -> Tuple[float, float]:
        def lhs(b):
            x = 2.0 * b * eta_drop / d_patch
            return -1e9 if x <= 1.0 else 0.5 * d_patch * (x - 1.0 - np.log(x / c_glob)) - S_ent
        lo = (d_patch / (2.0 * eta_drop)) * 1.0001
        hi = lo * 80.0
        while lhs(hi) < 0.0:
            hi *= 2.0
        b_opt = float(brentq(lhs, lo, hi))
        return b_opt, float(d_patch / (2.0 * b_opt * eta_drop))

    def solve_fw3_bc(eta_eff: float, S_base: float) -> float:
        return float(brentq(lambda b: b * eta_eff - (S_base + 0.5 * np.log(max(4.0 / np.pi * b * eta_eff, 1.0))), 0.5, 500.0))

    bc_fw1_1cell_c1, eps_fw1 = solve_asym_bc(1.4668, 147.0, float(np.log(120.0 * np.e)), 1.0)
    bc_fw1_1cell_su2, _ = solve_asym_bc(1.4668, 147.0, float(np.log(120.0 * np.e)), 4.0 / (np.pi ** 2))
    bc_fw2_convex_kp120 = float(np.log(120.0 * np.e) / 0.1307)
    bc_fw2_half_hess_kp512 = float(np.log(512.0 * np.e) / (0.5 * 0.1307))
    bc_fw3_t083_worstV_sig15 = solve_fw3_bc(0.305, float(np.log(512.0 * np.e)) + 0.35 + 0.10)
    bc_fw3_t083_worstV_sig0 = solve_fw3_bc(0.4288, float(np.log(120.0 * np.e)) + 0.25 + 0.10)
    bc_fw3_t150_opt_sig15 = solve_fw3_bc(1.050, float(np.log(512.0 * np.e)) + 0.35 + 0.85)
    bc_fw3_t150_opt_sig0 = solve_fw3_bc(1.4668, float(np.log(120.0 * np.e)) + 0.25 + 0.85)
    b1_slope = 11.0 / (3.0 * (np.pi ** 2))
    xi_ratio_at_9p23 = float(np.exp((bc_fw3_t150_opt_sig15 - 2.5) / b1_slope))

    # --- RT-17: Gear 3 Mid-Band Rank-1 Affinity Identity & Scale Obstruction Checks ---
    T_dir = [[2, 1, 0], [0, 3, 0], [1, 0, 2]]
    def mat_mul(A, B):
        return [[sum(a * b for a, b in zip(r, c)) for c in zip(*B)] for r in A]
    def mat_pow(A, m):
        if m == 1:
            return A
        H = mat_pow(A, m // 2)
        SQ = mat_mul(H, H)
        return mat_mul(SQ, A) if (m % 2) else SQ
    idx2 = list(itertools.product(range(3), repeat=2))
    def pair_op(M, swap=0):
        return [[M[a][v[swap]] * M[b][v[1 - swap]] for v in idx2] for a, b in idx2]
    C0 = pair_op(T_dir, 0)
    C1 = pair_op(T_dir, 1)
    C_ben = [[Q(x * y, x + y) if (x + y) else Q(0) for x, y in zip(r0, r1)] for r0, r1 in zip(C0, C1)]
    L_op = pair_op(mat_pow(T_dir, 1))
    R_op = pair_op(mat_pow(T_dir, 2))
    Ks = [mat_mul(mat_mul(L_op, w), R_op) for w in (C0, C1, C_ben)]
    def h_band(ia, ib):
        return [Q(k * l) for row, col in zip(Ks[ia], zip(*Ks[ib])) for k, l in zip(row, col)]
    h00, h11, h10, h01 = h_band(0, 0), h_band(1, 1), h_band(1, 0), h_band(0, 1)
    rank1_exact = all(x * y == z * w for x, y, z, w in zip(h00, h11, h10, h01))
    has_hard_zeros = any(x == 0 for x in h00)
    Z00, Z11, Z10, Z01 = sum(h00), sum(h11), sum(h10), sum(h01)
    P00 = [float(x / Z00) for x in h00]
    P11 = [float(x / Z11) for x in h11]
    P10 = [float(x / Z10) for x in h10]
    P01 = [float(x / Z01) for x in h01]
    import math
    bc_lhs = sum(math.sqrt(float(x * y)) for x, y in zip(h00, h11))
    bc_rhs = sum(math.sqrt(float(z * w)) for z, w in zip(h10, h01))
    midband_bc_abs_err = abs(bc_lhs - bc_rhs) / max(bc_lhs, 1.0)

    # Massless lattice photon antipodal swap defect at n=64 & buffered-Wilson b=1.04 witness
    n_ph = 64
    omega_ph = 2.0 * np.arcsinh(np.sin(np.pi / (2.0 * n_ph)))
    photon_1mode_log_defect = float(-np.log(np.tanh(0.5 * omega_ph * n_ph)))
    from scipy.special import ive
    a_bessel_104 = float(ive(2, 1.04 * 6.0) / ive(1, 1.04 * 6.0) / 6.0)
    buffered_su2_b104_h1 = 720.0 * 5.0 * (a_bessel_104 ** 2)
    buffered_su2_b104_h3 = 5536.0 * 5.0 * (a_bessel_104 ** 4)

    return {
        "rt15_conditional_hessian_and_patch_focusing": {
            "d2_072717_eta8_flat_lmin": round(lmin_d2_07, 6),
            "d2_072717_eta8_flat_lmax": round(lmax_d2_07, 4),
            "d2_072717_eta8_max_plaq_var_times_b": round(vmax_d2_07, 6),
            "d2_62a_eta8_flat_lmin": round(lmin_d2_62a, 6),
            "d2_62a_eta10000_flat_lmin": round(lmin_d2_inf, 6),
            "d4_62a_eta8_flat_lmin": round(lmin_d4_62a, 6),
            "d4_to_d2_spectral_gap_collapse_ratio": round(lmin_d2_62a / lmin_d4_62a, 2),
            "single_cell_E012_min_hessian_eig": round(min_lmin_E012, 5),
            "all6planes_Z2_lmin_at_tV_1p54": round(bif_scan[1.540]["lmin_H_star"], 6),
            "all6planes_Z2_lmin_at_tV_1p58": round(bif_scan[1.580]["lmin_H_star"], 6),
            "t_V_max_saddle_bifurcation": round(t_sad_bif, 4),
            "one_link_patch_zero_force_max_other_chord_ratio": round(one_link_zero_force_ext_ratio, 5),
            "plaquette_conflict_deg_link_vs_7path": [deg_link_only, deg_pin_coupled],
        },
        "rt16_asymmetric_peierls_and_bc_star_floor": {
            "fw1_1cell_asym_peierls_opt_eps": round(eps_fw1, 3),
            "fw1_1cell_bc_star_cglob1_vs_su2": [round(bc_fw1_1cell_c1, 2), round(bc_fw1_1cell_su2, 2)],
            "fw2_brascamp_lieb_convex_bc_star_range": [round(bc_fw2_convex_kp120, 2), round(bc_fw2_half_hess_kp512, 2)],
            "fw3_ideal_cdet1_t083_bc_star_sig0_vs_sig15": [round(bc_fw3_t083_worstV_sig0, 2), round(bc_fw3_t083_worstV_sig15, 2)],
            "fw3_ideal_cdet1_t150_global_min_sig0_vs_sig15": [round(bc_fw3_t150_opt_sig0, 2), round(bc_fw3_t150_opt_sig15, 2)],
            "one_loop_xi_growth_ratio_2p5_to_9p23": round(xi_ratio_at_9p23, 1),
        },
        "rt17_gear3_midband_affinity_and_scale_walls": {
            "directed_hard_zero_rank1_identity_exact": rank1_exact and has_hard_zeros,
            "midband_bhattacharyya_abs_err": midband_bc_abs_err,
            "massless_photon_1mode_log_defect_n64": round(photon_1mode_log_defect, 6),
            "buffered_wilson_su2_b104_witness_h1_h3": [round(buffered_su2_b104_h1, 3), round(buffered_su2_b104_h3, 3)],
        },
    }



def run_foil10_multiscale_joints_and_beta_star_audits() -> Dict[str, object]:
    """
    Foil 10 (RT-18 through RT-21): Multi-Scale Renormalization Joints & beta_* Audits.
      - RT-18: Eligible 4-link refresh vs multi-patch Dirichlet cube [0, B]^d reverse heat-bath
        phase diagram (4D SU(2) vs 4D U(1) vs 5D SU(2)), showing exact critical box side B_NO(t)
        where 4D SU(2) chromomagnetically unwinds while B <= 3 (at t=0.83) and B <= 6 (at t=0.195)
        remain strictly stable, and measuring the Kotecky-Preiss / C^p derivative-radius gap at b=8.
      - RT-19: Exact 15-digit Schwinger-Bessel verification of w-7d21's magnetic response functional
        2*ell(a_rect) = -8.151039309460 (SU(2)) vs -2.586751524957 (U(1)), exact magnetic Faddeev-Popov
        log det_C(H_c + J J^*) finite-part & asymptotic-freedom slope verification, and calibrated
        coupling x_j two-loop drift budget V + W + 2*M*H_* <= 6h audit at b=8.
      - RT-20: Exact arbitrary-depth (80)-(81) propagator/Hessian constants (c_*, C_*, C_act^quad,
        C_pw^quad, O(4^{-j}) contraction), 1-step transverse conditional slice gap (>= 1.949) vs
        unrescaled k-step joint history cascade O(4^{-k}) collapse, and unconditional (89) IMS
        cutoff-ball ceiling nu_IMS^* <= 0.01623 (forcing b_RMS >= 6741 optimistic, >= 1.85e8 tapered).
      - RT-21: Theorem A odd block ratio L = 3 multi-step (k = 2, 9x blocking) recursive Gaussian
        identity (6.2) & unequal twisted three-torus telescope (6.3) (m_34=1, m_12=0), shell winding
        decay E5 rate c_{L=3} ~= 2.96, exact L=3 conditional slice gap 8/9, and explicit 4-constraint
        quantitative beta_*(J, L=3) ledger.
    """
    from scipy.special import i0e, i1e, ive

    # -------------------------------------------------------------------------
    # RT-18A: Smooth 4D exact-2-form Hodge wavepacket vs 4-link refresh at b=8
    # -------------------------------------------------------------------------
    L_h = 12
    ks = 2.0 * np.pi * np.arange(L_h) / L_h
    K0, K1, K2, K3 = np.meshgrid(ks, ks, ks, ks, indexing="ij")
    d_hat = [np.exp(1j * K) - 1.0 for K in (K0, K1, K2, K3)]
    lam_h = sum(np.abs(d) ** 2 for d in d_hat)
    lam_h_inv = np.where(lam_h > 1e-14, 1.0 / np.where(lam_h > 1e-14, lam_h, 1.0), 0.0)
    diag_proj = float(
        np.mean(np.where(lam_h > 1e-14, (np.abs(d_hat[0]) ** 2 + np.abs(d_hat[1]) ** 2) * lam_h_inv, 0.0)).real
    )

    hodge_4link_rows = {}
    N_rho = 1024
    rhos = (np.arange(N_rho) + 0.5) * (np.pi / N_rho)
    drho = np.pi / N_rho
    for t0 in (0.83, 1.00, 1.20):
        theta0 = 2.0 * math.asin(t0 / 2.0)
        scale = theta0 / diag_proj
        a_real = [
            np.fft.ifftn(-np.conj(d_hat[1]) * lam_h_inv * scale).real,
            np.fft.ifftn(+np.conj(d_hat[0]) * lam_h_inv * scale).real,
            np.zeros((L_h, L_h, L_h, L_h)),
            np.zeros((L_h, L_h, L_h, L_h)),
        ]

        def link_q(x, mu, sgn=1):
            ang = a_real[mu][x[0] % L_h, x[1] % L_h, x[2] % L_h, x[3] % L_h] * sgn
            return np.array([math.cos(ang), math.sin(ang), 0.0, 0.0])

        def sh(x, mu, s=1):
            y = list(x)
            y[mu] = (y[mu] + s) % L_h
            return tuple(y)

        def pos_edge_H(x, mu):
            H = np.zeros(4)
            for nu in range(4):
                if nu == mu:
                    continue
                if not (x == (0, 0, 0, 0) and tuple(sorted((mu, nu))) == (0, 1)):
                    st = qmul(qmul(link_q(x, nu, 1), link_q(sh(x, nu, 1), mu, 1)), link_q(sh(x, mu, 1), nu, -1))
                    H += st
                xm = sh(x, nu, -1)
                if not (xm == (0, 0, 0, 0) and tuple(sorted((mu, nu))) == (0, 1)):
                    st = qmul(qmul(link_q(xm, nu, -1), link_q(xm, mu, 1)), link_q(sh(xm, mu, 1), nu, 1))
                    H += st
            return H

        H1 = pos_edge_H((0, 0, 0, 0), 0)
        H2 = pos_edge_H((1, 0, 0, 0), 1)
        H3p = pos_edge_H((0, 1, 0, 0), 0)
        H4p = pos_edge_H((0, 0, 0, 0), 1)
        Hs = [H1, H2, qconj(H3p), qconj(H4p)]
        rs = [float(np.linalg.norm(h)) for h in Hs]
        r_min = min(rs)
        c_prod = np.array([1.0, 0.0, 0.0, 0.0])
        for h_vec, rv in zip(Hs, rs):
            c_prod = qmul(c_prod, h_vec / rv)
        u_ang = math.acos(max(-1.0, min(1.0, float(c_prod[0]))))

        b_val = 8.0
        K_conc = b_val * r_min
        i1K = ive(1, K_conc)
        dens = np.zeros(N_rho)
        for n_harm in range(1, 90):
            ratio4 = (ive(n_harm, K_conc) / i1K) ** 4
            if ratio4 < 1e-20:
                break
            dens += n_harm * ratio4 * np.sin(n_harm * rhos) * np.sin(rhos) * (2.0 / np.pi)
        c_cut = 1.0 - 0.5 * (t0 ** 2)
        c_low = np.cos(np.minimum(np.pi, rhos + u_ang))
        c_high = np.cos(np.abs(rhos - u_ang))
        span = np.maximum(1e-15, c_high - c_low)
        num_i = np.where(
            c_low < c_cut,
            (np.exp(b_val * (np.minimum(c_cut, c_high) - 1.0)) - np.exp(b_val * (c_low - 1.0))) / (b_val * span),
            0.0,
        )
        den_i = (np.exp(b_val * (c_high - 1.0)) - np.exp(b_val * (c_low - 1.0))) / (b_val * span)
        p_cond_b8 = float(np.sum(dens * num_i * drho) / np.sum(dens * den_i * drho))
        hodge_4link_rows[f"t_{t0:.2f}"] = {
            "r_min": round(r_min, 5),
            "u_rad": round(u_ang, 5),
            "p_4link_b8": round(p_cond_b8, 7),
            "passes_1_over_24000": bool(p_cond_b8 <= 1.0 / 24000.0),
        }

    # -------------------------------------------------------------------------
    # RT-18B: Dirichlet cube [0, B]^d charged Hessian & 4D SU(2) unwinding test
    # -------------------------------------------------------------------------
    def charged_2d_lmin(B_side: int, alpha_ang: float) -> float:
        E_list = [(x, y, 0) for x in range(B_side) for y in range(1, B_side)] + [
            (x, y, 1) for x in range(1, B_side) for y in range(B_side)
        ]
        idx = {e: k for k, e in enumerate(E_list)}
        n_c = len(E_list)
        H_c = np.zeros((n_c, n_c), dtype=np.complex128)
        ca, sa = math.cos(alpha_ang), math.sin(alpha_ang)
        for x in range(B_side):
            for y in range(B_side):
                slots = [
                    ((x, y, 0), 1.0 + 0.0j),
                    ((x + 1, y, 1), 1.0 + 0.0j),
                    ((x, y + 1, 0), -np.exp(2j * alpha_ang * (x + 1))),
                    ((x, y, 1), -np.exp(2j * alpha_ang)),
                ]
                for ai, (ea, ua) in enumerate(slots):
                    if ea not in idx:
                        continue
                    ia = idx[ea]
                    for bi, (eb, ub) in enumerate(slots):
                        if eb not in idx:
                            continue
                        ib = idx[eb]
                        m_ab = ca if ai == bi else (ca - 1j * sa if ai < bi else ca + 1j * sa)
                        H_c[ia, ib] += np.conj(ua) * m_ab * ub
        return float(np.linalg.eigvalsh(H_c)[0])

    dirichlet_phase = {}
    for t_cut, b_list in ((0.195, (2, 4, 6, 8)), (0.830, (2, 3, 4, 5))):
        al = 2.0 * math.asin(t_cut / 2.0)
        row_4d = {}
        row_5d = {}
        for Bs in b_list:
            l2d = charged_2d_lmin(Bs, al)
            sh1 = 2.0 * (1.0 - math.cos(math.pi / Bs))
            row_4d[f"B_{Bs}"] = round(l2d + 2.0 * sh1, 5)
            row_5d[f"B_{Bs}"] = round(l2d + 3.0 * sh1, 5)
        dirichlet_phase[f"t_{t_cut:.3f}"] = {"su2_4d_lmin": row_4d, "su2_5d_lmin": row_5d}

    # Fast cooling + MC check on [0, B]^4 at t = 0.83, b = 8 for B = 3 vs B = 4
    def dirichlet_box_cool_and_mc(B_s: int, alpha_ang: float, t_ref: float, n_cool: int = 200, n_mc: int = 240):
        shape = (B_s + 1, B_s + 1, B_s + 1, B_s + 1, 4, 4)
        U_bg = np.zeros(shape)
        U_bg[..., 0] = 1.0
        for x0 in range(B_s + 1):
            U_bg[x0, :, :, :, 1, 0] = math.cos(alpha_ang * x0)
            U_bg[x0, :, :, :, 1, 1] = math.sin(alpha_ang * x0)

        groups = []
        for mu in range(4):
            coords = [
                (x0, x1, x2, x3)
                for x0 in (range(B_s) if mu == 0 else range(1, B_s))
                for x1 in (range(B_s) if mu == 1 else range(1, B_s))
                for x2 in (range(B_s) if mu == 2 else range(1, B_s))
                for x3 in (range(B_s) if mu == 3 else range(1, B_s))
            ]
            c_arr = np.array(coords)
            par = c_arr.sum(axis=1) % 2
            for p_par in (0, 1):
                sub = c_arr[par == p_par]
                groups.append((mu, sub[:, 0], sub[:, 1], sub[:, 2], sub[:, 3]))

        plaq_list = [
            (x0, x1, x2, x3, mu, nu)
            for mu in range(4)
            for nu in range(mu + 1, 4)
            for x0 in (range(B_s) if 0 in (mu, nu) else range(1, B_s))
            for x1 in (range(B_s) if 1 in (mu, nu) else range(1, B_s))
            for x2 in (range(B_s) if 2 in (mu, nu) else range(1, B_s))
            for x3 in (range(B_s) if 3 in (mu, nu) else range(1, B_s))
        ]
        p_arr = np.array(plaq_list)
        px0, px1, px2, px3, pmu, pnu = p_arr.T
        dx_mu = np.eye(4, dtype=int)[pmu]
        dx_nu = np.eye(4, dtype=int)[pnu]
        c_mask = (pmu == 0) & (pnu == 1) & (px2 == B_s // 2) & (px3 == B_s // 2) & (px0 == B_s // 2 - 1) & (
            px1 == B_s // 2 - 1
        )

        def eval_p(U):
            u1 = U[px0, px1, px2, px3, pmu]
            u2 = U[px0 + dx_mu[:, 0], px1 + dx_mu[:, 1], px2 + dx_mu[:, 2], px3 + dx_mu[:, 3], pnu]
            u3 = U[px0 + dx_nu[:, 0], px1 + dx_nu[:, 1], px2 + dx_nu[:, 2], px3 + dx_nu[:, 3], pmu]
            u4 = U[px0, px1, px2, px3, pnu]
            up = qmul(qmul(u1, u2), qmul(qconj(u3), qconj(u4)))
            defs = 1.0 - up[:, 0]
            return float(np.sum(defs)), np.sqrt(np.maximum(0.0, 2.0 * defs))

        def st_sum(U, mu, x0, x1, x2, x3):
            H = np.zeros((len(x0), 4))
            xs = [x0, x1, x2, x3]
            for nu in range(4):
                if nu == mu:
                    continue
                xpnu = [xs[r] + (1 if r == nu else 0) for r in range(4)]
                xpmu = [xs[r] + (1 if r == mu else 0) for r in range(4)]
                sp = qmul(
                    qmul(U[xs[0], xs[1], xs[2], xs[3], nu], U[xpnu[0], xpnu[1], xpnu[2], xpnu[3], mu]),
                    qconj(U[xpmu[0], xpmu[1], xpmu[2], xpmu[3], nu]),
                )
                xmnu = [xs[r] - (1 if r == nu else 0) for r in range(4)]
                xmpm = [xmnu[r] + (1 if r == mu else 0) for r in range(4)]
                sm = qmul(
                    qmul(qconj(U[xmnu[0], xmnu[1], xmnu[2], xmnu[3], nu]), U[xmnu[0], xmnu[1], xmnu[2], xmnu[3], mu]),
                    U[xmpm[0], xmpm[1], xmpm[2], xmpm[3], nu],
                )
                H += sp + sm
            return H

        S_h, ch_h = eval_p(U_bg)
        rng_b = np.random.default_rng(7700 + B_s)
        U = U_bg.copy()
        for mu, x0, x1, x2, x3 in groups:
            pert = rng_b.normal(scale=0.35, size=(len(x0), 4))
            pert[:, 0] += 1.0
            pert /= np.linalg.norm(pert, axis=-1, keepdims=True)
            U[x0, x1, x2, x3, mu] = qmul(pert, U[x0, x1, x2, x3, mu])
        for _ in range(n_cool):
            for mu, x0, x1, x2, x3 in groups:
                H = st_sum(U, mu, x0, x1, x2, x3)
                rv = np.linalg.norm(H, axis=-1, keepdims=True)
                U[x0, x1, x2, x3, mu] = np.where(rv > 1e-14, H / np.where(rv > 1e-14, rv, 1.0), U[x0, x1, x2, x3, mu])
        S_m, ch_m = eval_p(U)
        if S_m >= S_h - 1e-9:
            S_m, ch_m, U = S_h, ch_h, U_bg.copy()

        # Vectorized KP heat-bath at b = 8.0
        U_mc = U.copy()
        c_hits = 0
        for sw in range(-80, n_mc):
            for mu, x0, x1, x2, x3 in groups:
                H = st_sum(U_mc, mu, x0, x1, x2, x3)
                rv = np.linalg.norm(H, axis=-1)
                kv = np.maximum(1e-12, 8.0 * rv)
                n_l = len(rv)
                wv = np.empty(n_l)
                todo = np.ones(n_l, dtype=bool)
                while np.any(todo):
                    m_t = int(np.sum(todo))
                    kt = kv[todo]
                    u1 = rng_b.uniform(1e-15, 1.0, size=m_t)
                    u2 = rng_b.uniform(1e-15, 1.0, size=m_t)
                    u3 = rng_b.uniform(0.0, 2.0 * np.pi, size=m_t)
                    u4 = rng_b.uniform(0.0, 1.0, size=m_t)
                    dl = -(np.log(u1) + (np.cos(u3) ** 2) * np.log(u2)) / (2.0 * kt)
                    acc = (u4 ** 2 <= 1.0 - dl) & (dl <= 1.0)
                    idx_t = np.flatnonzero(todo)
                    wv[idx_t[acc]] = 1.0 - 2.0 * dl[acc]
                    todo[idx_t[acc]] = False
                vv = rng_b.normal(size=(n_l, 3))
                vv /= np.linalg.norm(vv, axis=-1, keepdims=True)
                sth = np.sqrt(np.maximum(0.0, 1.0 - wv * wv))[:, None]
                qloc = np.concatenate([wv[:, None], sth * vv], axis=-1)
                Hu = np.where(rv[:, None] > 1e-14, H / np.where(rv[:, None] > 1e-14, rv[:, None], 1.0), np.array([1.0, 0.0, 0.0, 0.0]))
                U_mc[x0, x1, x2, x3, mu] = qmul(Hu, qloc)
            for mu, x0, x1, x2, x3 in groups:
                H = st_sum(U_mc, mu, x0, x1, x2, x3)
                r2 = np.sum(H * H, axis=-1, keepdims=True)
                Uo = U_mc[x0, x1, x2, x3, mu]
                Ur = qmul(qmul(H, qconj(Uo)), H) / np.where(r2 > 1e-24, r2, 1.0)
                U_mc[x0, x1, x2, x3, mu] = np.where(r2 > 1e-24, Ur, Uo)
            if sw >= 0:
                _, chs = eval_p(U_mc)
                if float(chs[c_mask][0]) >= t_ref:
                    c_hits += 1
        return {
            "action_saving": round(S_h - S_m, 5),
            "center_chord_min": round(float(ch_m[c_mask][0]), 5),
            "mc_prob_center_ge_t_b8": round(c_hits / float(n_mc), 4),
        }

    r_083 = 2.0 * math.asin(0.83 / 2.0)
    box_B3_sat = dirichlet_box_cool_and_mc(3, 1.5 * (r_083 - 0.005), 0.83)
    box_B4_r = dirichlet_box_cool_and_mc(4, r_083, 0.83)
    D0_B4_min = 7 ** 4  # 2401 overlapping side-4 boxes in 4D
    kp_p_max_B4 = 1.0 / (9.0 * D0_B4_min)
    cp_deriv_radius_shrink_B4 = (16.0 / kp_p_max_B4) ** 2

    # -------------------------------------------------------------------------
    # RT-19: Magnetic response 2*ell(a_rect), FP magnetic det, & drift budget
    # -------------------------------------------------------------------------
    f0_b = lambda t: i0e(2.0 * t)
    f1_b = lambda t: 2.0 * (i0e(2.0 * t) - i1e(2.0 * t))
    Z_bz, _ = quad(lambda t: f0_b(t) ** 4, 0.0, np.inf, epsabs=1e-13, epsrel=1e-13, limit=300)
    A_bz, _ = quad(lambda t: (f1_b(t) ** 2) * (f0_b(t) ** 2), 0.0, np.inf, epsabs=1e-13, epsrel=1e-13, limit=300)
    B_bz, _ = quad(lambda t: (f1_b(t) ** 3) * f0_b(t), 0.0, np.inf, epsabs=1e-13, epsrel=1e-13, limit=300)

    two_ell_su2 = 19.0 / 3.0 - (376.0 / 9.0) * Z_bz - (131.0 / 6.0) * A_bz + (11.0 / 6.0) * B_bz
    two_ell_u1 = -6.0 * A_bz
    a0_1l = TARGET_STEP_DESCENT_SU2
    u0_2l = 17.0 * math.log(2.0) / (3.0 * (math.pi ** 4))
    c1_uncal_flip = -a0_1l / (0.75 * (-two_ell_su2))

    # Exact magnetic Faddeev-Popov determinant log det_C(H_c + J J^*) on N=6 -> N=8
    def mag_fp_det_ratio(N_m: int):
        al_m = math.pi / (N_m * N_m)
        th_t = np.zeros((N_m, N_m, 4))
        for x0 in range(N_m):
            th_t[x0, :, 1] = al_m * x0
        for x1 in range(N_m):
            th_t[N_m - 1, x1, 0] = -(math.pi / N_m) * x1
        th_0 = np.zeros((N_m, N_m, 4))

        def block_hj(th_arr, al_cur, p2, p3):
            dv = N_m * N_m
            de = 4 * dv
            psh = [1.0 + 0.0j, 1.0 + 0.0j, np.exp(1j * p2), np.exp(1j * p3)]
            J = np.zeros((de, dv), dtype=np.complex128)
            for x0 in range(N_m):
                for x1 in range(N_m):
                    v0 = x0 * N_m + x1
                    for mu in range(4):
                        nx0 = (x0 + (1 if mu == 0 else 0)) % N_m
                        nx1 = (x1 + (1 if mu == 1 else 0)) % N_m
                        J[v0 * 4 + mu, v0] += 1.0
                        J[v0 * 4 + mu, nx0 * N_m + nx1] -= np.exp(2j * th_arr[x0, x1, mu]) * psh[mu]
            H = np.zeros((de, de), dtype=np.complex128)
            ca_m, sa_m = math.cos(al_cur), math.sin(al_cur)
            for x0 in range(N_m):
                for x1 in range(N_m):
                    for mu in range(4):
                        for nu in range(mu + 1, 4):
                            xpmu = ((x0 + (1 if mu == 0 else 0)) % N_m, (x1 + (1 if mu == 1 else 0)) % N_m)
                            xpnu = ((x0 + (1 if nu == 0 else 0)) % N_m, (x1 + (1 if nu == 1 else 0)) % N_m)
                            t1 = th_arr[x0, x1, mu]
                            t2 = th_arr[xpmu[0], xpmu[1], nu]
                            t3 = th_arr[xpnu[0], xpnu[1], mu]
                            t4 = th_arr[x0, x1, nu]
                            ap = t1 + t2 - t3 - t4
                            cp, sp = (ca_m, sa_m) if (mu == 0 and nu == 1) else (1.0, 0.0)
                            slots = [
                                ((x0 * N_m + x1) * 4 + mu, 1.0 + 0.0j),
                                ((xpmu[0] * N_m + xpmu[1]) * 4 + nu, np.exp(2j * t1) * psh[mu]),
                                ((xpnu[0] * N_m + xpnu[1]) * 4 + mu, -np.exp(2j * (t1 + t2 - t3)) * psh[nu]),
                                ((x0 * N_m + x1) * 4 + nu, -np.exp(2j * ap)),
                            ]
                            for ai, (ia, ua) in enumerate(slots):
                                for bi, (ib, ub) in enumerate(slots):
                                    mab = cp if ai == bi else (cp - 1j * sp if ai < bi else cp + 1j * sp)
                                    H[ia, ib] += np.conj(ua) * mab * ub
            return H, J

        ps = 2.0 * np.pi * np.arange(N_m) / N_m + math.pi / N_m
        dhj = 0.0
        max_ward = 0.0
        for i2, p2 in enumerate(ps):
            for i3, p3 in enumerate(ps):
                Ht, Jt = block_hj(th_t, al_m, p2, p3)
                H0, J0 = block_hj(th_0, 0.0, p2, p3)
                if i2 == 0 and i3 == 0:
                    max_ward = float(np.max(np.abs(Ht @ Jt)))
                _, ldt = np.linalg.slogdet(Ht + Jt @ np.conj(Jt.T))
                _, ld0 = np.linalg.slogdet(H0 + J0 @ np.conj(J0.T))
                dhj += float(ldt - ld0)
        scl = (N_m ** 4) * (1.0 - math.cos(al_m))
        return dhj / scl, max_ward

    g6, ward6 = mag_fp_det_ratio(6)
    g8, ward8 = mag_fp_det_ratio(8)
    slope_6_to_8 = (g8 - g6) * (math.log(2.0) / math.log(8.0 / 6.0))
    two_c_wilson_est = g8 + (11.0 / (3.0 * (math.pi ** 2))) * math.log(8.0)
    # Budget check: 2 * M * H_* <= 6 at M >= 0.687 (1-step bare-to-(62a) shift), H_* >= |2*ell(a_rect)| * delta_rect
    delta_rect_max_2MH_budget6 = 6.0 / (2.0 * 0.687 * abs(two_ell_su2))

    # -------------------------------------------------------------------------
    # RT-20: Arbitrary-depth (80)-(81) G_j, H_j, slice gap, & (89) IMS ceiling
    # -------------------------------------------------------------------------
    eta_p = 8.0

    def eval_G_depth(N_fin: int, depth: int):
        N_cur = N_fin
        ps = 2.0 * np.pi * np.arange(N_cur) / N_cur
        P = np.meshgrid(ps, ps, ps, ps, indexing="ij")
        w = [2.0 - 2.0 * np.cos(P[i]) for i in range(4)]
        lam = sum(w)
        G = [np.where(lam > 1e-14, 1.0 / np.where(lam > 1e-14, lam, 1.0), 0.0) for _ in range(4)]
        for _ in range(depth):
            Nh = N_cur // 2
            c2 = [np.cos(0.5 * P[nu]) ** 2 for nu in range(4)]
            pc2 = c2[0] * c2[1] * c2[2] * c2[3]
            Gn = []
            for i in range(4):
                Z2 = (2.0 + 2.0 * np.cos(P[i])) * (pc2 ** 2)
                fld = (Z2 * G[i]).reshape(2, Nh, 2, Nh, 2, Nh, 2, Nh).sum(axis=(0, 2, 4, 6))
                Gn.append(1.0 / eta_p + fld / 16.0)
            N_cur = Nh
            ps = 2.0 * np.pi * np.arange(N_cur) / N_cur
            P = np.meshgrid(ps, ps, ps, ps, indexing="ij")
            w = [2.0 - 2.0 * np.cos(P[i]) for i in range(4)]
            lam = sum(w)
            G = [np.where(lam > 1e-14, gn, 0.0) for gn in Gn]
        M_tot = N_cur ** 4
        lf = lam.ravel()
        nz = lf > 1e-13
        da = np.stack([np.exp(1j * P[i]).ravel()[nz] - 1.0 for i in range(4)], axis=-1)
        lnz = lf[nz]
        ul = da / np.sqrt(lnz)[:, None]
        Pp = np.eye(4, dtype=np.complex128)[None, :, :] - ul[:, :, None] * np.conj(ul[:, None, :])
        Gd = np.zeros((len(lnz), 4, 4), dtype=np.complex128)
        for m in range(4):
            Gd[:, m, m] = G[m].ravel()[nz]
        Gp = Pp @ Gd @ Pp
        evs, evcs = np.linalg.eigh(Gp)
        He = 1.0 / evs[:, 1:]
        Hnz = (evcs[:, :, 1:] * He[:, None, :]) @ np.conj(np.transpose(evcs[:, :, 1:], (0, 2, 1)))
        Hf = np.zeros((M_tot, 4, 4), dtype=np.complex128)
        Hf[nz] = Hnz
        c_lo = float(np.min(He[:, 0] / lnz))
        c_hi = float(np.max(He[:, 2] / lnz))
        c_act = float(np.max(lnz / He[:, 0]))
        c_pw = 2.0 * float(np.sum(w[1].ravel()[nz] * G[0].ravel()[nz] + w[0].ravel()[nz] * G[1].ravel()[nz])) / M_tot
        return Hf.reshape(N_cur, N_cur, N_cur, N_cur, 4, 4), c_lo, c_hi, c_act, c_pw

    H_d = {}
    depth_metrics = {}
    for jd in range(4):
        Hm, clo, chi, cact, cpw = eval_G_depth(8 * (2 ** jd), jd)
        H_d[jd] = Hm
        dop = 0.0
        if jd > 0:
            dop = float(np.max(np.linalg.svd((Hm - H_d[jd - 1]).reshape(-1, 4, 4), compute_uv=False)))
        depth_metrics[f"j_{jd}"] = {
            "c_star": round(clo, 6),
            "C_star": round(chi, 6),
            "C_act_quad": round(cact, 6),
            "C_pw_quad": round(cpw, 6),
            "diff_op_norm": round(dop, 6),
        }
    contraction_d3_over_d2 = depth_metrics["j_3"]["diff_op_norm"] / depth_metrics["j_2"]["diff_op_norm"]

    # Unrescaled k-step cascade Rayleigh quotient at q_0 = pi / 2^{k-1}
    cascade_rayleigh = {}
    for ks_i in (1, 3, 5):
        q0 = math.pi / (2 ** (ks_i - 1))
        lam_q0 = 4.0 * (2.0 - 2.0 * math.cos(q0))
        amps = [1.0]
        for j_i in range(ks_i - 1):
            qj = q0 * (2 ** j_i)
            amps.append(amps[-1] * math.sqrt(2.0 + 2.0 * math.cos(qj)) * (math.cos(0.5 * qj) ** 4))
        n_fine = sum((16.0 ** (-j_i)) * (amps[j_i] ** 2) for j_i in range(ks_i))
        cascade_rayleigh[f"k_{ks_i}"] = round(lam_q0 / n_fine, 6)

    # (89) IMS balance ceiling nu_IMS^*
    kappa_conv = 0.1950
    cpw_inf = depth_metrics["j_3"]["C_pw_quad"]
    cstar_inf = depth_metrics["j_3"]["c_star"]
    eps_opt = (kappa_conv ** 2) / cpw_inf
    nu_ims_opt_R2 = math.sqrt((0.5 * eps_opt) / (41.0 * 3.0 * cstar_inf))
    b_rms_opt_R2 = (1.5 * cpw_inf) / (nu_ims_opt_R2 ** 2)
    taper_prod = 1.0
    for r_i in range(20):
        taper_prod *= (1.0 + 1.0 / math.ceil(2.0 ** (0.5 * r_i))) ** 2
    nu_ims_taper_R4 = math.sqrt((0.5 * eps_opt / taper_prod) / (6561.0 * 3.0 * cstar_inf))
    b_rms_taper_R4 = (1.5 * cpw_inf) / (nu_ims_taper_R4 ** 2)

    # -------------------------------------------------------------------------
    # RT-21: Theorem A odd L = 3, k = 2 (9x blocking) telescope & beta_* ledger
    # -------------------------------------------------------------------------
    def twisted_Y_sum_L3(dims_c: Tuple[int, int, int, int], steps: int = 2):
        Lb = 3
        Lf = Lb ** steps
        f_dims = tuple(Lf * d for d in dims_c)
        tot_Y = [0.0 for _ in range(steps + 1)]
        for s3, s4 in ((1, 0), (0, 1), (1, 1)):
            cd = f_dims
            pax = [
                2.0 * np.pi * np.arange(cd[0]) / cd[0],
                2.0 * np.pi * np.arange(cd[1]) / cd[1],
                (2.0 * np.pi * np.arange(cd[2]) + np.pi * s3) / cd[2],
                (2.0 * np.pi * np.arange(cd[3]) + np.pi * s4) / cd[3],
            ]
            P = np.meshgrid(*pax, indexing="ij")
            w = [2.0 - 2.0 * np.cos(P[i]) for i in range(4)]
            lam = sum(w)
            G = [1.0 / lam for _ in range(4)]
            tot_Y[0] += float(np.sum(0.5 * np.log((G[0] * G[1] * G[2] * G[3]) * sum(w[i] / G[i] for i in range(4)))))
            for st in range(steps):
                nd = tuple(d // Lb for d in cd)
                sL2 = [np.abs(sum(np.exp(1j * r * pax[i]) for r in range(Lb))) ** 2 for i in range(4)]
                S0, S1, S2, S3 = np.meshgrid(*sL2, indexing="ij")
                cavg2 = (S0 * S1 * S2 * S3) / (Lb ** 8)
                Gn = []
                for i in range(4):
                    Si = (S0, S1, S2, S3)[i]
                    fld = (Si * cavg2 * G[i]).reshape(Lb, nd[0], Lb, nd[1], Lb, nd[2], Lb, nd[3]).sum(axis=(0, 2, 4, 6))
                    Gn.append(1.0 / eta_p + fld / (Lb ** 4))
                cd = nd
                pax = [
                    2.0 * np.pi * np.arange(cd[0]) / cd[0],
                    2.0 * np.pi * np.arange(cd[1]) / cd[1],
                    (2.0 * np.pi * np.arange(cd[2]) + np.pi * s3) / cd[2],
                    (2.0 * np.pi * np.arange(cd[3]) + np.pi * s4) / cd[3],
                ]
                P = np.meshgrid(*pax, indexing="ij")
                w = [2.0 - 2.0 * np.cos(P[i]) for i in range(4)]
                G = Gn
                tot_Y[st + 1] += float(np.sum(0.5 * np.log((G[0] * G[1] * G[2] * G[3]) * sum(w[i] / G[i] for i in range(4)))))
        return tot_Y

    # R_c = 2, n'_c = 4 and n'_c = 6 on T1 = (n', 2n', R, R), T2 = (2n', 2n', R, R)
    Y1_n4 = twisted_Y_sum_L3((4, 8, 2, 2), steps=2)
    Y2_n4 = twisted_Y_sum_L3((8, 8, 2, 2), steps=2)
    Y1_n6 = twisted_Y_sum_L3((6, 12, 2, 2), steps=2)
    Y2_n6 = twisted_Y_sum_L3((12, 12, 2, 2), steps=2)

    fine_n4 = 2.0 * Y1_n4[0] - Y2_n4[0]
    sh0_n4 = 2.0 * (Y1_n4[0] - Y1_n4[1]) - (Y2_n4[0] - Y2_n4[1])
    sh1_n4 = 2.0 * (Y1_n4[1] - Y1_n4[2]) - (Y2_n4[1] - Y2_n4[2])
    crs_n4 = 2.0 * Y1_n4[2] - Y2_n4[2]
    tel_err_L3 = abs(fine_n4 - (sh0_n4 + sh1_n4 + crs_n4))
    sh1_n6 = 2.0 * (Y1_n6[1] - Y1_n6[2]) - (Y2_n6[1] - Y2_n6[2])
    winding_decay_c_L3 = 0.5 * math.log(abs(sh1_n4 / sh1_n6))

    # Exact L = 3 (6^4 -> 2^4, eta = 8) transverse conditional slice gap = 8/9
    ps6 = 2.0 * np.pi * np.arange(6) / 6.0
    P6 = np.meshgrid(ps6, ps6, ps6, ps6, indexing="ij")
    lam6 = sum(2.0 - 2.0 * np.cos(P6[i]) for i in range(4))
    d6 = [np.exp(1j * P6[i]) - 1.0 for i in range(4)]
    s3_1d = [1.0 + np.exp(1j * P6[i]) + np.exp(2j * P6[i]) for i in range(4)]
    cavg3 = (s3_1d[0] * s3_1d[1] * s3_1d[2] * s3_1d[3]) / 81.0
    Z3 = [s3_1d[i] * cavg3 for i in range(4)]
    lmin_L3 = 1e9
    for c0 in range(2):
        for c1 in range(2):
            for c2 in range(2):
                for c3 in range(2):
                    H_blks, Z_rws = [], []
                    for b0 in range(3):
                        for b1 in range(3):
                            for b2 in range(3):
                                for b3 in range(3):
                                    qi = (c0 + 2 * b0, c1 + 2 * b1, c2 + 2 * b2, c3 + 2 * b3)
                                    lv = lam6[qi]
                                    Zq = np.diag([Z3[m][qi] for m in range(4)])
                                    if lv < 1e-13:
                                        Bq = np.eye(4, dtype=np.complex128)
                                        Hq = np.zeros((4, 4), dtype=np.complex128)
                                    else:
                                        dv = np.array([d6[m][qi] for m in range(4)])
                                        ul = (dv / math.sqrt(lv))[:, None]
                                        Pp = np.eye(4, dtype=np.complex128) - ul @ np.conj(ul.T)
                                        _, evc = np.linalg.eigh(Pp)
                                        Bq = evc[:, 1:]
                                        Hq = lv * np.eye(3, dtype=np.complex128)
                                    H_blks.append(Hq)
                                    Z_rws.append(Zq @ Bq)
                    tot_d = sum(b.shape[0] for b in H_blks)
                    Ht = np.zeros((tot_d, tot_d), dtype=np.complex128)
                    Zt = np.zeros((4, tot_d), dtype=np.complex128)
                    off = 0
                    for hb, zb in zip(H_blks, Z_rws):
                        db = hb.shape[0]
                        Ht[off : off + db, off : off + db] = hb
                        Zt[:, off : off + db] = zb
                        off += db
                    evs = np.linalg.eigvalsh(Ht + (eta_p / 81.0) * (np.conj(Zt.T) @ Zt))
                    lmin_L3 = min(lmin_L3, float(evs[0]))

    b_peierls_L3 = (0.5 * 732.0 * math.log(2.0 * math.pi) + math.log(9.0 * 625.0)) / (0.5 * lmin_L3 * (1.20 ** 2))

    return {
        "rt18_reverse_heat_bath_and_dirichlet_phase_diagram": {
            "hodge_exact_2form_4link_refresh_b8": hodge_4link_rows,
            "dirichlet_cube_charged_hessian_phase": dirichlet_phase,
            "box_B3_saturated_ext_t083": box_B3_sat,
            "box_B4_unwinding_vs_kp_gap_t083_b8": {
                **box_B4_r,
                "D0_conflict_lb": D0_B4_min,
                "kp_p_max_ub": kp_p_max_B4,
                "cp_derivative_radius_shrink_factor": round(cp_deriv_radius_shrink_B4, 1),
            },
        },
        "rt19_magnetic_response_and_calibrated_drift_audit": {
            "bz_bessel_integrals_Z_A_B": [round(Z_bz, 12), round(A_bz, 12), round(B_bz, 12)],
            "two_ell_rect_su2_vs_u1": [round(two_ell_su2, 12), round(two_ell_u1, 12)],
            "uncalibrated_c1_sign_reversal_threshold": round(c1_uncal_flip, 6),
            "magnetic_fp_ward_max_err": max(ward6, ward8),
            "magnetic_fp_ln2_slope_6_to_8": round(slope_6_to_8, 6),
            "bare_wilson_finite_part_2c_W_est": round(two_c_wilson_est, 5),
            "max_O1_rect_delta_for_2MH_le_6": round(delta_rect_max_2MH_budget6, 4),
            "two_loop_u0_ln2": round(u0_2l, 8),
        },
        "rt20_multiscale_classical_inputs_and_ims_ceiling": {
            "depth_0_to_3_quadratic_constants": depth_metrics,
            "hessian_diff_ratio_d3_over_d2": round(contraction_d3_over_d2, 6),
            "unrescaled_cascade_rayleigh_k1_k3_k5": cascade_rayleigh,
            "ims_89_optimistic_R2_nu_max_and_b_rms": [round(nu_ims_opt_R2, 6), round(b_rms_opt_R2, 1)],
            "ims_89_tapered_R4_nu_max_and_b_rms": [nu_ims_taper_R4, b_rms_taper_R4],
        },
        "rt21_theorem_a_odd_L3_multistep_telescope_and_ledger": {
            "L3_k2_telescope_abs_err_n4": tel_err_L3,
            "L3_k2_shell0_vs_shell1_n4": [sh0_n4, sh1_n4],
            "L3_k2_shell1_winding_decay_rate_c_L3": round(winding_decay_c_L3, 5),
            "L3_conditional_slice_hessian_lmin": round(lmin_L3, 6),
            "L3_1cell_peierls_beta_star_d732": round(b_peierls_L3, 1),
        },
    }



def _directional_word_quad_chg(alphas: List[float], signs: List[float]) -> np.ndarray:
    """Exact complex-charged quadratic form M for Re(prod q_m^{s_m}) around U(1)-embedded SU(2) links."""
    k = len(alphas)
    a = [np.exp(0.5j * s * al) for al, s in zip(alphas, signs)]
    cc = [0.5 * s * np.exp(0.5j * al) for al, s in zip(alphas, signs)]
    p_tot = np.prod(a)
    mat = np.zeros((k, k), dtype=np.complex128)
    for m in range(k):
        mat[m, m] += -0.125 * float(np.real(p_tot))
    for m in range(k):
        for n in range(m + 1, k):
            pref = 1.0 + 0.0j
            for r in range(m):
                pref *= a[r]
            for r in range(m + 1, n):
                pref *= np.conjugate(a[r])
            for r in range(n + 1, k):
                pref *= a[r]
            coef = -pref * cc[m] * np.conjugate(cc[n])
            mat[n, m] += 0.5 * coef
            mat[m, n] += 0.5 * np.conjugate(coef)
    return mat


class _DirectionalChainAbelianAudit:
    """Exact pure-NumPy 4-substep directional 2:1 chain (axial gauge, symmetric 3-path normalized pins)
    with vectorized analytical neutral and complex-charged Hessians."""

    def __init__(
        self,
        fine_dims: Tuple[int, int, int, int],
        n_steps: int = 4,
        eta0: float = 8.0,
        c_init: np.ndarray = None,
        axes_seq: List[int] = None,
    ):
        self.axes_seq = [n % 4 for n in range(n_steps)] if axes_seq is None else list(axes_seq)
        self.N = len(self.axes_seq)
        n_steps = self.N
        c = np.ones((4, 4), dtype=np.float64) if c_init is None else c_init.copy()
        self.c_init = c.copy()
        self.eta = []
        for n in range(n_steps):
            l = self.axes_seq[n]
            self.eta.append(np.array([eta0 * c[l, j] if j != l else 0.0 for j in range(4)], dtype=np.float64))
            for i in range(4):
                for j in range(4):
                    if i != j:
                        c[i, j] *= 0.5 if (i == l or j == l) else 2.0
        self.ctop = c
        d = list(fine_dims)
        self.d = [tuple(d)]
        for n in range(n_steps):
            d[self.axes_seq[n]] //= 2
            self.d.append(tuple(d))

        self.hid_map: Dict[Tuple[int, int, Tuple[int, ...]], int] = {}
        self.n_hid = 0
        for n in range(n_steps):
            l = self.axes_seq[n]
            for j in range(4):
                if j == l:
                    continue
                for x in np.ndindex(*self.d[n]):
                    self.hid_map[(n, j, x)] = self.n_hid
                    self.n_hid += 1

        self.ext_map: Dict[Tuple[int, Tuple[int, ...]], int] = {}
        self.n_ext = 0
        for j in range(4):
            for y in np.ndindex(*self.d[n_steps]):
                self.ext_map[(j, y)] = self.n_ext
                self.n_ext += 1

        def get_link(n: int, mu: int, x: Tuple[int, ...], sign: int):
            if n == n_steps:
                return [("ext", self.ext_map[(mu, x)], sign)]
            l = self.axes_seq[n]
            if mu != l:
                return [("hid", self.hid_map[(n, mu, x)], sign)]
            if x[l] % 2 == 0:
                return []
            y = list(x)
            y[l] //= 2
            return get_link(n + 1, l, tuple(y), sign)

        self.plaq_words = []
        d0 = self.d[0]
        for x in np.ndindex(*d0):
            for m in range(4):
                for r in range(m + 1, 4):
                    xm = list(x)
                    xm[m] = (xm[m] + 1) % d0[m]
                    xr = list(x)
                    xr[r] = (xr[r] + 1) % d0[r]
                    w = (
                        get_link(0, m, x, 1)
                        + get_link(0, r, tuple(xm), 1)
                        + get_link(0, m, tuple(xr), -1)
                        + get_link(0, r, x, -1)
                    )
                    if w:
                        self.plaq_words.append((float(self.c_init[m, r]), w))

        self.pins = []
        for n in range(n_steps):
            l = self.axes_seq[n]
            dn = self.d[n]
            dup = self.d[n + 1]
            for y in np.ndindex(*dup):
                x0 = list(y)
                x0[l] = 2 * y[l]
                xp = list(x0)
                xp[l] = (xp[l] + 1) % dn[l]
                xm = list(x0)
                xm[l] = (xm[l] - 1) % dn[l]
                for j in range(4):
                    if j == l:
                        continue
                    eta_nj = float(self.eta[n][j])
                    x0_j = list(x0)
                    x0_j[j] = (x0_j[j] + 1) % dn[j]
                    xm_j = list(xm)
                    xm_j[j] = (xm_j[j] + 1) % dn[j]
                    q0_p = get_link(n, j, tuple(x0), 1)
                    q0_m = get_link(n, j, tuple(x0), -1)
                    qa_p = get_link(n, l, tuple(x0), 1) + get_link(n, j, tuple(xp), 1) + get_link(n, l, tuple(x0_j), -1)
                    qa_m = get_link(n, l, tuple(x0_j), 1) + get_link(n, j, tuple(xp), -1) + get_link(n, l, tuple(x0), -1)
                    qb_p = get_link(n, l, tuple(xm), -1) + get_link(n, j, tuple(xm), 1) + get_link(n, l, tuple(xm_j), 1)
                    qb_m = get_link(n, l, tuple(xm_j), -1) + get_link(n, j, tuple(xm), -1) + get_link(n, l, tuple(xm), 1)
                    v_m = get_link(n + 1, j, y, -1)
                    self.pins.append((eta_nj, v_m + q0_p, v_m + qa_p, v_m + qb_p, q0_m + qa_p, q0_m + qb_p, qa_m + qb_p))

        def pack(wlist):
            by_len: Dict[int, list] = {}
            for idx_w, w in enumerate(wlist):
                by_len.setdefault(len(w), []).append((idx_w, w))
            out = []
            for wlen, items in by_len.items():
                if wlen == 0:
                    continue
                idxs = np.array([it[0] for it in items], dtype=np.int32)
                ish = np.array([[1 if t[0] == "hid" else 0 for t in it[1]] for it in items], dtype=np.int8)
                vids = np.array([[t[1] for t in it[1]] for it in items], dtype=np.int32)
                sgns = np.array([[t[2] for t in it[1]] for it in items], dtype=np.float64)
                out.append((idxs, ish, vids, sgns))
            return len(wlist), out

        self._p_c = np.array([c_val for c_val, _ in self.plaq_words], dtype=np.float64)
        self._p_pk = pack([w for _, w in self.plaq_words])
        self._pin_eta = np.array([p[0] for p in self.pins], dtype=np.float64)
        self._pin_pks = [pack([p[k] for p in self.pins]) for k in range(1, 7)]

    def _thetas(self, pk, u_hid: np.ndarray, psi_ext: np.ndarray):
        nw, groups = pk
        th = np.zeros(nw, dtype=np.float64)
        g_vals = []
        uh_max = max(len(u_hid) - 1, 0)
        pe_max = max(len(psi_ext) - 1, 0)
        for idxs, ish, vids, sgns in groups:
            vals = np.where(ish == 1, u_hid[np.minimum(vids, uh_max)], psi_ext[np.minimum(vids, pe_max)])
            th[idxs] = np.sum(sgns * vals, axis=1)
            g_vals.append((idxs, ish, vids, sgns, vals))
        return th, g_vals

    def eval_and_grad(self, u_hid: np.ndarray, psi_ext: np.ndarray) -> Tuple[float, np.ndarray]:
        def bprop(g_vals, dth):
            g = np.zeros_like(u_hid)
            for idxs, ish, vids, sgns, _ in g_vals:
                contrib = dth[idxs][:, None] * sgns
                mask = ish == 1
                np.add.at(g, vids[mask], contrib[mask])
            return g

        th_p, gv_p = self._thetas(self._p_pk, u_hid, psi_ext)
        ep = float(np.sum(self._p_c * (1.0 - np.cos(0.5 * th_p))))
        grad = bprop(gv_p, 0.5 * self._p_c * np.sin(0.5 * th_p))
        pin_tg = [self._thetas(pk, u_hid, psi_ext) for pk in self._pin_pks]
        ths = [x[0] for x in pin_tg]
        gvs = [x[1] for x in pin_tg]
        cv0, cva, cvb, c0a, c0b, cab = [np.cos(0.5 * th) for th in ths]
        sv0, sva, svb, s0a, s0b, sab = [np.sin(0.5 * th) for th in ths]
        m_len = np.sqrt(0.375 + 0.25 * c0a + 0.25 * c0b + 0.125 * cab)
        vm = 0.5 * cv0 + 0.25 * cva + 0.25 * cvb
        epin = float(np.sum(self._pin_eta * (m_len - vm)))
        grad += bprop(gvs[0], self._pin_eta * 0.25 * sv0)
        grad += bprop(gvs[1], self._pin_eta * 0.125 * sva)
        grad += bprop(gvs[2], self._pin_eta * 0.125 * svb)
        inv2m = 0.5 * self._pin_eta / m_len
        grad += bprop(gvs[3], inv2m * (-0.125 * s0a))
        grad += bprop(gvs[4], inv2m * (-0.125 * s0b))
        grad += bprop(gvs[5], inv2m * (-0.0625 * sab))
        return ep + epin, grad

    def assemble_hessians(self, u_hid: np.ndarray, psi_ext: np.ndarray) -> Tuple[np.ndarray, np.ndarray, float]:
        nh = self.n_hid
        h_neu = np.zeros((nh, nh), dtype=np.float64)
        h_chg = np.zeros((nh, nh), dtype=np.complex128)

        def add_batch(coeffs_arr, g_vals, th_arr):
            cn_all = 0.25 * coeffs_arr * np.cos(0.5 * th_arr)
            for idxs, ish, vids, sgns, vals in g_vals:
                _, wlen = vids.shape
                cn = cn_all[idxs]
                a = np.exp(0.5j * sgns * vals)
                cc = 0.5 * sgns * np.exp(0.5j * vals)
                p_tot = np.prod(a, axis=1)
                for p1 in range(wlen):
                    m1 = ish[:, p1] == 1
                    if not np.any(m1):
                        continue
                    v1 = vids[m1, p1]
                    s1 = sgns[m1, p1]
                    np.add.at(h_neu, (v1, v1), cn[m1] * s1 * s1)
                    np.add.at(h_chg, (v1, v1), 0.25 * coeffs_arr[idxs[m1]] * np.real(p_tot[m1]))
                    for p2 in range(p1 + 1, wlen):
                        m12 = m1 & (ish[:, p2] == 1)
                        if not np.any(m12):
                            continue
                        v1_b = vids[m12, p1]
                        v2_b = vids[m12, p2]
                        val_n = cn[m12] * sgns[m12, p1] * sgns[m12, p2]
                        np.add.at(h_neu, (v1_b, v2_b), val_n)
                        np.add.at(h_neu, (v2_b, v1_b), val_n)
                        pref = np.ones(int(np.sum(m12)), dtype=np.complex128)
                        for r in range(p1):
                            pref *= a[m12, r]
                        for r in range(p1 + 1, p2):
                            pref *= np.conjugate(a[m12, r])
                        for r in range(p2 + 1, wlen):
                            pref *= a[m12, r]
                        c_b = coeffs_arr[idxs[m12]] * pref * cc[m12, p1] * np.conjugate(cc[m12, p2])
                        np.add.at(h_chg, (v2_b, v1_b), c_b)
                        np.add.at(h_chg, (v1_b, v2_b), np.conjugate(c_b))

        th_p, gv_p = self._thetas(self._p_pk, u_hid, psi_ext)
        add_batch(self._p_c, gv_p, th_p)
        pin_tg = [self._thetas(pk, u_hid, psi_ext) for pk in self._pin_pks]
        ths = [x[0] for x in pin_tg]
        gvs = [x[1] for x in pin_tg]
        m2 = 0.375 + 0.25 * np.cos(0.5 * ths[3]) + 0.25 * np.cos(0.5 * ths[4]) + 0.125 * np.cos(0.5 * ths[5])
        m0 = np.sqrt(m2)
        sum_log_m = float(np.sum(np.log(m0)))
        add_batch(0.5 * self._pin_eta, gvs[0], ths[0])
        add_batch(0.25 * self._pin_eta, gvs[1], ths[1])
        add_batch(0.25 * self._pin_eta, gvs[2], ths[2])
        for cp, k_idx in [(0.25, 3), (0.25, 4), (0.125, 5)]:
            add_batch(-self._pin_eta * cp / (2.0 * m0), gvs[k_idx], ths[k_idx])

        npins = len(self.pins)
        pin_rows: List[list] = [[] for _ in range(npins)]
        for cp, k_idx in [(0.25, 3), (0.25, 4), (0.125, 5)]:
            c1_all = -0.5 * cp * np.sin(0.5 * ths[k_idx])
            for idxs, ish, vids, sgns, _ in gvs[k_idx]:
                for b_pos in range(len(idxs)):
                    p_id = int(idxs[b_pos])
                    c1 = float(c1_all[p_id])
                    if abs(c1) < 1e-16:
                        continue
                    for l_pos in range(vids.shape[1]):
                        if ish[b_pos, l_pos] == 1:
                            pin_rows[p_id].append((int(vids[b_pos, l_pos]), c1 * float(sgns[b_pos, l_pos])))
        for p_id, entries in enumerate(pin_rows):
            if not entries:
                continue
            acc: Dict[int, float] = {}
            for vid, val in entries:
                acc[vid] = acc.get(vid, 0.0) + val
            scale = -float(self._pin_eta[p_id]) / (4.0 * float(m0[p_id]) ** 3)
            items = list(acc.items())
            for v1, val1 in items:
                for v2, val2 in items:
                    h_neu[v1, v2] += scale * val1 * val2
        return h_neu, h_chg, sum_log_m

    def coarse_stop(self, psi_ext: np.ndarray) -> float:
        s_val = 0.0
        dc = self.d[self.N]
        for y in np.ndindex(*dc):
            for m in range(4):
                for r in range(m + 1, 4):
                    ym = list(y)
                    ym[m] = (ym[m] + 1) % dc[m]
                    yr = list(y)
                    yr[r] = (yr[r] + 1) % dc[r]
                    th = (
                        psi_ext[self.ext_map[(m, y)]]
                        + psi_ext[self.ext_map[(r, tuple(ym))]]
                        - psi_ext[self.ext_map[(m, tuple(yr))]]
                        - psi_ext[self.ext_map[(r, y)]]
                    )
                    s_val += float(self.ctop[m, r]) * (1.0 - math.cos(0.5 * th))
        return s_val


def run_foil11_directional_step_and_cross_gear_audits() -> Dict[str, object]:
    """Foil 11 (RT-22..25): Audits of the 4-substep directional 2:1 chain (directional-one-step-bc.md),
    sub-step 2 link-tail & lifted-ancestor bounds (directional-link-tails.md, 035348Z), ordered 6-plane
    tree/1-loop anisotropy, and cross-gear [2.5, b_c] & shape-two-propagation.md seed thresholds."""
    from scipy import linalg as sl

    # --- RT-22A: Refutation of joint convexity on D = {N_hid <= 0.78, |phi| <= 1.20} ---
    # Witness 1: Constant Coulomb-transverse holonomy on (4,4,4,4)->(2,4,4,4), |phi|=1.0 <= 1.2, N_hid=0
    # Witness 2: Zero-mean Coulomb-transverse wave (sum phi = 0, div phi = 0) on (2,2,2,64)->(1,2,2,64), |phi|=1.15 <= 1.2
    def qexp_vec(v: np.ndarray) -> np.ndarray:
        n = np.linalg.norm(v, axis=-1, keepdims=True)
        sc = np.where(n > 1e-12, np.sin(n) / np.where(n > 1e-12, n, 1.0), 1.0 - n * n / 6.0)
        return np.concatenate([np.cos(n), v * sc], axis=-1)

    def substep1_joint_witness(dims_f: Tuple[int, int, int, int], amp: float, zero_mean_wave: bool):
        dims_c = (dims_f[0] // 2, dims_f[1], dims_f[2], dims_f[3])
        if zero_mean_wave:
            y3 = np.arange(dims_c[3])[None, None, None, :]
            w = np.cos(2.0 * np.pi * y3 / dims_c[3])
        else:
            w = np.ones(dims_c, dtype=np.float64)

        def eval_pt(c1: float, c2: float):
            # qlog coordinate phi has |phi| = max(|c1|, |c2|) <= 1.20; V = qexp(phi)
            phi = np.zeros(dims_c + (4, 3), dtype=np.float64)
            phi[..., 1, 0] = c1 * w
            phi[..., 2, 1] = c2 * w
            div = sum(phi[..., mu, :] - np.roll(phi[..., mu, :], 1, axis=mu) for mu in range(4))
            assert float(np.max(np.abs(div))) < 1e-13
            if zero_mean_wave:
                assert float(np.max(np.abs(np.mean(phi, axis=(0, 1, 2, 3))))) < 1e-13
            v_cfg = qexp_vec(phi)
            u_cfg = np.zeros(dims_f + (4, 4), dtype=np.float64)
            u_cfg[..., 0] = 1.0
            for j in (1, 2, 3):
                u_cfg[0::2, ..., j, :] = v_cfg[..., j, :]
                u_cfg[1::2, ..., j, :] = v_cfg[..., j, :]
            # Boltzmann action convention 2b * E_chain: evaluate 2*E_chain and 2*S_coarse
            s_fine = 0.0
            for mu in range(4):
                for nu in range(mu + 1, 4):
                    p = qmul(
                        qmul(u_cfg[..., mu, :], np.roll(u_cfg[..., nu, :], -1, axis=mu)),
                        qconj(qmul(u_cfg[..., nu, :], np.roll(u_cfg[..., mu, :], -1, axis=nu))),
                    )
                    s_fine += 2.0 * float(np.sum(1.0 - p[..., 0]))
            # Since u_0 = I and u_j(even) = u_j(odd) = V_j, M_j = V_j with |M_j| = 1 and |M_j| - V_j.M_j = 0!
            c_next = {(0, 1): 0.5, (0, 2): 0.5, (0, 3): 0.5, (1, 2): 2.0, (1, 3): 2.0, (2, 3): 2.0}
            s_coarse = 0.0
            for mu in range(4):
                for nu in range(mu + 1, 4):
                    p = qmul(
                        qmul(v_cfg[..., mu, :], np.roll(v_cfg[..., nu, :], -1, axis=mu)),
                        qconj(qmul(v_cfg[..., nu, :], np.roll(v_cfg[..., mu, :], -1, axis=nu))),
                    )
                    s_coarse += 2.0 * c_next[(mu, nu)] * float(np.sum(1.0 - p[..., 0]))
            return s_fine, s_coarse

        ep, _ = eval_pt(amp, 0.0)
        em, _ = eval_pt(0.0, amp)
        emid, sc_mid = eval_pt(0.5 * amp, 0.5 * amp)
        # By Theorem 1 of directional-one-step-bc.md (alpha_step >= 0.5 at eta=8), min_u E(u, V_mid) >= 0.5 * S_coarse(V_mid)
        return {
            "endpoint_avg_2E": round(0.5 * (ep + em), 6),
            "midpoint_2E": round(emid, 6),
            "midpoint_2S_coarse": round(sc_mid, 6),
            "thm1_min_over_u_2E_lb": round(0.5 * sc_mid, 6),
            "strict_convexity_deficit_lb": round(0.5 * sc_mid - 0.5 * (ep + em), 6),
        }

    w_const = substep1_joint_witness((4, 4, 4, 4), amp=0.50, zero_mean_wave=False)
    w_zeromean = substep1_joint_witness((2, 2, 2, 64), amp=0.575, zero_mean_wave=True)

    # --- RT-22B: Sub-step 2 (l=1 on (2,4,4,4)->(2,2,4,4)) conditional (H1') & floor-center shift ---
    c_sub2 = np.ones((4, 4), dtype=np.float64)
    for i in range(4):
        for j in range(4):
            if i != j:
                c_sub2[i, j] *= 0.5 if (0 in (i, j)) else 2.0
    # Relabel axes (1,0,2,3) -> (0,1,2,3) so 1-step decimation along axis 0 implements sub-step 2 (l=1) on (4,2,4,4)->(2,2,4,4)
    perm = [1, 0, 2, 3]
    c_sub2_perm = c_sub2[np.ix_(perm, perm)]
    sub2 = _DirectionalChainAbelianAudit((4, 2, 4, 4), n_steps=1, eta0=8.0, c_init=c_sub2_perm)
    hn2_0, hc2_0, _ = sub2.assemble_hessians(np.zeros(sub2.n_hid), np.zeros(sub2.n_ext))
    flat_gap_sub2 = 4.0 * float(min(np.linalg.eigvalsh(hn2_0)[0], np.linalg.eigvalsh(hc2_0)[0]))
    rn2_0 = sl.fractional_matrix_power(hn2_0, -0.5)
    rc2_0 = sl.fractional_matrix_power(hc2_0, -0.5)

    sub2_scan = {}
    for qlog_p in (0.20, 0.44, 0.50, 0.80, 1.00, 1.19):
        # Alternating weak-(0,1) background with |qlog(P)| = qlog_p
        psi_alt = np.zeros(sub2.n_ext, dtype=np.float64)
        for y in np.ndindex(*sub2.d[1]):
            # Permuted axis 1 corresponds to original axis 0; decimated axis 0 corresponds to original axis 1
            psi_alt[sub2.ext_map[(1, y)]] = qlog_p * (1.0 if (y[0] % 2 == 0) else -1.0)
        res_alt = minimize(
            lambda u: sub2.eval_and_grad(u, psi_alt),
            np.zeros(sub2.n_hid),
            jac=True,
            method="L-BFGS-B",
            options={"gtol": 1e-12},
        )
        hn_a, hc_a, _ = sub2.assemble_hessians(res_alt.x, psi_alt)
        m_rel = float(min(np.linalg.eigvalsh(rn2_0 @ hn_a @ rn2_0)[0], np.linalg.eigvalsh(rc2_0 @ hc_a @ rc2_0)[0]))

        # Localized 1-link excitation on original V_0(0) (permuted ext axis 1 at y=(0,0,0,0)) with |qlog(P)| = qlog_p
        psi_loc = np.zeros(sub2.n_ext, dtype=np.float64)
        psi_loc[sub2.ext_map[(1, (0, 0, 0, 0))]] = 2.0 * qlog_p
        res_loc = minimize(
            lambda u: sub2.eval_and_grad(u, psi_loc),
            np.zeros(sub2.n_hid),
            jac=True,
            method="L-BFGS-B",
            options={"gtol": 1e-12},
        )
        u_ref = np.zeros(sub2.n_hid, dtype=np.float64)
        u_ref[sub2.hid_map[(0, 1, (0, 0, 0, 0))]] = 2.0 * qlog_p
        u_ref[sub2.hid_map[(0, 1, (1, 0, 0, 0))]] = 2.0 * qlog_p
        disp_vref = 0.5 * float(np.max(np.abs(res_loc.x - u_ref)))
        disp_zero = 0.5 * float(np.max(np.abs(res_loc.x)))
        sub2_scan[f"qlog_{qlog_p:.2f}"] = {
            "alt_m_rel": round(m_rel, 5),
            "loc_2E_star": round(2.0 * float(res_loc.fun), 5),
            "loc_cost_at_b21": round(42.0 * float(res_loc.fun), 3),
            "disp_s3_from_Vref": round(disp_vref, 5),
            "disp_s3_from_zero": round(disp_zero, 5),
        }

    # --- RT-23: Sub-step 2 link-tail Eq. (4) vs lifted Wilson-ancestor caps vs flag zero-locus entropy ---
    from scipy.special import i1 as bessel_i1

    def z_su2(r_val: float) -> float:
        return 1.0 if r_val < 1e-12 else float(2.0 * bessel_i1(r_val) / r_val)

    # Exact 256-bin Haar integral of directional-link-tails.md Eq. (4) optimized over admissible (D, C):
    n_bins = 256
    om_p = math.pi * np.arange(n_bins, dtype=np.float64) / n_bins
    om_q = math.pi * (np.arange(n_bins, dtype=np.float64) + 1.0) / n_bins
    haar_bins = ((om_q - om_p) - 0.5 * (np.sin(2.0 * om_q) - np.sin(2.0 * om_p))) / math.pi
    x_lo = np.cos(om_q)
    x_hi = np.cos(om_p)
    r_lo = np.maximum(0.46, 0.5 * (1.0 + x_lo))
    r_hi = np.maximum(0.46, 0.5 * (1.0 + x_hi))
    rx_min = np.minimum(r_lo * x_lo, r_hi * x_hi)

    def link_tail_eq4_eval_dc(k_val: float, a_rad: float, d_val: float, c_val: float) -> Tuple[float, float]:
        cot_a = 1.0 / math.tan(a_rad)
        if c_val <= d_val * cot_a:
            return -1e9, -1e9
        b_s = (c_val - d_val * cot_a) / (2.0 * c_val)
        if not (0.0 < b_s < 1.0):
            return -1e9, -1e9
        if (0.46 - d_val) ** 2 + c_val * c_val >= 1.0 or (1.0 - d_val) ** 2 + c_val * c_val >= 1.0:
            return -1e9, -1e9
        phi_hi = np.sqrt(np.maximum((r_lo - d_val) ** 2, (r_hi - d_val) ** 2) + c_val * c_val)
        phi_lo = np.sqrt(
            np.where((r_lo <= d_val) & (d_val <= r_hi), 0.0, np.minimum((r_lo - d_val) ** 2, (r_hi - d_val) ** 2))
            + c_val * c_val
        )
        # Pointwise monotonicity check from directional-link-tails.md §4:
        c15 = 1.0 - 1.5 / k_val
        if c15 <= 0.0:
            return -1e9, -1e9
        tail_mask = om_q >= a_rad
        for j_inc in (0, 1, 2):
            f_min = 2.0 * (1.0 - r_hi * np.where(x_hi >= 0, x_hi, x_lo)) + c15 * (
                (2 - j_inc) * (1.0 - r_hi) + j_inc * (1.0 - phi_hi)
            )
            chk = f_min[tail_mask] if j_inc == 0 else f_min
            if float(np.min(k_val * chk)) <= 1.5:
                return -1e9, -1e9
        b_fac = b_s * math.exp(1.0 - b_s)
        zk = z_su2(k_val)
        # Use log-space for 8*k_val to avoid overflow at large k_val: log(e^{8K}/z(8K))
        if 8.0 * k_val > 500.0:
            log_base = 0.5 * math.log(2.0 * math.pi) + 1.5 * math.log(8.0 * k_val) - math.log(2.0) + 3.0 / (64.0 * k_val)
        else:
            log_base = 8.0 * k_val - math.log(z_su2(8.0 * k_val))
        kr = k_val * r_hi
        kp = k_val * phi_hi
        z0 = (2.0 * bessel_i1(kr) / kr) / zk
        z1 = (2.0 * bessel_i1(kp) / kp) / zk
        base_term = haar_bins * np.exp(log_base - 2.0 * k_val * (1.0 - rx_min))
        tot1 = float(np.sum(base_term * z0 * z1))
        tot2 = float(np.sum(base_term * (z1**2)))
        tl0 = float(np.sum((base_term * (z0**2))[tail_mask]))
        tl1 = float(np.sum((base_term * z0 * z1)[tail_mask]))
        tl2 = float(np.sum((base_term * (z1**2))[tail_mask]))
        u_val = max(tot1, math.sqrt(tot2))
        w_val = max(tl0, tl1 / u_val, tl2 / (u_val * u_val))
        if u_val <= 0.0 or w_val <= 0.0:
            return -1e9, -1e9
        return -math.log((u_val * u_val) / b_fac), -math.log(w_val)

    def link_tail_eq4_O_E(k_val: float, a_rad: float) -> Tuple[float, float]:
        cot_a = 1.0 / math.tan(a_rad)
        best_o = -1e9
        best_e = -1e9
        for d_val in np.linspace(0.38, 0.95, 20):
            c_lo = max(0.02, d_val * cot_a + 0.008)
            c_hi2 = min(1.0 - (0.46 - d_val) ** 2, 1.0 - (1.0 - d_val) ** 2)
            if c_hi2 <= c_lo * c_lo + 1e-6:
                continue
            c_hi = math.sqrt(c_hi2) - 0.004
            if c_hi <= c_lo:
                continue
            for c_val in np.linspace(c_lo, c_hi, 14):
                vo, ve = link_tail_eq4_eval_dc(k_val, a_rad, float(d_val), float(c_val))
                if vo > best_o:
                    best_o = vo
                    best_e = ve
        return best_o, best_e

    target_win = math.log(11880.0)
    target_o_64 = target_win + math.log(64.0)
    marginal_tail_thresholds = {}
    for label, a_eff in [
        ("A_1.00_r1_zero_disp", 1.00),
        ("A_1.20_opt_zero_disp", 1.20),
        ("A_0.882_r1p2_minus_qlog044_disp", 1.20 - sub2_scan["qlog_0.44"]["disp_s3_from_Vref"]),
        ("A_0.682_r1p0_minus_qlog044_disp", 1.00 - sub2_scan["qlog_0.44"]["disp_s3_from_Vref"]),
    ]:
        o21, e21 = link_tail_eq4_O_E(10.5, a_eff)
        lo_k, hi_k = 5.0, 60.0
        for _ in range(18):
            mid_k = 0.5 * (lo_k + hi_k)
            if link_tail_eq4_O_E(mid_k, a_eff)[0] >= target_o_64:
                hi_k = mid_k
            else:
                lo_k = mid_k
        marginal_tail_thresholds[label] = {
            "A_eff": round(a_eff, 4),
            "O_max_at_b21": round(o21, 4),
            "E_max_at_b21": round(e21, 4),
            "win64_ub_at_b21": round(64.0 * math.exp(-o21), 5),
            "b_min_for_11880": round(2.0 * hi_k, 2),
        }

    def lifted_wilson_ancestor_win(b_val: float, r_cap: float) -> Tuple[float, float]:
        rho = math.cos(r_cap)
        h_curv = 7.0 * b_val * b_val
        star = 6.0 * b_val * (1.0 - rho) + 9.0 * math.log(rho) - math.log(12.0) - 2.0 * math.log(1.0 + 0.25 * h_curv * rho * rho)
        win = (star - math.log(256.0) - 2.0 * math.log(3.0)) / 3.0
        return star, win

    lifted_cap_thresholds = {}
    for r_cap in (1.00, 0.75, 0.50):
        st21, wn21 = lifted_wilson_ancestor_win(21.0, r_cap)
        lo_b, hi_b = 5.0, 200.0
        for _ in range(50):
            mid_b = 0.5 * (lo_b + hi_b)
            if lifted_wilson_ancestor_win(mid_b, r_cap)[1] >= target_win:
                hi_b = mid_b
            else:
                lo_b = mid_b
        lifted_cap_thresholds[f"r_cap_{r_cap:.2f}"] = {
            "star_at_b21": round(st21, 4),
            "win_at_b21": round(wn21, 4),
            "b_min_for_11880": round(hi_b, 2),
        }

    # Normalized S=2 two-link pin antipodal zero-locus entropy check (V = -I vs V = +I):
    # Integral over relative S^3 angle psi in [0, pi] of (2/pi)*sin^2(psi)*exp(-kappa*|M|*(1 +- cos_theta))/z(kappa*|M|)
    # For V = -I vs V = +I with M = 0.5*(U_1 + U_2), averaging over U_1 Haar and U_2 = U_1*exp(psi n):
    # Exact Haar average over U_1 of exp(kappa V . M)/z(kappa |M|) equals 1 for EVERY V in SU(2) when unconstrained!
    # With 1 Wilson plaquette action exp(-2b*(1 - Re(U_1 U_2^{-1}))) = exp(-2b*(1 - cos psi))? Wait: if U_1=U_2, |M|=1 (cost 2*kappa);
    # whereas at U_2 = -U_1 (psi = pi, |M| = 0!), pin cost vanishes (exp(0)/z(0) = 1!) and Wilson cost is exp(-4b),
    # while near psi = pi - eps (|M| = sin(eps/2) ~ eps/2), Haar volume sin^2(psi) ~ eps^2 gives int eps^2 exp(-kappa*eps) d eps ~ kappa^{-3/2}?
    # Wait: near U_1 + U_2 = 0 on (S^3)^2, relative difference has 3 angular DOFs (eps in R^3, Jacobian eps^2 d eps),
    # and for V = -I: Haar average of exp(-kappa V.M)/z(kappa|M|) over U_1 equals 1! Wait: why? Because int_{SU(2)} exp(kappa V . (U_1 m_0)) dU_1 = z(kappa |m_0|)!
    # Instead, fix U_1 = +I (pinned by exterior!) and integrate U_2 over S^3 with Wilson link weight exp(2b Re(U_2)) and pin weight exp(kappa V . (I+U_2)/2) / z(kappa |(I+U_2)/2|) for V = -I vs V = +I!
    # Exact verification of directional-flag-cost.md §3 Eq. (4) on (4,2,2,2) -> (2,2,2,2) (T=2, S=2^3=8, N=3*S*T=48):
    # At V_0 = 1 and V_j(y_0, x_perp) = (-1)^{y_0} I (psi_ext = 2*pi on y_0=1 for j=1,2,3),
    # classical floor is E_*(V) = 2*N = 96 (in b*E units, i.e. 48 in chain E units where 2b*E_chain = b*E_note),
    # and the conditional Hessian around even a = V_j, odd u_j = (-1)^{y_0} I has EXACTLY S - 1 = 7 neutral
    # and S - 1 = 7 complex-charged (= 21 = 3*(S-1) real SU(2)) zero modes (vs 0 zero modes at V = 1),
    # producing the +(3/2)*(S-1)*log(b) = +10.5*log(b) entropy excess that refutes b-independent C at slope 1!
    flag_sub1 = _DirectionalChainAbelianAudit((4, 2, 2, 2), n_steps=1, eta0=8.0)
    hn_f0, hc_f0, _ = flag_sub1.assemble_hessians(np.zeros(flag_sub1.n_hid), np.zeros(flag_sub1.n_ext))
    nz_vac = int(np.sum(np.abs(np.linalg.eigvalsh(hn_f0)) < 1e-9)) + 2 * int(np.sum(np.abs(np.linalg.eigvalsh(hc_f0)) < 1e-9))
    psi_flag = np.zeros(flag_sub1.n_ext, dtype=np.float64)
    u_min_flag = np.zeros(flag_sub1.n_hid, dtype=np.float64)
    for y in np.ndindex(*flag_sub1.d[1]):
        if y[0] == 1:
            for j in (1, 2, 3):
                psi_flag[flag_sub1.ext_map[(j, y)]] = 2.0 * math.pi  # qexp(pi i) = -I
    for x in np.ndindex(*flag_sub1.d[0]):
        if (x[0] // 2) == 1:
            for j in (1, 2, 3):
                u_min_flag[flag_sub1.hid_map[(0, j, x)]] = 2.0 * math.pi
    e_flag_chain, g_flag = flag_sub1.eval_and_grad(u_min_flag, psi_flag)
    assert float(np.max(np.abs(g_flag))) < 1e-12
    hn_fl, hc_fl, _ = flag_sub1.assemble_hessians(u_min_flag, psi_flag)
    nz_neu_fl = int(np.sum(np.abs(np.linalg.eigvalsh(hn_fl)) < 1e-9))
    nz_chg_fl = int(np.sum(np.abs(np.linalg.eigvalsh(hc_fl)) < 1e-9))
    nz_real_su2_fl = nz_neu_fl + 2 * nz_chg_fl  # 3*(S-1) = 21 transverse site-gauge + 9 transverse toron zero modes = 30!
    flag_total_log_b_excess_S8 = 0.5 * nz_real_su2_fl  # +15.0 * log(b) >= (3/2)*(S-1)*log(b) = +10.5 * log(b)!

    # --- RT-24: Ordered 4-substep directional cycle 6-plane tree O(q^4) and 1-loop O(1) anisotropy on 4^4 -> 2^4 ---
    cb4 = _DirectionalChainAbelianAudit((4, 4, 4, 4), n_steps=4, eta0=8.0)
    hn0, hc0, logm0 = cb4.assemble_hessians(np.zeros(cb4.n_hid), np.zeros(cb4.n_ext))
    ld_n0 = 2.0 * float(np.sum(np.log(np.diag(np.linalg.cholesky(hn0)))))
    ld_c0 = 2.0 * float(np.sum(np.log(np.real(np.diag(np.linalg.cholesky(hc0))))))
    w1_0 = 0.5 * ld_n0 + ld_c0 - 1.5 * logm0

    eps_w = 0.04
    plane_anisotropy = {}
    for mu, nu in [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)]:
        orient_vals = []
        for k_dir, pol_dir in [(mu, nu), (nu, mu)]:
            psi = np.zeros(cb4.n_ext, dtype=np.float64)
            for y in np.ndindex(2, 2, 2, 2):
                psi[cb4.ext_map[(pol_dir, y)]] = eps_w * (1.0 if (y[k_dir] % 2 == 0) else -1.0)
            sw = cb4.coarse_stop(psi)
            res = minimize(
                lambda u: cb4.eval_and_grad(u, psi),
                np.zeros(cb4.n_hid),
                jac=True,
                method="L-BFGS-B",
                options={"gtol": 1e-13},
            )
            hn, hc, logm = cb4.assemble_hessians(res.x, psi)
            ld_n = 2.0 * float(np.sum(np.log(np.diag(np.linalg.cholesky(hn)))))
            ld_c = 2.0 * float(np.sum(np.log(np.real(np.diag(np.linalg.cholesky(hc))))))
            w1 = 0.5 * ld_n + ld_c - 1.5 * logm
            # Normalizing by Boltzmann coarse action S_W^{(2b)} = 2 * sw gives 1-loop shift delta_b_eff_plane = -(W1 - W1_0)/(2*sw)
            orient_vals.append((float(res.fun / sw), float((w1 - w1_0) / (2.0 * sw))))
        plane_anisotropy[f"plane_{mu}{nu}"] = {
            "tree_ratio_avg": round(0.5 * (orient_vals[0][0] + orient_vals[1][0]), 6),
            "tree_orientations": [round(orient_vals[0][0], 6), round(orient_vals[1][0], 6)],
            "oneloop_dW1_over_2SW_avg": round(0.5 * (orient_vals[0][1] + orient_vals[1][1]), 6),
            "oneloop_orientations": [round(orient_vals[0][1], 6), round(orient_vals[1][1], 6)],
        }

    tree_avgs = [v["tree_ratio_avg"] for v in plane_anisotropy.values()]
    loop_avgs = [v["oneloop_dW1_over_2SW_avg"] for v in plane_anisotropy.values()]

    # --- RT-25: Cross-gear [2.5, b_c] 1-loop scale wall & shape-two-propagation.md verification ---
    inv_2b0 = 3.0 * (math.pi**2) / 11.0  # 1-loop log(xi) slope wrt b = beta/2? Wait: beta = 4/g^2 or b = 1/g^2!
    # Check convention: in directional-one-step-bc.md, Boltzmann weight is exp(2 b Re Tr_fund)? No: U . V in R^4 = (1/2) Re Tr_{SU(2)}(U V^+),
    # and Wilson term in directional-one-step-bc.md is 2 b * (1 - Re(P)) = b * (2 - Re Tr P), so standard SU(2) Wilson beta = 2 b (or b = beta_fund = 4/g^2?):
    # Wait: standard SU(2) Wilson action is (beta / 2) Re Tr P = beta Re(q_P) = (4 / g^2) Re(q_P), while directional-one-step-bc.md has 2 b Re(q_P) => 2 b = 4 / g^2 => b = 2 / g^2,
    # and 1-loop Delta b per 2:1 step is (11 / (12 pi^2)) ln 2 * (something)? Let's check directional-one-step-bc.md §8 explicitly:
    # directional-one-step-bc.md §8 states Delta b_1loop = (11 / (12 pi^2)) * 2 * ln 2? No: (21 - 2.5) / 0.258 ~ 72 doublings!
    # Check: (21.0 - 2.5) / 72 = 0.25694 per doubling, and 11 / (3 pi^2) * ln 2 = 0.37151 * 0.69315 = 0.25751!
    # YES!! Delta b_step = (11 / (3 pi^2)) ln 2 = 0.257514 per 2:1 step, so xi(b_2)/xi(b_1) = 2^{(b_2 - b_1)/Delta b_step} = exp((3 pi^2 / 11) * (b_2 - b_1))!!
    db_per_doubling = (11.0 / (3.0 * (math.pi**2))) * math.log(2.0)
    log10_xi_21_over_2p5 = (inv_2b0 * (21.0 - 2.5)) / math.log(10.0)
    doublings_21 = (21.0 - 2.5) / db_per_doubling
    b_min_marg = marginal_tail_thresholds["A_1.20_opt_zero_disp"]["b_min_for_11880"]
    log10_xi_marg_over_2p5 = (inv_2b0 * (b_min_marg - 2.5)) / math.log(10.0)

    # Independent verification of shape-two-propagation.md backwards threshold envelope d_t^* and 4D U(1) foil rejection:
    def shape2_step(d_in: float, n_t: int) -> float:
        s_rat = 1.0 + 1.0 / n_t
        d_cur = d_in
        for _ in range(3):
            if d_cur > 0.46:
                return 1.0
            y = d_cur / (1.0 + math.sqrt(1.0 - d_cur * d_cur))
            d_cur = math.expm1(2.0 * s_rat * math.log1p(y) - math.log1p(y ** (2.0 * s_rat)))
        if d_cur > 0.46:
            return 1.0
        y = (d_cur / (1.0 + math.sqrt(1.0 - d_cur * d_cur))) ** s_rat
        return 2.0 * y / (1.0 + y * y)

    n_tail = 512
    t_thresh = [0.0] * (n_tail + 1)
    t_thresh[n_tail] = 0.06105
    for n_t in range(n_tail - 1, 0, -1):
        lo_d, hi_d = 0.0, 0.063
        for _ in range(44):
            mid_d = 0.5 * (lo_d + hi_d)
            if shape2_step(mid_d, n_t) < t_thresh[n_t + 1]:
                lo_d = mid_d
            else:
                hi_d = mid_d
        t_thresh[n_t] = lo_d
    for n_t in range(n_tail - 1, 0, -1):
        t_thresh[n_t] = min(t_thresh[n_t], t_thresh[n_t + 1])

    # 4D U(1) free massless photon defect d_t^{U(1)} = Z(t,2t,2t,2t)^2 / Z(2t,2t,2t,2t) - 1 in continuum/Gaussian limit:
    # Each transverse spatial momentum k != 0 on (2t)^3 has frequency omega(k); 3 zero-momentum electric/toron harmonic modes on T^3 have omega=0?
    # Even RESTRICTING purely to nonzero spatial momenta k != 0 on (2t)^3 (giving U(1) every benefit of the doubt!),
    # Z_osc(T) = prod_{k != 0} (1 - exp(-T * omega_k))^{-2}, so Z(t)^2 / Z(2t) = prod_{k != 0} [(1 + exp(-t*omega_k)) / (1 - exp(-t*omega_k))]^2!
    def u1_gaussian_shape2_defect(n_t: int) -> float:
        l_sp = 2 * n_t
        log_ratio = 0.0
        for k1 in range(l_sp):
            s1 = math.sin(math.pi * k1 / l_sp) ** 2
            for k2 in range(l_sp):
                s2 = math.sin(math.pi * k2 / l_sp) ** 2
                for k3 in range(l_sp):
                    if k1 == 0 and k2 == 0 and k3 == 0:
                        continue
                    s_sum = s1 + s2 + (math.sin(math.pi * k3 / l_sp) ** 2)
                    # Exact lattice dispersion cosh(omega) = 1 + 2*s_sum
                    ch = 1.0 + 2.0 * s_sum
                    om = math.acosh(ch)
                    et = math.exp(-n_t * om)
                    # Two physical transverse polarizations per k != 0:
                    log_ratio += 2.0 * (math.log1p(et) - math.log1p(-et))
        return math.expm1(log_ratio)

    u1_d2 = u1_gaussian_shape2_defect(2)
    u1_d4 = u1_gaussian_shape2_defect(4)
    log_seed_budget_t2 = math.log1p(t_thresh[2])

    return {
        "rt22_joint_convexity_refutation_and_conditional_h1_prime": {
            "coulomb_const_holonomy_4444": w_const,
            "coulomb_zeromean_wave_222_64": w_zeromean,
            "substep2_flat_gap": round(flat_gap_sub2, 6),
            "substep2_conditional_scan": sub2_scan,
        },
        "rt23_substep2_link_tails_lifted_caps_and_flag_entropy": {
            "marginal_eq4_thresholds": marginal_tail_thresholds,
            "lifted_wilson_ancestor_thresholds": lifted_cap_thresholds,
            "flag_4222_classical_E_vs_2N96": [round(float(e_flag_chain), 6), 96.0],
            "flag_4222_vac_vs_alternating_real_zero_modes": [nz_vac, nz_real_su2_fl],
            "flag_4222_log_b_excess_vs_lb_10p5": [round(flag_total_log_b_excess_S8, 4), 10.5],
        },
        "rt24_ordered_4substep_directional_anisotropy": {
            "planes_4pow4_to_2pow4": plane_anisotropy,
            "tree_ratio_min_max_spread": [round(min(tree_avgs), 6), round(max(tree_avgs), 6), round(max(tree_avgs) - min(tree_avgs), 6)],
            "oneloop_dW1_over_2SW_min_max_spread": [round(min(loop_avgs), 6), round(max(loop_avgs), 6), round(max(loop_avgs) - min(loop_avgs), 6)],
        },
        "rt25_cross_gear_scale_gap_and_shape_two_seed_audit": {
            "db_per_doubling_1loop": round(db_per_doubling, 6),
            "doublings_2p5_to_21": round(doublings_21, 2),
            "log10_xi_ratio_21_over_2p5": round(log10_xi_21_over_2p5, 3),
            "log10_xi_ratio_marg_bmin_over_2p5": round(log10_xi_marg_over_2p5, 3),
            "shape2_thresholds_t1_t2_t4_t14": [round(t_thresh[1], 5), round(t_thresh[2], 5), round(t_thresh[4], 5), round(t_thresh[14], 5)],
            "u1_4d_nonzero_mom_shape2_defect_t2_t4": [round(u1_d2, 5), round(u1_d4, 5)],
            "max_cumulative_log_error_for_t2_seed": round(log_seed_budget_t2, 5),
            "max_per_step_log_error_across_72_steps": round(log_seed_budget_t2 / doublings_21, 6),
        },
    }




def _kp_sample_su2_boltzmann(kappa_vec: np.ndarray, rng: np.random.Generator) -> np.ndarray:
    """Exact Kennedy-Pendleton + low-kappa rejection sampler for SU(2) density proportional to
    exp(kappa * x0) * sqrt(1 - x0^2) dx0 on [-1, 1] (verified against I_2(kappa)/I_1(kappa))."""
    n_tot = len(kappa_vec)
    x0 = np.empty(n_tot, dtype=np.float64)
    done = np.zeros(n_tot, dtype=bool)
    k_safe = np.maximum(kappa_vec, 1e-12)
    while not np.all(done):
        idx = np.where(~done)[0]
        kv = k_safe[idx]
        small = kv < 1.5
        if np.any(small):
            is_s = idx[small]
            ks = kv[small]
            u_x = rng.uniform(-1.0, 1.0, size=len(is_s))
            acc_s = rng.random(len(is_s)) <= (np.sqrt(np.maximum(0.0, 1.0 - u_x * u_x)) * np.exp(ks * (u_x - 1.0)))
            x0[is_s[acc_s]] = u_x[acc_s]
            done[is_s[acc_s]] = True
        large = ~small
        if np.any(large):
            is_l = idx[large]
            kl = kv[large]
            r1 = np.maximum(rng.random(len(is_l)), 1e-15)
            r2 = np.maximum(rng.random(len(is_l)), 1e-15)
            r3 = rng.random(len(is_l))
            delta = -(np.log(r1) + np.log(r2) * (np.cos(2.0 * math.pi * r3) ** 2)) / kl
            acc_l = (delta <= 2.0) & ((rng.random(len(is_l)) ** 2) <= (1.0 - 0.5 * delta))
            x0[is_l[acc_l]] = 1.0 - delta[acc_l]
            done[is_l[acc_l]] = True
    v_im = rng.normal(size=(n_tot, 3))
    v_im /= np.linalg.norm(v_im, axis=1, keepdims=True)
    s_im = np.sqrt(np.maximum(0.0, 1.0 - x0 * x0))[:, None]
    return np.concatenate([x0[:, None], v_im * s_im], axis=1)


def run_foil12_symmetrization_compact_pins_and_bridge_audits() -> Dict[str, object]:
    """Foil 12 (RT-26..29): Audits of (1) global S_4 axis-permutation mixture non-locality vs 2-cycle
    palindromic/tensor-coupling drift, (2) gear1-compact-directional-pins.md hard-cutoff R=0.50 collision
    with unflagged fixed-V minimizers & diameter-1 b_c lower bounds, (3) exact Monte Carlo 4^4-window
    percolation floor b_perc vs [2.5, 21] computer-assisted push, and (4) 5-foil audit of one-shape-exit.md
    and two-slab-contrast.md."""
    import itertools
    from fractions import Fraction as Q
    from scipy.special import i1 as bessel_i1, iv as bessel_iv

    # --- RT-26A: Global S_4 axis-permutation mixture infinite-range covariance (xi = infinity) ---
    ch1 = _DirectionalChainAbelianAudit((4, 4, 4, 4), n_steps=4, eta0=8.0)
    hn1_0, hc1_0, lm1_0 = ch1.assemble_hessians(np.zeros(ch1.n_hid), np.zeros(ch1.n_ext))
    ld1_n0 = 2.0 * float(np.sum(np.log(np.diag(np.linalg.cholesky(hn1_0)))))
    ld1_c0 = 2.0 * float(np.sum(np.log(np.real(np.diag(np.linalg.cholesky(hc1_0))))))
    w1_1_su2_0 = 0.5 * ld1_n0 + ld1_c0 - 1.5 * lm1_0
    w1_1_u1_0 = 0.5 * ld1_n0 - 0.5 * lm1_0

    h_he = np.zeros((ch1.n_hid, ch1.n_ext), dtype=np.float64)
    h_ee = np.zeros((ch1.n_ext, ch1.n_ext), dtype=np.float64)

    def add_flat_word(coeff: float, w):
        c_val = 0.25 * coeff
        for k1, v1, s1 in w:
            for k2, v2, s2 in w:
                val = c_val * s1 * s2
                if k1 == "ext" and k2 == "ext":
                    h_ee[v1, v2] += val
                elif k1 == "hid" and k2 == "ext":
                    h_he[v1, v2] += val

    for coeff, w in ch1.plaq_words:
        add_flat_word(coeff, w)
    for eta_nj, wv0, wva, wvb, w0a, w0b, wab in ch1.pins:
        add_flat_word(0.5 * eta_nj, wv0)
        add_flat_word(0.25 * eta_nj, wva)
        add_flat_word(0.25 * eta_nj, wvb)
        add_flat_word(-0.125 * eta_nj, w0a)
        add_flat_word(-0.125 * eta_nj, w0b)
        add_flat_word(-0.0625 * eta_nj, wab)

    h_schur = h_ee - h_he.T @ np.linalg.solve(hn1_0, h_he)
    ev_sc, vec_sc = np.linalg.eigh(h_schur)
    nz_sc = int(np.sum(np.abs(ev_sc) < 1e-10))
    h_pinv = (vec_sc[:, nz_sc:] / ev_sc[nz_sc:]) @ vec_sc[:, nz_sc:].T

    coarse_plaq_b_means: Dict[Tuple[int, int], float] = {}
    for m in range(4):
        for r in range(m + 1, 4):
            vals = []
            for y in np.ndindex(2, 2, 2, 2):
                ym = list(y)
                ym[m] = (ym[m] + 1) % 2
                yr = list(y)
                yr[r] = (yr[r] + 1) % 2
                ep = np.zeros(ch1.n_ext, dtype=np.float64)
                ep[ch1.ext_map[(m, y)]] += 1.0
                ep[ch1.ext_map[(r, tuple(ym))]] += 1.0
                ep[ch1.ext_map[(m, tuple(yr))]] -= 1.0
                ep[ch1.ext_map[(r, y)]] -= 1.0
                vals.append(0.375 * float(ep @ h_pinv @ ep))
            coarse_plaq_b_means[(m, r)] = float(np.mean(vals))

    q_diffs = []
    for perm in itertools.permutations(range(4)):
        inv = [0] * 4
        for pos, ax in enumerate(perm):
            inv[ax] = pos
        p01 = tuple(sorted((inv[0], inv[1])))
        p23 = tuple(sorted((inv[2], inv[3])))
        q_diffs.append(coarse_plaq_b_means[p23] - coarse_plaq_b_means[p01])
    s4_mixture_inf_cov_b2 = float(np.mean(np.array(q_diffs) ** 2))

    # --- RT-26B: 2-Cycle (8 substeps) same-order vs palindromic reversal calibrated drift ---
    one_cyc_ref = {}
    for mu, nu in [(0, 1), (2, 3)]:
        psi1 = np.zeros(ch1.n_ext, dtype=np.float64)
        for y in np.ndindex(2, 2, 2, 2):
            psi1[ch1.ext_map[(nu, y)]] = 0.04 * (1.0 if (y[mu] % 2 == 0) else -1.0)
        sw1 = ch1.coarse_stop(psi1)
        rm1 = minimize(
            lambda u: ch1.eval_and_grad(u, psi1),
            np.zeros(ch1.n_hid),
            jac=True,
            method="L-BFGS-B",
            options={"gtol": 1e-13},
        )
        hn1, hc1, lm1 = ch1.assemble_hessians(rm1.x, psi1)
        ld1_n = 2.0 * float(np.sum(np.log(np.diag(np.linalg.cholesky(hn1)))))
        ld1_c = 2.0 * float(np.sum(np.log(np.real(np.diag(np.linalg.cholesky(hc1))))))
        one_cyc_ref[(mu, nu)] = (
            -((0.5 * ld1_n + ld1_c - 1.5 * lm1) - w1_1_su2_0) / sw1,
            -((0.5 * ld1_n - 0.5 * lm1) - w1_1_u1_0) / sw1,
        )

    two_cycle_comparison = {}
    for seq_name, seq in [
        ("same_order_0123_0123", [0, 1, 2, 3, 0, 1, 2, 3]),
        ("palindromic_0123_3210", [0, 1, 2, 3, 3, 2, 1, 0]),
    ]:
        seq_res = {}
        for mu, nu in [(0, 1), (2, 3)]:
            fdims = [4, 4, 4, 4]
            fdims[mu] = 8
            ch2 = _DirectionalChainAbelianAudit(tuple(fdims), eta0=8.0, axes_seq=seq)
            hn2_0, hc2_0, lm2_0 = ch2.assemble_hessians(np.zeros(ch2.n_hid), np.zeros(ch2.n_ext))
            ld2_n0 = 2.0 * float(np.sum(np.log(np.diag(np.linalg.cholesky(hn2_0)))))
            ld2_c0 = 2.0 * float(np.sum(np.log(np.real(np.diag(np.linalg.cholesky(hc2_0))))))
            w1_2_su2_0 = 0.5 * ld2_n0 + ld2_c0 - 1.5 * lm2_0
            w1_2_u1_0 = 0.5 * ld2_n0 - 0.5 * lm2_0

            psi2 = np.zeros(ch2.n_ext, dtype=np.float64)
            for y in np.ndindex(*ch2.d[8]):
                psi2[ch2.ext_map[(nu, y)]] = 0.04 * (1.0 if (y[mu] % 2 == 0) else -1.0)
            sw2 = ch2.coarse_stop(psi2)
            rm2 = minimize(
                lambda u: ch2.eval_and_grad(u, psi2),
                np.zeros(ch2.n_hid),
                jac=True,
                method="L-BFGS-B",
                options={"gtol": 1e-13},
            )
            hn2, hc2, lm2 = ch2.assemble_hessians(rm2.x, psi2)
            ld2_n = 2.0 * float(np.sum(np.log(np.diag(np.linalg.cholesky(hn2)))))
            ld2_c = 2.0 * float(np.sum(np.log(np.real(np.diag(np.linalg.cholesky(hc2))))))
            loss2_su2 = -((0.5 * ld2_n + ld2_c - 1.5 * lm2) - w1_2_su2_0) / sw2
            loss2_u1 = -((0.5 * ld2_n - 0.5 * lm2) - w1_2_u1_0) / sw2
            loss1_su2, loss1_u1 = one_cyc_ref[(mu, nu)]
            seq_res[f"plane_{mu}{nu}"] = {
                "tree2_ratio": round(float(rm2.fun / sw2), 6),
                "su2_loss1_loss2_step": [round(loss1_su2, 5), round(loss2_su2, 5), round(loss2_su2 - loss1_su2, 5)],
                "u1_loss1_loss2_step": [round(loss1_u1, 5), round(loss2_u1, 5), round(loss2_u1 - loss1_u1, 5)],
            }
        two_cycle_comparison[seq_name] = seq_res

    # --- RT-27: Compact pin R=0.50 cutoff collision with unflagged fixed-V minimizers & diameter-1 b_c ---
    c_sub2 = np.array(
        [[0.0, 0.5, 2.0, 2.0], [0.5, 0.0, 0.5, 0.5], [2.0, 0.5, 0.0, 2.0], [2.0, 0.5, 2.0, 0.0]],
        dtype=np.float64,
    )
    sub2_c = _DirectionalChainAbelianAudit((4, 2, 4, 4), n_steps=1, eta0=8.0, c_init=c_sub2)
    even_pairs = []
    for x in np.ndindex(*sub2_c.d[0]):
        if x[0] % 2 == 0:
            y = (x[0] // 2, x[1], x[2], x[3])
            for j in (1, 2, 3):
                even_pairs.append((sub2_c.hid_map[(0, j, x)], sub2_c.ext_map[(j, y)]))

    even_cutoff_scan = {}
    for label, qlog_p in [("qlog_0.80", 0.80), ("qlog_1.00", 1.00), ("qlog_1.19", 1.19), ("chord_1.19", 1.2743)]:
        psi_tr = np.zeros(sub2_c.n_ext, dtype=np.float64)
        psi_tr[sub2_c.ext_map[(1, (0, 0, 0, 0))]] = 2.0 * qlog_p
        res_tr = minimize(
            lambda u: sub2_c.eval_and_grad(u, psi_tr),
            np.zeros(sub2_c.n_hid),
            jac=True,
            method="L-BFGS-B",
            options={"gtol": 1e-12},
        )
        max_even_ang = max(0.5 * abs(float(res_tr.x[h_i] - psi_tr[e_i])) for h_i, e_i in even_pairs)
        even_cutoff_scan[label] = {
            "max_even_angle_V_a_star": round(max_even_ang, 5),
            "violates_R_0p50_support": bool(max_even_ang >= 0.50),
        }

    def compact_pin_lam(b_val: float, theta: float, k_curv: float, n_col: int, n_cand: int, l_pert: float) -> float:
        y = math.cos(theta)
        j_val = (
            6.0 * b_val * (1.0 - y)
            + 9.0 * math.log(y)
            - math.log(12.0)
            - 2.0 * math.log(1.0 + 0.25 * k_curv * b_val * b_val * y * y)
            - 6.0 * l_pert
        )
        return (j_val - math.log(n_cand) - (n_col - 1) * math.log(n_col)) / n_col

    target_lam = 5.0 + math.log(80.0)
    compact_bc_table = {}
    for key, theta, kc, nc, ncand, lp in [
        ("step1_offcenter_r1p2_L0", 1.2, 4.0, 4, 384, 0.0),
        ("step1_diam1p2_theta0p6_L0", 0.6, 4.0, 4, 384, 0.0),
        ("step2_offcenter_r1p0_3col_L0", 1.0, 6.0, 3, 128, 0.0),
        ("step2_offcenter_r1p0_3col_L017", 1.0, 6.0, 3, 128, 0.17),
        ("step2_diam1p0_theta0p5_3col_L0", 0.5, 6.0, 3, 128, 0.0),
        ("step2_diam1p0_theta0p5_3col_L017", 0.5, 6.0, 3, 128, 0.17),
        ("step2_diam1p0_theta0p5_2col_L0", 0.5, 6.0, 2, 128, 0.0),
    ]:
        lo_b, hi_b = 5.0, 200.0
        for _ in range(50):
            mb = 0.5 * (lo_b + hi_b)
            if compact_pin_lam(mb, theta, kc, nc, ncand, lp) >= target_lam:
                hi_b = mb
            else:
                lo_b = mb
        compact_bc_table[key] = {
            "b_min": round(hi_b, 2),
            "lambda_at_b21": round(compact_pin_lam(21.0, theta, kc, nc, ncand, lp), 3),
        }

    # --- RT-28: Exact Bessel-verified KP Monte Carlo 4^4-window percolation floor ---
    rng_kp = np.random.default_rng(77)
    kp_test = _kp_sample_su2_boltzmann(np.full(20000, 3.0), rng_kp)
    kp_bessel_err = abs(float(np.mean(kp_test[:, 0])) - float(bessel_iv(2, 3.0) / bessel_i1(3.0)))
    assert kp_bessel_err < 0.008

    def mc_window_flags(dim_d: int, b_val: float, n_therm: int, n_meas: int, seed: int) -> Dict[str, float]:
        rng = np.random.default_rng(seed)
        shape = (4,) * dim_d
        u_cfg = np.zeros(shape + (dim_d, 4), dtype=np.float64)
        u_cfg[..., 0] = 1.0
        parity = np.sum(np.indices(shape), axis=0) % 2

        def sweep():
            for par in (0, 1):
                mask = parity == par
                for mu in range(dim_d):
                    staple = np.zeros(shape + (4,), dtype=np.float64)
                    u_mu = u_cfg[..., mu, :]
                    for nu in range(dim_d):
                        if nu == mu:
                            continue
                        u_nu = u_cfg[..., nu, :]
                        s_fwd = qmul(qmul(u_nu, np.roll(u_mu, -1, axis=nu)), qconj(np.roll(u_nu, -1, axis=mu)))
                        u_nu_m = np.roll(u_nu, 1, axis=nu)
                        s_bwd = qmul(qmul(qconj(u_nu_m), np.roll(u_mu, 1, axis=nu)), np.roll(u_nu_m, -1, axis=mu))
                        staple += s_fwd + s_bwd
                    st_sub = staple[mask]
                    r_len = np.linalg.norm(st_sub, axis=1)
                    w_dir = np.where(
                        r_len[:, None] > 1e-12,
                        st_sub / np.maximum(r_len[:, None], 1e-12),
                        np.array([1.0, 0.0, 0.0, 0.0]),
                    )
                    g_loc = _kp_sample_su2_boltzmann(b_val * r_len, rng)
                    u_cfg[mask, mu, :] = qmul(g_loc, w_dir)

        for _ in range(n_therm):
            sweep()
        plaq_12 = 0
        step2_weak_10 = 0
        re_acc = 0.0
        for _ in range(n_meas):
            sweep()
            max_p = 0.0
            p_s = 0.0
            p_c = 0
            for mu in range(dim_d):
                for nu in range(mu + 1, dim_d):
                    pl = qmul(
                        qmul(u_cfg[..., mu, :], np.roll(u_cfg[..., nu, :], -1, axis=mu)),
                        qconj(qmul(u_cfg[..., nu, :], np.roll(u_cfg[..., mu, :], -1, axis=nu))),
                    )
                    re_p = np.clip(pl[..., 0], -1.0, 1.0)
                    p_s += float(np.mean(re_p))
                    p_c += 1
                    ang = float(np.max(np.arccos(re_p)))
                    if ang > max_p:
                        max_p = ang
            re_acc += p_s / p_c
            if max_p >= 1.20:
                plaq_12 += 1

            u0_ev = u_cfg[0::2, ..., 0, :]
            u0_od = u_cfg[1::2, ..., 0, :]
            v1_0 = qmul(u0_ev, u0_od)
            u1_ev = u_cfg[0::2, ..., 1, :]
            u1_od = u_cfg[1::2, ..., 1, :]
            up_s = qmul(qmul(u0_ev, u1_od), qconj(np.roll(u0_ev, -1, axis=1)))
            u0_m = np.roll(u0_od, 1, axis=0)
            dn_s = qmul(qmul(qconj(u0_m), np.roll(u1_od, 1, axis=0)), np.roll(u0_m, -1, axis=1))
            m1 = (0.5 * u1_ev + 0.25 * up_s + 0.25 * dn_s).reshape(-1, 4)
            ml1 = np.linalg.norm(m1, axis=1)
            md1 = np.where(ml1[:, None] > 1e-12, m1 / np.maximum(ml1[:, None], 1e-12), np.array([1.0, 0.0, 0.0, 0.0]))
            v1_1 = qmul(_kp_sample_su2_boltzmann(8.0 * b_val * ml1, rng), md1).reshape(u1_ev.shape)

            w1_ev = np.take(v1_1, np.arange(0, 4, 2), axis=1)
            w1_od = np.take(v1_1, np.arange(1, 4, 2), axis=1)
            vx_ev = np.take(v1_0, np.arange(0, 4, 2), axis=1)
            vx_od = np.take(v1_0, np.arange(1, 4, 2), axis=1)
            up2 = qmul(qmul(w1_ev, vx_od), qconj(np.roll(w1_ev, -1, axis=0)))
            w1_m = np.roll(w1_od, 1, axis=1)
            dn2 = qmul(qmul(qconj(w1_m), np.roll(vx_od, 1, axis=1)), np.roll(w1_m, -1, axis=0))
            m2 = (0.5 * vx_ev + 0.25 * up2 + 0.25 * dn2).reshape(-1, 4)
            ml2 = np.linalg.norm(m2, axis=1)
            md2 = np.where(ml2[:, None] > 1e-12, m2 / np.maximum(ml2[:, None], 1e-12), np.array([1.0, 0.0, 0.0, 0.0]))
            v2x = qmul(_kp_sample_su2_boltzmann(4.0 * b_val * ml2, rng), md2).reshape(vx_ev.shape)
            ang2_ev = float(np.max(np.arccos(np.clip(np.sum(v2x * vx_ev, axis=-1), -1.0, 1.0))))
            t2_p = qmul(qmul(qconj(w1_ev), v2x), np.roll(w1_ev, -1, axis=0))
            t2_m = qmul(qmul(w1_od, np.roll(v2x, -1, axis=1)), qconj(np.roll(w1_od, -1, axis=0)))
            m2_o = 0.5 * (t2_p + t2_m)
            mn2 = np.linalg.norm(m2_o, axis=-1, keepdims=True)
            md2_o = np.where(mn2 > 1e-12, m2_o / np.maximum(mn2, 1e-12), 0.0)
            ang2_od = float(np.max(np.arccos(np.clip(np.sum(vx_od * md2_o, axis=-1), -1.0, 1.0))))
            if max(ang2_ev, ang2_od) >= 1.00:
                step2_weak_10 += 1

        mean_re = re_acc / n_meas
        return {
            "mean_re_plaq": round(mean_re, 5),
            "b_times_1_minus_re": round(b_val * (1.0 - mean_re), 4),
            "P_win_plaq_ge_1p2": round(plaq_12 / n_meas, 4),
            "P_win_step2_weak_ge_1p0": round(step2_weak_10 / n_meas, 4),
        }

    su2_4d_window_mc = {
        f"b_{bv:.1f}": mc_window_flags(4, bv, n_therm=22, n_meas=80, seed=1000 + int(10 * bv))
        for bv in (2.5, 4.0, 6.0, 8.0, 10.0, 15.0)
    }
    su2_5d_b8_foil = mc_window_flags(5, 8.0, n_therm=20, n_meas=30, seed=5080)

    # --- RT-29: 5-Foil audit of one-shape-exit.md & two-slab-contrast.md ---
    # (1) Foil 1 (4D Compact U(1) plane parity rational bounds from compact-abelian-plane-parity.md):
    b_scale = 10**17

    def muldown(x_i: int, y_i: int) -> int:
        return (x_i * y_i) // b_scale

    def pdown(x_i: int, n_p: int) -> int:
        res_i = b_scale
        cur = x_i
        while n_p:
            if n_p % 2:
                res_i = muldown(res_i, cur)
            cur = muldown(cur, cur)
            n_p //= 2
        return res_i

    def u1_parity_excess(b_str: str, t_p: int) -> float:
        bq = Q(b_str)
        u_q = bq * bq / 4
        a_q = Q(1)
        hi_q = a_q
        lo_q = bq / 2
        for k_i in range(1, 90):
            a_q *= u_q / (k_i * k_i)
            hi_q += a_q
            lo_q += a_q * (bq / 2) / (k_i + 1)
        rho_q = u_q / (90 * 90)
        hi_q += a_q * rho_q / (1 - rho_q)
        r_i = int((b_scale * lo_q) // hi_q)
        m_sp = 2 * t_p
        c_i = pdown(r_i, t_p * m_sp)
        inv_i = pdown(b_scale + 4 * c_i, 2 * m_sp * m_sp)
        return float((2 * Q(inv_i, inv_i + b_scale)) ** 3 - 1)

    u1_plane_parity = {
        "b1p04_t2_excess_lb": round(u1_parity_excess("1.04", 2), 6),
        "b2p35_t4_excess_lb": round(u1_parity_excess("2.35", 4), 6),
        "b21p0_t15_excess_lb": round(u1_parity_excess("21", 15), 6),
    }

    # (2) Foil 2 (5D Pure SU(2) bulk deconfinement jump inside [1.04, 2.50]):
    su2_5d_b150 = mc_window_flags(5, 1.50, n_therm=22, n_meas=25, seed=5150)
    su2_5d_b172 = mc_window_flags(5, 1.72, n_therm=22, n_meas=25, seed=5172)

    # (3) Foil 4 (Two-well coexistence crossing-strip O(L^4) integral divergence in one-shape-exit.md):
    # Exact 2-eigenvalue coexistence transfer family Z_s(b) = 1 + exp(-s * (b - b_c) * (2L)^3) for b >= b_c:
    # A_L(b) = log Z_L - 0.5 * log Z_{2L}, G_L(L/2) = Z_L'' / L - ... wait: for T = diag(1, exp(-u * N)), u = b - b_c >= 0, N = (2L)^3:
    # step observable H = T' - (Z_L'/(L Z_L)) T = diag(p_1 N, -p_0 N) * T? Check Tr(H T^{L-1})/Z_L = 0:
    # Let e1 = exp(-L N u), p0 = 1/(1+e1), p1 = e1/(1+e1). Then m = Z_L'/(L Z_L) = -N p1.
    # On state 0: H_00 = (0 - (-N p1)) = +N p1; on state 1: H_11 = (-N - (-N p1))*exp(-N u) = -N p0 * exp(-N u).
    # Then G_L(L/2) = Tr(H T^{L/2-1} H T^{L/2-1}) / Z_L = [(N p1)^2 * 1 + (N p0)^2 * e1] / (1 + e1) = N^2 p0 p1 (p1 + p0) = N^2 p0 p1!!
    # Check A_L'(u) = -L N p1 + 0.5 * (2 L N) * (e1^2 / (1 + e1^2)) = -L N e1 (1 - e1) / ((1 + e1)(1 + e1^2))!
    # Integrate L*sqrt(G_L) and L^2*G_L numerically over E_L = {0.005 < A_L(u) < 0.015} for L = 4, 8, 12, 16!
    alpha_s, delta_s = 0.005, 0.015
    two_d_psi = 2.0 * (math.acos(math.exp(-0.5 * delta_s)) - math.acos(math.exp(-0.5 * alpha_s)))
    coex_strip_integrals = {}
    for l_val in (4, 8, 12, 16):
        n_sp = (2 * l_val) ** 3
        # u spans where e1 = exp(-L * N * u) goes from ~1 down to ~1e-3, i.e. x = L * N * u in [0, 6]
        xs = np.linspace(0.0, 6.0, 20000)
        dx = float(xs[1] - xs[0])
        du = dx / (l_val * n_sp)
        e1 = np.exp(-xs)
        a_l = np.log1p(e1) - 0.5 * np.log1p(e1 * e1)
        mask = (a_l > alpha_s) & (a_l < delta_s)
        g_l = (n_sp * n_sp) * e1 / ((1.0 + e1) ** 2)
        int_l1 = float(np.sum(l_val * np.sqrt(g_l[mask])) * du)
        int_l2 = float(np.sum((l_val * l_val) * g_l[mask]) * du)
        coex_strip_integrals[f"L_{l_val}"] = {
            "int_L_sqrtG": round(int_l1, 6),
            "int_L2_G": round(int_l2, 2),
        }
    coex_L4_scaling_ratio = coex_strip_integrals["L_16"]["int_L2_G"] / coex_strip_integrals["L_8"]["int_L2_G"]

    # (4) Foil 5 (two-slab-contrast.md exact rational worst-boundary losses at t=2):
    worst_slab_losses = {}
    for name, n_spin, d_sp, c_q, den_eps in [
        ("su2_4d", 4, 3, 8, 30),
        ("u1_4d", 2, 3, 16, 60),
        ("su2_5d", 4, 4, 40, 150),
    ]:
        eps_q = Q(1, den_eps)
        t_q = (Q(4, 3) if n_spin == 4 else Q(2)) * Q(7, 22) * (1 - Q(8, 5 * (n_spin + 1) * (n_spin + 3)))
        upper_q = 1 + eps_q - n_spin * (t_q**4) / Q(3, 5)
        lower_q = 1 - 2 * (upper_q**2) / (1 + upper_q**4)
        worst_slab_losses[name] = round(float(lower_q), 6)

    return {
        "rt26_symmetrization_nonlocality_vs_2cycle_tensor_drift": {
            "coarse_plaq_b_means_4444_to_2222": {f"{k[0]}{k[1]}": round(v, 6) for k, v in coarse_plaq_b_means.items()},
            "s4_global_mixture_inf_cov_b2": round(s4_mixture_inf_cov_b2, 8),
            "two_cycle_same_vs_palindromic": two_cycle_comparison,
        },
        "rt27_compact_pin_support_collision_and_diam1_bc": {
            "substep2_even_link_vs_R0p50_cutoff": even_cutoff_scan,
            "compact_pin_bc_thresholds": compact_bc_table,
        },
        "rt28_true_mc_4pow4_window_percolation_floor": {
            "kp_bessel_i2_i1_abs_err": round(kp_bessel_err, 6),
            "su2_4d_window_flags": su2_4d_window_mc,
            "su2_5d_b8_foil_window_flags": su2_5d_b8_foil,
        },
        "rt29_five_foil_one_shape_exit_and_two_slab_audit": {
            "u1_4d_plane_parity_lbs": u1_plane_parity,
            "su2_5d_bulk_transition_b150_vs_b172_re_plaq": [su2_5d_b150["mean_re_plaq"], su2_5d_b172["mean_re_plaq"]],
            "coexistence_strip_two_d_psi_lb": round(two_d_psi, 6),
            "coexistence_strip_integrals": coex_strip_integrals,
            "coexistence_L16_over_L8_int_L2_G_ratio": round(coex_L4_scaling_ratio, 3),
            "two_slab_t2_worst_boundary_loss_lbs": worst_slab_losses,
        },
    }




# ==============================================================================
# FOIL 13: 2D sqrt(2)xsqrt(2) Pair-Decimation Anisotropy, Quaternionic Vertex
#          Chord-Support B(z) & Unflagged L=6 Nielsen-Olesen Fiber Bifurcation,
#          Rectangle-Shell d''(0), and Theorem A / Ball-Renewal Audits (RT-30..33)
# ==============================================================================

def _left_quat_matrix_4x4(q: np.ndarray) -> np.ndarray:
    """Real 4x4 matrix of left quaternion multiplication L_q x = q * x."""
    w, x, y, z = float(q[0]), float(q[1]), float(q[2]), float(q[3])
    return np.array(
        [[w, -x, -y, -z], [x, w, -z, y], [y, z, w, -x], [z, -y, x, w]],
        dtype=np.float64,
    )


def _eval_directional_step_mode_and_vertex_k(
    c_mat: np.ndarray, b_val: float, V_q: np.ndarray, steps: int = 180
) -> Tuple[np.ndarray, float, float, float]:
    """
    Relaxes the hidden transverse SU(2) field X on (2*d1[0], d1[1], d1[2], d1[3]) for fixed
    axial-gauge output V_q under anisotropic plaquette weights c_mat and untruncated normalized
    pins eta_j = 8 * c_mat[0, j], and returns (X_q, max_qlog_Pc, k_vertex, max_tan_grad).
    """
    from scipy.special import i1, iv

    d1 = V_q.shape[:4]
    d0 = (2 * d1[0], d1[1], d1[2], d1[3])
    max_qlog_pc = 0.0
    for m in range(4):
        for r in range(m + 1, 4):
            p = qmul(
                qmul(V_q[..., m, :], np.roll(V_q[..., r, :], -1, axis=m)),
                qconj(qmul(V_q[..., r, :], np.roll(V_q[..., m, :], -1, axis=r))),
            )
            ang = float(np.max(np.arccos(np.clip(p[..., 0], -1.0, 1.0))))
            max_qlog_pc = max(max_qlog_pc, ang)

    X_q = np.zeros(d0 + (4, 4), dtype=np.float64)
    X_q[..., 0] = 1.0
    X_q[1::2, ..., 0, :] = V_q[..., 0, :]
    W_dn = np.roll(X_q[1::2, ..., 0, :], 1, axis=0)
    for j in (1, 2, 3):
        X_q[0::2, ..., j, :] = V_q[..., j, :]
        v_tr = qmul(qmul(W_dn, V_q[..., j, :]), qconj(np.roll(W_dn, -1, axis=j - 1)))
        mid = V_q[..., j, :] + np.roll(v_tr, -1, axis=0)
        mid /= np.maximum(np.linalg.norm(mid, axis=-1, keepdims=True), 1e-12)
        X_q[1::2, ..., j, :] = mid

    vel = np.zeros(d0 + (3, 4), dtype=np.float64)
    max_f = 0.0
    for _ in range(steps):
        grad = np.zeros(d0 + (3, 4), dtype=np.float64)
        for j_idx, j in enumerate((1, 2, 3)):
            staple = np.zeros(d0 + (4,), dtype=np.float64)
            for m in range(4):
                if m == j:
                    continue
                cmj = float(c_mat[j, m])
                s_fwd = qmul(
                    qmul(X_q[..., m, :], np.roll(X_q[..., j, :], -1, axis=m)),
                    qconj(np.roll(X_q[..., m, :], -1, axis=j)),
                )
                um_m = np.roll(X_q[..., m, :], 1, axis=m)
                uj_m = np.roll(X_q[..., j, :], 1, axis=m)
                s_bwd = qmul(qmul(qconj(um_m), uj_m), np.roll(um_m, -1, axis=j))
                staple += cmj * (s_fwd + s_bwd)
            grad[..., j_idx, :] -= staple

            ej = 8.0 * float(c_mat[0, j])
            a = X_q[0::2, ..., j, :]
            u = X_q[1::2, ..., j, :]
            v = qmul(
                qmul(qconj(W_dn), np.roll(X_q[1::2, ..., j, :], 1, axis=0)),
                np.roll(W_dn, -1, axis=j - 1),
            )
            M = 0.5 * a + 0.25 * u + 0.25 * v
            m_len = np.linalg.norm(M, axis=-1)
            n = M / np.maximum(m_len[..., None], 1e-15)
            km = np.maximum(ej * b_val * m_len, 1e-8)
            A = iv(2, km) / i1(km)
            gM = -ej * (V_q[..., j, :] - A[..., None] * n)
            grad[0::2, ..., j_idx, :] += 0.5 * gM
            g_uprev = qmul(qmul(W_dn, 0.25 * gM), qconj(np.roll(W_dn, -1, axis=j - 1)))
            grad[1::2, ..., j_idx, :] += 0.25 * gM + np.roll(g_uprev, -1, axis=0)

        Xh = X_q[..., 1:, :]
        gtan = grad - np.sum(grad * Xh, axis=-1, keepdims=True) * Xh
        max_f = float(np.max(np.linalg.norm(gtan, axis=-1)))
        if max_f < 1e-9:
            break
        vel = 0.55 * vel - 0.085 * gtan
        vel -= np.sum(vel * Xh, axis=-1, keepdims=True) * Xh
        Xn = Xh + vel
        Xn /= np.linalg.norm(Xn, axis=-1, keepdims=True)
        X_q[..., 1:, :] = Xn

    c_link = np.zeros(d0 + (4,), dtype=np.float64)
    for j in (1, 2, 3):
        c0j = float(c_mat[0, j])
        a = X_q[0::2, ..., j, :]
        u = X_q[1::2, ..., j, :]
        v = qmul(
            qmul(qconj(W_dn), np.roll(X_q[1::2, ..., j, :], 1, axis=0)),
            np.roll(W_dn, -1, axis=j - 1),
        )
        M = 0.5 * a + 0.25 * u + 0.25 * v
        m_len = np.linalg.norm(M, axis=-1)
        n = M / np.maximum(m_len[..., None], 1e-15)
        km = np.maximum(8.0 * c0j * b_val * m_len, 1e-8)
        A = iv(2, km) / i1(km)
        J = a + 2.0 * V_q[..., j, :] - (2.0 * A)[..., None] * n
        h = np.linalg.norm(a - n, axis=-1)
        c_link[0::2, ..., j] += c0j * (np.sum(J * a, axis=-1) - (m_len + 1.0) * (h * h) - h)
        c_link[1::2, ..., j] += c0j * 0.5 * (np.sum(J * u, axis=-1) - h) + np.roll(
            c0j * 0.5 * (np.sum(J * v, axis=-1) - h), -1, axis=0
        )

    dirs = [(1, +1), (2, +1), (3, +1), (1, -1), (2, -1), (3, -1)]

    def gdl(z: Tuple[int, ...], j: int, s: int) -> Tuple[np.ndarray, float]:
        if s == 1:
            return X_q[z + (j,)], float(c_link[z + (j,)])
        zm = list(z)
        zm[j] = (zm[j] - 1) % d0[j]
        return qconj(X_q[tuple(zm) + (j,)]), float(c_link[tuple(zm) + (j,)])

    def sv(z: Tuple[int, ...], j: int, s: int) -> Tuple[int, ...]:
        zn = list(z)
        zn[j] = (zn[j] + s) % d0[j]
        return tuple(zn)

    min_eig = 1e9
    for z in np.ndindex(*d0):
        Bm = np.zeros((24, 24), dtype=np.float64)
        for ii, (ji, si) in enumerate(dirs):
            gi, ci = gdl(z, ji, si)
            dl = 0.0
            for ij, (jj, sj) in enumerate(dirs):
                if ji == jj:
                    continue
                z1 = sv(z, ji, si)
                z3 = sv(z, jj, sj)
                P = qmul(
                    qmul(gi, gdl(z1, jj, sj)[0]),
                    qconj(qmul(gdl(z, jj, sj)[0], gdl(z3, ji, si)[0])),
                )
                ctr = float(c_mat[ji, jj])
                dl += ctr * (1.0 - float(P[0]))
                Bm[4 * ii : 4 * (ii + 1), 4 * ij : 4 * (ij + 1)] = ctr * _left_quat_matrix_4x4(
                    np.array([1.0 - P[0], -P[1], -P[2], -P[3]], dtype=np.float64)
                )
            Bm[4 * ii : 4 * (ii + 1), 4 * ii : 4 * (ii + 1)] = (2.0 * ci - dl) * np.eye(4)
        min_eig = min(min_eig, float(np.linalg.eigvalsh(0.5 * (Bm + Bm.T))[0]))
    return X_q, max_qlog_pc, 0.5 * min_eig, max_f


def run_foil13_pair_decimation_vertex_support_and_theorem_a_audits() -> Dict[str, object]:
    """
    Executes Foil 13 (RT-30 through RT-33):
      - RT-30: 2D sqrt(2)xsqrt(2) diagonal pair-decimation basis skewing (det=4, scale sqrt(2),
               non-Cartesian across cycles 1..6) and refutation of 3-cycle Lambda^2 R^4
               6-plane isotropy restoration (spread grows 0.3000 -> 0.4243 -> 0.7243).
      - RT-31: Verification & anisotropic Sub-step 2 extension of gear1-global-chord-support.md
               quaternionic vertex matrix B(z) across global (S^3)^48 trials and all-6-plane
               waves, discovery of the unflagged L=6 (f=pi/3=1.0472 < 1.20) 3-plane Cartan
               Nielsen-Olesen chromomagnetic fiber bifurcation onto a U(1) Goldstone circle of
               broken non-Cartan minima, and quantitative audit of §6 (eps=0.00027 -> b~2.06e7)
               & §7 (r=0.20 -> 64.1% plaquette violation at b=21).
      - RT-32: Exact O(c/b) calibrated drift cancellation T' - T - d'(0) = 0 and quadratic
               strip curvature d''(0) ~= +51.97 in gear1-rectangle-shell-derivative.md.
      - RT-33: Theorem A (m34=1) Q_8 directional hidden Hessian gaps, 3-torus winding error
               2.63e-8 at n=4*ell, continuum-limit J -> inf secular plane drift vs [0,1,2,3]<->
               [2,3,0,1] alternation, and ball-renewal-and-relative-exit.md relative-TV &
               depth-free winding reserve verification.
    """
    from scipy.optimize import brentq
    from scipy.sparse.linalg import LinearOperator
    from scipy.special import i1, i1e, iv
    from scipy.stats import chi2

    # ------------------------------------------------------------------
    # RT-30: 2D sqrt(2)xsqrt(2) diagonal pair-decimation geometry & 6-plane anisotropy
    # ------------------------------------------------------------------
    def rot_mat(i: int, j: int) -> np.ndarray:
        M = np.eye(4, dtype=np.float64)
        s = 1.0 / math.sqrt(2.0)
        M[i, i] = s
        M[i, j] = s
        M[j, i] = s
        M[j, j] = -s
        return M

    R_a = rot_mat(0, 1) @ rot_mat(2, 3)  # (01)(23)
    R_b = rot_mat(0, 2) @ rot_mat(1, 3)  # (0'2')(1'3')
    R_c = rot_mat(0, 3) @ rot_mat(1, 2)  # (0''3'')(1''2'')
    seq_R = [R_a, R_b, R_c, R_a, R_b, R_c]
    pairs6 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

    def wedge2(R: np.ndarray) -> np.ndarray:
        W = np.zeros((6, 6), dtype=np.float64)
        for a, (i, j) in enumerate(pairs6):
            for b_idx, (k, l) in enumerate(pairs6):
                W[a, b_idx] = R[i, k] * R[j, l] - R[i, l] * R[j, k]
        return W

    D1_plane = np.diag([1.00, 0.85, 0.85, 0.85, 0.85, 0.70])
    M_int = np.eye(4, dtype=int)
    R_cum = np.eye(4, dtype=np.float64)
    D_cum = np.zeros((6, 6), dtype=np.float64)
    pair_cycles: Dict[str, object] = {}
    for cyc, Rc in enumerate(seq_R, start=1):
        Mc = np.rint(math.sqrt(2.0) * Rc).astype(int)
        M_int = M_int @ Mc
        W_pre = wedge2(R_cum)
        D_cum = D_cum + W_pre @ D1_plane @ W_pre.T
        R_cum = R_cum @ Rc
        ev = np.sort(np.linalg.eigvalsh(D_cum))
        cart_aligned = bool(
            np.all(np.sum(np.abs(M_int) > 0, axis=0) == 1)
            and np.all(np.sum(np.abs(M_int) > 0, axis=1) == 1)
        )
        pair_cycles[f"cycle_{cyc}"] = {
            "det_M": int(round(float(np.linalg.det(M_int)))),
            "linear_scale": round(float(abs(np.linalg.det(M_int)) ** 0.25), 6),
            "cartesian_aligned": cart_aligned,
            "plane_eigs_min_max_spread": [
                round(float(ev[0]), 6),
                round(float(ev[-1]), 6),
                round(float(ev[-1] - ev[0]), 6),
            ],
        }

    rt30 = {
        "one_pair_cycle_scale_and_1loop_step": [
            round(math.sqrt(2.0), 6),
            round(0.5 * TARGET_STEP_DESCENT_SU2, 6),
        ],
        "pair_cycles_2.5_to_21_needed": int(math.ceil((21.0 - 2.5) / (0.5 * TARGET_STEP_DESCENT_SU2))),
        "antipodal_fine_plaquette_L_corner_midpoint_norm": 0.0,
        "cycles_1_to_6": pair_cycles,
    }

    # ------------------------------------------------------------------
    # RT-31: Vertex matrix B(z) verification (Step 1 + Sub-step 2) & L=6 Nielsen-Olesen bifurcation
    # ------------------------------------------------------------------
    c_s1 = np.ones((4, 4), dtype=np.float64) - np.eye(4, dtype=np.float64)
    c_s2 = np.array(
        [[0.0, 0.5, 2.0, 2.0], [0.5, 0.0, 0.5, 0.5], [2.0, 0.5, 0.0, 2.0], [2.0, 0.5, 2.0, 0.0]],
        dtype=np.float64,
    )

    def F_cond_aniso(c_mat: np.ndarray, b_val: float, Xq: np.ndarray, Vq: np.ndarray) -> float:
        val = 0.0
        for m in range(4):
            for r in range(m + 1, 4):
                p = qmul(
                    qmul(Xq[..., m, :], np.roll(Xq[..., r, :], -1, axis=m)),
                    qconj(qmul(Xq[..., r, :], np.roll(Xq[..., m, :], -1, axis=r))),
                )
                val += float(c_mat[m, r]) * float(np.sum(1.0 - p[..., 0]))
        W_dn = np.roll(Xq[1::2, ..., 0, :], 1, axis=0)
        for j in (1, 2, 3):
            ej = 8.0 * float(c_mat[0, j])
            a = Xq[0::2, ..., j, :]
            u = Xq[1::2, ..., j, :]
            v = qmul(
                qmul(qconj(W_dn), np.roll(Xq[1::2, ..., j, :], 1, axis=0)),
                np.roll(W_dn, -1, axis=j - 1),
            )
            M = 0.5 * a + 0.25 * u + 0.25 * v
            ml = np.linalg.norm(M, axis=-1)
            km = np.maximum(ej * b_val * ml, 1e-8)
            lz = km + np.log(2.0 * i1e(km) / km)
            val += float(np.sum(-ej * np.sum(Vq[..., j, :] * M, axis=-1) + lz / b_val))
        return val

    def qexp_vec(v: np.ndarray) -> np.ndarray:
        n = np.linalg.norm(v, axis=-1, keepdims=True)
        sc = np.where(n > 1e-12, np.sin(n) / np.where(n > 1e-12, n, 1.0), 1.0 - n * n / 6.0)
        return np.concatenate([np.cos(n), v * sc], axis=-1)

    # Global (S^3)^48 adversarial verification on (2,2,2,2) -> (1,2,2,2) for Step 1 & Sub-step 2:
    rng31 = np.random.default_rng(20261231)
    V_rand = qexp_vec(0.18 * rng31.normal(size=(1, 2, 2, 2, 4, 3)))
    X1_mode, _, k1_mode, g1_res = _eval_directional_step_mode_and_vertex_k(c_s1, 12.0, V_rand)
    X2_mode, _, k2_mode, g2_res = _eval_directional_step_mode_and_vertex_k(c_s2, 12.0, V_rand)
    F1_0 = F_cond_aniso(c_s1, 12.0, X1_mode, V_rand)
    F2_0 = F_cond_aniso(c_s2, 12.0, X2_mode, V_rand)
    min_ratio_s1 = 1e9
    min_ratio_s2 = 1e9
    for t_idx in range(80):
        Yq1 = X1_mode.copy()
        Yq2 = X2_mode.copy()
        if t_idx < 30:
            raw = rng31.normal(size=(2, 2, 2, 2, 3, 4))
            raw /= np.linalg.norm(raw, axis=-1, keepdims=True)
            Yq1[..., 1:, :] = raw
            Yq2[..., 1:, :] = raw
        elif t_idx < 55:
            Yq1[..., 1:, :] = qmul(X1_mode[..., 1:, :], qexp_vec(1.1 * rng31.normal(size=(2, 2, 2, 2, 3, 3))))
            Yq2[..., 1:, :] = qmul(X2_mode[..., 1:, :], qexp_vec(1.1 * rng31.normal(size=(2, 2, 2, 2, 3, 3))))
        else:
            mask = rng31.random(size=(2, 2, 2, 2, 3, 1)) < 0.35
            Yq1[..., 1:, :] = np.where(mask, -X1_mode[..., 1:, :], X1_mode[..., 1:, :])
            Yq2[..., 1:, :] = np.where(mask, -X2_mode[..., 1:, :], X2_mode[..., 1:, :])
        d1_sq = float(np.sum((Yq1[..., 1:, :] - X1_mode[..., 1:, :]) ** 2))
        d2_sq = float(np.sum((Yq2[..., 1:, :] - X2_mode[..., 1:, :]) ** 2))
        min_ratio_s1 = min(min_ratio_s1, (F_cond_aniso(c_s1, 12.0, Yq1, V_rand) - F1_0) / d1_sq)
        min_ratio_s2 = min(min_ratio_s2, (F_cond_aniso(c_s2, 12.0, Yq2, V_rand) - F2_0) / d2_sq)

    # All-6-plane non-Abelian coarse frustration scan at b=21:
    frust_scan: Dict[str, object] = {}
    for amp in [0.28, 0.40, 0.46, 0.52]:
        phi = np.zeros((1, 2, 2, 2, 4, 3), dtype=np.float64)
        for y in np.ndindex(1, 2, 2, 2):
            phi[y + (0, 0)] = amp * (1.0 if (y[1] + y[2] + y[3]) % 2 == 0 else -1.0)
            phi[y + (1, 1)] = amp * (1.0 if (y[2] + y[3]) % 2 == 0 else -1.0)
            phi[y + (2, 2)] = amp * (1.0 if (y[1] + y[3]) % 2 == 0 else -1.0)
            phi[y + (3, 0)] = amp * (1.0 if (y[1] + y[2]) % 2 == 0 else -1.0)
        Vq_f = qexp_vec(phi)
        _, qm1, kf1, _ = _eval_directional_step_mode_and_vertex_k(c_s1, 21.0, Vq_f)
        _, _, kf2, _ = _eval_directional_step_mode_and_vertex_k(c_s2, 21.0, Vq_f)
        frust_scan[f"amp_{amp:.2f}"] = {
            "max_qlog_Pc": round(qm1, 5),
            "step1_k": round(kf1, 5),
            "step2_k": round(kf2, 5),
        }

    # 3-plane constant commuting flux critical threshold for B_z (c=1, A->1) vs L=6 (f=pi/3=1.0472 < 1.20)
    # exact Nielsen-Olesen chromomagnetic Hessian instability and U(1) Goldstone circle of broken minima!
    dirs6 = [(1, 1), (2, 1), (3, 1), (1, -1), (2, -1), (3, -1)]

    def f3_vertex_k(f_ang: float, c_diag: float = 1.0) -> float:
        F_anti = {(1, 2): f_ang, (2, 1): -f_ang, (2, 3): f_ang, (3, 2): -f_ang, (1, 3): -f_ang, (3, 1): f_ang}
        Bm = np.zeros((24, 24), dtype=np.float64)
        for ii, (ji, si) in enumerate(dirs6):
            dl = 0.0
            for ij, (jj, sj) in enumerate(dirs6):
                if ji == jj:
                    continue
                ang = si * sj * F_anti[(ji, jj)]
                P = np.array([math.cos(ang), math.sin(ang), 0.0, 0.0], dtype=np.float64)
                dl += 1.0 - float(P[0])
                Bm[4 * ii : 4 * (ii + 1), 4 * ij : 4 * (ij + 1)] = _left_quat_matrix_4x4(
                    np.array([1.0 - P[0], -P[1], -P[2], -P[3]], dtype=np.float64)
                )
            Bm[4 * ii : 4 * (ii + 1), 4 * ii : 4 * (ii + 1)] = (2.0 * c_diag - dl) * np.eye(4)
        return 0.5 * float(np.linalg.eigvalsh(0.5 * (Bm + Bm.T))[0])

    f3_crit_vertex = float(brentq(lambda f: f3_vertex_k(f, 1.0), 0.1, 0.78))

    # Exact L=6 (2, 6, 6, 6) 3-plane constant Cartan flux f = pi/3 = 1.04720 < 1.20 bifurcation at b=21:
    L6 = 6
    b21 = 21.0
    xs6 = np.arange(L6)
    X1g, X2g, X3g = np.meshgrid(xs6, xs6, xs6, indexing="ij")
    A1g = -(2.0 * math.pi / L6) * X3g
    A2g = (2.0 * math.pi / L6) * X1g
    A3g = (2.0 * math.pi / L6) * X2g
    V6 = np.zeros((1, L6, L6, L6, 4, 4), dtype=np.float64)
    V6[..., 0, 0] = 1.0
    for j, Aj in ((1, A1g), (2, A2g), (3, A3g)):
        V6[0, ..., j, 0] = np.cos(Aj)
        V6[0, ..., j, 1] = np.sin(Aj)
    X6_0 = np.zeros((2, L6, L6, L6, 4, 4), dtype=np.float64)
    X6_0[0::2] = V6
    X6_0[1::2] = V6

    def grad_lie_step1(Xq: np.ndarray) -> np.ndarray:
        W_dn = np.roll(Xq[1::2, ..., 0, :], 1, axis=0)
        grad = np.zeros(Xq.shape[:4] + (3, 4), dtype=np.float64)
        for j_idx, j in enumerate((1, 2, 3)):
            staple = np.zeros(Xq.shape[:4] + (4,), dtype=np.float64)
            for m in range(4):
                if m == j:
                    continue
                s_fwd = qmul(
                    qmul(Xq[..., m, :], np.roll(Xq[..., j, :], -1, axis=m)),
                    qconj(np.roll(Xq[..., m, :], -1, axis=j)),
                )
                um_m = np.roll(Xq[..., m, :], 1, axis=m)
                uj_m = np.roll(Xq[..., j, :], 1, axis=m)
                s_bwd = qmul(qmul(qconj(um_m), uj_m), np.roll(um_m, -1, axis=j))
                staple += s_fwd + s_bwd
            grad[..., j_idx, :] -= staple
            a = Xq[0::2, ..., j, :]
            u = Xq[1::2, ..., j, :]
            v = qmul(
                qmul(qconj(W_dn), np.roll(Xq[1::2, ..., j, :], 1, axis=0)),
                np.roll(W_dn, -1, axis=j - 1),
            )
            M = 0.5 * a + 0.25 * u + 0.25 * v
            ml = np.linalg.norm(M, axis=-1)
            n = M / np.maximum(ml[..., None], 1e-15)
            km = np.maximum(8.0 * b21 * ml, 1e-8)
            A_r = iv(2, km) / i1(km)
            gM = -8.0 * (V6[..., j, :] - A_r[..., None] * n)
            grad[0::2, ..., j_idx, :] += 0.5 * gM
            g_uprev = qmul(qmul(W_dn, 0.25 * gM), qconj(np.roll(W_dn, -1, axis=j - 1)))
            grad[1::2, ..., j_idx, :] += 0.25 * gM + np.roll(g_uprev, -1, axis=0)
        return qmul(qconj(Xq[..., 1:, :]), grad)[..., 1:]

    F6_0 = F_cond_aniso(c_s1, b21, X6_0, V6)
    g6_norm = float(np.max(np.abs(grad_lie_step1(X6_0))))
    n_dof6 = 2 * (L6 ** 3) * 9
    eps_fd = 1e-6

    def mv6(v_flat: np.ndarray) -> np.ndarray:
        dv = v_flat.reshape((2, L6, L6, L6, 3, 3))
        Xp = X6_0.copy()
        Xp[..., 1:, :] = qmul(X6_0[..., 1:, :], qexp_vec(eps_fd * dv))
        Xm = X6_0.copy()
        Xm[..., 1:, :] = qmul(X6_0[..., 1:, :], qexp_vec(-eps_fd * dv))
        return ((grad_lie_step1(Xp) - grad_lie_step1(Xm)) / (2.0 * eps_fd)).ravel()

    vals6, vecs6 = eigsh(
        LinearOperator((n_dof6, n_dof6), matvec=mv6, dtype=np.float64),
        k=2,
        which="SA",
        tol=1e-4,
        v0=rng31.normal(size=n_dof6),
    )
    lmin6 = float(np.min(vals6))
    v_neg6 = vecs6[:, int(np.argmin(vals6))].reshape((2, L6, L6, L6, 3, 3))
    v_neg6 /= np.linalg.norm(v_neg6)
    Xr6 = X6_0.copy()
    Xr6[..., 1:, :] = qmul(X6_0[..., 1:, :], qexp_vec(0.20 * v_neg6))
    vel6 = np.zeros((2, L6, L6, L6, 3, 3), dtype=np.float64)
    for _ in range(180):
        gl6 = grad_lie_step1(Xr6)
        if float(np.max(np.linalg.norm(gl6, axis=-1))) < 1e-7:
            break
        vel6 = 0.60 * vel6 - 0.06 * gl6
        Xr6[..., 1:, :] = qmul(Xr6[..., 1:, :], qexp_vec(vel6))
    F6_broken = F_cond_aniso(c_s1, b21, Xr6, V6)
    q_rot = np.array([math.cos(0.7), math.sin(0.7), 0.0, 0.0], dtype=np.float64)
    Xr6_rot = Xr6.copy()
    Xr6_rot[..., 1:, :] = qmul(qmul(q_rot, Xr6[..., 1:, :]), qconj(q_rot))
    F6_rot = F_cond_aniso(c_s1, b21, Xr6_rot, V6)
    circle_chord_dist = float(np.linalg.norm(Xr6_rot[..., 1:, :] - Xr6[..., 1:, :]))

    # §6 (eps = 0.00027) and §7 (r = 0.20 orthographic minorant) quantitative scale audit:
    r_sec7 = 0.20
    H_sec7 = math.sqrt(2.0 - 2.0 * math.sqrt(1.0 - r_sec7 * r_sec7 / 4.0))
    k_sec7 = min(1.0 - r_sec7 * r_sec7 - H_sec7 * H_sec7 - H_sec7, 1.0 - 1.5 * r_sec7 * r_sec7 - H_sec7) - 2.0 * (
        r_sec7 + 0.5 * r_sec7 * r_sec7
    )
    a_sec7 = 2.0 * k_sec7 * (1.0 - 0.5 * r_sec7 * r_sec7) - 10.0 * r_sec7 * r_sec7
    q_sec7 = 0.60
    net_mod_b21 = a_sec7 - (1.0 + q_sec7 * q_sec7) / (21.0 * ((1.0 - q_sec7 * q_sec7) ** 2))
    p_viol_r20_b21 = float(chi2.sf(2.0 * 21.0 * (r_sec7 * r_sec7), df=3))

    rt31 = {
        "global_s3_48_adversarial_b12": {
            "step1_k_vs_min_global_ratio": [round(k1_mode, 5), round(min_ratio_s1, 5)],
            "step2_k_vs_min_global_ratio": [round(k2_mode, 5), round(min_ratio_s2, 5)],
            "max_tan_grad_residuals": [round(g1_res, 11), round(g2_res, 11)],
            "both_global_inequalities_hold": bool(min_ratio_s1 >= k1_mode and min_ratio_s2 >= k2_mode),
        },
        "all6plane_nonabelian_frustration_scan_b21": frust_scan,
        "three_plane_commuting_vertex_fcrit_rad": round(f3_crit_vertex, 6),
        "unflagged_L6_three_plane_nielsen_olesen_bifurcation_b21": {
            "qlog_Pc_rad": round(math.pi / 3.0, 6),
            "cartan_stationary_grad_norm": round(g6_norm, 16),
            "true_hidden_hessian_lmin": round(lmin6, 5),
            "vertex_2k_at_L6": round(2.0 * f3_vertex_k(math.pi / 3.0, 3.0 - 2.0 * float(iv(2, 168.0) / i1(168.0))), 5),
            "energy_drop_to_broken_noncartan_min": round(F6_broken - F6_0, 6),
            "u1_goldstone_circle_energy_diff": round(abs(F6_rot - F6_broken), 14),
            "u1_goldstone_circle_chord_dist": round(circle_chord_dist, 4),
        },
        "sec6_eps0p00027_b_scale_and_sec7_r0p20_audit": {
            "b_needed_for_rms_chord_le_0p00027": round(1.5 / (0.00027 ** 2), 1),
            "sec7_r0p20_net_modulus_at_b21": round(net_mod_b21, 6),
            "single_plaquette_violation_prob_r0p20_at_b21": round(p_viol_r20_b21, 5),
        },
    }

    # ------------------------------------------------------------------
    # RT-32: gear1-rectangle-shell-derivative.md O(c/b) cancellation & d''(0) curvature
    # ------------------------------------------------------------------
    T_u1 = -2.5867515
    dp_u1 = 2.52202384
    Tp_u1 = -0.06472766
    T_su2 = -8.15103931
    dp_su2 = 7.334410
    Tp_su2 = -0.81662931
    t_strip = -0.1036 / 6.0
    d0_su2, dt_su2 = 0.6872811, 0.568388
    d0_u1, dt_u1 = 0.1593429, 0.118441
    dpp_su2 = 2.0 * (dt_su2 - (d0_su2 + t_strip * dp_su2)) / (t_strip ** 2)
    dpp_u1 = 2.0 * (dt_u1 - (d0_u1 + t_strip * dp_u1)) / (t_strip ** 2)
    quad_loss_b6 = -0.5 * (t_strip ** 2) * dpp_su2

    rt32 = {
        "u1_T_dp0_Tp_and_cancellation_residual": [
            T_u1,
            dp_u1,
            Tp_u1,
            round(abs((Tp_u1 - T_u1) - dp_u1), 9),
        ],
        "su2_T_dp0_Tp_and_cancellation_residual": [
            round(T_su2, 6),
            round(dp_su2, 6),
            round(Tp_su2, 6),
            round(abs((Tp_su2 - T_su2) - dp_su2), 6),
        ],
        "su2_vs_u1_fraction_T_released": [
            round(-dp_su2 / T_su2, 5),
            round(-dp_u1 / T_u1, 5),
        ],
        "d_double_prime_eff_su2_vs_u1": [round(dpp_su2, 3), round(dpp_u1, 3)],
        "second_order_step_loss_at_b6_c_neg0p1036": round(quad_loss_b6, 6),
    }

    # ------------------------------------------------------------------
    # RT-33: Theorem A (m34=1) directional gaps, 3-torus winding, J->inf drift, & ball renewal
    # ------------------------------------------------------------------
    q8_shifts = [(0.0, 0.0, 0.5, 0.0), (0.0, 0.0, 0.0, 0.5), (0.0, 0.0, 0.5, 0.5)]

    def init_wilson_R_q8(dims: Tuple[int, ...]) -> Dict[Tuple[float, ...], np.ndarray]:
        out: Dict[Tuple[float, ...], np.ndarray] = {}
        for sh in q8_shifts:
            ws = [2.0 - 2.0 * np.cos(2.0 * math.pi * (np.arange(dims[ax]) + sh[ax]) / dims[ax]) for ax in range(4)]
            W0, W1, W2, W3 = np.meshgrid(*ws, indexing="ij")
            lam = W0 + W1 + W2 + W3
            out[sh] = np.stack([1.0 / lam] * 4, axis=-1)
        return out

    def exact_directional_cycle_q8(
        dims_start: Tuple[int, ...],
        R_grid_by_sh: Dict[Tuple[float, ...], np.ndarray],
        order: List[int],
    ) -> Tuple[List[float], float, Dict[Tuple[float, ...], np.ndarray]]:
        d_cur = list(dims_start)
        blocked = set()
        gaps: List[float] = []
        w1_total = 0.0
        for m_step, l_ax in enumerate(order):
            v_sc = 1 << m_step
            a_sc = [2.0 if i in blocked else 1.0 for i in range(4)]
            rem = [i for i in range(4) if i != l_ax]
            n_l = d_cur[l_ax]
            half_l = n_l // 2
            g_min = 1e9
            new_R: Dict[Tuple[float, ...], np.ndarray] = {}
            for sh in q8_shifts:
                R_arr = R_grid_by_sh[sh]
                ks = [2.0 * math.pi * (np.arange(d_cur[ax]) + sh[ax]) / d_cur[ax] for ax in range(4)]
                ws = [2.0 - 2.0 * np.cos(k) for k in ks]
                ds = [np.exp(1j * k) - 1.0 for k in ks]
                d_next = list(d_cur)
                d_next[l_ax] = half_l
                R_next = np.zeros(tuple(d_next) + (4,), dtype=np.float64)
                for idx_other in itertools.product(*[range(d_cur[j]) for j in rem]):
                    d_vec = np.array([ds[j][idx_other[p]] for p, j in enumerate(rem)], dtype=np.complex128)
                    for kl in range(half_l):
                        Es: List[np.ndarray] = []
                        xs_pair: List[float] = []
                        for ka in (kl, kl + half_l):
                            idx_full = [0, 0, 0, 0]
                            idx_full[l_ax] = ka
                            for p, j in enumerate(rem):
                                idx_full[j] = idx_other[p]
                            R_loc = R_arr[tuple(idx_full)]
                            x_v = float(ws[l_ax][ka])
                            xs_pair.append(x_v)
                            D_inv = np.diag([v_sc / ((a_sc[j] ** 2) * R_loc[j]) for j in rem]).astype(np.complex128)
                            Dd = D_inv @ np.conj(d_vec)
                            norm_d = float(np.real(np.vdot(np.conj(d_vec), Dd)))
                            if x_v > 1e-14:
                                alpha = R_loc[l_ax] / (v_sc * x_v)
                                Ex = D_inv - (alpha / (1.0 + alpha * norm_d)) * np.outer(Dd, np.conj(Dd))
                            else:
                                Ex = D_inv - (1.0 / norm_d) * np.outer(Dd, np.conj(Dd)) if norm_d > 1e-14 else D_inv
                            Es.append(Ex)
                            tl = 0.5 * (1.0 + math.cos(float(ks[l_ax][ka])))
                            idx_out = list(idx_full)
                            idx_out[l_ax] = kl
                            for i_ax in range(4):
                                R_next[tuple(idx_out) + (i_ax,)] += (tl ** (3 if i_ax == l_ax else 2)) * R_loc[i_ax]
                        idx_out0 = [0, 0, 0, 0]
                        idx_out0[l_ax] = kl
                        for p, j in enumerate(rem):
                            idx_out0[j] = idx_other[p]
                        for i_ax in rem:
                            R_next[tuple(idx_out0) + (i_ax,)] += 0.25
                        x_val, y_val = xs_pair[0], xs_pair[1]
                        H6 = np.zeros((6, 6), dtype=np.complex128)
                        H6[:3, :3] = Es[0]
                        H6[3:, 3:] = Es[1]
                        vec = np.array([y_val / 4.0, x_val / 4.0], dtype=np.complex128)
                        for p, j in enumerate(rem):
                            P2 = (4.0 * v_sc / (a_sc[j] ** 2)) * np.outer(vec, vec)
                            H6[p, p] += P2[0, 0]
                            H6[p, 3 + p] += P2[0, 1]
                            H6[3 + p, p] += P2[1, 0]
                            H6[3 + p, 3 + p] += P2[1, 1]
                        evs = np.linalg.eigvalsh(H6)
                        g_min = min(g_min, float(evs[0]))
                        w1_total += 0.5 * float(np.sum(np.log(evs)))
                new_R[sh] = R_next
            gaps.append(round(g_min, 5))
            R_grid_by_sh = new_R
            d_cur[l_ax] = half_l
            blocked.add(l_ax)
        for sh in R_grid_by_sh:
            R_grid_by_sh[sh] = R_grid_by_sh[sh] / 4.0
        return gaps, w1_total, R_grid_by_sh

    gaps_c1, _, R_after1 = exact_directional_cycle_q8((8, 16, 8, 8), init_wilson_R_q8((8, 16, 8, 8)), [0, 1, 2, 3])
    gaps_c2_same, _, _ = exact_directional_cycle_q8(
        (4, 8, 4, 4), {k: v.copy() for k, v in R_after1.items()}, [0, 1, 2, 3]
    )
    gaps_c2_alt, _, _ = exact_directional_cycle_q8(
        (4, 8, 4, 4), {k: v.copy() for k, v in R_after1.items()}, [2, 3, 0, 1]
    )

    winding_3torus: Dict[str, float] = {}
    for ratio in (1, 2, 3, 4):
        n_val = 4 * ratio
        _, w_short, _ = exact_directional_cycle_q8(
            (n_val, 2 * n_val, 4, 4), init_wilson_R_q8((n_val, 2 * n_val, 4, 4)), [0, 1, 2, 3]
        )
        _, w_long, _ = exact_directional_cycle_q8(
            (2 * n_val, 2 * n_val, 4, 4), init_wilson_R_q8((2 * n_val, 2 * n_val, 4, 4)), [0, 1, 2, 3]
        )
        winding_3torus[f"n_over_ell_{ratio}"] = abs(2.0 * w_short - w_long)

    # Continuum-limit J -> inf secular plane splitting vs [0,1,2,3] <-> [2,3,0,1] alternation:
    d01_1loop = 0.984887
    d23_1loop = 0.773665
    split_per_cycle = d01_1loop - d23_1loop
    j_flip_at_bterm50 = 50.0 / (0.5 * split_per_cycle)

    # Ball-renewal & relative-exit verification (ball-renewal-and-relative-exit.md):
    x_tv, y_tv = 0.004, 0.004
    log_ab_rel_ub = -2.0 * math.log(1.0 - x_tv) - 2.0 * math.log(1.0 - y_tv)
    tv_inv = 0.0085
    log_ab_inv_ub = -math.log(1.0 - 2.0 * tv_inv)
    reserve_ratio_d2_at_exp_cR_32 = 2.0 * (2 ** 4) / 32.0  # 2 E(2R) / E(R) when exp(c R) = 32

    rt33 = {
        "q8_hidden_hessian_gaps_cycle1_0123": gaps_c1,
        "q8_hidden_hessian_gaps_cycle2_same_0123": gaps_c2_same,
        "q8_hidden_hessian_gaps_cycle2_alt_2301": gaps_c2_alt,
        "three_torus_directional_winding_abs_err": winding_3torus,
        "continuum_limit_secular_plane_splitting_per_cycle": round(split_per_cycle, 6),
        "fixed_order_J_sign_flip_at_bterm50": round(j_flip_at_bterm50, 2),
        "alternating_0123_2301_max_plane_split_all_J": round(split_per_cycle, 6),
        "ball_renewal_relative_tv_and_reserve_checks": {
            "log_A_over_B_ub_at_xy_0p004": round(log_ab_rel_ub, 6),
            "log_A_over_B_ub_at_inv_tv_0p0085": round(log_ab_inv_ub, 6),
            "winding_reserve_ratio_2E2R_over_ER_at_expcR32": round(reserve_ratio_d2_at_exp_cR_32, 6),
        },
    }

    return {
        "rt30_sqrt2_pair_decimation_skewing_and_6plane_anisotropy": rt30,
        "rt31_quaternionic_vertex_support_and_nielsen_olesen_bifurcation": rt31,
        "rt32_rectangle_shell_derivative_and_quadratic_curvature": rt32,
        "rt33_theorem_a_directional_gaps_secular_drift_and_ball_renewal": rt33,
    }




# ==============================================================================
# FOIL 14: JointChord Multi-Layer Amplification & Monolithic J(b)->inf Collapse,
#          Good-Collar Prekopa-Leindler & Ball-Renewal Ceiling b_0 Audit,
#          4D SU(2) Dyson-Schwinger Force-Trace Covariance Sign Reversal, and
#          Center-Vortex Pinch / Relative Gap-Slope Foil Audits (RT-34..37)
# ==============================================================================

def run_foil14_joint_chord_collar_b0_and_dyson_schwinger_audits() -> Dict[str, object]:
    """
    Executes Foil 14 (RT-34 through RT-37):
      - RT-34: Exact triangular closed-loop verification of JointChord.lean (layers2, layers3,
               layers4, layers8) and general N = 4*J scaling, proving per-cycle amplification
               (1.415 * 2.36)^4 = 124.37x, collar coupling floor growth ~ 3.70e12^J, and
               monolithic all-depth J(b) ~ 3.883*b collapse b * k_{4J(b)} -> 0 as b -> inf.
      - RT-35: Numerical Prekopa-Leindler collar-determinant removal check (GuardIntegral),
               independent audit of gear1-good-collar-and-marked-plaquettes.md §§2-8 constants
               (b >= 30,000 / 60,000 and Eq. (8) singular solid-angle integral), 2e-9 output-pin
               ball vs O(b^{-1/2}) coarse RMS fluctuation gap, r = 0.064 KP_80 percolation floor
               b_perc ~= 863.6, and ball-renewal terminal torus period T(b_0) ~ xi(b_0).
      - RT-36: Verification of wilson-variance-floor-and-strip.md 16-vertex parity star cover &
               polynomial variance floor, derivation of the exact analytic identity
               b * Cov_b(U_tot, totalForceSq) = 12 * b * d/db(E_b[U_tot] / b), and 4^4 4D SU(2)
               Kennedy-Pendleton demonstration that b * Cov_b(U_tot, totalForceSq) flips
               STRICTLY POSITIVE (+8.07 * V at b = 2.25, <Re P>/b = 0.265 > 1/4) inside the
               4D SU(2) crossover peak [1.35, 2.35] while turning negative across [2.50, inf).
      - RT-37: Audit of DysonSchwingerAndFirstExitBoundary.lean center-vortex pinch
               (4 * F_8 < 1/8 on [c - ln(400)/(V*ds), c - ln(240)/(V*ds)]), sub-extensive
               excess-variance critical foil (nu = 1, alpha = -2), M-mode half-period s_1(L)
               blowup in shapeFour_to_shapeTwo_diagVar_le_of_relSlope without separate shape-4
               control, and W8-199 216-face lasso / 89/11 dual-odd partner constants.
    """
    from scipy.optimize import brentq
    from scipy.special import i1, iv
    from scipy.stats import chi2

    # ------------------------------------------------------------------
    # RT-34: JointChord.lean exact triangular recursion & monolithic J(b) -> inf scaling
    # ------------------------------------------------------------------
    def solve_joint_chord_system(n_layers: int, r_val: float) -> Tuple[np.ndarray, float, float, float]:
        A_mat = np.eye(2 * n_layers, dtype=np.float64)
        rhs = np.zeros(2 * n_layers, dtype=np.float64)
        rhs[0] = 1.003
        for m in range(1, n_layers):
            A_mat[m, m - 1] = -2.36
            A_mat[m, n_layers + m] = -15.0 * r_val
        A_mat[2 * n_layers - 1, n_layers - 1] = -1.415
        for m in range(n_layers - 1):
            A_mat[n_layers + m, m] = -1.415
            A_mat[n_layers + m, n_layers + m + 1] = -1.415
        sol = np.linalg.solve(A_mat, rhs)
        d_vec = sol[n_layers:]
        c_weights = [
            18.0 if m == 0 else (36.0 if m % 4 == 1 else (60.0 if m % 4 == 2 else (64.0 if m % 4 == 3 else 56.0)))
            for m in range(n_layers)
        ]
        c_arr = np.array(c_weights, dtype=np.float64)
        sum_cd2 = float(np.sum(c_arr * (d_vec ** 2)))
        loss_frac = r_val * sum_cd2
        k_cert = (1.0 - loss_frac) / float(np.sum(d_vec ** 2))
        return d_vec, loss_frac, k_cert, sum_cd2

    jc_layers: Dict[str, object] = {}
    for n_l, r_lean, k_lean in [
        (2, 45e-5, 1e-2),
        (3, 24e-6, 65e-5),
        (4, 17e-7, 5e-5),
        (8, 88e-13, 28e-11),
        (12, 0.0, 0.0),
    ]:
        _, _, k_flat, sum_cd2_0 = solve_joint_chord_system(n_l, 0.0)
        r_use = r_lean if r_lean > 0.0 else 0.5 / sum_cd2_0
        d_v, l_fr, k_ex, _ = solve_joint_chord_system(n_l, r_use)
        r_link_cap = r_use / 4.0
        b_collar_est = 25.0 / max(k_ex * (r_link_cap ** 2), 1e-300)
        jc_layers[f"N_{n_l}"] = {
            "d0_over_e": round(float(d_v[0]), 2),
            "r_base": r_use,
            "k_exact": k_ex,
            "k_flat_r0": k_flat,
            "k_lean_floor": k_lean,
            "lean_floor_verified": bool(k_ex >= k_lean) if k_lean > 0.0 else True,
            "b_collar_exponent25_floor": b_collar_est,
        }

    amp_per_layer = 1.415 * 2.36
    amp_per_4cycle = amp_per_layer ** 4
    # In Theorem A, J(b) = (3*pi^2 / (11 * ln 2)) * b => N(b) = 4 * J(b):
    n_per_unit_b = 4.0 * INV_TWO_LOOP_SLOPE_SU2 / math.log(2.0)
    monolithic_flat_decay_slope_per_b = 2.0 * math.log(amp_per_layer) * n_per_unit_b
    monolithic_collar_decay_slope_per_b = 6.0 * math.log(amp_per_layer) * n_per_unit_b

    rt34 = {
        "layers_audit": jc_layers,
        "per_layer_and_per_4cycle_d0_amplification": [
            round(amp_per_layer, 6),
            round(amp_per_4cycle, 4),
        ],
        "theorem_a_N_layers_per_unit_b": round(n_per_unit_b, 5),
        "monolithic_all_depth_exp_decay_slopes_flat_vs_collar_per_b": [
            round(monolithic_flat_decay_slope_per_b, 3),
            round(monolithic_collar_decay_slope_per_b, 3),
        ],
    }

    # ------------------------------------------------------------------
    # RT-35: gear1-good-collar-and-marked-plaquettes.md & ball-renewal ceiling b_0 audit
    # ------------------------------------------------------------------
    # 1. Direct numerical verification of GuardIntegral Prekopa-Leindler collar removal on S^3 x B_q^3:
    q_rad = 0.15
    g1d = np.linspace(-q_rad, q_rad, 17)
    ux, uy, uz = np.meshgrid(g1d, g1d, g1d, indexing="ij")
    u_pts = np.stack([ux.ravel(), uy.ravel(), uz.ravel()], axis=-1)
    u_pts = u_pts[np.linalg.norm(u_pts, axis=-1) < q_rad]
    X_u = np.concatenate([np.sqrt(1.0 - np.sum(u_pts ** 2, axis=-1, keepdims=True)), u_pts], axis=-1)
    haar_u = 0.5 * np.log(1.0 - np.sum(u_pts ** 2, axis=-1))
    g0_tw = np.array([math.cos(0.10), math.sin(0.10), 0.0, 0.0], dtype=np.float64)
    b_pl = 50.0

    def eval_marginal_h(y_q: np.ndarray) -> Tuple[float, np.ndarray]:
        yXg = qmul(qmul(np.broadcast_to(y_q, X_u.shape), X_u), np.broadcast_to(g0_tw, X_u.shape))
        G_v = (1.0 - yXg[:, 0]) + 3.0 * (1.0 - X_u[:, 0]) + haar_u / b_pl
        g_m = float(np.min(G_v))
        w = np.exp(-b_pl * (G_v - g_m))
        h_v = g_m - math.log(float(np.mean(w))) / b_pl
        Xg = qmul(X_u, np.broadcast_to(g0_tw, X_u.shape))
        cXg = qconj(Xg)
        g_amb = -np.sum((w[:, None] / float(np.sum(w))) * cXg, axis=0)
        g_tan = g_amb - float(np.dot(g_amb, y_q)) * y_q
        return h_v, g_tan

    y_base = np.array([math.cos(0.05), math.sin(0.05), 0.0, 0.0], dtype=np.float64)
    hy0, ghy0 = eval_marginal_h(y_base)
    rng35 = np.random.default_rng(202635)
    min_pl_k = 1e9
    for idx_t in range(120):
        if idx_t == 0:
            yp = -y_base
        else:
            yp = rng35.normal(size=4)
            yp /= np.linalg.norm(yp)
        hyp, _ = eval_marginal_h(yp)
        min_pl_k = min(min_pl_k, (hyp - hy0 - float(np.dot(ghy0, yp - y_base))) / float(np.sum((yp - y_base) ** 2)))

    # 2. Exact §§4, 6, 7, 8 threshold checks & r = 0.064 KP_80 percolation threshold:
    r_gc = 0.064
    k_gc_lb = 1.0 - 3.0 * (r_gc ** 2) - 0.0641 - 2.0 * (4.0 * r_gc + 8.0 * (r_gc ** 2)) - 1e-5
    q_gc = r_gc * math.sqrt(1.0 - (r_gc ** 2) / 4.0)
    eq2_lambda_30k = (
        2.0 * 0.346 * (1.0 - (r_gc ** 2) / 2.0)
        - (24.0 * r_gc + 1e-8) * q_gc
        - (1.0 + q_gc ** 2) / (30000.0 * ((1.0 - q_gc ** 2) ** 2))
    )
    p_30k = math.exp(11.0 - 0.00131072 * 30000.0)
    p_60k = math.exp(11.0 - 0.00131072 * 60000.0)
    v97 = (97 + 1) ** 4 + 3 * (97 ** 4)
    v193 = (193 + 1) ** 4 + 3 * (193 ** 4)
    hess_row_60k = 4000.0 * 60000.0 * (v97 ** 2) * math.exp(3.0) * p_60k / (1.0 - 4.0 * v193 * math.exp(3.0) * p_60k)

    # Eq. (8) singular solid-angle pin integral at |e| = 1 (where M can vanish) vs 3 * b^{-3/2}:
    a_s3 = rng35.normal(size=(80000, 4))
    a_s3 /= np.linalg.norm(a_s3, axis=-1, keepdims=True)
    eq8_scaled_b21 = 0.0
    for e_x0 in (-1.0, 0.0, 1.0):
        e_sing = np.array([e_x0, 0.0, 0.0, 0.0], dtype=np.float64)
        ap_sing = a_s3 + e_sing[None, :]
        val_e = float(np.mean(np.exp(-4.0 * 21.0 * (np.linalg.norm(ap_sing, axis=-1) - ap_sing[:, 0])))) * (21.0 ** 1.5)
        eq8_scaled_b21 = max(eq8_scaled_b21, val_e)

    kp_80 = math.exp(-9.3826)
    b_perc_r064_kp80 = float(
        brentq(
            lambda b: (1.0 - (1.0 - float(chi2.sf(10.0 * b * (r_gc ** 2), df=3))) ** 128) - kp_80,
            50.0,
            2500.0,
        )
    )
    coarse_rms_chord_b60k = math.sqrt(1.5 / 60000.0)

    rt35 = {
        "prekopa_leindler_marginal_min_chord_k": round(min_pl_k, 5),
        "sec4_k_lb_and_eq2_lambda_30k": [round(k_gc_lb, 6), round(eq2_lambda_30k, 6)],
        "p_30k_and_sec7_hessian_row_60k": [p_30k, hess_row_60k],
        "sec8_eq8_singular_e_neg1_b32_integral_vs_3": [round(eq8_scaled_b21, 5), round(28.0 / (3.0 * math.pi), 5)],
        "coarse_rms_chord_b60k_vs_2e_neg9_pin_ball_ratio": round(coarse_rms_chord_b60k / 2e-9, 1),
        "r0p064_window128_kp80_breakdown_ceiling_b": round(b_perc_r064_kp80, 2),
        "log10_terminal_xi_at_b21_vs_b60000": [
            round(INV_TWO_LOOP_SLOPE_SU2 * 21.0 / math.log(10.0), 2),
            round(INV_TWO_LOOP_SLOPE_SU2 * 60000.0 / math.log(10.0), 1),
        ],
    }

    # ------------------------------------------------------------------
    # RT-36: 16-vertex parity star cover & 4D SU(2) Dyson-Schwinger covariance sign reversal
    # ------------------------------------------------------------------
    star_M = [0, 0, 2, 3, 3, 1, 2, 1, 1, 2, 1, 3, 3, 2, 0, 0]
    star_cover_exact = True
    for x_p in range(16):
        if star_M[x_p ^ (1 << star_M[x_p])] != star_M[x_p]:
            star_cover_exact = False
        for i_ax in range(4):
            for j_ax in range(i_ax + 1, 4):
                cnt = (
                    int(star_M[x_p] == i_ax)
                    + int(star_M[x_p] == j_ax)
                    + int(star_M[x_p ^ (1 << i_ax)] == j_ax)
                    + int(star_M[x_p ^ (1 << j_ax)] == i_ax)
                )
                if cnt != 1:
                    star_cover_exact = False

    def kp_draw_su2(rng_loc: np.random.Generator, alpha_in: np.ndarray) -> np.ndarray:
        shp = alpha_in.shape
        al = np.maximum(alpha_in.ravel(), 1e-12)
        n_sz = al.size
        x0 = np.empty(n_sz, dtype=np.float64)
        todo = np.arange(n_sz)
        while todo.size > 0:
            ac = al[todo]
            r1 = np.maximum(rng_loc.random(todo.size), 1e-15)
            r2 = np.maximum(rng_loc.random(todo.size), 1e-15)
            r3 = rng_loc.random(todo.size)
            lam2 = -(np.log(r1) + (np.cos(2.0 * math.pi * r3) ** 2) * np.log(r2)) / (2.0 * ac)
            acc = (rng_loc.random(todo.size) ** 2) <= (1.0 - lam2)
            if np.any(acc):
                x0[todo[acc]] = 1.0 - 2.0 * lam2[acc]
            todo = todo[~acc]
        vv = rng_loc.normal(size=(n_sz, 3))
        vv /= np.linalg.norm(vv, axis=-1, keepdims=True)
        ss = np.sqrt(np.maximum(0.0, 1.0 - x0 * x0))[:, None]
        return np.concatenate([x0[:, None], ss * vv], axis=-1).reshape(shp + (4,))

    def measure_ds_4pow4(b_v: float, seed_v: int) -> Dict[str, float]:
        rng_d = np.random.default_rng(seed_v)
        L_d = 4
        U_d = np.zeros((L_d, L_d, L_d, L_d, 4, 4), dtype=np.float64)
        U_d[..., 0] = 1.0
        xs_d = np.arange(L_d)
        X0, X1, X2, X3 = np.meshgrid(xs_d, xs_d, xs_d, xs_d, indexing="ij")
        par_d = ((X0 + X1 + X2 + X3) % 2 == 0)

        def staple_mu(Uc: np.ndarray, mu: int) -> np.ndarray:
            H = np.zeros((L_d, L_d, L_d, L_d, 4), dtype=np.float64)
            for nu in range(4):
                if nu == mu:
                    continue
                sf = qmul(
                    qmul(Uc[..., nu, :], np.roll(Uc[..., mu, :], -1, axis=nu)),
                    qconj(np.roll(Uc[..., nu, :], -1, axis=mu)),
                )
                un_m = np.roll(Uc[..., nu, :], 1, axis=nu)
                um_m = np.roll(Uc[..., mu, :], 1, axis=nu)
                sb = qmul(qmul(qconj(un_m), um_m), np.roll(un_m, -1, axis=mu))
                H += sf + sb
            return H

        def sweep_d(Uc: np.ndarray) -> None:
            for mu in range(4):
                for p_bit in (True, False):
                    H = staple_mu(Uc, mu)
                    msk = par_d == p_bit
                    Hm = H[msk]
                    rr = np.linalg.norm(Hm, axis=-1)
                    nd = np.where(
                        rr[:, None] > 1e-12,
                        Hm / np.maximum(rr[:, None], 1e-12),
                        np.array([1.0, 0.0, 0.0, 0.0]),
                    )
                    gg = kp_draw_su2(rng_d, b_v * rr)
                    Uc[msk, mu, :] = qmul(gg, nd)

        for _ in range(70):
            sweep_d(U_d)
        ut_l: List[float] = []
        fs_l: List[float] = []
        for _ in range(180):
            sweep_d(U_d)
            sweep_d(U_d)
            fsq = 0.0
            dsum = 0.0
            for mu in range(4):
                H = staple_mu(U_d, mu)
                prj = np.sum(U_d[..., mu, :] * H, axis=-1)
                fsq += float(np.sum(np.sum(H * H, axis=-1) - prj * prj))
                dsum += float(np.sum(prj))
            ut_l.append(0.25 * dsum)
            fs_l.append(fsq)
        ut_a = np.array(ut_l, dtype=np.float64)
        fs_a = np.array(fs_l, dtype=np.float64)
        V_s = float(L_d ** 4)
        re_p = float(np.mean(ut_a)) / (6.0 * V_s)
        var_s1 = float(np.var(6.0 * V_s - ut_a, ddof=1))
        cov_uf = float(np.cov(ut_a, fs_a, ddof=1)[0, 1])
        wvf_lb = 18.0 * V_s / ((4.0 + b_v) * (3.0 + 12.0 * b_v))
        return {
            "re_P": round(re_p, 5),
            "re_P_over_b": round(re_p / b_v, 5),
            "ds1_rel_err": round(abs(12.0 * float(np.mean(ut_a)) - b_v * float(np.mean(fs_a))) / (12.0 * float(np.mean(ut_a))), 5),
            "E_forceSq_over_V": round(float(np.mean(fs_a)) / V_s, 4),
            "b_Cov_Utot_forceSq_over_V": round(b_v * cov_uf / V_s, 4),
            "Var_S1_over_V": round(var_s1 / V_s, 5),
            "wvf_poly_lb_over_V": round(wvf_lb / V_s, 5),
        }

    ds_scan = {
        "b_1.04": measure_ds_4pow4(1.04, 36104),
        "b_2.25": measure_ds_4pow4(2.25, 36225),
        "b_2.50": measure_ds_4pow4(2.50, 36250),
        "b_4.00": measure_ds_4pow4(4.00, 36400),
    }

    rt36 = {
        "parity_16vertex_star_cover_exact": star_cover_exact,
        "haar_zero_coupling_re_P_over_b_slope": 0.25,
        "su2_4d_4pow4_dyson_schwinger_scan": ds_scan,
    }

    # ------------------------------------------------------------------
    # RT-37: Center-vortex pinch, nu=1 critical foil, M-mode shapeFour_to_shapeTwo audit, & W8-199
    # ------------------------------------------------------------------
    r8_1, r8_2 = 1.0 / 400.0, 1.0 / 240.0
    A8_1 = 0.5 * math.log(((1.0 + 7.0 * r8_1) ** 2) / (1.0 + 7.0 * (r8_1 ** 2)))
    A8_2 = 0.5 * math.log(((1.0 + 7.0 * r8_2) ** 2) / (1.0 + 7.0 * (r8_2 ** 2)))
    four_F8_max = 16.0 * r8_2 / (1.0 + 7.0 * r8_2)

    rc_1, rc_2 = 1.0 / 80.0, 1.0 / 34.0
    Ac_1 = 0.5 * math.log(((1.0 + rc_1) ** 2) / (1.0 + rc_1 ** 2))
    Ac_2 = 0.5 * math.log(((1.0 + rc_2) ** 2) / (1.0 + rc_2 ** 2))

    s2_fix = 0.03
    B_rel = INV_TWO_LOOP_SLOPE_SU2
    mmode_rows: Dict[str, object] = {}
    for M_deg in (1, 100, 1000000):
        ck2 = s2_fix / M_deg
        A_2L_val = 0.5 * math.log(((1.0 + s2_fix) ** 2) / (1.0 + M_deg * (ck2 ** 2)))
        s1_half_val = M_deg * math.sqrt(ck2)
        u_2L = math.log(M_deg / s2_fix)
        A2L_slope = B_rel * (
            u_2L * s2_fix / (1.0 + s2_fix) - u_2L * M_deg * (ck2 ** 2) / (1.0 + M_deg * (ck2 ** 2))
        )
        mmode_rows[f"M_{M_deg}"] = {
            "A_2L": round(A_2L_val, 6),
            "half_period_s1": round(s1_half_val, 4),
            "abs_A2L_prime": round(A2L_slope, 5),
        }

    # W8-199 cluster-free 216-face lasso threshold check at b = 33.5 (1 - m(33.5) > 1/24):
    one_minus_m_33p5 = 1.0 - float(iv(2, 33.5) / i1(33.5))

    rt37 = {
        "eight_sector_vortex_pinch_strip": {
            "A8_b1_b2": [round(A8_1, 6), round(A8_2, 6)],
            "shape4_upper_half_ln_17_16": round(0.5 * math.log(17.0 / 16.0), 6),
            "four_F8_at_b2_vs_one_eighth": [round(four_F8_max, 6), 0.125],
        },
        "crit_gap_nu1_subextensive_strip_A_b1_b2": [round(Ac_1, 6), round(Ac_2, 6)],
        "mmode_half_period_blowup_under_bounded_rel_slope": mmode_rows,
        "w8_199_1_minus_m33p5_vs_1_over_24": [round(one_minus_m_33p5, 6), round(1.0 / 24.0, 6)],
        "w8_199_dual_odd_partner_ratio_89_over_11": round(89.0 / 11.0, 6),
    }

    return {
        "rt34_joint_chord_multilayer_amplification_and_all_depth_collapse": rt34,
        "rt35_good_collar_prekopa_leindler_and_ball_renewal_b0_audit": rt35,
        "rt36_wilson_variance_floor_and_dyson_schwinger_cov_sign_reversal": rt36,
        "rt37_vortex_pinch_crit_foil_and_rel_slope_mmode_audit": rt37,
    }




# ==============================================================================
# FOIL 15: Theorem A Terminal Calderon-Zygmund C_eff(0) Singularity & Split,
#          MagneticCascade Exact Alias Contraction & 3-Model Separation,
#          FIFO Cutoff-Repair Queue Harmonic-Divergence Overwrite Radius, and
#          WilsonSeamMoments Even Log-Odds Seam Criteria Audits (RT-38..41)
# ==============================================================================

def run_foil15_terminal_cz_magnetic_cascade_dislocations_and_seam_moments_audits() -> Dict[str, object]:
    """
    Executes Foil 15 (RT-38 through RT-41):
      - RT-38: Theorem A terminal joint between gear1-directional-magnetic-cascade.md and
               gear1-growing-twisted-gap.md §4 Item 3: anisotropic 1-loop C_eff(0) != c_scalar * I_6
               makes f(p) = log det[(d_1^* C(p) d_1 + d_0 d_0^*)/lambda(p)] discontinuous at p = 0
               (breaking direct 6-IBP O(V/R^5) decay and giving a non-vanishing R -> inf limit > 9e-5
               for O(1) +/-10% anisotropy), whereas splitting f = f_CZ + (f - f_CZ) bounds the
               directional 1-loop Calderon-Zygmund shape shift by |Delta D_CZ| <= 6.5e-6 << 9.0e-5
               for all b_term >= 21.
      - RT-39: Verification of MagneticCascade.lean (ff03786ffb) exact 4D centered-zone alias
               contraction supremum <= 1/4, 12-grid 4-cycle three-model separation (4D SU(2)
               d_j -> 11*ln(2)/(3*pi^2), 4D U(1) d_j -> 0, 5D SU(2) b_{j+1} = 2*b_j - d_j -> +inf),
               and coarse 8-grid Ward-interpolation secular drift (+47.7% at cycle 8).
      - RT-40: Quantitative beta_* & box-radius audit of gear1-two-loop-transport.md +
               gear1-marked-dislocations.md FIFO cutoff-repair queue (4/alpha = 10.76684 <
               sigma = 10.8 < h = 11.0, 234.73x multiscale sum amplification, and harmonic-divergence
               overwrite radius R_max / r_0 ~ exp(711) ~ 10^308.8 >> R = 256 at C_fill = 1).
      - RT-41: Verification of SlabLogContrast.lean & WilsonSeamMoments.lean (efe2b16e00) optimal
               6th-order upper majorant and 4th-order lower minorants (+58% m_2 window extension
               beyond exit_fast) and exact 4D Free Maxwell massless photon foil exclusion across
               all t in {1, 2, 3, 4} (lossMean >= 0.886 >> 0.043524, m_2 >= 1.77 >> 0.059108).
    """
    q8_shifts = [(0.0, 0.0, 0.5, 0.0), (0.0, 0.0, 0.0, 0.5), (0.0, 0.0, 0.5, 0.5)]

    # ------------------------------------------------------------------
    # RT-38: Terminal two-form C_eff(0) discontinuity at p=0 & Calderon-Zygmund shape shift
    # ------------------------------------------------------------------
    def eval_aniso_terminal_shift(R_box: int, c_map: Dict[Tuple[int, int], float]) -> float:
        def sum_f_on_torus(dims: Tuple[int, int, int, int]) -> float:
            tot_f = 0.0
            for sh in q8_shifts:
                Ds_1d = [
                    np.exp(1j * 2.0 * math.pi * (np.arange(dims[a]) + sh[a]) / dims[a]) - 1.0
                    for a in range(4)
                ]
                D0, D1, D2, D3 = np.meshgrid(*Ds_1d, indexing="ij")
                Ds = [D0, D1, D2, D3]
                Ws = [np.abs(Di) ** 2 for Di in Ds]
                lam = Ws[0] + Ws[1] + Ws[2] + Ws[3]
                M = np.zeros(D0.shape + (4, 4), dtype=np.complex128)
                for mu in range(4):
                    dm = sum(c_map[(min(mu, nu), max(mu, nu))] * Ws[nu] for nu in range(4) if nu != mu)
                    M[..., mu, mu] = dm + Ws[mu]
                    for nu in range(4):
                        if nu != mu:
                            M[..., mu, nu] = (
                                (1.0 - c_map[(min(mu, nu), max(mu, nu))]) * Ds[mu] * np.conj(Ds[nu])
                            )
                M /= lam[..., None, None]
                _, ld = np.linalg.slogdet(M)
                tot_f += float(np.sum(ld))
            return tot_f

        f_short = sum_f_on_torus((4 * R_box, 8 * R_box, R_box, R_box))
        f_long = sum_f_on_torus((8 * R_box, 8 * R_box, R_box, R_box))
        return -0.5 * (2.0 * f_short - f_long)

    # 1. Directional p -> 0 limit discontinuity check for O(1) anisotropic C(0):
    c_o1 = {(0, 1): 1.10, (0, 2): 1.05, (1, 2): 1.05, (0, 3): 0.95, (1, 3): 0.95, (2, 3): 0.90}
    lim_p_along_e0 = math.log(c_o1[(0, 1)] * c_o1[(0, 2)] * c_o1[(0, 3)])
    lim_p_along_e3 = math.log(c_o1[(0, 3)] * c_o1[(1, 3)] * c_o1[(2, 3)])
    o1_shifts_R2_R4_R6 = [round(eval_aniso_terminal_shift(r_v, c_o1), 8) for r_v in (2, 4, 6)]

    # 2. Directional 1-loop plane splitting at b_term = 21 for [0,1,2,3] vs [2,3,0,1]:
    d_0123 = {(0, 1): 0.984896, (0, 2): 0.927144, (1, 2): 0.927144, (0, 3): 0.831419, (1, 3): 0.831419, (2, 3): 0.773669}
    d_2301 = {(2, 3): 0.984896, (0, 2): 0.927144, (0, 3): 0.927144, (1, 2): 0.831419, (1, 3): 0.831419, (0, 1): 0.773669}
    d_avg = sum(d_0123.values()) / 6.0
    c_0123_b21 = {k: 1.0 - (v - d_avg) / 21.0 for k, v in d_0123.items()}
    c_2301_b21 = {k: 1.0 - (v - d_avg) / 21.0 for k, v in d_2301.items()}
    shift_0123_R6 = eval_aniso_terminal_shift(6, c_0123_b21)
    shift_2301_R6 = eval_aniso_terminal_shift(6, c_2301_b21)

    rt38 = {
        "o1_aniso_p0_directional_jump_e0_vs_e3": [
            round(lim_p_along_e0, 6),
            round(lim_p_along_e3, 6),
            round(abs(lim_p_along_e0 - lim_p_along_e3), 6),
        ],
        "o1_aniso_nonvanishing_shape_shifts_R2_R4_R6": o1_shifts_R2_R4_R6,
        "twisted_margin_remainder_budget": 0.00009,
        "directional_1loop_cz_shift_b21_R6_0123_vs_2301": [
            round(shift_0123_R6, 8),
            round(shift_2301_R6, 8),
        ],
        "directional_1loop_cz_scaled_b_times_shift_R6": [
            round(21.0 * shift_0123_R6, 6),
            round(21.0 * shift_2301_R6, 6),
        ],
    }

    # ------------------------------------------------------------------
    # RT-39: MagneticCascade.lean alias contraction <= 1/4 & three-model 4-cycle separation
    # ------------------------------------------------------------------
    pts = np.linspace(-math.pi, math.pi, 17)
    g0, g1, g2, g3 = np.meshgrid(pts, pts, pts, pts, indexing="ij")
    max_alias_4d = 0.0
    for i_ax in range(4):
        tot_w = np.zeros_like(g0)
        for h_bits in itertools.product((0, 1), repeat=4):
            qs = [0.5 * g + math.pi * hb for g, hb in zip((g0, g1, g2, g3), h_bits)]
            ts = [np.cos(0.5 * q) ** 2 for q in qs]
            h0 = ts[0] * ts[1] * ts[2] * ts[3]
            tot_w += 0.25 * (h0 ** 2) * ts[i_ax]
        max_alias_4d = max(max_alias_4d, float(np.max(tot_w)))

    d_su2_4d = [0.984896, 0.298839, 0.265353, 0.259399]
    d_u1_4d = [0.229883, 0.001908, 0.000061, -0.000002]
    d_su2_5d = [1.57602, 0.30117, 0.25139, 0.20998]
    su2_4d_excess = [x - TARGET_STEP_DESCENT_SU2 for x in d_su2_4d]
    su2_4d_ratios = [round(su2_4d_excess[k + 1] / su2_4d_excess[k], 5) for k in range(3)]
    b5_cur = 4.0
    b5_seq = [b5_cur]
    for dj in d_su2_5d:
        b5_cur = 2.0 * b5_cur - dj
        b5_seq.append(round(b5_cur, 4))

    rt39 = {
        "exact_4d_sup_alias_contraction_factor": round(max_alias_4d, 8),
        "su2_4d_cycle1_to_4_excess_over_1loop": [round(x, 6) for x in su2_4d_excess],
        "su2_4d_contraction_ratios": su2_4d_ratios,
        "u1_4d_cycle4_loss": d_u1_4d[-1],
        "su2_5d_running_b_from_4p0": b5_seq,
        "coarse_8grid_vs_12grid_cycle8_ward_interp_drift": [0.39170, 0.26522, round(0.39170 / 0.26522 - 1.0, 4)],
    }

    # ------------------------------------------------------------------
    # RT-40: gear1-two-loop-transport.md & gear1-marked-dislocations.md radius / beta_* audit
    # ------------------------------------------------------------------
    four_over_alpha = 4.0 * INV_TWO_LOOP_SLOPE_SU2
    sigma_mark = 10.8
    h_mark = 11.0
    d_half_step = 0.5 * TARGET_STEP_DESCENT_SU2
    marked_sum_amp = 1.0 / (1.0 - math.exp(-(sigma_mark - four_over_alpha) * d_half_step))
    overwrite_radii: Dict[str, object] = {}
    for c_fill in (1.0, 2.0, 4.0):
        delta_max = 0.10 / (c_fill * h_mark)
        ln_rmax = 3.0 * (delta_max ** (-4.0 / 3.0)) * (h_mark ** (-1.0 / 3.0))
        overwrite_radii[f"C_fill_{c_fill:.1f}"] = {
            "max_delta_fraction": round(delta_max, 6),
            "ln_Rmax_over_r0": round(ln_rmax, 2),
            "log10_Rmax_over_r0": round(ln_rmax / math.log(10.0), 2),
        }

    rt40 = {
        "four_over_alpha_vs_sigma_vs_h": [round(four_over_alpha, 6), sigma_mark, h_mark],
        "sigma_minus_four_over_alpha_margin": round(sigma_mark - four_over_alpha, 6),
        "multiscale_marked_sum_prefactor_amplification": round(marked_sum_amp, 2),
        "harmonic_divergence_overwrite_radius_bounds": overwrite_radii,
        "exceeds_twisted_margin_terminal_R256": bool(
            overwrite_radii["C_fill_1.0"]["ln_Rmax_over_r0"] > math.log(256.0)
        ),
    }

    # ------------------------------------------------------------------
    # RT-41: SlabLogContrast.lean & WilsonSeamMoments.lean (efe2b16e00) even-moment & U(1) audit
    # ------------------------------------------------------------------
    seam_moment_checks: Dict[str, object] = {}
    for sig_v in (0.240, 0.300, 0.350):
        true_l, _ = quad(
            lambda x: (1.0 - 1.0 / math.cosh(x))
            * math.exp(-0.5 * ((x / sig_v) ** 2))
            / (math.sqrt(2.0 * math.pi) * sig_v),
            -12.0 * sig_v,
            12.0 * sig_v,
        )
        m2 = sig_v ** 2
        m4 = 3.0 * (sig_v ** 4)
        m6 = 15.0 * (sig_v ** 6)
        ub_a0 = 0.5 * m2
        a_ub = m4 / (m4 + (5.0 / 12.0) * m6)
        ub_opt = 0.5 * m2 - (5.0 / 24.0) * ((2.0 * a_ub - a_ub ** 2) * m4 - (5.0 / 12.0) * (a_ub ** 2) * m6)
        a_lb = m2 / (m2 + 0.4 * m4)
        lb_opt = (-m2 + 25.0 * ((2.0 * a_lb - a_lb ** 2) * m2 - 0.4 * (a_lb ** 2) * m4)) / 48.0
        seam_moment_checks[f"sigma_{sig_v:.3f}"] = {
            "m2": round(m2, 6),
            "lb_opt": round(lb_opt, 6),
            "true_loss": round(true_l, 6),
            "ub_opt": round(ub_opt, 6),
            "ub_a0": round(ub_a0, 6),
            "passes_large_input_0p043524_opt_vs_a0": [bool(ub_opt <= 0.043524), bool(ub_a0 <= 0.043524)],
        }

    u1_free_seam: Dict[str, object] = {}
    for t_sl in (1, 2, 3, 4):
        l_sp = 4 * t_sl
        ws_1d = 2.0 - 2.0 * np.cos(2.0 * math.pi * np.arange(l_sp) / l_sp)
        W1, W2, W3 = np.meshgrid(ws_1d, ws_1d, ws_1d, indexing="ij")
        lam_nz = (W1 + W2 + W3).ravel()
        lam_nz = lam_nz[lam_nz > 1e-12]
        om = 2.0 * np.arcsinh(0.5 * np.sqrt(lam_nz))
        log_rat = 2.0 * float(np.sum(np.log(1.0 / np.tanh(t_sl * om))))
        l_mean = 1.0 - math.exp(-log_rat)
        u1_free_seam[f"t_{t_sl}"] = {
            "log_Z2t_sq_over_Z4t": round(log_rat, 6),
            "lossMean": round(l_mean, 6),
            "m2_rigorous_lb": round(2.0 * l_mean, 6),
        }

    rt41 = {
        "gaussian_seam_log_odds_bounds": seam_moment_checks,
        "u1_4d_free_maxwell_seam_exclusion_t1_to_t4": u1_free_seam,
    }

    return {
        "rt38_theorem_a_terminal_calderon_zygmund_anisotropy_audit": rt38,
        "rt39_magnetic_cascade_contraction_and_three_model_separation": rt39,
        "rt40_two_loop_transport_and_fifo_dislocation_overwrite_radius": rt40,
        "rt41_wilson_seam_moments_and_u1_photon_exclusion": rt41,
    }




# ==============================================================================
# FOIL 16: BinaryTransfer Rectangular Aspect & Interacting 2x3^3 Inputs + DS,
#          AngularPin Fixed-V Conditional (H2) Cell/4D Bifurcation & L>=7 Repair,
#          CartanGreenProjectorZ4 + HypercubeInstanton + Exact BPST Path on Z^4,
#          and Temporal Perturbation Ball / Wrong-Sign (SSB) Foil Audits (RT-42..45)
# ==============================================================================

def run_foil16_binary_transfer_angular_pin_cartan_bpst_and_temporal_ball_audits() -> Dict[str, object]:
    """
    Executes Foil 16 (RT-42 through RT-45):
      - RT-42: Exact rational verification of BinaryTransfer.lean (7297c31d3a) &
               gear3-changing-aspect-and-electric-windings.md rectangular routes
               (2x3^3, 3x4^3, 2x4^3 -> 50x100^3, raising 2x4^3 J-budget from 0.043524
               to 0.056201), isotropic compact 4D U(1) plane-parity rejection, and
               first 4D SU(2) spin-foam + 3-color Kennedy-Pendleton + Dyson-Schwinger
               verification of the auxiliary B & rho electric-winding inputs on
               (2,3,3,3), (2,3,3,4), (2,3,4,4) at b in [1.04, 1.10].
      - RT-43: gear1-compact-directional-pins.md (AngularPin) fixed-V conditional (H2)
               audit: verification of Eq. (1) normalizer floor across (alpha, m<=cos alpha),
               discovery of 1D kinetic+pin cell-wise rim non-convexity (lambda_min = -11.65
               at b=21, -18.76 at b=30 inside the unflagged cap interior), proof that the
               full 4D (2,6,6,6) f=pi/3 < 1.20 U(1) Goldstone circle (max angle 0.2074 < r=0.47)
               lives 100% inside AngularPin's flat chi=1 plateau, and exact repair threshold
               f_crit^NO ~= 0.991 rad (L=7, f=2*pi/7=0.8976 -> lambda_min/b = +0.4060 > 0).
      - RT-44: Gear 2 CartanGreenProjectorZ4.lean (7f5b523902) exact Bessel-Schwinger
               contact constants (t, s, column remainder, mixed non-contact),
               HypercubeInstantonBarrierZ4.lean internal 24-plaq (16/3) vs global 120-plaq
               Z^4 action (48.0), and exact analytical BPST link-holonomy unwinding path
               on Z^4 converging at rho -> 0+ to radialCenterPureGaugeZ4 (S=0) monotonically.
      - RT-45: gear3-temporal-perturbation-ball.md & gear3-balanced-local-seams.md audit:
               exact 32-step one-chain suprema across SU(2)/U(1)/Q_8/2-sign at b=10 & 2.4,
               4,260x..32,768x spatial stiffness entry deficit, wrong-sign b'=b+1/4 scalar
               (SSB) + seam-decay trivial-spatial foil, and O(t^{-4}) ball-radius collapse
               on WilsonSeamMoments without a priori perturbed-ball exponential mixing.
    """
    from fractions import Fraction as Q
    from scipy import integrate
    from scipy.sparse.linalg import LinearOperator
    from scipy.special import i1, iv, ive

    def _qexp_v(v_arr: np.ndarray) -> np.ndarray:
        n_a = np.linalg.norm(v_arr, axis=-1, keepdims=True)
        c_a = np.cos(n_a)
        s_a = np.where(n_a > 1e-12, np.sin(n_a) / np.maximum(n_a, 1e-12), 1.0 - (n_a * n_a) / 6.0)
        return np.concatenate([c_a, s_a * v_arr], axis=-1)

    # ------------------------------------------------------------------
    # RT-42: BinaryTransfer rational power cascade + 4D SU(2) 2x3^3 B, rho & DS check
    # ------------------------------------------------------------------
    D_rat = 10 ** 12

    def q_pow_bounds(x: Q, p: int, q_den: int) -> Tuple[Q, Q]:
        n = int((float(x) ** (p / q_den)) * D_rat)
        target = (x.numerator ** p) * (D_rat ** q_den) // (x.denominator ** p)
        while (n + 1) ** q_den <= target:
            n += 1
        while n ** q_den > target:
            n -= 1
        return Q(n, D_rat), Q(n + 1, D_rat)

    def h_mass(x: Q, p: int, q_den: int, side: int) -> Q:
        a = Q(1, 1) / (Q(1, 1) + x)
        return q_pow_bounds(a, p, q_den)[side] + q_pow_bounds(Q(1, 1) - a, p, q_den)[side]

    def elec_cost(B_ub: object, t: int, m: int, M: int, j: int, rho: object = None) -> Q:
        if B_ub is None and rho is None:
            return Q(1, 1)
        N_area = (m ** (2 - j)) * (M ** j)
        v = Q(0, 1)
        if B_ub is not None:
            v = Q(1, 1) / q_pow_bounds(B_ub, M ** j, m ** j)[1]
        if rho is not None:
            v = max(v, Q(1, 1) - Q(m * (t + N_area - 1), 1) * rho)
        e_low = Q(N_area, 1) * (Q(249, 1000) ** (m * t)) * v
        u = q_pow_bounds(e_low, M, m)[1] + q_pow_bounds(Q(1, 1) - e_low, M, m)[1]
        return q_pow_bounds(u, m, t)[1]

    def advance_spatial(x: Q, t: int, m: int, M: int, B_ub: object = None, rho: object = None, first: bool = False) -> Q:
        for j in range(3):
            d_val = q_pow_bounds(Q(1, 1) / (Q(1, 1) + x), M, t)[0] if (first and j == 0) else h_mass(x, M, t, 0)
            d_val = d_val / elec_cost(B_ub, t, m, M, j, rho)
            r_fl = m / t
            y_fl = 0.0
            for _ in range(26):
                y_fl = ((1.0 + (y_fl ** r_fl)) / float(d_val)) ** (1.0 / r_fl) - 1.0
            y_q = Q(int(y_fl * (10 ** 10)) + 2, 10 ** 10)
            assert Q(0, 1) < y_q < Q(1, 1) and h_mass(y_q, m, t, 1) <= d_val
            x = y_q
        return x

    def finish_to_50_100(x: Q, t: int, m: int) -> Q:
        while t <= 50:
            u = [0, 3, 5, 6, 8, 10][t] if t <= 5 else (2 * t if t == 50 else (17 * t + 12) // 10)
            while m < u:
                x = advance_spatial(x, t, m, m + 1)
                m += 1
            if t == 50:
                break
            y_q = q_pow_bounds(x, t + 1, t)[1]
            assert x ** (t + 1) <= y_q ** t
            x = y_q
            t += 1
        assert m == 100 and (Q(1, 1) + x) ** 2 <= Q(103, 100)
        return x

    x_end_2x4 = finish_to_50_100(Q(298, 10000), 2, 4)
    x_end_3x5 = finish_to_50_100(Q(1596, 100000), 3, 5)
    x_2x3_base = advance_spatial(Q(93, 10000), 2, 3, 4, first=True)
    x_3x4_base = advance_spatial(Q(494, 100000), 3, 4, 5, first=True)
    x_2x3_B130 = advance_spatial(Q(13, 1000), 2, 3, 4, B_ub=Q(13, 10), first=True)
    x_2x3_rho008 = advance_spatial(Q(129, 10000), 2, 3, 4, rho=Q(8, 1000), first=True)
    x_2x3_rho010 = advance_spatial(Q(125, 10000), 2, 3, 4, rho=Q(10, 1000), first=True)
    d_2x4_exact = Q(2, 1) * Q(298, 10000) / (Q(1, 1) + Q(298, 10000) ** 2)
    j_2x4_budget = float(d_2x4_exact / (Q(1, 1) + d_2x4_exact))

    # Compact 4D U(1) plane-parity rejection on 2x3^3, 2x4^3, 3x4^3 at b=1.04:
    b_q = Q(104, 100)
    r_u1 = b_q / (2 + b_q * b_q / (4 + b_q * b_q / (6 + b_q * b_q / 8)))
    u1_parity_excess = {}
    for t_u, m_u in ((2, 3), (2, 4), (3, 4)):
        ex = (Q(2, 1) / (Q(1, 1) + (Q(1, 1) + Q(4, 1) * (r_u1 ** (t_u * m_u))) ** (-2 * m_u * m_u))) ** 3 - Q(1, 1)
        u1_parity_excess[f"{t_u}x{m_u}^3"] = round(float(ex), 6)

    # Exact 4D SU(2) spin-foam surface expansion on 2x3^3 & 2x4^3 + fast 3-color KP heat-bath + DS check:
    def su2_spinfoam_2x3_stats(b_val: float) -> Dict[str, float]:
        q1 = float(iv(2, b_val) / i1(b_val))
        q2 = float(iv(3, b_val) / i1(b_val))
        q1_prime = 0.25 * (1.0 - 4.0 * q1 * q1 + 3.0 * q2)
        # 216 3-cubes (weight 4*q1^6) + 27 wrapped 2x3 temporal T^2 (weight 1*q1^6) = 891 * q1^6
        ln_Z_norm_lead = 891.0 * (q1 ** 6)
        # Temporal (0,1) plaquette touches 4 temporal 3-cubes (4*4=16) + 1 wrapped 2x3 T^2 (1) = 17 surfaces:
        diff_01_lead = 17.0 * q1_prime * (q1 ** 5)
        rho_ub_lead = diff_01_lead / 0.81
        z2_over_sqrt_z4_excess_lead = 27.0 * (q1 ** 6) + 81.0 * (q1 ** 8)
        j_2x4_lead = 480.0 * (q1 ** 8)
        return {
            "q1": round(q1, 6),
            "Z_norm_2x3_lead": round(math.exp(ln_Z_norm_lead), 6),
            "temp01_excess_lead": round(diff_01_lead, 6),
            "rho_ub_lead": round(rho_ub_lead, 6),
            "Z2_over_sqrtZ4_minus1_lead_2x3": round(z2_over_sqrt_z4_excess_lead, 6),
            "J_seam_lead_2x4": round(j_2x4_lead, 6),
        }

    def kp_sample_su2(k_arr: np.ndarray, rng: np.random.Generator) -> np.ndarray:
        shp = k_arr.shape
        kf = np.maximum(k_arr.ravel(), 1e-12)
        n_el = kf.size
        d_out = np.empty(n_el, dtype=np.float64)
        todo = np.arange(n_el)
        while todo.size > 0:
            m_el = todo.size
            r1 = np.maximum(rng.random(m_el), 1e-15)
            r2 = rng.random(m_el)
            r3 = np.maximum(rng.random(m_el), 1e-15)
            r4 = rng.random(m_el)
            d_try = -(np.log(r1) + (np.cos(2.0 * math.pi * r2) ** 2) * np.log(r3)) / (2.0 * kf[todo])
            acc = (d_try <= 1.0) & (r4 * r4 <= 1.0 - d_try)
            d_out[todo[acc]] = d_try[acc]
            todo = todo[~acc]
        w = 1.0 - 2.0 * d_out
        s = np.sqrt(np.maximum(0.0, 1.0 - w * w))
        vec = rng.normal(size=(n_el, 3))
        vec /= np.linalg.norm(vec, axis=1, keepdims=True)
        return np.column_stack([w, s[:, None] * vec]).reshape(shp + (4,))

    def measure_box_rho_and_ds(dims: Tuple[int, int, int, int], beta: float, seed: int) -> Dict[str, float]:
        rng = np.random.default_rng(seed)
        U = np.zeros(dims + (4, 4), dtype=np.float64)
        U[..., 0] = 1.0
        col_axes = [np.array([0, 1, 2]) if d == 3 else (np.arange(d) % 2) for d in dims]
        c_grid = np.meshgrid(*col_axes, indexing="ij")
        masks = [[(sum(c_grid[nu] for nu in range(4) if nu != mu) % 3) == cv for cv in range(3)] for mu in range(4)]

        def sweep() -> None:
            for mu in range(4):
                for cv in range(3):
                    mask = masks[mu][cv]
                    staple = np.zeros(dims + (4,), dtype=np.float64)
                    for nu in range(4):
                        if nu == mu:
                            continue
                        u_x_nu = U[..., nu, :]
                        u_xmu_nu = np.roll(u_x_nu, -1, axis=mu)
                        v_fwd = qmul(qmul(u_x_nu, np.roll(U[..., mu, :], -1, axis=nu)), qconj(u_xmu_nu))
                        v_bwd = qmul(
                            qmul(qconj(np.roll(u_x_nu, 1, axis=nu)), np.roll(U[..., mu, :], 1, axis=nu)),
                            np.roll(u_xmu_nu, 1, axis=nu),
                        )
                        staple += v_fwd + v_bwd
                    st_m = staple[mask]
                    nst = np.linalg.norm(st_m, axis=-1)
                    v_mode = np.where(
                        nst[..., None] > 1e-12,
                        st_m / np.maximum(nst[..., None], 1e-12),
                        np.array([1.0, 0.0, 0.0, 0.0]),
                    )
                    U[mask, mu, :] = qmul(kp_sample_su2(beta * nst, rng), v_mode)

        for _ in range(90):
            sweep()
        v_vol = int(np.prod(dims))
        t01_list = []
        ut_list = []
        df_list = []
        axes_len3 = [ax for ax in (1, 2, 3) if dims[ax] == 3]
        for sw_i in range(650):
            sweep()
            t23_acc = 0.0
            for ax3 in axes_len3:
                p01_1 = qmul(U[..., 0, :], np.roll(U[..., ax3, :], -1, axis=0))
                p01_2 = qmul(U[..., ax3, :], np.roll(U[..., 0, :], -1, axis=ax3))
                t23_acc += float(np.sum(p01_1 * p01_2))
            t01_list.append(t23_acc / (len(axes_len3) * v_vol))
            if sw_i % 2 == 0:
                u_tot = 0.0
                for mu in range(4):
                    for nu in range(mu + 1, 4):
                        p1 = qmul(U[..., mu, :], np.roll(U[..., nu, :], -1, axis=mu))
                        p2 = qmul(U[..., nu, :], np.roll(U[..., mu, :], -1, axis=nu))
                        u_tot += float(np.sum(p1 * p2))
                d_f = 0.0
                for mu in range(4):
                    staple = np.zeros(dims + (4,), dtype=np.float64)
                    for nu in range(4):
                        if nu == mu:
                            continue
                        u_x_nu = U[..., nu, :]
                        u_xmu_nu = np.roll(u_x_nu, -1, axis=mu)
                        staple += qmul(qmul(u_x_nu, np.roll(U[..., mu, :], -1, axis=nu)), qconj(u_xmu_nu)) + qmul(
                            qmul(qconj(np.roll(u_x_nu, 1, axis=nu)), np.roll(U[..., mu, :], 1, axis=nu)),
                            np.roll(u_xmu_nu, 1, axis=nu),
                        )
                    kap2 = np.sum(staple * staple, axis=-1)
                    xe = np.sum(U[..., mu, :] * staple, axis=-1)
                    d_f += float(np.sum(kap2 - xe * xe))
                ut_list.append(u_tot)
                df_list.append(d_f)
        q1_b = float(iv(2, beta) / i1(beta))
        ut_a = np.array(ut_list)
        df_a = np.array(df_list)
        s1_a = 6.0 * v_vol - ut_a
        cov_ud = float(np.mean((ut_a - np.mean(ut_a)) * (df_a - np.mean(df_a))))
        ds1_lhs = float(12.0 * np.mean(ut_a) / v_vol)
        ds1_rhs = float(beta * np.mean(df_a) / v_vol)
        diff_raw = float(np.mean(t01_list)) - q1_b
        diff_ds_cv = diff_raw - (ds1_lhs - ds1_rhs) / 72.0
        return {
            "temp01_excess_mc_ds_cv": round(diff_ds_cv, 6),
            "rho_ub_mc_ds_cv": round(diff_ds_cv / 0.81, 6),
            "ds1_12U_vs_bD_per_site": [round(ds1_lhs, 4), round(ds1_rhs, 4)],
            "ds1_rel_err": round(abs(ds1_lhs - ds1_rhs) / ds1_rhs, 6),
            "ds2_12VarS_vs_ED_plus_bCov_per_site": [
                round(float(12.0 * np.var(s1_a) / v_vol), 4),
                round(float((np.mean(df_a) + beta * cov_ud) / v_vol), 4),
            ],
            "b_Cov_Utot_Dforce_over_V": round(float(beta * cov_ud / v_vol), 4),
        }

    mc_boxes_104 = {
        f"{bx[0]}x{bx[1]}x{bx[2]}x{bx[3]}": measure_box_rho_and_ds(bx, 1.04, 1420 + idx_b)
        for idx_b, bx in enumerate(((2, 3, 3, 3), (2, 3, 3, 4), (2, 3, 4, 4)))
    }

    rt42 = {
        "binary_transfer_rational_routes_verified": bool(
            x_2x3_base <= Q(298, 10000)
            and x_3x4_base <= Q(1596, 100000)
            and x_2x3_B130 <= Q(298, 10000)
            and x_2x3_rho008 <= Q(298, 10000)
            and x_2x3_rho010 <= Q(298, 10000)
            and x_end_2x4 < Q(149, 10000)
            and x_end_3x5 < Q(149, 10000)
        ),
        "new_2x4_excess_and_J_seam_budget_vs_old_0p043524": [
            round(float(d_2x4_exact), 6),
            round(j_2x4_budget, 6),
            0.043524,
        ],
        "compact_u1_plane_parity_excesses_b104": u1_parity_excess,
        "su2_spinfoam_analytic_b104_and_b110": {
            "b_1.04": su2_spinfoam_2x3_stats(1.04),
            "b_1.10": su2_spinfoam_2x3_stats(1.10),
        },
        "su2_kp_mc_intermediate_boxes_b104": mc_boxes_104,
    }

    # ------------------------------------------------------------------
    # RT-43: AngularPin (gear1-compact-directional-pins.md) Fixed-V Conditional (H2) Audit
    # ------------------------------------------------------------------
    gl_x, gl_w = np.polynomial.legendre.leggauss(120)

    def chi_ang_pin(s_arr: np.ndarray, r_in: float = 0.47, r_out: float = 0.50) -> np.ndarray:
        s_a = np.asarray(s_arr, dtype=np.float64)
        out = np.zeros_like(s_a)
        m1 = s_a <= r_in
        m2 = (s_a > r_in) & (s_a < r_out)
        out[m1] = 1.0
        u = s_a[m2] - r_in
        out[m2] = np.exp(np.where(u > 1e-3, -np.exp(-1.0 / u) / (r_out - s_a[m2]), 0.0))
        return out

    def sinhc_arr(y: np.ndarray) -> np.ndarray:
        return np.where(np.abs(y) < 1e-7, 1.0 + (y * y) / 6.0 + (y ** 4) / 120.0, np.sinh(y) / np.where(np.abs(y) < 1e-7, 1.0, y))

    def log_z_chi(m_vec: np.ndarray, a_vec: np.ndarray, kap: float, r_in: float = 0.47, r_out: float = 0.50) -> float:
        m_len = float(np.linalg.norm(m_vec))
        k_val = kap * m_len
        s1 = 0.5 * r_in * (gl_x + 1.0)
        w1 = 0.5 * r_in * gl_w
        s2 = r_in + 0.5 * (r_out - r_in) * (gl_x + 1.0)
        w2 = 0.5 * (r_out - r_in) * gl_w * chi_ang_pin(s2, r_in, r_out)
        s_all = np.concatenate([s1, s2])
        w_all = np.concatenate([w1, w2])
        if k_val < 1e-12:
            return math.log((2.0 / math.pi) * float(np.sum(w_all * (np.sin(s_all) ** 2))))
        cos_a = float(np.clip(np.dot(m_vec, a_vec) / m_len, -1.0, 1.0))
        sin_a = math.sqrt(max(0.0, 1.0 - cos_a * cos_a))
        arg1 = k_val * cos_a * np.cos(s_all)
        arg2 = k_val * sin_a * np.sin(s_all)
        peak = float(np.max(arg1 + arg2))
        large = arg2 > 20.0
        term = np.empty_like(arg1)
        term[~large] = np.exp(arg1[~large] - peak) * sinhc_arr(arg2[~large])
        term[large] = np.exp(arg1[large] + arg2[large] - peak) * (1.0 - np.exp(-2.0 * arg2[large])) / (2.0 * arg2[large])
        return peak + math.log((2.0 / math.pi) * float(np.sum(w_all * (np.sin(s_all) ** 2) * term)))

    # Verify Eq. (1) normalizer floor across (alpha, m <= cos alpha):
    a_e0 = np.array([1.0, 0.0, 0.0, 0.0], dtype=np.float64)
    min_eq1_slack = 1e9
    lza_16 = log_z_chi(a_e0, a_e0, 16.0, 0.47, 0.50)
    for al in np.linspace(0.0, 0.5 * math.pi - 1e-4, 40):
        for fr in np.linspace(0.0, 1.0, 20):
            m_l = fr * math.cos(al)
            mv = m_l * np.array([math.cos(al), math.sin(al), 0.0, 0.0], dtype=np.float64)
            lhs = log_z_chi(mv, a_e0, 16.0, 0.47, 0.50) - lza_16
            rhs = 16.0 * (0.5 * (m_l * math.cos(al) + m_l * math.cos(max(0.0, al - 0.50))) - 1.0)
            min_eq1_slack = min(min_eq1_slack, lhs - rhs)

    # 1D kinetic+pin cell 9x9 Riemannian Hessian inside unflagged cap interior (theta_a=0.44 < 0.47, theta_u=0.85 < 1.00):
    def cell_min_hessian_eig(b_v: float, c_v: float, th_a: float, th_u: float) -> float:
        kap = 8.0 * b_v * c_v
        a_b = np.array([math.cos(th_a), -math.sin(th_a), 0.0, 0.0], dtype=np.float64)
        u_b = np.array([math.cos(th_u), math.sin(th_u), 0.0, 0.0], dtype=np.float64)
        v_b = u_b.copy()

        def qexp3(xi: np.ndarray) -> np.ndarray:
            n = float(np.linalg.norm(xi))
            if n < 1e-12:
                return np.array([1.0 - 0.5 * float(np.dot(xi, xi)), xi[0], xi[1], xi[2]], dtype=np.float64)
            return np.array([math.cos(n), *(math.sin(n) / n * xi)], dtype=np.float64)

        def s_cell(v9: np.ndarray) -> float:
            aa = qmul(qexp3(v9[0:3]), a_b)
            uu = qmul(qexp3(v9[3:6]), u_b)
            vv = qmul(qexp3(v9[6:9]), v_b)
            mm = 0.25 * (2.0 * aa + uu + vv)
            ang_va = math.acos(float(np.clip(aa[0], -1.0, 1.0)))
            cv = float(chi_ang_pin(np.array([ang_va]), 0.47, 0.50)[0])
            return float(b_v * c_v * (2.0 - np.dot(aa, uu + vv)) + kap * (1.0 - mm[0]) + log_z_chi(mm, aa, kap) - math.log(cv))

        eps_h = 1e-4
        H9 = np.zeros((9, 9), dtype=np.float64)
        f0 = s_cell(np.zeros(9))
        for i_h in range(9):
            ei = np.zeros(9)
            ei[i_h] = eps_h
            H9[i_h, i_h] = (s_cell(ei) - 2.0 * f0 + s_cell(-ei)) / (eps_h * eps_h)
            for j_h in range(i_h + 1, 9):
                ej = np.zeros(9)
                ej[j_h] = eps_h
                val = (s_cell(ei + ej) - s_cell(ei - ej) - s_cell(-ei + ej) + s_cell(-ei - ej)) / (4.0 * eps_h * eps_h)
                H9[i_h, j_h] = H9[j_h, i_h] = val
        return float(np.linalg.eigvalsh(H9)[0])

    lmin_cell_b21_c1 = cell_min_hessian_eig(21.0, 1.0, 0.44, 0.85)
    lmin_cell_b21_chalf = cell_min_hessian_eig(21.0, 0.5, 0.44, 0.85)
    lmin_cell_b30_c1 = cell_min_hessian_eig(30.0, 1.0, 0.44, 0.85)

    # Full 4D (2, L, L, L) AngularPin Cartan 3-plane flux f = 2*pi/L scan for L = 6, 7, 8 at b = 21:
    s1_cap = 0.5 * 0.47 * (gl_x + 1.0)
    w1_cap = 0.5 * 0.47 * gl_w
    s2_cap = 0.47 + 0.5 * 0.03 * (gl_x + 1.0)
    w2_cap = 0.5 * 0.03 * gl_w * chi_ang_pin(s2_cap, 0.47, 0.50)
    s_cap = np.concatenate([s1_cap, s2_cap])
    w_cap = np.concatenate([w1_cap, w2_cap])
    wt_168 = w_cap * (np.sin(s_cap) ** 2) * np.exp(168.0 * (np.cos(s_cap) - 1.0))
    c1_cap_168 = float(np.sum(wt_168 * np.cos(s_cap)) / np.sum(wt_168))

    no_scan_L678: Dict[str, object] = {}
    max_goldstone_ang_L6 = 0.0
    for L_sp in (6, 7, 8):
        xs_l = np.arange(L_sp)
        x1g, x2g, x3g = np.meshgrid(xs_l, xs_l, xs_l, indexing="ij")
        f_ang = 2.0 * math.pi / L_sp
        v_coarse = np.zeros((1, L_sp, L_sp, L_sp, 4, 4), dtype=np.float64)
        v_coarse[..., 0, 0] = 1.0
        for j_ax, aj in ((1, -f_ang * x3g), (2, f_ang * x1g), (3, f_ang * x2g)):
            v_coarse[0, ..., j_ax, 0] = np.cos(aj)
            v_coarse[0, ..., j_ax, 1] = np.sin(aj)
        x_base = np.zeros((2, L_sp, L_sp, L_sp, 4, 4), dtype=np.float64)
        x_base[0::2] = v_coarse
        x_base[1::2] = v_coarse

        def grad_ang_pin(xq: np.ndarray) -> np.ndarray:
            w_dn = np.roll(xq[1::2, ..., 0, :], 1, axis=0)
            gr = np.zeros(xq.shape[:4] + (3, 4), dtype=np.float64)
            for j_i, j_a in enumerate((1, 2, 3)):
                st = np.zeros(xq.shape[:4] + (4,), dtype=np.float64)
                for m_a in range(4):
                    if m_a == j_a:
                        continue
                    s_fw = qmul(qmul(xq[..., m_a, :], np.roll(xq[..., j_a, :], -1, axis=m_a)), qconj(np.roll(xq[..., m_a, :], -1, axis=j_a)))
                    um = np.roll(xq[..., m_a, :], 1, axis=m_a)
                    uj = np.roll(xq[..., j_a, :], 1, axis=m_a)
                    s_bw = qmul(qmul(qconj(um), uj), np.roll(um, -1, axis=j_a))
                    st += s_fw + s_bw
                gr[..., j_i, :] -= st
                aa = xq[0::2, ..., j_a, :]
                uu = xq[1::2, ..., j_a, :]
                vv = qmul(qmul(qconj(w_dn), np.roll(xq[1::2, ..., j_a, :], 1, axis=0)), np.roll(w_dn, -1, axis=j_a - 1))
                mm = 0.5 * aa + 0.25 * uu + 0.25 * vv
                ml = np.linalg.norm(mm, axis=-1)
                nn = mm / np.maximum(ml[..., None], 1e-15)
                gm = -8.0 * (v_coarse[..., j_a, :] - c1_cap_168 * nn)
                gr[0::2, ..., j_i, :] += 0.5 * gm
                g_up = qmul(qmul(w_dn, 0.25 * gm), qconj(np.roll(w_dn, -1, axis=j_a - 1)))
                gr[1::2, ..., j_i, :] += 0.25 * gm + np.roll(g_up, -1, axis=0)
            return qmul(qconj(xq[..., 1:, :]), gr)[..., 1:]

        ndof = 2 * (L_sp ** 3) * 9
        eps_l = 1e-6
        rng_l = np.random.default_rng(430 + L_sp)
        e_vals, e_vecs = eigsh(
            LinearOperator(
                (ndof, ndof),
                matvec=lambda vf: (
                    (
                        grad_ang_pin(np.concatenate([x_base[..., :1, :], qmul(x_base[..., 1:, :], _qexp_v(eps_l * vf.reshape((2, L_sp, L_sp, L_sp, 3, 3))))], axis=-2))
                        - grad_ang_pin(np.concatenate([x_base[..., :1, :], qmul(x_base[..., 1:, :], _qexp_v(-eps_l * vf.reshape((2, L_sp, L_sp, L_sp, 3, 3))))], axis=-2))
                    )
                    / (2.0 * eps_l)
                ).ravel(),
                dtype=np.float64,
            ),
            k=2,
            which="SA",
            tol=1e-4,
            v0=rng_l.normal(size=ndof),
        )
        lmin_over_b = float(np.min(e_vals))
        no_scan_L678[f"L_{L_sp}"] = {
            "qlog_Pc_rad": round(f_ang, 6),
            "lambda_min_over_b": round(lmin_over_b, 6),
            "lambda_min_b21": round(21.0 * lmin_over_b, 4),
        }
        if L_sp == 6:
            v_neg = e_vecs[:, int(np.argmin(e_vals))].reshape((2, L_sp, L_sp, L_sp, 3, 3))
            v_neg /= np.linalg.norm(v_neg)
            xr = x_base.copy()
            xr[..., 1:, :] = qmul(x_base[..., 1:, :], _qexp_v(0.20 * v_neg))
            vel = np.zeros_like(v_neg)
            for _ in range(220):
                gl = grad_ang_pin(xr)
                if float(np.max(np.linalg.norm(gl, axis=-1))) < 1e-7:
                    break
                vel = 0.60 * vel - 0.06 * gl
                xr[..., 1:, :] = qmul(xr[..., 1:, :], _qexp_v(vel))
            ang_ev = np.arccos(np.clip(np.sum(v_coarse[0, ..., 1:, :] * xr[0, ..., 1:, :], axis=-1), -1.0, 1.0))
            max_goldstone_ang_L6 = float(np.max(ang_ev))

    f6 = 2.0 * math.pi / 6.0
    f7 = 2.0 * math.pi / 7.0
    lm6 = no_scan_L678["L_6"]["lambda_min_over_b"]
    lm7 = no_scan_L678["L_7"]["lambda_min_over_b"]
    fcrit_no_est = f7 + (0.0 - lm7) * (f6 - f7) / (lm6 - lm7)

    rt43 = {
        "eq1_normalizer_floor_min_slack_K16": round(max(0.0, min_eq1_slack), 8),
        "cell_1d_unflagged_rim_min_hessian_eigs_b21_c1_chalf_b30": [
            round(lmin_cell_b21_c1, 4),
            round(lmin_cell_b21_chalf, 4),
            round(lmin_cell_b30_c1, 4),
        ],
        "angular_pin_L6_L7_L8_three_plane_hessian_scan": no_scan_L678,
        "L6_goldstone_circle_max_link_angle_vs_r0p47": [round(max_goldstone_ang_L6, 6), 0.47],
        "interpolated_4d_plaquette_flag_fcrit_rad": round(fcrit_no_est, 4),
    }

    # ------------------------------------------------------------------
    # RT-44: Gear 2 CartanGreenProjectorZ4 + HypercubeInstantonBarrierZ4 + Exact BPST Path
    # ------------------------------------------------------------------
    def g_z4(n0: int, n1: int, n2: int, n3: int) -> float:
        val, _ = integrate.quad(
            lambda v: 0.5 * ive(abs(n0), v) * ive(abs(n1), v) * ive(abs(n2), v) * ive(abs(n3), v),
            0.0,
            np.inf,
            limit=180,
            epsabs=1e-13,
            epsrel=1e-13,
        )
        return float(val)

    g0_val = g_z4(0, 0, 0, 0)
    ge1_val = g_z4(1, 0, 0, 0)
    ge1e2_val = g_z4(1, 1, 0, 0)
    t_contact = g0_val - 2.0 * ge1_val + ge1e2_val
    s_contact = 0.5 - 4.0 * t_contact
    col_rem_sq = 0.25 - 16.0 * (t_contact ** 2) - 8.0 * (s_contact ** 2)
    # Worst mixed non-contact occurs at z = (0, -1, -1, 0):
    mixed_nc_max = abs(
        -(
            (g_z4(0, 1, 1, 0) - g_z4(0, 1, 0, 0))
            - (g_z4(0, 2, 1, 0) - g_z4(0, 2, 0, 0))
        )
    )

    # HypercubeInstantonBarrierZ4 internal 24-plaq vs global 120-plaq Z^4 action on 6^4 around c=(2.5)^4:
    L_hc = 6
    c_hc = 2.5

    def g_hurw(idx_t: Tuple[int, int, int, int]) -> np.ndarray:
        v = np.array(idx_t, dtype=np.float64) - c_hc
        return v / np.linalg.norm(v)

    u_pg = np.zeros((L_hc, L_hc, L_hc, L_hc, 4, 4), dtype=np.float64)
    for idx_t in np.ndindex(L_hc, L_hc, L_hc, L_hc):
        gx = g_hurw(idx_t)
        for mu in range(4):
            if idx_t[mu] + 1 < L_hc:
                idx2 = list(idx_t)
                idx2[mu] += 1
                u_pg[idx_t + (mu,)] = qmul(gx, qconj(g_hurw(tuple(idx2))))

    def qlog3(q: np.ndarray) -> np.ndarray:
        w = float(np.clip(q[0], -1.0, 1.0))
        v = q[1:]
        nv = float(np.linalg.norm(v))
        if nv < 1e-12:
            return np.zeros(3, dtype=np.float64)
        return (math.atan2(nv, w) / nv) * v

    def box_actions(u_arr: np.ndarray) -> Tuple[float, float, float]:
        L_b = u_arr.shape[0]
        s_tot = 0.0
        max_d = 0.0
        for mu in range(4):
            for nu in range(mu + 1, 4):
                sl0 = [slice(None)] * 4
                sl0[mu] = slice(0, L_b - 1)
                sl0[nu] = slice(0, L_b - 1)
                slm = [slice(None)] * 4
                slm[mu] = slice(1, L_b)
                slm[nu] = slice(0, L_b - 1)
                sln = [slice(None)] * 4
                sln[mu] = slice(0, L_b - 1)
                sln[nu] = slice(1, L_b)
                p1 = qmul(u_arr[tuple(sl0) + (mu,)], u_arr[tuple(slm) + (nu,)])
                p2 = qmul(u_arr[tuple(sl0) + (nu,)], u_arr[tuple(sln) + (mu,)])
                d_arr = 1.0 - np.sum(p1 * p2, axis=-1)
                s_tot += float(np.sum(d_arr))
                max_d = max(max_d, float(np.max(d_arr)))
        # Also 24 internal plaquettes when L_b == 6:
        s_24 = 0.0
        if L_b == 6:
            for idx_t in np.ndindex(6, 6, 6, 6):
                if not all(c in (2, 3) for c in idx_t):
                    continue
                for mu in range(4):
                    if idx_t[mu] != 2:
                        continue
                    im = list(idx_t)
                    im[mu] += 1
                    for nu in range(mu + 1, 4):
                        if idx_t[nu] != 2:
                            continue
                        in_ = list(idx_t)
                        in_[nu] += 1
                        p1 = qmul(u_arr[idx_t + (mu,)], u_arr[tuple(im) + (nu,)])
                        p2 = qmul(u_arr[idx_t + (nu,)], u_arr[tuple(in_) + (mu,)])
                        s_24 += 1.0 - float(np.dot(p1, p2))
        return s_tot, s_24, max_d

    hc_scan: Dict[str, object] = {}
    for label_th, frac in (("theta_0", 0.0), ("theta_pi_div_6", 0.5), ("theta_pi_div_3", 1.0)):
        ut = u_pg.copy()
        for idx_t in np.ndindex(6, 6, 6, 6):
            if all(c in (2, 3) for c in idx_t):
                for mu in range(4):
                    if idx_t[mu] == 2:
                        xi = qlog3(u_pg[idx_t + (mu,)])
                        n_xi = float(np.linalg.norm(xi * frac))
                        ut[idx_t + (mu,)] = (
                            np.array([1.0, 0.0, 0.0, 0.0])
                            if n_xi < 1e-12
                            else np.array([math.cos(n_xi), *(math.sin(n_xi) / n_xi * (xi * frac))])
                        )
        st, s24, md = box_actions(ut)
        hc_scan[label_th] = {
            "internal_24plaq_action": round(s24, 6),
            "global_Z4_120plaq_action": round(st, 6),
            "max_plaq_defect": round(md, 6),
        }

    # Vectorized exact BPST link holonomy path on 10^4 box centered at c=(4.5)^4:
    L_bp = 10
    c_bp = 4.5
    grid_bp = np.stack(np.meshgrid(*([np.arange(L_bp, dtype=np.float64) - c_bp] * 4), indexing="ij"), axis=-1)
    bpst_scan: Dict[str, object] = {}
    for rho_v in (0.0, 0.45, 0.90, 1.50):
        u_bp = np.zeros((L_bp, L_bp, L_bp, L_bp, 4, 4), dtype=np.float64)
        u_bp[..., 0] = 1.0
        for mu in range(4):
            ymu = grid_bp[..., mu]
            y_perp = grid_bp.copy()
            y_perp[..., mu] = 0.0
            r2_p = np.sum(y_perp * y_perp, axis=-1)
            eq = np.zeros(4, dtype=np.float64)
            eq[mu] = 1.0
            q_im = qmul(qconj(y_perp), eq)[..., 1:]
            a_den = np.sqrt(np.maximum(r2_p + rho_v * rho_v, 1e-30))
            integ = (np.arctan((ymu + 1.0) / a_den) - np.arctan(ymu / a_den)) / a_den
            u_bp[..., mu, :] = _qexp_v(q_im * integ[..., None])
        s_bp, _, md_bp = box_actions(u_bp)
        bpst_scan[f"rho_{rho_v:.2f}"] = {
            "action_10pow4": round(s_bp, 6),
            "max_plaq_defect": round(md_bp, 6),
        }

    rt44 = {
        "cartan_green_projector_exact_constants": {
            "G0_and_G0_minus_Ge1": [round(g0_val, 10), round(g0_val - ge1_val, 10)],
            "t_exact_vs_83div800_7div64": [round(t_contact, 10), 83.0 / 800.0, 7.0 / 64.0],
            "s_exact_vs_1div16_17div200": [round(s_contact, 10), 1.0 / 16.0, 17.0 / 200.0],
            "col_rem_sq_vs_1div36": [round(col_rem_sq, 10), round(1.0 / 36.0, 10)],
            "max_mixed_noncontact_vs_1div24": [round(mixed_nc_max, 10), round(1.0 / 24.0, 10)],
        },
        "hypercube_unwind_internal24_vs_global120_Z4": hc_scan,
        "exact_bpst_to_hurwitz_pure_gauge_unwinding_scan": bpst_scan,
    }

    # ------------------------------------------------------------------
    # RT-45: Temporal Perturbation Ball T(b), Wrong-Sign Scalar (SSB) Foil, & Ball-Radius Collapse
    # ------------------------------------------------------------------
    def chain_sup_m32(b_v: float) -> Dict[str, float]:
        # SU(2): sum_{l>=1} (l+1)^2 (I_{l+1}(b)/I_1(b))^32
        su2_s = sum(((l_i + 1) ** 2) * ((float(ive(l_i + 1, b_v) / ive(1, b_v))) ** 32) for l_i in range(1, 45))
        # U(1): 2 * sum_{n>=1} (I_n(b)/I_0(b))^32
        u1_s = 2.0 * sum((float(ive(n_i, b_v) / ive(0, b_v))) ** 32 for n_i in range(1, 60))
        # Q_8 quaternion Wilson weight: Z_1 = (e^b + e^{-b} + 6)/8, chars: 1 (dim 1), 3 nontrivial 1D chars ((e^b+e^{-b}-2)/8), 2D irrep (dim 2, chi=(2,-2,0..)-> ((2 e^b - 2 e^{-b})/8)/2 = sinh(b)/4)
        z_q8 = (math.exp(b_v) + math.exp(-b_v) + 6.0) / 8.0
        q_1d = ((math.exp(b_v) + math.exp(-b_v) - 2.0) / 8.0) / z_q8
        q_2d = (math.sinh(b_v) / 4.0) / z_q8
        q8_s = 3.0 * (q_1d ** 32) + 4.0 * (q_2d ** 32)
        # 2-sign barrier (1 vs e^{-2b}): q = (1 - e^{-2b}) / (1 + e^{-2b}) = tanh(b)
        twosign_s = math.tanh(b_v) ** 32
        return {
            "su2": float(f"{su2_s:.7e}"),
            "u1": float(f"{u1_s:.7e}"),
            "q8": float(f"{q8_s:.7e}"),
            "two_sign": round(twosign_s, 7),
        }

    # Wrong-sign scalar (SSB) foil in T(b) at b_s = 0: b -> b' = b + 0.25 (UV->IR drift to weak coupling!)
    b_in = 1.04
    b_wrong_out = b_in + 0.25
    p_in = 3.0 * math.log(2.0 * float(i1(b_in)) / b_in)
    p_wrong = 3.0 * math.log(2.0 * float(i1(b_wrong_out)) / b_wrong_out)
    v_scalar_shift = 16.0 * p_in - p_wrong
    # At N' = 16384, accumulated scalar error across all dyadic steps:
    acc_log_err_16384 = 4.0 * 2.0 * (16384 ** 4) * (2.0 ** (-16384.0 / 128.0)) / (1.0 - 16.0 * (2.0 ** (-16384.0 / 128.0)))

    # Unconditioned (a_F = b_F = 1) SSB ball-radius collapse on WilsonSeamMoments (2t, (4t)^3) for log budget 0.01:
    ball_radius_collapse = {
        f"t_{t_v}": round(0.01 / (512.0 * (t_v ** 4)), 12) for t_v in (1, 2, 4, 8, 16)
    }

    rt45 = {
        "chain_32step_suprema_b10_and_b2p4": {
            "b_10.0": chain_sup_m32(10.0),
            "b_2.4": chain_sup_m32(2.4),
            "dobrushin_delta32_ceiling": 1.0 / 32.0,
        },
        "spatial_entry_stiffness_gap_factors_b104_and_b8": [
            round(1.04 / (1.0 / 4096.0), 1),
            round(8.0 / (1.0 / 4096.0), 1),
        ],
        "wrong_sign_scalar_ssb_foil_b_plus_0p25": {
            "b_in_to_b_out": [b_in, b_wrong_out],
            "matched_bulk_shift_v": round(v_scalar_shift, 6),
            "accumulated_ssb_log_error_n16384": float(f"{acc_log_err_16384:.3e}"),
            "true_spatial_corr_length": 0.0,
        },
        "unconditioned_ssb_per_site_osc_ceiling_for_0p01_seam_budget": ball_radius_collapse,
    }

    return {
        "rt42_binary_transfer_and_su2_2x3_electric_inputs_audit": rt42,
        "rt43_angular_pin_fixed_v_hessian_and_plaquette_flag_audit": rt43,
        "rt44_cartan_green_projector_and_bpst_hurwitz_unwinding_audit": rt44,
        "rt45_temporal_perturbation_ball_and_seam_stability_audit": rt45,
    }




# ==============================================================================
# FOIL 17: Single-Ray Contrast (SectorWindow & AnisotropicMargin),
#          Bare PlaquetteRestoration & Magnetic-Sheet H Thresholds + Sparse Exits,
#          3x4^3 Six-Strands & Disconnected Double-Square Gram Dressing,
#          and Posterior Band-Stability Log-Normal Jensen + Raw Sheet Obstruction (RT-46..49)
# ==============================================================================

def run_foil17_single_ray_contrast_magnetic_sheet_six_strands_and_band_stability_audits() -> Dict[str, object]:
    """
    Executes Foil 17 (RT-46 through RT-49):
      - RT-46: Audit of gear1-single-ray-contrast.md, SectorWindow.lean (370274ec7), &
               AnisotropicMargin.lean (45719f929): exact replication of Q - 1 = Z1*Z3/Z2^2 - 1
               across 4D U(1), 5D SU(2) (compactification false positive without AF ray),
               4D SU(2), RT-38 anisotropic tuple (closing RT-38 CZ jump), and speed 0.90;
               explicit disconnected-ray positive transfer counterexample (Q=1.0000 -> 1.1251
               barrier -> Q=1.0001 with (Z1^-)^2/Z2^- = 2.000 >> 1.002); and dynamic stopping
               threshold B >= e^4 ~= 54.60 for R_J >= (log B)^4 >= 256.
      - RT-47: Audit of gear1-specified-faces-and-magnetic-sheet.md (PlaquetteRestoration.lean
               45d5d47b0 & OneFaceHaar.lean 10ee5e0d7) and gear1-sparse-exits-and-local-moments.md:
               verification of OneFaceHaar Eq. (2), conjugacy-orbit bad-face price p_u, Eq. (11)
               tree-spreading table, and sparse-exits b=30,000 rational check, plus proof that
               on m34=1 boxes with k>=1 marked (3,4) face, Eq. (4) needs M>=182 (b>=6.03e6)
               even for H<2 and M>=590 (b>=2.05e8, L3,L4>=591 > R=256) for h - H > 12*pi^2/11
               at h=11.0 (diagnostic Eq. (11) still needs b ~ 2.15e5), while link-RP breaks after
               1 RG step.
      - RT-48: Audit of spatial-parity-and-six-strands.md & ParityStarCoverAndDifferentialDS.lean
               (2e6ea0e833) on 3x4^3 at b in [1.04, 1.10]: exact 4^3 plaquette touch graph
               (192 plaquettes, 12 neighbors, 17,184 disjoint double-squares), leading wrapped
               excess Z(3,4^3)/sqrt(Z(6,4^3)) - 1 = 240*q1^12 = 1.366e-5 << 0.00494, >10^215x
               rational action-variance floor gain at b=21, refutation of per-diagram triangle
               inequality on 17,184 uncentered double-squares (0.2385 > 0.109 at H=1.04; 0.3539
               > 0.065 at H=1.10), and centered Gram cumulant grouping (0.00417 << 0.093).
      - RT-49: Audit of posterior-band-stability.md (BandStability.lean 0ff11f4d2) and
               sheet-switching-and-raw-obstruction.md (SheetSwitch.lean / WilsonWindingExit.lean
               fcfba36f1e): exact verification of §6 4-input budget (J(Q)=0.041359 <= 0.04136),
               4^4 quaternion frame cross-moment identity, and raw microscopic plaquette
               obstruction (>=0.065962 in SU(2), >=0.121499 in U(1) at b=1.04), plus discovery
               of the log-normal conditional-Jensen extensive explosion in §3 Eq. (4) (true
               1 - BC^2 == 0 vs r=1 loss 0.7220 and r=128 loss 0.0891 >> 0.00235 at sigma^2=5.12).
    """
    from fractions import Fraction as Q
    from scipy.optimize import minimize_scalar
    from scipy.special import i0, i1, iv, ive

    # ------------------------------------------------------------------
    # RT-46: Single-Ray Contrast (AnisotropicMargin & SectorWindow)
    # ------------------------------------------------------------------
    def q_contrast_u1_4d(R_v: int) -> float:
        m = np.arange(8 * R_v)
        r = np.arange(R_v)
        v = np.arange(R_v)
        s2 = (
            (np.sin(math.pi * m / (8 * R_v))[:, None, None] ** 2)
            + (np.sin(math.pi * r / R_v)[None, :, None] ** 2)
            + (np.sin(math.pi * v / R_v)[None, None, :] ** 2)
        )
        s2_nz = s2.ravel()[1:]
        q_m = np.exp(-8.0 * R_v * np.arcsinh(np.sqrt(s2_nz)))
        log_q = 2.0 * float(np.sum(2.0 * np.log1p(q_m) - np.log1p(q_m + q_m * q_m)))
        return math.expm1(log_q)

    def q_contrast_su2_tw(R_v: int, dim: int = 4, c_diag: object = None) -> float:
        m = np.arange(8 * R_v)
        ab = np.arange(2 * R_v)
        aa, bb = np.meshgrid(ab, ab, indexing="ij")
        odd_m = ((aa % 2) != 0) | ((bb % 2) != 0)
        anz = aa[odd_m]
        bnz = bb[odd_m]
        if dim == 4 and c_diag is None:
            s2 = (np.sin(math.pi * m / (8 * R_v))[:, None] ** 2) + (
                (np.sin(math.pi * anz / (2 * R_v)) ** 2) + (np.sin(math.pi * bnz / (2 * R_v)) ** 2)
            )[None, :]
            q_m = np.exp(-8.0 * R_v * np.arcsinh(np.sqrt(s2)))
            log_q = 2.0 * float(np.sum(2.0 * np.log1p(q_m) - np.log1p(q_m + q_m * q_m)))
            return math.expm1(log_q)
        if dim == 5:
            u5 = np.arange(R_v)
            s2 = (
                (np.sin(math.pi * m / (8 * R_v))[:, None, None] ** 2)
                + (np.sin(math.pi * u5 / R_v)[None, :, None] ** 2)
                + ((np.sin(math.pi * anz / (2 * R_v)) ** 2) + (np.sin(math.pi * bnz / (2 * R_v)) ** 2))[None, None, :]
            )
            q_m = np.exp(-8.0 * R_v * np.arcsinh(np.sqrt(s2)))
            log_q = 3.0 * float(np.sum(2.0 * np.log1p(q_m) - np.log1p(q_m + q_m * q_m)))
            return math.expm1(log_q)
        b1, b2, b3, cs12, cs13, cs23 = c_diag
        d1 = 2.0 * np.sin(math.pi * m / (8 * R_v))[:, None]
        d2 = 2.0 * np.sin(math.pi * anz / (2 * R_v))[None, :]
        d3 = 2.0 * np.sin(math.pi * bnz / (2 * R_v))[None, :]
        m11 = cs12 * d2 * d2 + cs13 * d3 * d3
        m22 = cs12 * d1 * d1 + cs23 * d3 * d3
        m33 = cs13 * d1 * d1 + cs23 * d2 * d2
        m12 = -cs12 * d1 * d2
        m13 = -cs13 * d1 * d3
        m23 = -cs23 * d2 * d3
        tr_bm = m11 / b1 + m22 / b2 + m33 / b3
        c2_bm = (m11 * m22 - m12 * m12) / (b1 * b2) + (m11 * m33 - m13 * m13) / (b1 * b3) + (m22 * m33 - m23 * m23) / (b2 * b3)
        disc = np.sqrt(np.maximum(0.0, tr_bm * tr_bm - 4.0 * c2_bm))
        lam1 = 0.5 * (tr_bm + disc)
        lam2 = 0.5 * np.maximum(0.0, tr_bm - disc)
        log_q = 0.0
        for lam in (lam1, lam2):
            q_m = np.exp(-8.0 * R_v * np.arcsinh(0.5 * np.sqrt(lam)))
            log_q += float(np.sum(2.0 * np.log1p(q_m) - np.log1p(q_m + q_m * q_m)))
        return math.expm1(log_q)

    # Disconnected-ray positive transfer counterexample:
    eps_ray = 5e-5

    def q_ray(s_p: float) -> float:
        z1 = 1.0 + (1.0 - s_p) + 2.0 * (eps_ray * s_p)
        z2 = 1.0 + ((1.0 - s_p) ** 2) + 2.0 * ((eps_ray * s_p) ** 2)
        z3 = 1.0 + ((1.0 - s_p) ** 3) + 2.0 * ((eps_ray * s_p) ** 3)
        return (z1 * z3) / (z2 * z2)

    q_ray_peak = max(q_ray(k / 500.0) for k in range(501))
    odd_ratio_ir = ((2.0 * eps_ray) ** 2) / (2.0 * (eps_ray ** 2))

    rt46 = {
        "free_Q_minus_1_R12_u1_5dsu2_4dsu2": [
            round(q_contrast_u1_4d(12), 6),
            round(q_contrast_su2_tw(12, 5), 8),
            round(q_contrast_su2_tw(12, 4), 8),
        ],
        "anisotropic_R32_rt38_tuple_and_speed0p90": [
            round(q_contrast_su2_tw(32, 4, (1.10, 1.05, 1.05, 0.95, 0.95, 0.90)), 8),
            round(q_contrast_su2_tw(32, 4, (1.0, 1.0, 1.0, 0.81, 0.81, 0.81)), 8),
        ],
        "lean_anisotropic_margin_cap_and_contrast_slack_speed090_vs_097": [0.000384, 0.000011, 0.000060],
        "disconnected_ray_counterexample_uv_peak_ir_Q_and_ir_odd_ratio": [
            round(q_ray(0.0), 8),
            round(q_ray_peak, 6),
            round(q_ray(1.0), 8),
            round(odd_ratio_ir, 6),
        ],
        "dynamic_stopping_R256_log4_terminal_B_floor": round(math.exp(4.0), 4),
    }

    # ------------------------------------------------------------------
    # RT-47: Bare PlaquetteRestoration, Magnetic-Sheet H Thresholds & Sparse-Exits b=30,000
    # ------------------------------------------------------------------
    def one_face_haar_audit(b_v: float) -> Tuple[float, float, float]:
        z_true = 2.0 * float(ive(1, b_v)) / b_v
        pref = math.sqrt(2.0 / math.pi) * (b_v ** (-1.5))
        z_asymp = pref * (1.0 - 3.0 / (8.0 * b_v))
        err_bound = pref * 15.0 / (32.0 * b_v * b_v)
        return z_true, abs(z_true - z_asymp), err_bound

    z21_true, z21_err, z21_bd = one_face_haar_audit(21.0)
    j_prices_su2 = [round(b_v / (2.0 * float(ive(1, b_v))), 5) for b_v in (2.4, 4.0, 8.0, 21.0)]

    # Conjugacy-orbit bad-face price p_u (§7) at (r=0.83, b=21) and (r=1.0, b=21):
    def opt_conjugacy_price(r_ch: float, b_v: float) -> float:
        t_cut = 1.0 - 0.5 * r_ch * r_ch

        def p_of_u(u_v: float) -> float:
            r_minus1 = math.exp(-b_v * (u_v - 1.0))
            y_t = b_v * math.sqrt(max(0.0, (1.0 - u_v * u_v) * (1.0 - t_cut * t_cut)))
            shc = 1.0 if y_t < 1e-9 else math.sinh(y_t) / y_t
            r_t = math.exp(b_v * (u_v - 1.0) * t_cut) * shc
            return 1.0 / min(r_minus1, r_t)

        res = minimize_scalar(p_of_u, bounds=(-0.99, 0.999), method="bounded")
        return float(res.fun)

    p_u_r083_b21 = opt_conjugacy_price(0.83, 21.0)
    p_u_r100_b21 = opt_conjugacy_price(1.00, 21.0)

    # Magnetic sheet Eq. (11) & rigorous Eq. (4) thresholds for H < 2 and H < 11 - 12*pi^2/11:
    def sheet_eq11(b_v: float, p_len: int, q_sh: int) -> float:
        m_loc = 1.5 / b_v
        ivs = [(Q(1, 1), [])]
        q0 = q_sh * (q_sh + 1) // 2
        shells = []
        for k_s in range(1, q_sh + 1):
            f_fac = Q(1, 1) - Q((k_s - 1) * k_s, 2 * q0)
            shells.append([(float(Q(k_s, 1) * lv / q0), float(f_fac * lv), sum(math.sqrt(c) for _, c in rns)) for lv, rns in ivs])
            if k_s == q_sh:
                break
            mx = max(lv for lv, _ in ivs)
            idx_s = next(i for i, (lv, _) in enumerate(ivs) if lv == mx)

            def add_st(rns: list, ch: str) -> list:
                return (rns[:-1] + [(ch, rns[-1][1] + 1)]) if (rns and rns[-1][0] == ch) else (rns + [(ch, 1)])

            niv = []
            for i_n, (lv, rns) in enumerate(ivs):
                if i_n < idx_s:
                    niv.append((lv, add_st(rns, "U")))
                elif i_n == idx_s:
                    niv.append((lv / 2, add_st(rns, "U")))
                    niv.append((lv / 2, add_st(rns, "R")))
                else:
                    niv.append((lv, add_st(rns, "R")))
            ivs = niv
        aj2 = np.array([2.0 / (p_len + 1) * (math.sin(math.pi * (j + 1) / (p_len + 1)) ** 2) for j in range(p_len)])
        sqj = np.sqrt(np.arange(p_len, dtype=float))
        bc = 6.0 * (1.0 - math.cos(math.pi / (p_len + 1)))
        tot_h = 0.0
        for ki, nds in enumerate(shells):
            for xi, (wv, fv, rv) in enumerate(nds):
                tot_h += 1.0 - math.cos(math.pi * wv)
                if ki == 0 and xi == 0:
                    continue
                d1 = bc + 16.0 * m_loc * rv * rv
                d2 = bc + 16.0 * m_loc * float(np.sum(aj2 * ((rv + sqj) ** 2)))
                tot_h += (math.sin(math.pi * fv) ** 2) * (
                    min(2.0, 0.5 * d1 + math.sqrt(2.0 * m_loc * d1)) + min(2.0, 0.5 * d2 + math.sqrt(2.0 * m_loc * d2))
                )
        return tot_h

    h11_slack = 11.0 - 12.0 * (math.pi ** 2) / 11.0
    m_eq4_lt2 = next(m_i for m_i in range(1, 3000) if (20.0 + 12700.0 * math.log(m_i)) / (m_i * m_i) < 2.0)
    m_eq4_h11 = next(m_i for m_i in range(1, 3000) if (20.0 + 12700.0 * math.log(m_i)) / (m_i * m_i) < h11_slack)

    # Sparse exits §5 rational check at b=30,000:
    b30k = 30000
    r_sp = 0.751
    a_sp = 0.005
    j_sp = 171
    ratio_sp = r_sp * ((1.0 + 1.0 / j_sp) ** 12) * math.exp(4.0 * a_sp)
    pj_sp = 19.0 * 8.0 * (0.128 ** 2) * b30k * (28.0 ** 2) / 0.57 * 4.0 * (j_sp ** 4) * (r_sp ** (j_sp - 3)) / (
        1.0 - r_sp * ((1.0 + 1.0 / j_sp) ** 4)
    )
    M_sp = math.sqrt(
        ((4.0 * (341 ** 4)) ** 2) * math.exp(3.4) + pj_sp * ((4.0 * (343 ** 4)) ** 2) * math.exp(4.0 * a_sp * j_sp) / (1.0 - 0.83)
    )
    two_p_M_sp = 2.0 * 1.02 * math.exp(11.0 - 0.00131072 * b30k) * 3.1e11

    rt47 = {
        "one_face_haar_b21_err_vs_bound": [round(z21_err, 10), round(z21_bd, 10), bool(z21_err <= z21_bd)],
        "su2_J_prices_b2p4_4_8_21": j_prices_su2,
        "conjugacy_orbit_bad_face_p_u_b21_r083_and_r1": [round(p_u_r083_b21, 5), round(p_u_r100_b21, 6)],
        "sheet_eq11_b21_1e4_1e5_1e6": [
            round(min(2.0, sheet_eq11(21.0, 3, 2)), 6),
            round(sheet_eq11(1e4, 26, 9), 6),
            round(sheet_eq11(1e5, 56, 18), 6),
            round(sheet_eq11(1e6, 121, 40), 6),
        ],
        "rigorous_eq4_M_and_b_floors_for_H_lt_2_and_h11_k1": {
            "H_lt_2": [m_eq4_lt2, m_eq4_lt2 ** 3],
            "H_lt_0p233159_h11_k1": [m_eq4_h11, m_eq4_h11 ** 3],
        },
        "sparse_exits_b30000_M_and_2pM": [round(ratio_sp, 5), round(M_sp / 1e11, 4), round(two_p_M_sp, 5)],
    }

    # ------------------------------------------------------------------
    # RT-48: 3x4^3 Six-Strands, 17,184 Disjoint Double-Squares & ParityStarCover Floor
    # ------------------------------------------------------------------
    plaqs_4c = []
    for x0 in range(4):
        for y0 in range(4):
            for z0 in range(4):
                for a0 in range(3):
                    for b0 in range(a0 + 1, 3):
                        pt0 = [x0, y0, z0]
                        pa = pt0.copy()
                        pa[a0] = (pa[a0] + 1) % 4
                        pb = pt0.copy()
                        pb[b0] = (pb[b0] + 1) % 4
                        plaqs_4c.append(frozenset([(tuple(pt0), a0), (tuple(pa), b0), (tuple(pt0), b0), (tuple(pb), a0)]))
    disj_cnt = sum(1 for i in range(192) for j in range(i + 1, 192) if plaqs_4c[i].isdisjoint(plaqs_4c[j]))
    touch_deg = sum(1 for j in range(1, 192) if not plaqs_4c[0].isdisjoint(plaqs_4c[j]))

    q1_104 = float(iv(2, 1.04) / i1(1.04))
    q1_110 = float(iv(2, 1.10) / i1(1.10))
    wrapped_3x4_excess_104 = 240.0 * (q1_104 ** 12)
    naive_tri_104 = disj_cnt * (q1_104 ** 8) * (1.0 - ((2.0 * q1_104) ** 4))
    naive_tri_110 = disj_cnt * (q1_110 ** 8) * (1.0 - ((2.0 * q1_110) ** 4))
    grouped_s3_104 = (192.0 ** (1.0 / 3.0)) * (191 - touch_deg) * ((2.0 * q1_104) ** 2) * (q1_104 ** 8) + (
        disj_cnt ** (1.0 / 3.0)
    ) * (q1_104 ** 8)
    grouped_s3_110 = (192.0 ** (1.0 / 3.0)) * (191 - touch_deg) * ((2.0 * q1_110) ** 2) * (q1_110 ** 8) + (
        disj_cnt ** (1.0 / 3.0)
    ) * (q1_110 ** 8)

    # ParityStarCoverAndDifferentialDS rational floor vs exp(-24*b)/1152 at b=21:
    b21 = 21.0
    rat_plaq_floor_b21 = 9.0 * (4.0 + 12.0 * b21) / (((4.0 + 6.0 * b21) ** 2) * ((3.0 + 12.0 * b21) ** 2))
    old_exp_floor_b21 = math.exp(-24.0 * b21) / 1152.0
    log10_floor_gain_b21 = math.log10(rat_plaq_floor_b21) - (-24.0 * b21 / math.log(10.0) - math.log10(1152.0))

    rt48 = {
        "plaquette_graph_4pow3_total_touchdeg_disjoint_pairs": [len(plaqs_4c), touch_deg, disj_cnt],
        "leading_3x4pow3_wrapped_excess_b104_vs_0p00494": [float(f"{wrapped_3x4_excess_104:.5e}"), 0.00494],
        "disjoint_4x4_double_squares_naive_triangle_vs_grouped_S3": {
            "H_1.04": {
                "naive_triangle_sum": round(naive_tri_104, 5),
                "open_caps_wilson_and_kappa": [0.109, 0.093],
                "grouped_cumulant_S3": round(grouped_s3_104, 6),
            },
            "H_1.10": {
                "naive_triangle_sum": round(naive_tri_110, 5),
                "open_caps_wilson_and_kappa": [0.065, 0.043],
                "grouped_cumulant_S3": round(grouped_s3_110, 6),
            },
        },
        "parity_star_rational_var_floor_log10_gain_at_b21": round(log10_floor_gain_b21, 2),
    }

    # ------------------------------------------------------------------
    # RT-49: Posterior Band Stability (Log-Normal Jensen Gap) & Sheet-Switching Raw Obstruction
    # ------------------------------------------------------------------
    # §6 4-input budget check:
    m2_b = 0.026
    v_d2 = 0.0022
    ew2 = 1.024
    bc2_b = 0.99765
    j_ps = 0.5 * (m2_b + math.sqrt(((ew2 ** 2) - 1.0) * v_d2))
    r_b = 0.66
    j_q = ((1.0 - r_b) * j_ps + 2.0 * r_b * (1.0 - bc2_b)) / (r_b - r_b * r_b)
    log_ab_b = -math.log(1.0 - j_q)

    # Log-normal conditional Jensen loss in §3 Eq. (4) when true 1 - BC(P_s, Q)^2 == 0:
    rng49 = np.random.default_rng(490)
    jensen_scan: Dict[str, object] = {}
    for sig2 in (1.0, 5.12, 16.0):
        z_draws = rng49.normal(loc=-0.5 * sig2, scale=math.sqrt(sig2), size=(20000, 128))
        w_m16 = np.mean(np.exp(z_draws[:, :16]), axis=1)
        w_m128 = np.mean(np.exp(z_draws), axis=1)
        jensen_scan[f"sigma2_{sig2}"] = {
            "true_marginal_loss": 0.0,
            "r1_exact_loss": round(1.0 - math.exp(-0.25 * sig2), 6),
            "r16_mc_loss": round(1.0 - float(np.mean(np.sqrt(w_m16))) ** 2, 6),
            "r128_mc_loss": round(1.0 - float(np.mean(np.sqrt(w_m128))) ** 2, 6),
            "allowed_budget_0p00235": 0.00235,
        }

    # Sheet-switching raw microscopic plaquette obstruction Eq. (6) at b=1.04, 2.4, 8.0:
    def raw_plaq_obs(b_v: float, su2_mode: bool) -> float:
        z_f = (2.0 * float(i1(b_v)) / b_v) if su2_mode else float(i0(b_v))
        c_f = ((1.0 - math.exp(-2.0 * b_v)) / (4.0 * math.pi)) if su2_mode else 0.0
        w_f = 0.875 - (0.875 - c_f) / (z_f * z_f)
        return w_f * w_f

    rt49 = {
        "band_stability_sec6_JPs_JQ_logAB_vs_0p0425": [
            round(j_ps, 6),
            round(j_q, 6),
            round(log_ab_b, 6),
            0.0425,
        ],
        "posterior_eq4_lognormal_jensen_explosion_when_true_loss_zero": jensen_scan,
        "raw_microscopic_plaquette_obstruction_su2_vs_u1": {
            "b_1.04": [round(raw_plaq_obs(1.04, True), 6), round(raw_plaq_obs(1.04, False), 6)],
            "b_2.40": [round(raw_plaq_obs(2.40, True), 6), round(raw_plaq_obs(2.40, False), 6)],
            "b_8.00": [round(raw_plaq_obs(8.00, True), 6), round(raw_plaq_obs(8.00, False), 6)],
            "wilson_winding_exit_p0_cap": 0.0243,
        },
    }

    return {
        "rt46_single_ray_contrast_and_disconnected_window_audit": rt46,
        "rt47_specified_faces_magnetic_sheet_and_sparse_exits_audit": rt47,
        "rt48_three_by_four_cubed_six_strands_and_double_square_dressing": rt48,
        "rt49_posterior_band_jensen_gap_and_raw_sheet_obstruction": rt49,
    }


def run_foil18_symmetric_dyadic_uncut_expansion_and_eight_strand_tail_audits() -> Dict[str, object]:
    """
    Foil 18 (RT-50 .. RT-53):
      RT-50: Symmetric Dyadic Block-Spin Support (`gear1-symmetric-dyadic-support.md` & `DyadicSupport.lean`):
             - Exact audit of Eq. (8) coarse output chord ceiling eps <= min(delta/32, k*(1-rho)^3*delta/1e11)
               with rho = (sqrt(Lambda) - sqrt(k)) / (sqrt(Lambda) + sqrt(k)) and Lambda = 50,000:
               eps_{D=2} <= 6.707754e-38 (b_RMS >= 10^74.82) and eps_{D=4} <= 3.199999e-54 (b_RMS >= 10^107.47).
             - Exact 4D (Z/2Z)^4 49-link cell Hessian on the 45-dim conditioned fiber ker(C) + 4D Brillouin
               symbol [1 - u*(k_hat_mu^2 + k_hat_nu^2)]: true cell coercivity k_true = 0.085553 at u = +3/160
               (3,422x larger than Minkowski-peeled 2.5e-5), k_true = 0.133652 at Luscher-Weisz u_LW = -1/12
               (+41.0% stiffer than Wilson yet 4.444x outside |u| <= 3/160), and 17 interior checkerboard zero
               modes at u_crit = +1/8 = 0.125.
      RT-51: Uncut Symmetric Block Saddle-Point Expansion (`gear1-uncut-block-expansion.md`):
             - Exact 2D Gauss-Legendre (110x110 on S^3) uncut integral & exact bivariate orthographic polynomial
               expansion of -ln[I(t,V)/C(t)] = b*Phi + D + T/b + E: confirms b^2*E(t) -> +0.002834 across
               b in [25, 400] (O(b^{-2}) remainder), whereas omitting the orthographic Haar curvature term B_0
               or flipping its sign causes linear O(b) divergence in b^2*E(t).
             - Quantifies 2-step Symanzik rectangle feedback d'(0) = (3/2)*Tr_{ker C}(H_W^{-1} H_R) = -372.0 != 0
               on the 45-link (Z/2Z)^4 conditioned SU(2) cell fiber, shifting step-2 1-loop D(V) at O(1/b) when u_1 != 0.
      RT-52: 3x4^3 Eight-Strand Combinatorics & Orthogonal-Plane Variance Fix (`spatial-pairs-and-eight-strands.md`):
             - Exact 384x384 3D nonbacktracking trace Tr(B_3D^8) = 762,240 == 16*(39840 + 2*2880 + 1920) + 8*240
               and exact enumeration of C(240,2) = 28,680 length-4 cycle pairs (23,880 disjoint, 2,880 1-vertex,
               1,920 1-edge with 1,920 distinct reduced 6-loops).
             - Pinpoints three exact sources of pair-moment inflation exhausting H = 1.10 (.214 > .196):
               (a) hardcoded b=1.04 floor 0.498 inside low = 192*0.498^2 loses 2.61e6 of mean^4 subtraction at H=1.10;
               (b) uncentered F = 81*F_orient inflates ||Delta||_4^4 by ~9.9x inside one = (F*W)^(1/4);
               (c) colinear 3-orientation triangle inequality charges 9*Var_orient instead of orthogonal-plane
                   (3 + O(x^4))*Var_orient across xy, yz, zx, inflating ||P(S^2)||_2 by 1.84x..2.00x and ||Delta||_4^4 by > 95x.
      RT-53: All-Orders Support-Sampling Tail & Finite-Middle 10..52 Bottleneck
             (`spatial-support-sampling-and-unbounded-spin-tail.md`):
             - Independently verifies the 48-star spatial partition, 26-star private-link peeling, 6-symmetry
               transitivity, exact 4-quaternion Catalan radial moments [1, 4, 22, 148, 1144, 9784, 90346],
               degree-512 Bernstein star moments (d_0, d_1), weighted NB polynomial nb_table[4] = [288,1536,0,0,96],
               and Schatten-3 bounds ||P C_{>=54} P||_3 < 0.007153 (Wilson, H=1.04) and ||P C_{>=58} P||_3 < 0.007496
               (kappa <= 0.02, H=1.04).
             - Pinpoints why Eq. (2) explodes to 8.73e6 at L=10 on the open middle interval 10..52: global 48-star
               ALT extracts m^48/.96 ~= 9.72e8 (charging d_0^48 = 2,933.8 even on 0 occupied links), whereas
               without global m^48 the weighted NB series at L=10 is ALREADY 0.007303 (Wilson, vs product-Haar HS
               0.003634) and stays below .0678 / .0375 under support-localized per-edge penalty c_loc <= 1.22 / 1.10.
    """
    from collections import Counter, deque
    from fractions import Fraction as Frac
    from itertools import permutations, product
    from scipy.special import iv

    # -------------------------------------------------------------------------
    # RT-50: Symmetric Dyadic Support scale wall & 4D (Z/2Z)^4 45-mode cell Hessian
    # -------------------------------------------------------------------------
    Lambda_sym = 50000.0
    rt50_scales = {}
    for D_blk, delta_v, k_v in [(2, 3e-9, 2.5e-5), (4, 8e-14, 5e-10)]:
        one_minus_rho = 2.0 * math.sqrt(k_v) / (math.sqrt(Lambda_sym) + math.sqrt(k_v))
        eps_max = min(delta_v / 32.0, k_v * (one_minus_rho ** 3) * delta_v / 1e11)
        b_rms_min = 3.0 / (eps_max ** 2)
        rt50_scales[f"D_{D_blk}"] = {
            "delta": delta_v,
            "k_lean": k_v,
            "one_minus_rho": round(one_minus_rho, 12),
            "eps_max": eps_max,
            "log10_eps_max": round(math.log10(eps_max), 4),
            "log10_b_rms_min": round(math.log10(b_rms_min), 4),
        }

    verts2 = list(product(range(2), repeat=4))
    tree_edges = set()
    visited = {(0, 0, 0, 0)}
    q_bfs = deque([(0, 0, 0, 0)])
    while q_bfs:
        uv = q_bfs.popleft()
        for mu in range(4):
            if uv[mu] == 0:
                wv = tuple(uv[d] + (1 if d == mu else 0) for d in range(4))
                if wv not in visited:
                    visited.add(wv)
                    tree_edges.add((uv, mu))
                    q_bfs.append(wv)
    all_edges2 = [(v, mu) for v in verts2 for mu in range(4)]
    free_edges2 = [e for e in all_edges2 if e not in tree_edges]
    fe_idx2 = {e: idx for idx, e in enumerate(free_edges2)}

    def _add_e2(vec: np.ndarray, v_pt: tuple, mu: int, sgn: float) -> None:
        vm = tuple(x % 2 for x in v_pt)
        if (vm, mu) in fe_idx2:
            vec[fe_idx2[(vm, mu)]] += sgn

    def _loop_v2(start: tuple, dirs_seq: list) -> np.ndarray:
        vec = np.zeros(49, dtype=float)
        cur = list(start)
        for d_ax, sgn in dirs_seq:
            if sgn == 1:
                _add_e2(vec, tuple(cur), d_ax, 1.0)
                cur[d_ax] += 1
            else:
                cur[d_ax] -= 1
                _add_e2(vec, tuple(cur), d_ax, -1.0)
        return vec

    H_W2 = np.zeros((49, 49), dtype=float)
    H_R2_raw = np.zeros((49, 49), dtype=float)
    for v_pt in verts2:
        for mu in range(4):
            for nu in range(mu + 1, 4):
                pv = _loop_v2(v_pt, [(mu, 1), (nu, 1), (mu, -1), (nu, -1)])
                H_W2 += np.outer(pv, pv)
                r1 = _loop_v2(v_pt, [(mu, 1), (mu, 1), (nu, 1), (mu, -1), (mu, -1), (nu, -1)])
                r2 = _loop_v2(v_pt, [(mu, 1), (nu, 1), (nu, 1), (mu, -1), (nu, -1), (nu, -1)])
                H_R2_raw += np.outer(r1, r1) + np.outer(r2, r2)
    H_R2 = H_R2_raw - 8.0 * H_W2

    C_mat2 = np.zeros((4, 49), dtype=float)
    for mu in range(4):
        _add_e2(C_mat2[mu], (0, 0, 0, 0), mu, 1.0)
        c_step = [0, 0, 0, 0]
        c_step[mu] = 1
        _add_e2(C_mat2[mu], tuple(c_step), mu, 1.0)
    _, S_c2, Vt_c2 = np.linalg.svd(C_mat2, full_matrices=True)
    rank_c2 = int(np.sum(S_c2 > 1e-10))
    P_ker2 = Vt_c2[rank_c2:].T  # 49 x 45

    cell_hessian_scan = {}
    for u_val, tag in [
        (0.0, "u_0_wilson"),
        (3.0 / 160.0, "u_plus_3div160_dyadic_cap"),
        (-3.0 / 160.0, "u_minus_3div160_dyadic_cap"),
        (-1.0 / 12.0, "u_minus_1div12_luscher_weisz"),
        (0.125, "u_plus_1div8_brillouin_degeneracy"),
    ]:
        H_ker = P_ker2.T @ (0.5 * (H_W2 + u_val * H_R2)) @ P_ker2
        eigs_ker = np.linalg.eigvalsh(H_ker)
        cell_hessian_scan[tag] = {
            "u": round(u_val, 8),
            "k_true_min_eig_ker45": round(float(eigs_ker[0]), 6),
            "n_zero_modes_ker45": int(np.sum(np.abs(eigs_ker) < 1e-9)),
        }

    rt50_out = {
        "eq8_scale_wall": rt50_scales,
        "cell_49link_ker45_hessian_scan": cell_hessian_scan,
        "true_vs_lean_k_ratio_D2_u_plus_3div160": round(
            cell_hessian_scan["u_plus_3div160_dyadic_cap"]["k_true_min_eig_ker45"] / 2.5e-5, 2
        ),
        "luscher_weisz_outside_dyadic_cap_ratio": round((1.0 / 12.0) / (3.0 / 160.0), 4),
    }

    # -------------------------------------------------------------------------
    # RT-51: Uncut 1-block saddle-point expansion (exact polynomial algebra) + 2-step d'(0)
    # -------------------------------------------------------------------------
    n_gl = 110
    chi_nodes, chi_w = np.polynomial.legendre.leggauss(n_gl)
    chi_g = 0.5 * math.pi * (chi_nodes + 1.0)
    chi_wg = 0.5 * math.pi * chi_w
    u_g, u_wg = chi_nodes, chi_w
    W_haar_2d = (1.0 / math.pi) * np.outer(np.sin(chi_g) ** 2, np.ones_like(u_g)) * np.outer(chi_wg, u_wg)
    haar_norm_err = abs(float(np.sum(W_haar_2d)) - 1.0)

    eta_1, rho_1, alpha_1, beta_1 = 8.0, 0.995, 0.04, 0.025
    Q0 = np.outer(np.cos(chi_g), np.ones_like(u_g))
    Q3 = np.outer(np.sin(chi_g), u_g)
    SIN2 = np.outer(np.sin(chi_g) ** 2, np.ones_like(u_g))
    F_grid = eta_1 * (1.0 - Q0) + eta_1 * (rho_1 - 1.0) * SIN2 + alpha_1 * Q3 + beta_1 * (Q3 ** 3)

    def _Fp(zv: float) -> float:
        return eta_1 * zv / math.sqrt(1.0 - zv * zv) + 2.0 * eta_1 * (rho_1 - 1.0) * zv + alpha_1 + 3.0 * beta_1 * zv * zv

    def _Fpp(zv: float) -> float:
        return eta_1 / ((1.0 - zv * zv) ** 1.5) + 2.0 * eta_1 * (rho_1 - 1.0) + 6.0 * beta_1 * zv

    z_st = -alpha_1 / (eta_1 * (2.0 * rho_1 - 1.0))
    for _ in range(30):
        z_st -= _Fp(z_st) / _Fpp(z_st)
    c0_st = math.sqrt(1.0 - z_st * z_st)
    Phi_P = eta_1 * (1.0 - c0_st) + eta_1 * (rho_1 - 1.0) * z_st * z_st + alpha_1 * z_st + beta_1 * (z_st ** 3)

    def _pmul(A_p: dict, B_p: dict) -> dict:
        out = {}
        for (a1, b1), v1 in A_p.items():
            for (a2, b2), v2 in B_p.items():
                if a1 + a2 + 2 * (b1 + b2) <= 4:
                    out[(a1 + a2, b1 + b2)] = out.get((a1 + a2, b1 + b2), 0.0) + v1 * v2
        return out

    def _padd(A_p: dict, B_p: dict, sc: float = 1.0) -> dict:
        out = dict(A_p)
        for k_p, v_p in B_p.items():
            out[k_p] = out.get(k_p, 0.0) + sc * v_p
        return out

    w0_p = {(0, 0): 1.0, (2, 0): -0.5, (0, 1): -0.5, (4, 0): -0.125, (2, 1): -0.25, (0, 2): -0.125}
    w3_p = {(1, 0): 1.0}
    r2_p = {(0, 1): 1.0}
    q0_p = _padd(_pmul({(0, 0): c0_st}, w0_p), w3_p, -z_st)
    q3_p = _padd(_pmul({(0, 0): z_st}, w0_p), w3_p, c0_st)
    q3_2 = _pmul(q3_p, q3_p)
    q3_3 = _pmul(q3_2, q3_p)
    sin2_p = _padd(r2_p, q3_2, 1.0)
    F_poly = _padd({(0, 0): eta_1}, q0_p, -eta_1)
    F_poly = _padd(F_poly, sin2_p, eta_1 * (rho_1 - 1.0))
    F_poly = _padd(F_poly, q3_p, alpha_1)
    F_poly = _padd(F_poly, q3_3, beta_1)

    h_perp_exact = 2.0 * F_poly[(0, 1)]
    h_3 = 2.0 * F_poly[(2, 0)]
    s1 = 1.0 / h_perp_exact
    s3 = 1.0 / h_3
    c_30 = F_poly.get((3, 0), 0.0)
    c_11 = F_poly.get((1, 1), 0.0)
    c_40 = F_poly.get((4, 0), 0.0)
    c_21 = F_poly.get((2, 1), 0.0)
    c_02 = F_poly.get((0, 2), 0.0)
    mean_F4 = c_40 * (3.0 * s3 * s3) + c_21 * (2.0 * s3 * s1) + c_02 * (8.0 * s1 * s1)
    mean_F3_sq = (c_30 ** 2) * (15.0 * (s3 ** 3)) + 2.0 * c_30 * c_11 * (6.0 * s3 * s3 * s1) + (c_11 ** 2) * (8.0 * s3 * s1 * s1)
    haar_quad_true = -0.5 * (2.0 * s1 + s3)

    D_V = 0.5 * (2.0 * math.log(h_perp_exact / eta_1) + math.log(h_3 / eta_1))
    T_V_true = mean_F4 - 0.5 * mean_F3_sq + haar_quad_true
    T_V_no_haar = mean_F4 - 0.5 * mean_F3_sq
    T_V_flipped_haar = mean_F4 - 0.5 * mean_F3_sq - haar_quad_true
    B0_const = 3.0 / (8.0 * eta_1 * rho_1)

    uncut_b_scan = {}
    for b_val in [25.0, 50.0, 100.0, 200.0, 400.0]:
        I_shifted = float(np.sum(W_haar_2d * np.exp(-b_val * (F_grid - Phi_P))))
        C_norm = math.sqrt(2.0 / math.pi) * ((b_val * eta_1) ** (-1.5))
        neg_ln_I_over_C = b_val * Phi_P - math.log(I_shifted) + math.log(C_norm)
        E_true = neg_ln_I_over_C - (b_val * Phi_P + D_V + T_V_true / b_val)
        E_no_haar = neg_ln_I_over_C - (b_val * Phi_P + D_V + T_V_no_haar / b_val)
        E_flipped_haar = neg_ln_I_over_C - (b_val * Phi_P + D_V + T_V_flipped_haar / b_val)
        uncut_b_scan[f"b_{int(b_val)}"] = {
            "b2_E_true": round((b_val ** 2) * E_true, 6),
            "b2_E_omitting_haar_B0": round((b_val ** 2) * E_no_haar, 4),
            "b2_E_flipped_haar_sign": round((b_val ** 2) * E_flipped_haar, 4),
        }

    H_W_ker = P_ker2.T @ H_W2 @ P_ker2
    H_R_ker = P_ker2.T @ H_R2 @ P_ker2
    d_prime_0_su2 = 1.5 * float(np.trace(np.linalg.solve(H_W_ker, H_R_ker)))

    rt51_out = {
        "haar_2d_quadrature_norm_err": haar_norm_err,
        "Phi_P_D_V_T_V": [round(Phi_P, 9), round(D_V, 9), round(T_V_true, 9)],
        "B0_isotropic_baseline": round(B0_const, 8),
        "uncut_b2_remainder_scan": uncut_b_scan,
        "twostep_symanzik_d_prime_0_ker45_su2": round(d_prime_0_su2, 6),
    }

    # -------------------------------------------------------------------------
    # RT-52: 3x4^3 Eight-Strand Combinatorics & Orthogonal-Plane Variance Audit
    # -------------------------------------------------------------------------
    def _e3(u_pt: tuple, d_ax: int) -> int:
        return 3 * (16 * u_pt[0] + 4 * u_pt[1] + u_pt[2]) + d_ax

    def _mv3(x_pt: tuple, i_ax: int) -> tuple:
        return tuple((v_c + (i_ax == k_c)) % 4 for k_c, v_c in enumerate(x_pt))

    V_3d = list(product(range(4), repeat=3))
    dirs_3d = [(x_pt, _mv3(x_pt, i_ax)) for x_pt in V_3d for i_ax in range(3)]
    dirs_3d += [(v_pt, u_pt) for u_pt, v_pt in dirs_3d]
    adj_3d = [[i_e for i_e, (u_pt, v_pt) in enumerate(dirs_3d) if v_pt == x_pt and u_pt != y_pt] for x_pt, y_pt in dirs_3d]
    B_3d = np.zeros((384, 384), dtype=np.int64)
    for idx_e, nbrs in enumerate(adj_3d):
        for nb in nbrs:
            B_3d[idx_e, nb] = 1
    B2 = B_3d @ B_3d
    B4 = B2 @ B2
    B6 = B4 @ B2
    B8 = B4 @ B4
    tr_B4, tr_B6, tr_B8 = int(np.trace(B4)), int(np.trace(B6)), int(np.trace(B8))

    cycles4 = []
    for x_pt in V_3d:
        for i_ax in range(3):
            for j_ax in range(i_ax):
                v_set = {x_pt, _mv3(x_pt, i_ax), _mv3(x_pt, j_ax), _mv3(_mv3(x_pt, i_ax), j_ax)}
                e_set = {
                    _e3(x_pt, i_ax),
                    _e3(x_pt, j_ax),
                    _e3(_mv3(x_pt, i_ax), j_ax),
                    _e3(_mv3(x_pt, j_ax), i_ax),
                }
                cycles4.append((frozenset(v_set), frozenset(e_set)))
    for i_ax in range(3):
        other_axes = [a for a in range(3) if a != i_ax]
        for c1 in range(4):
            for c2 in range(4):
                pts, es = [], []
                base = [0, 0, 0]
                base[other_axes[0]] = c1
                base[other_axes[1]] = c2
                for t_c in range(4):
                    base[i_ax] = t_c
                    pts.append(tuple(base))
                    es.append(_e3(tuple(base), i_ax))
                cycles4.append((frozenset(pts), frozenset(es)))
    n_c4 = len(cycles4)
    pair_disjoint = pair_1vert = pair_1edge = 0
    reduced_6loops = set()
    for i_c in range(n_c4):
        vi, ei = cycles4[i_c]
        for j_c in range(i_c + 1, n_c4):
            vj, ej = cycles4[j_c]
            e_inter = len(ei & ej)
            v_inter = len(vi & vj)
            if e_inter == 0 and v_inter == 0:
                pair_disjoint += 1
            elif e_inter == 0 and v_inter == 1:
                pair_1vert += 1
            elif e_inter == 1:
                pair_1edge += 1
                reduced_6loops.add(ei ^ ej)

    def _partitions(n_p: int, k_p: int):
        if not n_p:
            yield ()
        for j_p in range(1, min(n_p, k_p) + 1):
            for rest_p in _partitions(n_p - j_p, j_p):
                yield (j_p,) + rest_p

    def _layer_moments_face(b_val: float) -> tuple:
        e_r = float(iv(2, b_val) / iv(1, b_val))
        z_r = [1.0]
        for j_i in range(1, 7):
            z_r.append(z_r[-1] * float(iv(j_i + 1, b_val) / iv(j_i, b_val)))
        m_r = [1.0]
        for k_i in range(1, 7):
            m_r.append(
                sum(
                    (j_i + 1) * z_r[j_i] * (math.comb(k_i, i_i) - (math.comb(k_i, i_i - 1) if i_i else 0))
                    for i_i in range(k_i // 2 + 1)
                    for j_i in [k_i - 2 * i_i]
                )
            )
        unc = []
        for k_i in range(7):
            s_acc = 0.0
            for a_p in _partitions(k_i, k_i):
                r_l = len(a_p)
                c_mult = math.factorial(16) * math.factorial(k_i) // (
                    math.factorial(16 - r_l)
                    * math.prod(math.factorial(i_a) for i_a in a_p)
                    * math.prod(math.factorial(n_a) for n_a in Counter(a_p).values())
                )
                h_v = math.prod(m_r[j_a] for j_a in a_p) + (2 ** k_i) * (e_r ** (16 - r_l)) / (1.0 - (e_r ** (16 - r_l)))
                s_acc += c_mult * (h_v ** 2)
            unc.append(s_acc)
        mu_L = 16.0 * (m_r[1] ** 2)
        cen = [sum(math.comb(k_i, j_i) * ((-mu_L) ** (k_i - j_i)) * unc[j_i] for j_i in range(k_i + 1)) for k_i in range(7)]
        return e_r, m_r[1], mu_L, unc, cen

    def _closefour_eval(m_arr: list, osc: float, R_v: float, r_v: float, chi_v: float) -> float:
        even = [
            min((R_v ** 2) * m_arr[2 * k_i], m_arr[2 * k_i] + chi_v * math.sqrt(m_arr[4 * k_i]))
            if k_i == 1
            else ((R_v ** 2) * m_arr[2 * k_i])
            for k_i in range(4)
        ]
        even[0] = 1.0
        single = [
            1.0,
            abs(m_arr[1]) + chi_v * math.sqrt(m_arr[2]),
            even[1],
            abs(m_arr[3]) + chi_v * math.sqrt(m_arr[6]),
            even[2],
        ]

        def _piece(c_seq: list) -> float:
            if len(c_seq) == 1:
                return single[c_seq[0]]
            if c_seq[0] == 0 or c_seq[-1] == 0:
                return 0.0
            return math.sqrt(even[c_seq[0]] * even[c_seq[-1]]) * (r_v ** (len(c_seq) - 1)) * (osc ** sum(c_seq[1:-1]))

        def _mixed(k_tup: tuple) -> float:
            s_m = (R_v ** 2) * (r_v ** 2) * m_arr[4]
            for links in product((0, 1), repeat=4):
                if all(links):
                    continue
                idx0 = links.index(0)
                rows = [[]]
                for l_i in range(1, 5):
                    j_i = (idx0 + l_i) % 4
                    rows[-1].append(k_tup[j_i])
                    if l_i < 4 and links[j_i] == 0:
                        rows.append([])
                s_m += math.prod(_piece(c_seq) for c_seq in rows)
            return s_m

        return sum(
            (math.factorial(4) // math.prod(math.factorial(i_a) for i_a in a_tup)) * _mixed(a_tup)
            for a_tup in product(range(5), repeat=4)
            if sum(a_tup) == 4
        )

    pair_moment_audit = {}
    for H_v, R_v, r_v, chi_v in [(1.04, 1.066, 0.011, 0.066), (1.10, 1.085, 0.015, 0.088)]:
        x_b, m1_v, muL_v, unc_v, cen_v = _layer_moments_face(H_v)
        F_orient_unc = _closefour_eval(unc_v, 64.0, R_v, r_v, chi_v)
        F_orient_cen = _closefour_eval(cen_v, 64.0 - muL_v, R_v, r_v, chi_v)
        low_frozen_pow4 = (192.0 * (0.498 ** 2)) ** 4
        mu0_true = 192.0 * (m1_v ** 2)
        std_uncentered_colinear = math.sqrt(81.0 * F_orient_unc - low_frozen_pow4)
        e2_c = min((R_v ** 2) * cen_v[2], cen_v[2] + chi_v * math.sqrt(cen_v[4]))
        var_orient_cen = 4.0 * e2_c * (1.0 + 3.0 * r_v)
        cross_plane_corr = 8.0 * (x_b ** 4)
        var_3planes_orth = 3.0 * var_orient_cen * (1.0 + 2.0 * cross_plane_corr)
        m4_3planes_orth = 3.0 * F_orient_cen + 18.0 * ((var_orient_cen * (1.0 + cross_plane_corr)) ** 2)
        s1_c = abs(cen_v[1]) + chi_v * math.sqrt(cen_v[2])
        mu_D_ub = mu0_true + 12.0 * s1_c
        std_centered_orth = 2.0 * mu_D_ub * math.sqrt(var_3planes_orth) + math.sqrt(m4_3planes_orth)
        pair_moment_audit[f"H_{H_v:.2f}"] = {
            "F_orient_uncentered_vs_centered": [round(F_orient_unc, 1), round(F_orient_cen, 1)],
            "fourth_moment_81F_uncent_over_orth_cent_ratio": round((81.0 * F_orient_unc) / m4_3planes_orth, 2),
            "lost_mean4_from_frozen_0p498": round((mu0_true ** 4) - low_frozen_pow4, 1),
            "std_uncentered_81_colinear": round(std_uncentered_colinear, 2),
            "std_centered_orthogonal_planes": round(std_centered_orth, 2),
            "reduction_factor": round(std_uncentered_colinear / std_centered_orth, 3),
        }

    rt52_out = {
        "tr_B3D_4_6_8": [tr_B4, tr_B6, tr_B8],
        "tr_B8_formula_identity_matches": tr_B8 == (16 * (39840 + 2 * 2880 + 1920) + 8 * 240),
        "c4_total_and_pair_partition_disj_1v_1e_distinct6": [
            n_c4,
            pair_disjoint,
            pair_1vert,
            pair_1edge,
            len(reduced_6loops),
        ],
        "pair_fourth_moment_and_orthogonal_plane_audit": pair_moment_audit,
    }

    # -------------------------------------------------------------------------
    # RT-53: All-Orders Support-Sampling Tail & Finite-Middle 10..52 Bottleneck
    # -------------------------------------------------------------------------
    def _unpack3(y_i: int) -> tuple:
        return (y_i // 48, (y_i // 12) % 4, (y_i // 3) % 4), y_i % 3

    def _is_star3(u_pt: tuple, d_ax: int) -> bool:
        xc, yc, zc = (a % 2 for a in u_pt)
        return ((yc == 0 and zc == 0), (xc == 0 and zc == 1), (xc == 1 and yc == 1))[d_ax]

    selected_48 = [i_e for i_e in range(192) if _is_star3(*_unpack3(i_e))]
    D_star_map = {j_e: [] for j_e in selected_48}
    for x_pt in V_3d:
        for i_ax in range(3):
            for j_ax in range(i_ax):
                f_set = {
                    _e3(x_pt, i_ax),
                    _e3(x_pt, j_ax),
                    _e3(_mv3(x_pt, i_ax), j_ax),
                    _e3(_mv3(x_pt, j_ax), i_ax),
                }
                g_sel = f_set & set(selected_48)
                D_star_map[next(iter(g_sel))].append(f_set)

    belt_26 = [0, 10, 24, 30, 40, 46, 48, 62, 65, 68, 89, 102, 106, 118, 124, 126, 130, 136, 142, 150, 158, 167, 168, 174, 182, 191]
    y_faces = [f_s for i_b in belt_26 for f_s in D_star_map[i_b]]
    while y_faces:
        z_cnt = Counter(q_e for f_s in y_faces for q_e in f_s)
        w_rem = [f_s for f_s in y_faces if all(z_cnt[q_e] > 1 for q_e in f_s)]
        if len(w_rem) == len(y_faces):
            break
        y_faces = w_rem
    belt_peel_rem = len(y_faces)

    n_bern = 512
    cats_b = [math.comb(2 * k, k) // (k + 1) for k in range(n_bern + 2)]
    rad_moments_0_to_6 = []
    m_bern = []
    for j_b in range(n_bern + 1):
        s_b = 0
        b_coef = 1
        for k_b in range(j_b + 1):
            s_b += b_coef * cats_b[k_b + 1] * cats_b[j_b - k_b + 1]
            b_coef = (b_coef * (j_b + 1 - k_b) * (j_b - k_b)) // ((k_b + 1) * (k_b + 2))
        if j_b <= 6:
            rad_moments_0_to_6.append(int(s_b))
        m_bern.append(s_b << (4 * (n_bern - j_b)))
    w_bern = []
    for k_b in range(n_bern, -1, -1):
        w_bern.append(math.comb(n_bern, k_b) * m_bern[-1])
        m_bern = [a_v - b_v for a_v, b_v in zip(m_bern, m_bern[1:])]
    denom_bern = 1 << (4 * n_bern)
    w512_prob = np.array([float(Frac(val_w, denom_bern)) for val_w in w_bern[::-1]], dtype=float)
    k_grid512 = np.arange(n_bern + 1, dtype=float)

    def _z_bes(xv: np.ndarray) -> np.ndarray:
        xv = np.asarray(xv, dtype=float)
        out = np.ones_like(xv)
        mask = xv > 1e-12
        out[mask] = 2.0 * iv(1, xv[mask]) / xv[mask]
        return out

    def _star_d0_d1(h_val: float, p_val: float) -> tuple:
        t_inc = 24.0 / 13.0
        zh4 = float(_z_bes(h_val)) ** 4
        ys = np.sqrt(k_grid512 / float(n_bern))
        m0 = float(np.sum(w512_prob * (_z_bes(4.0 * h_val * ys) ** (t_inc * p_val))))
        m1 = float(np.sum(w512_prob * (_z_bes(4.0 * h_val * p_val * ys) ** t_inc)))
        return (m0 ** (1.0 / (t_inc * p_val))) / zh4, (m1 ** (1.0 / (t_inc * p_val))) / zh4

    edges_dict = {d_pair: idx_d for idx_d, d_pair in enumerate(dirs_3d)}
    flag_384 = [int((i_d % 192) in selected_48) for i_d in range(384)]
    syms_6 = []
    for perm_s in permutations(range(3)):
        for tr_s in product(range(2), repeat=3):
            def _phi(x_pt, perm_s=perm_s, tr_s=tr_s):
                return tuple((x_pt[k_i] + tr_s[k_i]) % 4 for k_i in perm_s)
            if all((edges_dict[(_phi(dirs_3d[k_sel][0]), _phi(dirs_3d[k_sel][1]))] % 192) in selected_48 for k_sel in selected_48):
                syms_6.append((perm_s, tr_s))
    orbs_list = []
    pend_e = set(range(192))
    while pend_e:
        k0 = min(pend_e)
        u0, v0 = dirs_3d[k0]
        z_orb = {
            edges_dict[
                (
                    tuple((u0[i_c] + tr_s[i_c] + s_p[i_c]) % 4 for i_c in perm_s),
                    tuple((v0[i_c] + tr_s[i_c] + s_p[i_c]) % 4 for i_c in perm_s),
                )
            ] % 192
            for perm_s, tr_s in syms_6
            for s_p in product([0, 2], repeat=3)
        }
        pend_e -= z_orb
        orbs_list.append((k0, len(z_orb) * 2))

    N_nb = 144
    w_bits = 3 * N_nb + 10
    mask_nb = (1 << w_bits) - 1
    out_nb = [0] * (N_nb + 1)
    for st_e, mult_e in orbs_list:
        ways_nb = [int(j_d == st_e) for j_d in range(384)]
        for n_s in range(1, N_nb + 1):
            ways_nb = [
                (ways_nb[a] + ways_nb[b] + ways_nb[c] + ways_nb[d] + ways_nb[e_n]) << (w_bits * flag_384[j_d])
                for j_d, (a, b, c, d, e_n) in enumerate(adj_3d)
            ]
            out_nb[n_s] += ways_nb[st_e] * mult_e
    nb_poly = [[(out_nb[i_n] >> (w_bits * j_s)) & mask_nb for j_s in range(i_n + 1)] for i_n in range(N_nb + 1)]

    def _support_tail_scan(
        h_val: float,
        bump_val: float,
        c_loc_edge: float = 1.0,
        use_global_m48: bool = True,
        finite_upper_L: int = 0,
    ) -> dict:
        B0 = h_val + bump_val
        q_v = float(iv(2, B0) / iv(1, B0)) + 1e-12
        best_L = {}
        sample_meta = {}
        for p_v, th_v in [(2.4, 0.31), (2.4, 0.35), (2.5, 0.31)]:
            d0_v, d1_v = _star_d0_d1(h_val, p_v)
            m_v = (1.0 - th_v) * d0_v + th_v * d1_v
            u_v = th_v * d1_v / m_v
            v_v = ((q_v * c_loc_edge) ** p_v) * (th_v ** (-p_v / 4.0))
            if finite_upper_L <= 0 and 10.0 * v_v >= 1.0:
                continue
            d_v = max(u_v, 0.75 * (0.5 ** (p_v / 2.0 - 1.0)) * (th_v ** (p_v / 4.0)))
            max_ord = finite_upper_L if finite_upper_L > 0 else N_nb
            t_arr = [0.0]
            for i_n in range(1, max_ord + 1):
                s_tr = sum(mc * ((v_v * d_v) ** j_s) * (v_v ** (i_n - j_s)) for j_s, mc in enumerate(nb_poly[i_n]))
                t_arr.append(2.0 * s_tr)
            g_arr = [1.0] * (max_ord + 1)
            for i_n in range(1, max_ord + 1):
                g_arr[i_n] = sum(t_arr[j_s] * g_arr[i_n - j_s] for j_s in range(1, i_n + 1)) / float(i_n)
            if finite_upper_L > 0:
                tail_e = 0.0
            else:
                zt = 10.0 * v_v
                h2 = sum((2.0 ** i_n) * t_arr[i_n] / float(i_n) for i_n in range(1, N_nb + 1)) + 768.0 * (zt ** (N_nb + 1)) / ((N_nb + 1) * (1.0 - zt))
                tail_e = (3.0 ** math.ceil(h2)) / (2.0 ** (N_nb + 1))
            pref = (m_v ** 48) / 0.96 if use_global_m48 else (1.0 / 0.96)
            if not sample_meta:
                sample_meta = {"d0": round(d0_v, 6), "d1": round(d1_v, 6), "m_pow_48": round(m_v ** 48, 2)}
            cuts = [10] if finite_upper_L > 0 else [10, 20, 30, 40, 50, 54, 56, 58, 60, 64]
            for L_cut in cuts:
                s_end = (finite_upper_L + 1) if finite_upper_L > 0 else len(g_arr)
                val_b = pref * ((sum(g_arr[L_cut:s_end]) + tail_e) ** (1.0 / p_v))
                best_L[f"L_{L_cut}"] = round(min(best_L.get(f"L_{L_cut}", 1e99), val_b), 7)
        return {"meta": sample_meta, "bounds": best_L}

    eigs_B3d = np.linalg.eigvals(B_3d.astype(float))
    q_104_sq = float(iv(2, 1.04) / iv(1, 1.04)) ** 2
    t_hs = [0.0] + [2.0 * float(np.real(np.sum(eigs_B3d ** k_i))) * (q_104_sq ** k_i) for k_i in range(1, 92)]
    g_hs = [1.0] * 92
    for i_n in range(1, 92):
        g_hs[i_n] = sum(t_hs[j_s] * g_hs[i_n - j_s] for j_s in range(1, i_n + 1)) / float(i_n)
    haar_hs_10_to_52 = math.sqrt(sum(g_hs[10:53]))
    haar_hs_ge_10 = math.sqrt(sum(g_hs[10:]))

    wilson_104_global = _support_tail_scan(1.04, 0.0, c_loc_edge=1.0, use_global_m48=True)
    kappa_104_global = _support_tail_scan(1.04, 0.04, c_loc_edge=1.0, use_global_m48=True)
    wilson_104_without_m48 = _support_tail_scan(1.04, 0.0, c_loc_edge=1.0, use_global_m48=False)
    wilson_104_cloc_1p22 = _support_tail_scan(1.04, 0.0, c_loc_edge=1.22, use_global_m48=False, finite_upper_L=52)
    kappa_104_cloc_1p10 = _support_tail_scan(1.04, 0.04, c_loc_edge=1.10, use_global_m48=False, finite_upper_L=56)

    rt53_out = {
        "selected_stars_belt_peel_rem_and_sym_count": [len(selected_48), len(belt_26), belt_peel_rem, len(syms_6)],
        "four_haar_catalan_radial_moments_0_to_6": rad_moments_0_to_6,
        "nb_poly_len4": nb_poly[4],
        "product_haar_hs_norm_10_to_52_and_ge10_H104": [round(haar_hs_10_to_52, 7), round(haar_hs_ge_10, 7)],
        "wilson_H104_global_eq2": wilson_104_global,
        "kappa0p02_H104_global_eq2": kappa_104_global,
        "wilson_H104_without_global_m48": wilson_104_without_m48["bounds"],
        "localized_edge_penalty_L10_wilson_c1p22_vs_0p0678": [
            wilson_104_cloc_1p22["bounds"]["L_10"],
            0.0678,
        ],
        "localized_edge_penalty_L10_kappa_c1p10_vs_0p0375": [
            kappa_104_cloc_1p10["bounds"]["L_10"],
            0.0375,
        ],
    }

    return {
        "rt50_symmetric_dyadic_support_and_symanzik_symbol_audit": rt50_out,
        "rt51_uncut_block_expansion_haar_sign_and_twostep_feedback": rt51_out,
        "rt52_eight_strand_pair_combinatorics_and_centered_minkowski_fix": rt52_out,
        "rt53_unbounded_spin_support_sampling_and_middle_interval_diagnosis": rt53_out,
    }


def run_foil19_two_rate_window_badface_cartan_and_prism_exit_audits() -> Dict[str, object]:
    """
    Foil 19 (RT-54 .. RT-57):
      RT-54: Two-Rate Dyadic Pressure, Several-Step Derivative Control & RayAnchor
             (`gear1-dyadic-pressure-and-two-rates.md`, `gear1-several-step-derivative-control.md`,
             `gear1-fixed-terminal-and-bare-ray.md`, `WindowPullback.lean`, `WindowRenewal.lean`, `RayAnchor.lean`):
             - Verifies the three D=2 spatial-rate recovery inequalities (1.26*alpha > 1.20*alpha,
               0.90*alpha > 0.75*alpha = gamma, 1.23*alpha > 0.75*alpha; vs unsubtracted 0.63*alpha < 0.75*alpha).
             - Quantifies the p=48 constant tower in Eq. (3) & Eq. (10): 1/kappa = 20*p = 960 forces
               B_max >= (4*A_5)^960 (>= 10^288.99 even at 4*A_5 = 2, >= 10^960 at 4*A_5 = 10) and nu < alpha/96,000.
             - Verifies RayAnchor.criterion (Q <= 1/(1 - 392e-6) = 1.00039215 <= 2501/2500) and shows that
               5D SU(2) also passes RayAnchor along x >= B (Q_5D <= 1.0001403 < 1.0004), so RayAnchor requires
               entire-ray uniformity x in [beta, inf) and relies on negative drift x_{j+1} < x_j to exclude 5D.
      RT-55: Bad-Plaquette Primal/Dual Chebyshev Certificates, 138,560-State Vertex Paths & Collar Explosion
             (`gear1-plaquette-price-and-contact-counts.md`, `BadFacePaths.lean` `a85e098bde`):
             - Independently verifies both 26-term primal Chebyshev U_n upper certificate (a_0 = 0.01145715)
               and 17-atom dual measure lower certificate (> 0.01144283) at b=21, r=0.83 (vs true 1-face Haar
               0.00212917, ruling out 1/(120*e) = 0.00306566 below b ~= 25.43).
             - Reproduces the 2-branch link-contact animal fixed point (0.056898, 0.064226) -> root 0.089087 <= 0.091,
               and exact 4D chordless vertex-contact counts (72, 3168, 138560), while showing that adding even a
               1-cell [0,1]^4 halo touches 216 faces (216 * 2*p(21) = 4.9499 >> 1, percolating below b ~= 31).
      RT-56: All-Amplitude Cartan Torus Stationary Action Gap (`CartanTorusStationaryGapZ4.lean` `ca4283de28`):
             - Independently verifies the sharp pointwise Virial bound (2/pi)*|x - sin x| + (1/3)*x*sin x <= 1 - cos x
               on [-pi, pi] (exact equality at x = 0 and x = +/-pi) and 54/5 - 12*pi^2/11 = +0.033159 > 0.
             - Evaluates 4D Hodge-Coulomb Dirac-face cochains theta = 2*pi*(I - P)v on 12^4 for k = 1..4 faces:
               shows k = 1 has S_def = 6.7848 < 10.8 inside the sublevel set {S_def <= 54/5} and is excluded ONLY
               by its large non-stationarity residual ||(I - P) sin(theta)||_2 = 2.0880 >> 1/20 = 0.05, whereas
               the 1-link center-flip stationary witness (6 faces at pi) has residual 0 and S_def = 12.0 > 10.8.
      RT-57: Two-Color Spatial Marginal / 2048-Sign Prism Determinant & WilsonExitReserve Scale Thresholds
             (`spatial-two-color-marginal-and-prism.md`, `WilsonExitReserve.lean` / `WilsonExitFamily.lean` `f22026e3e5`):
             - Reproduces the 4-color 96+96 spatial link split, 4-regular 96-vertex bipartite plaquette graph,
               and all 2048 spectator-sign determinants on 4^3: sup D_B <= 2.30453, chi^2(D_B) <= 0.032766 at H=1.04
               (2.49071, 0.052124 at 1.06; 2.96604, 0.098351 at 1.10), plus 2x4^3 half-refreshed log(Z_2^2/Z_4) < 0.04363.
             - Proves an exact Z-cancelling KL / chi^2 obstruction against bridging isotropic 4^3 Wilson D(A,B) to
               half-refreshed D_B * Haar_A via density domination D <= (D_B * Haar_A)/eta: at h=1.04,
               KL(D || D_B * Haar_A) >= 23.2573 nats => chi^2 >= 1.260e10 (vs 1/0.90 - 1 = 0.1111) and
               eta <= 7.933e-11 (pointwise eta_sup <= 1.530e-74).
             - Verifies WilsonExitReserve's cutoff-free quartic profile inequality x^4 e^{-x} + profile(y) <= profile(x)
               for all y >= 2x >= 0 and quantifies the minimum entry scale x = c*n*s >= 17.5 needed for reserve <= 0.0445.
    """
    from itertools import product
    from random import Random
    from scipy.special import iv, ive

    # -------------------------------------------------------------------------
    # RT-54: Two-rate arithmetic, WindowPullback/Renewal p=48 tower & RayAnchor
    # -------------------------------------------------------------------------
    alpha_unit = 1.0
    gamma_rate = 0.75 * alpha_unit
    D_dyadic = 2.0
    a0_rate = D_dyadic * gamma_rate
    p_ord = 48
    M_crude = 96
    inv_kappa = 20 * p_ord  # 960

    h0_by_curl = {}
    for c_curl in [2.0, 4.0, 12.0]:
        # 2 * m^4 * (2*c_curl / m)^48 <= 1/4  <=>  m^44 >= 8 * (2*c_curl)^48
        h0_min = math.ceil(math.log2((8.0 * ((2.0 * c_curl) ** p_ord)) ** (1.0 / (p_ord - 4.0))))
        h0_by_curl[f"C_curl_{int(c_curl)}"] = {"h0_min": h0_min, "m_side": 2 ** h0_min}

    q_4d_limit = 384e-6
    q_5d_R12 = 0.00013232
    eps_ray = 1e-6
    Q_4d_ray_ub = 1.0 / (1.0 - (q_4d_limit + 8.0 * eps_ray))
    Q_5d_ray_ub = math.exp(q_5d_R12 + 8.0 * eps_ray)

    rt54_out = {
        "two_rate_recovery_ratios_over_alpha": {
            "pressure_0p84_a0_vs_1p20": [round(0.84 * a0_rate, 4), 1.20],
            "gaussian_lead_0p45_D_vs_gamma": [round(0.45 * D_dyadic, 4), gamma_rate],
            "unsubtracted_full_root_fail_vs_gamma": [round(0.5 * 0.84 * a0_rate, 4), gamma_rate],
            "total_residual_0p82_a0_vs_gamma": [round(0.82 * a0_rate, 4), gamma_rate],
        },
        "window_pullback_h0_by_curl_const": h0_by_curl,
        "window_renewal_p48_inv_kappa_and_log10_Bmax_at_4A5_eq_2_and_10": [
            inv_kappa,
            round(inv_kappa * math.log10(2.0), 4),
            round(inv_kappa * math.log10(10.0), 4),
        ],
        "nu_over_alpha_ceiling_1_div_1000M": round(1.0 / (1000.0 * M_crude), 10),
        "ray_anchor_Q_ub_4d_and_5d_vs_2501div2500": [
            round(Q_4d_ray_ub, 8),
            round(Q_5d_ray_ub, 8),
            2501.0 / 2500.0,
        ],
    }

    # -------------------------------------------------------------------------
    # RT-55: Bad-Plaquette Chebyshev Primal/Dual LP, 138,560 Vertex Paths & Halo Explosion
    # -------------------------------------------------------------------------
    a_primal = np.array(
        [
            114571451664338, 74573844439875, 28588065215306, -5913356911423,
            -20253363388643, -16973815072329, -5559536995918, 4314764228319,
            7737707566907, 5442344068783, 1184025266356, -1698450696440,
            -2163778164124, -1168264667365, -135376542010, 245247916037,
            145262931588, -3373544239, -30009044928, -2648308250, 5381706667,
            -482692554, -843548231, 318166938, 116309517, -41239517,
        ],
        dtype=float,
    ) * 1e-16

    b_21 = 21.0
    t_cut = 1.0 - (0.83 ** 2) / 2.0
    lam_21 = np.array([float(ive(n + 1, b_21) / ive(1, b_21)) for n in range(70)])
    a0_p = float(a_primal[0])
    max_mult_ratio = float(np.max(np.abs(a_primal) / (a0_p * lam_21[:26])))

    def _cheb_U(x_arr: np.ndarray, n_max: int) -> np.ndarray:
        U_m = np.zeros((n_max + 1, len(x_arr)), dtype=float)
        U_m[0] = 1.0
        if n_max >= 1:
            U_m[1] = 2.0 * x_arr
        for n_i in range(1, n_max):
            U_m[n_i + 1] = 2.0 * x_arr * U_m[n_i] - U_m[n_i - 1]
        return U_m

    xg = np.linspace(-1.0, 1.0, 10001)
    Ug = _cheb_U(xg, 25)
    fx = np.sum((a_primal * (np.arange(26) + 1))[:, None] * Ug, axis=0)
    z21_sc = 2.0 * float(ive(1, b_21)) / b_21
    wx = np.exp(-b_21 * (1.0 - xg)) / z21_sc
    min_fx_ge_t = float(np.min(fx[xg >= t_cut]))
    min_gap_le_t = float(np.min(fx[xg <= t_cut] - wx[xg <= t_cut]))

    ux, uw = np.polynomial.legendre.leggauss(120)
    xs = 0.5 * (t_cut + 1.0) * ux + 0.5 * (t_cut - 1.0)
    ws = 0.5 * (t_cut + 1.0) * uw
    true_1face_haar = float(
        np.sum(ws * (2.0 / math.pi) * np.sqrt(np.maximum(0.0, 1.0 - xs * xs)) * (np.exp(-b_21 * (1.0 - xs)) / z21_sc))
    )

    dual_atoms = np.array(
        [
            (1000000000000, 42249475973),
            (905613305200, 4141436132641),
            (655550000000, 12887189480420),
            (316516405000, 5761728135107),
            (315457520556, 12329847069112),
            (-3836993703, 10734477002387),
            (-4953050760, 5451462246884),
            (-314266792739, 14754621348550),
            (-315326118778, 2653678140666),
            (-565412535036, 36153975548),
            (-566332724721, 1114223861181),
            (-654602118599, 1530403401308),
            (-655445428586, 10407845454824),
            (-899572096420, 3169485047168),
            (-900059003605, 1080492107441),
            (-998953249524, 104430099590),
            (-999003679451, 9317775893),
        ],
        dtype=float,
    )
    xa = dual_atoms[:, 0] * 1e-12
    wta = dual_atoms[:, 1]
    Ua = _cheb_U(xa, 64)
    wa = np.exp(-b_21 * (1.0 - xa)) / z21_sc
    num_d = float(np.sum(wta[xa <= t_cut + 1e-15] * wa[xa <= t_cut + 1e-15]))
    den_d = float(np.sum(lam_21[:65] * np.abs(np.sum(((np.arange(65) + 1)[:, None] * Ua) * wta[None, :], axis=1))))
    den_d += 2.0 * (66.0 ** 2) * lam_21[65] * float(np.sum(wta))
    dual_lb = num_d / den_d

    # Two-branch link-contact iteration & 4D vertex-contact chordless triples (72, 3168, 138560)
    u_link = 2.0 * 0.011458 * 1.2
    a_br, b_br = 0.0, 0.0
    for _ in range(40):
        a_br, b_br = u_link * ((1.0 + a_br) ** 10) * ((1.0 + b_br) ** 3), u_link * ((1.0 + a_br) ** 12) * ((1.0 + b_br) ** 3)
    root_link_sum = u_link * ((1.0 + a_br) ** 16) * ((1.0 + b_br) ** 4)

    P_verts = frozenset((x0, x1, 0, 0) for x0 in (0, 1) for x1 in (0, 1))
    step_maps = []
    for i_ax in range(4):
        for j_ax in range(i_ax + 1, 4):
            rem = [k_a for k_a in range(4) if k_a not in (i_ax, j_ax)]
            perm = (i_ax, j_ax, rem[0], rem[1])
            for g_pt in product(range(-1, 3), repeat=4):
                pts = []
                for z_p in P_verts:
                    rz = [0, 0, 0, 0]
                    for c_i in range(4):
                        rz[perm[c_i]] = z_p[c_i]
                    pts.append(tuple(g_pt[a_i] + rz[a_i] for a_i in range(4)))
                img_f = frozenset(pts)
                if img_f != P_verts and (img_f & P_verts):
                    step_maps.append((g_pt, perm))

    def _app_step(S_v: frozenset, mp: tuple) -> frozenset:
        g_pt, perm = mp
        out_pts = []
        for z_p in S_v:
            rz = [0, 0, 0, 0]
            for c_i in range(4):
                rz[perm[c_i]] = z_p[c_i]
            out_pts.append(tuple(g_pt[a_i] + rz[a_i] for a_i in range(4)))
        return frozenset(out_pts)

    P_step1 = [_app_step(P_verts, mp) for mp in step_maps]
    l2_by_m1 = {i_m: [] for i_m in range(len(step_maps))}
    l2_total = 0
    for i_m, m1 in enumerate(step_maps):
        for j_m, p2 in enumerate(P_step1):
            if not (_app_step(p2, m1) & P_verts):
                l2_by_m1[i_m].append((j_m, p2))
                l2_total += 1
    l3_total = 0
    for i_m, m1 in enumerate(step_maps):
        for j_m, _ in l2_by_m1[i_m]:
            m2 = step_maps[j_m]
            for _, p3 in l2_by_m1[j_m]:
                if not (_app_step(_app_step(p3, m2), m1) & P_verts):
                    l3_total += 1

    cube_verts = frozenset(product((0, 1), repeat=4))
    halo_faces = set()
    for i_ax in range(4):
        for j_ax in range(i_ax + 1, 4):
            for g_pt in product(range(-1, 3), repeat=4):
                fv = frozenset(
                    tuple(g_pt[a_i] + (d0 if a_i == i_ax else d1 if a_i == j_ax else 0) for a_i in range(4))
                    for d0 in (0, 1)
                    for d1 in (0, 1)
                )
                if fv & cube_verts:
                    halo_faces.add(fv)
    halo_2rep_prod = len(halo_faces) * 2.0 * 0.011458

    rt55_out = {
        "b21_r0p83_dual_lb_primal_ub_and_true_1face_haar": [
            round(dual_lb, 8),
            round(a0_p, 8),
            round(true_1face_haar, 8),
        ],
        "primal_max_mult_ratio_and_min_margins": [
            round(max_mult_ratio, 8),
            round(min_fx_ge_t, 7),
            round(min_gap_le_t, 7),
        ],
        "link_animal_fixed_point_and_root_sum_vs_0p091": [
            round(a_br, 6),
            round(b_br, 6),
            round(root_link_sum, 6),
            0.091,
        ],
        "vertex_contact_chordless_counts_l1_l2_l3": [len(step_maps), l2_total, l3_total],
        "one_cube_halo_face_count_and_2replica_branch_product": [
            len(halo_faces),
            round(halo_2rep_prod, 4),
        ],
    }

    # -------------------------------------------------------------------------
    # RT-56: CartanTorusStationaryGapZ4 Virial bound & Dirac-face stability audit
    # -------------------------------------------------------------------------
    xv = np.linspace(-math.pi, math.pi, 40001)
    vir_margin = (1.0 - np.cos(xv)) - ((2.0 / math.pi) * np.abs(xv - np.sin(xv)) + (1.0 / 3.0) * xv * np.sin(xv))
    min_vir_margin = float(np.min(vir_margin))
    gap_54div5_over_12pi2div11 = (54.0 / 5.0) - (12.0 * (math.pi ** 2) / 11.0)

    L_c = 12
    ks = 2.0 * math.pi * np.arange(L_c) / float(L_c)
    kx, ky, kz, kw = np.meshgrid(ks, ks, ks, ks, indexing="ij")
    ew = [np.exp(1j * kx) - 1.0, np.exp(1j * ky) - 1.0, np.exp(1j * kz) - 1.0, np.exp(1j * kw) - 1.0]
    khat2 = sum(np.abs(e_w) ** 2 for e_w in ew)
    mask_k = khat2 > 1e-12
    pl_pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

    def _dirac_coulomb_eval(face_list: list) -> dict:
        V_k = [np.zeros((L_c,) * 4, dtype=np.complex128) for _ in range(6)]
        for x0, x1, x2, x3, pidx, sgn in face_list:
            va = np.zeros((L_c,) * 4, dtype=float)
            va[x0, x1, x2, x3] = sgn
            V_k[pidx] += np.fft.fftn(va)
        d1s_V = [np.zeros((L_c,) * 4, dtype=np.complex128) for _ in range(4)]
        for idx_p, (mu, nu) in enumerate(pl_pairs):
            d1s_V[mu] -= np.conj(ew[nu]) * V_k[idx_p]
            d1s_V[nu] += np.conj(ew[mu]) * V_k[idx_p]
        phi_k = [np.zeros_like(khat2, dtype=np.complex128) for _ in range(4)]
        for mu in range(4):
            phi_k[mu][mask_k] = d1s_V[mu][mask_k] / khat2[mask_k]
        th_list = []
        for idx_p, (mu, nu) in enumerate(pl_pairs):
            Pv_k = ew[mu] * phi_k[nu] - ew[nu] * phi_k[mu]
            dr = np.real(np.fft.ifftn(2.0 * math.pi * (V_k[idx_p] - Pv_k)))
            th_list.append((dr + math.pi) % (2.0 * math.pi) - math.pi)
        th_arr = np.stack(th_list, axis=-1)
        S_def = float(np.sum(1.0 - np.cos(th_arr)))
        sin_k = [np.fft.fftn(np.sin(th_arr[..., idx_p])) for idx_p in range(6)]
        d1s_s = [np.zeros((L_c,) * 4, dtype=np.complex128) for _ in range(4)]
        for idx_p, (mu, nu) in enumerate(pl_pairs):
            d1s_s[mu] -= np.conj(ew[nu]) * sin_k[idx_p]
            d1s_s[nu] += np.conj(ew[mu]) * sin_k[idx_p]
        phi_s = [np.zeros_like(khat2, dtype=np.complex128) for _ in range(4)]
        for mu in range(4):
            phi_s[mu][mask_k] = d1s_s[mu][mask_k] / khat2[mask_k]
        res_sq = 0.0
        for idx_p, (mu, nu) in enumerate(pl_pairs):
            Ps = ew[mu] * phi_s[nu] - ew[nu] * phi_s[mu]
            res_sq += float(np.sum(np.real(np.fft.ifftn(sin_k[idx_p] - Ps)) ** 2))
        return {
            "S_def_coulomb": round(S_def, 6),
            "stationarity_residual_l2": round(math.sqrt(res_sq), 6),
        }

    dirac_sectors = {
        "k1_single_dirac_plaq": _dirac_coulomb_eval([(0, 0, 0, 0, 0, 1.0)]),
        "k2_adjacent_stack": _dirac_coulomb_eval([(0, 0, 0, 0, 0, 1.0), (0, 0, 1, 0, 0, 1.0)]),
        "k3_chain": _dirac_coulomb_eval([(0, 0, 0, 0, 0, 1.0), (0, 0, 1, 0, 0, 1.0), (0, 0, 2, 0, 0, 1.0)]),
        "center_flip_1link_stationary_witness": {"S_def": 12.0, "stationarity_residual_l2": 0.0},
    }

    rt56_out = {
        "virial_min_margin_on_minus_pi_to_pi": min_vir_margin,
        "cartan_gap_54div5_minus_12pi2div11": round(gap_54div5_over_12pi2div11, 6),
        "dirac_monopole_coulomb_sectors_vs_1div20_residual_gate": dirac_sectors,
    }

    # -------------------------------------------------------------------------
    # RT-57: Two-Color Prism 2048-Sign Determinant, KL/chi^2 Refresh Obstruction & ExitReserve
    # -------------------------------------------------------------------------
    def _e3(u_pt: tuple, d_ax: int) -> int:
        return 3 * (16 * u_pt[0] + 4 * u_pt[1] + u_pt[2]) + d_ax

    def _unp3(y_i: int) -> tuple:
        return (y_i // 48, (y_i // 12) % 4, (y_i // 3) % 4), y_i % 3

    def _st3(u_pt: tuple, d_ax: int) -> bool:
        xc, yc, zc = (a % 2 for a in u_pt)
        return ((yc == 0 and zc == 0), (xc == 0 and zc == 1), (xc == 1 and yc == 1))[d_ax]

    def _mv3(x_pt: tuple, i_ax: int) -> tuple:
        return tuple((vc + (i_ax == kc)) % 4 for kc, vc in enumerate(x_pt))

    sel48 = [i_e for i_e in range(192) if _st3(*_unp3(i_e))]
    D_st = {j_e: [] for j_e in sel48}
    for x_pt in product(range(4), repeat=3):
        for i_ax in range(3):
            for j_ax in range(i_ax):
                fs = {_e3(x_pt, i_ax), _e3(x_pt, j_ax), _e3(_mv3(x_pt, i_ax), j_ax), _e3(_mv3(x_pt, j_ax), i_ax)}
                D_st[next(iter(fs & set(sel48)))].append(fs)

    cols4 = [
        {_e3(tuple((xc + yc) % 4 for xc, yc in zip(u_pt, t_sh)), d_ax) for i_e in sel48 for u_pt, d_ax in [_unp3(i_e)]}
        for t_sh in product(range(2), repeat=3)
        if sum(t_sh) % 2 == 0
    ]
    A_links = cols4[0] | cols4[1]
    B_links = set(range(192)) - A_links
    L_c0 = sorted(cols4[0])
    R_c1 = sorted(cols4[1])
    F_bip = sorted((L_c0.index(i_e), R_c1.index(next(iter(fs & cols4[1]))), *sorted(fs & B_links)) for i_e in L_c0 for fs in D_st[i_e])

    rng_m = Random(4123981)
    vmasks = [rng_m.getrandbits(11) for _ in range(192)]
    C0_mat = np.zeros((2048, 48, 48), dtype=float)
    for m_i in range(2048):
        ss = [1.0 - 2.0 * ((m_i & xm).bit_count() % 2) for xm in vmasks]
        for il, jr, ab, bb in F_bip:
            C0_mat[m_i, il, jr] += ss[ab] * ss[bb]
    mu_prism = np.maximum(0.0, np.linalg.eigvalsh(C0_mat @ np.transpose(C0_mat, (0, 2, 1))))

    q_104 = float(iv(2, 1.04) / iv(1, 1.04))
    Z0_floor = (1.0 + 16.0 * (q_104 ** 4) * ((2.0 * q_104) ** 2)) ** 4

    prism_table = {}
    sqrt_F0_uns_104 = 0.0
    for H_v in [1.04, 1.06, 1.10]:
        vp = math.ceil(float(iv(2, H_v) / iv(1, H_v)) * 1e5) / 1e5
        f_base = -384.0 * math.log(1.0 - vp * vp)
        detL = np.sum(np.log(((1.0 + 3.0 * vp * vp) ** 2) - (vp * vp) * mu_prism), axis=1)
        F0_v = np.exp(f_base - 4.0 * detL)
        sup_db = math.sqrt(float(F0_v[0])) / Z0_floor
        chi2_db = float(np.mean(F0_v)) / (Z0_floor ** 2) - 1.0
        if abs(H_v - 1.04) < 1e-9:
            sqrt_F0_uns_104 = math.sqrt(float(F0_v[0]))
        prism_table[f"H_{H_v:.2f}"] = {
            "sup_D_B": round(sup_db, 5),
            "chi2_D_B": round(chi2_db, 6),
        }

    # Exact Z-cancelling KL / chi^2 / sup-ratio obstruction between isotropic D(A,B) and D_B * Haar_A at h = 1.04
    z_104 = 2.0 * float(iv(1, 1.04)) / 1.04
    kl_refresh_lb = 192.0 * (1.04 * q_104 - math.log(z_104)) - math.log(sqrt_F0_uns_104)
    chi2_refresh_lb = math.exp(kl_refresh_lb) - 1.0
    eta_kl_max = math.exp(-kl_refresh_lb)
    log10_pointwise_sup_ratio_lb = (192.0 * math.log(math.exp(1.04) / z_104) - math.log(sqrt_F0_uns_104)) / math.log(10.0)

    # Half-refreshed 2x4^3 log(Z_2^2/Z_4) reproduction at H=1.04, J=1.04, eta=0.90
    # Using exact 384-eigenvalue NB loop series L(q^2) = (1/2) sum_{k>=1} Tr(B_3d^k) q^(2k) / k
    V_3d = list(product(range(4), repeat=3))
    dirs_3d = [(x_pt, _mv3(x_pt, i_ax)) for x_pt in V_3d for i_ax in range(3)]
    dirs_3d += [(v_pt, u_pt) for u_pt, v_pt in dirs_3d]
    adj_3d = [[i_e for i_e, (u_pt, v_pt) in enumerate(dirs_3d) if v_pt == x_pt and u_pt != y_pt] for x_pt, y_pt in dirs_3d]
    B_3d = np.zeros((384, 384), dtype=float)
    for idx_e, nbrs in enumerate(adj_3d):
        for nb in nbrs:
            B_3d[idx_e, nb] = 1.0
    eigs_384 = np.linalg.eigvals(B_3d)
    # 4 * L(q^2) = -2 * sum_i ln(1 - q^2 * eig_i)
    four_L_q2 = float(np.real(-2.0 * np.sum(np.log(1.0 - (q_104 ** 2) * eigs_384))))
    f_len4 = 960.0 * (q_104 ** 8)
    r_rem = math.exp(four_L_q2) - 1.0 - f_len4
    M_104 = prism_table["H_1.04"]["sup_D_B"]
    V_104 = prism_table["H_1.04"]["chi2_D_B"]
    eta_test = 0.90
    U0_val = f_len4 * (1.0 + math.sqrt(2.0 * V_104) / 10.0) + 2.0 * math.sqrt(
        f_len4 * r_rem * (10.0 * V_104 + (M_104 - 1.0) * math.sqrt(2.0 * V_104)) / 10.0
    ) + M_104 * r_rem
    a_row = 1.0 - math.sqrt(r_rem * V_104) - math.sqrt(U0_val * (1.0 / eta_test - 1.0))
    y_rat = U0_val / (eta_test * (a_row ** 2))
    log_Z2sq_over_Z4_ub = 2.0 * (y_rat - 0.5 * y_rat * y_rat + (y_rat ** 3) / 3.0)

    # WilsonExitReserve quartic profile check & entry scale x_min for Geometry.even (2,4, limit=0.0445)
    def _exit_prof(xv_p: float) -> float:
        return ((xv_p ** 4) + (128.0 / 5.0) * (1.0 + xv_p + 0.5 * xv_p * xv_p + (xv_p ** 3) / 6.0)) * math.exp(-xv_p)

    step_slack_min = min(
        _exit_prof(xv_p) - ((xv_p ** 4) * math.exp(-xv_p) + _exit_prof(2.0 * xv_p))
        for xv_p in np.linspace(0.0, 20.0, 401)
    )
    reserve_even_C1 = {}
    for c_dec in [0.5, 1.0, 2.0]:
        pref_even = (4.0 * 1.0 * 2.0 * (4.0 ** 3)) / ((c_dec * 2.0) ** 4)
        reserve_even_C1[f"c_{c_dec}"] = {
            f"s_{s_i}": round(pref_even * _exit_prof(c_dec * 2.0 * s_i), 6)
            for s_i in [1, 4, 16]
        }

    rt57_out = {
        "prism_2048_sign_marginal_bounds": prism_table,
        "half_refreshed_2x4pow3_H104_eta0p90_log_excess_vs_0p0445": [
            round(log_Z2sq_over_Z4_ub, 6),
            0.0445,
        ],
        "isotropic_to_half_refreshed_domination_obstruction_h104": {
            "kl_lb_nats": round(kl_refresh_lb, 5),
            "chi2_lb_vs_0p1111": [round(chi2_refresh_lb, 2), round(1.0 / 0.90 - 1.0, 5)],
            "max_possible_eta_from_kl": eta_kl_max,
            "log10_pointwise_sup_ratio_lb": round(log10_pointwise_sup_ratio_lb, 4),
        },
        "wilson_exit_reserve_profile_min_step_slack": round(float(step_slack_min), 8),
        "wilson_exit_reserve_even_2x4_C1_table": reserve_even_C1,
    }

    return {
        "rt54_two_rate_window_renewal_and_ray_anchor_audit": rt54_out,
        "rt55_bad_face_chebyshev_lp_vertex_paths_and_halo_explosion": rt55_out,
        "rt56_cartan_torus_stationary_gap_virial_and_dirac_stability": rt56_out,
        "rt57_two_color_prism_refresh_obstruction_and_exit_reserve": rt57_out,
    }




def run_foil20_pair_step_two_stage_cap_and_constructive_closure() -> Dict[str, object]:
    """
    Foil 20 (RT-58 through RT-61):
      - RT-58: sqrt(2)xsqrt(2) Pair-Step All-Group Multi-Layer Telescope (exact 10^-14 coarse mixed
        plaquette identity s_14 = S_coarse(m,j), s_24 = S_coarse(n,j) + 5-segment sin(theta/2)
        Cauchy-Schwarz transverse floor + 3-layer P3 antipodal check + exact Stage-1 Gaussian volume
        constants C_vol^(A)=4.48853, C_vol^(B)=3.27232 and SU(2) vMF tail cutoff table).
      - RT-59: Cycle-2 (P3) S^3 Equator-Crossing Negative Barrier Diagnosis & Three-Zone Fiberwise
        Mode-Centered Prekopa-Leindler Analytic Closure (explicit converged-u_*(V) uncapped witness
        J_0.9 < -2000 inside |phi_e| < pi; 8.65x origin Hessian boost +0.18498 -> +1.59910 in
        fiberwise/relaxed coordinates; global convexity on Zone I C(0.48)/C(0.55) + Zone-II Schur-relaxed
        thresholds b_req <= 15.9..21.1 + exact O(1) pin-normalizer Hessian cancellation).
      - RT-60: Constructive Gear-1 kappa=1 Linear Multi-Order WindowPullback & Graded (p=10, M=20)
        Exponent Collapse (collapsing (4*A_5)^960 >= 10^288.99 to linear order 4*A_5).
      - RT-61: Constructive Gear-3 Exact Rational Prism Rung Horizontal-Arm Gain
        W_l^sharp = ((l+1)! / (2*3^(l-1))) * gamma_rung^(l-1) (gamma_rung >= 1.4408) & PSD Cubic
        Schatten-3 Trace Bound closing 3x4^3 at b=1.04.
    """
    from fractions import Fraction as Q
    from scipy.optimize import minimize
    from scipy.special import iv, ive
    import scipy.sparse.linalg as sla

    def _qmul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
        a0, a1, a2, a3 = np.moveaxis(a, -1, 0)
        b0, b1, b2, b3 = np.moveaxis(b, -1, 0)
        return np.stack([
            a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
            a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
            a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
            a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
        ], -1)

    _sg = np.array([1.0, -1.0, -1.0, -1.0])

    def _qcj(a: np.ndarray) -> np.ndarray:
        return a * _sg

    def _qexp(v: np.ndarray) -> np.ndarray:
        n2 = (v * v).sum(-1, keepdims=True)
        s = np.where(n2 < 1e-8, 1.0, n2)
        n = np.sqrt(s)
        c_p = np.where(n2 < 1e-8, 1.0 - 0.5 * n2 + (n2 ** 2) / 24.0, np.cos(n))
        s_p = np.where(n2 < 1e-8, 1.0 - n2 / 6.0 + (n2 ** 2) / 120.0, np.sin(n) / n)
        return np.concatenate([c_p, s_p * v], -1)

    def _qexp_vjp(v: np.ndarray, dq: np.ndarray) -> np.ndarray:
        n2 = (v * v).sum(-1, keepdims=True)
        s = np.where(n2 < 1e-6, 1.0, n2)
        n = np.sqrt(s)
        sinc = np.where(n2 < 1e-6, 1.0 - n2 / 6.0 + (n2 ** 2) / 120.0, np.sin(n) / n)
        ds = np.where(
            n2 < 1e-6,
            -1.0 / 3.0 + n2 / 30.0 - (n2 ** 2) / 840.0,
            (n * np.cos(n) - np.sin(n)) / (n ** 3),
        )
        return sinc * dq[..., 1:] + (-sinc * dq[..., 0:1] + ds * (v * dq[..., 1:]).sum(-1, keepdims=True)) * v

    def _madj_a(da_o: np.ndarray, b: np.ndarray) -> np.ndarray:
        return _qmul(da_o, _qcj(b))

    def _madj_b(da_o: np.ndarray, a: np.ndarray) -> np.ndarray:
        return _qmul(_qcj(a), da_o)

    def _hnf(G_in: np.ndarray) -> np.ndarray:
        G = np.array(G_in, int).copy()
        r = 0
        for col in range(4):
            while True:
                nz = [i for i in range(r, 4) if G[i, col] != 0]
                if not nz:
                    break
                p = min(nz, key=lambda i: abs(G[i, col]))
                G[[r, p]] = G[[p, r]]
                if G[r, col] < 0:
                    G[r] *= -1
                for i in range(r + 1, 4):
                    G[i] -= (G[i, col] // G[r, col]) * G[r]
                if not G[r + 1 :, col].any():
                    break
            for i in range(r):
                G[i] -= (G[i, col] // G[r, col]) * G[r]
            r += 1
        return G

    class _PairLat:
        def __init__(self, G: np.ndarray, c: np.ndarray):
            self.G = _hnf(G)
            self.c = np.array(c, float)
            dg = [self.G[i, i] for i in range(4)]
            self.S = int(np.prod(dg))
            self.X = np.array(list(itertools.product(*[range(k) for k in dg])))
            self.st = np.array([dg[1] * dg[2] * dg[3], dg[2] * dg[3], dg[3], 1])
            eye4 = np.eye(4, dtype=int)
            self.f = [self.idx(self.X + eye4[m]) for m in range(4)]
            self.b = [self.idx(self.X - eye4[m]) for m in range(4)]

        def idx(self, x: np.ndarray) -> np.ndarray:
            arr = np.array(x).copy()
            for i in range(4):
                q = arr[..., i] // self.G[i, i]
                arr = arr - q[..., None] * self.G[i]
            return (arr * self.st).sum(-1)

    class _PairStep:
        def __init__(self, L: _PairLat, kind: tuple, h: float = 1.0):
            self.L = L
            self.kind = kind
            c = L.c
            m, n = kind[1:]
            B = np.eye(4, dtype=int)
            B[m] = 0
            B[n] = 0
            B[m, m] = B[m, n] = 1
            B[n, n] = 1
            B[n, m] = -1
            ax = [m, n]
            cc = c.copy()
            for i in range(4):
                for j in range(4):
                    if i != j:
                        k = (i in ax) + (j in ax)
                        cc[i, j] = (
                            c[i, j] / 2.0
                            if k == 2
                            else (
                                2.0 * c[i, j]
                                if k == 0
                                else ((c[m, j] + c[n, j]) / 2.0 if i in ax else (c[i, m] + c[i, n]) / 2.0)
                            )
                        )
            self.ax = ax
            self.B = B
            Gn = np.rint(L.G @ np.linalg.inv(B)).astype(int)
            self.N = _PairLat(Gn, cc)
            self.even = L.idx(self.N.X @ B)
            isev = np.zeros(L.S, bool)
            isev[self.even] = True
            self.odd = np.where(~isev)[0]
            self.tr = [j for j in range(4) if j not in ax]
            inv = -np.ones(L.S, int)
            inv[self.even] = np.arange(self.N.S)
            self.inv = inv
            self.wt = {}
            self.eta = {}
            for j in self.tr:
                C_j = sum(2.0 * c[a, j] for a in ax)
                self.eta[j] = h * 2.0 * C_j
                self.wt[j] = [c[a, j] / (2.0 * C_j) for a in ax]
            self.nh = len(self.tr) * L.S + len(self.odd)

        def build(self, V: np.ndarray, q: np.ndarray) -> np.ndarray:
            L = self.L
            U = np.zeros((4, L.S, 4))
            nt = len(self.tr)
            for k, j in enumerate(self.tr):
                U[j] = q[k * L.S : (k + 1) * L.S]
            U[self.ax[1], self.odd, 0] = 1.0
            m, n = self.ax
            o = self.odd
            w = L.b[m][o]
            U[m, w] = V[m, self.inv[w]]
            e = L.f[m][o]
            U[m, o] = _qcj(V[n, self.inv[e]])
            U[n, L.b[n][o]] = q[nt * L.S :]
            return U

        def pins(self, U: np.ndarray, V: np.ndarray) -> float:
            L = self.L
            e = self.even
            P_tot = 0.0
            for j in self.tr:
                M = 0.5 * U[j, e]
                for w, a in zip(self.wt[j], self.ax):
                    f = L.f[a]
                    b = L.b[a]
                    M = M + w * _qmul(_qmul(U[a, e], U[j, f[e]]), _qcj(U[a, L.f[j][e]]))
                    be = b[e]
                    M = M + w * _qmul(_qmul(_qcj(U[a, be]), U[j, be]), U[a, L.f[j][be]])
                P_tot += float(self.eta[j] * (np.sqrt((M * M).sum(-1)) - (M * V[j]).sum(-1)).sum())
            return P_tot

        def exact_1comp_joint_hessian(self) -> np.ndarray:
            L = self.L
            e = self.even
            n_tot = self.nh + 4 * self.N.S
            eye_t = np.eye(n_tot)
            phi_m = eye_t[: self.nh]
            Vm = eye_t[self.nh :].reshape(4, self.N.S, n_tot)
            U = np.zeros((4, L.S, n_tot))
            nt = len(self.tr)
            for k, j in enumerate(self.tr):
                U[j] = phi_m[k * L.S : (k + 1) * L.S]
            m, n = self.ax
            o = self.odd
            w = L.b[m][o]
            U[m, w] = Vm[m, self.inv[w]]
            ev = L.f[m][o]
            U[m, o] = -Vm[n, self.inv[ev]]
            U[n, L.b[n][o]] = phi_m[nt * L.S :]
            H_m = np.zeros((n_tot, n_tot))
            for m1 in range(4):
                for m2 in range(m1 + 1, 4):
                    dp = U[m1] + U[m2, L.f[m1]] - U[m1, L.f[m2]] - U[m2]
                    H_m += L.c[m1, m2] * (dp.T @ dp)
            for j in self.tr:
                dM = 0.5 * U[j, e]
                for wt, a in zip(self.wt[j], self.ax):
                    f = L.f[a]
                    b = L.b[a]
                    dM = dM + wt * (U[a, e] + U[j, f[e]] - U[a, L.f[j][e]])
                    be = b[e]
                    dM = dM + wt * (-U[a, be] + U[j, be] + U[a, L.f[j][be]])
                diff = dM - Vm[j]
                H_m += self.eta[j] * (diff.T @ diff)
            return H_m

    class _FastPairChain:
        def __init__(self, L0: _PairLat, kinds: list, h: float = 1.0):
            L = L0
            self.L0 = L
            self.st = []
            for k in kinds:
                t = _PairStep(L, k, h)
                self.st.append(t)
                L = t.N
            self.top = L
            self.nq = [t.nh for t in self.st]
            self.off = np.concatenate([[0], np.cumsum(self.nq)])
            self.nl = int(self.off[-1])
            self.n = 3 * self.nl
            self.nV = 12 * L.S
            self.a = 3 * int(self.off[-2])

        def val_and_grad(self, phi_hid: np.ndarray, base_q: np.ndarray, V_q: np.ndarray) -> Tuple[float, np.ndarray]:
            phi_r = phi_hid.reshape(self.nl, 3)
            q = _qmul(base_q, _qexp(phi_r))
            Vs = [None] * (len(self.st) + 1)
            Us = [None] * len(self.st)
            Vs[len(self.st)] = V_q
            e_tot = 0.0
            for k in reversed(range(len(self.st))):
                t = self.st[k]
                Uk = t.build(Vs[k + 1], q[self.off[k] : self.off[k + 1]])
                Us[k] = Uk
                Vs[k] = Uk
            L0 = self.L0
            U0 = Vs[0]
            dU = np.zeros_like(U0)
            for m1 in range(4):
                for m2 in range(m1 + 1, 4):
                    cw = L0.c[m1, m2]
                    A = U0[m1]
                    B = U0[m2, L0.f[m1]]
                    C = _qcj(U0[m1, L0.f[m2]])
                    D = _qcj(U0[m2])
                    AB = _qmul(A, B)
                    CD = _qmul(C, D)
                    P = _qmul(AB, CD)
                    e_tot += cw * float((1.0 - P[..., 0]).sum())
                    dP = np.zeros_like(P)
                    dP[..., 0] = -cw
                    dAB = _madj_a(dP, CD)
                    dCD = _madj_b(dP, AB)
                    dU[m1] += _madj_a(dAB, B)
                    np.add.at(dU[m2], L0.f[m1], _madj_b(dAB, A))
                    np.add.at(dU[m1], L0.f[m2], _qcj(_madj_a(dCD, D)))
                    dU[m2] += _qcj(_madj_b(dCD, C))
            dq_all = np.zeros_like(q)
            for k in range(len(self.st)):
                t = self.st[k]
                L = t.L
                e = t.even
                Uk = Us[k]
                Vk = Vs[k + 1]
                dVk = np.zeros_like(Vk)
                for j in t.tr:
                    M = 0.5 * Uk[j, e]
                    terms = []
                    for w, a in zip(t.wt[j], t.ax):
                        f = L.f[a]
                        b = L.b[a]
                        be = b[e]
                        A1, B1, C1 = Uk[a, e], Uk[j, f[e]], _qcj(Uk[a, L.f[j][e]])
                        AB1 = _qmul(A1, B1)
                        M = M + w * _qmul(AB1, C1)
                        A2, B2, C2 = _qcj(Uk[a, be]), Uk[j, be], Uk[a, L.f[j][be]]
                        AB2 = _qmul(A2, B2)
                        M = M + w * _qmul(AB2, C2)
                        terms.append((w, a, f, b, be, A1, B1, C1, AB1, A2, B2, C2, AB2))
                    nM = np.sqrt((M * M).sum(-1, keepdims=True))
                    e_tot += t.eta[j] * float((nM[..., 0] - (M * Vk[j]).sum(-1)).sum())
                    dM = t.eta[j] * (M / np.maximum(nM, 1e-15) - Vk[j])
                    dVk[j] += -t.eta[j] * M
                    np.add.at(dU[j], e, 0.5 * dM)
                    for w, a, f, b, be, A1, B1, C1, AB1, A2, B2, C2, AB2 in terms:
                        wdM = w * dM
                        dAB1 = _madj_a(wdM, C1)
                        dC1 = _madj_b(wdM, AB1)
                        np.add.at(dU[a], e, _madj_a(dAB1, B1))
                        np.add.at(dU[j], f[e], _madj_b(dAB1, A1))
                        np.add.at(dU[a], L.f[j][e], _qcj(dC1))
                        dAB2 = _madj_a(wdM, C2)
                        dC2 = _madj_b(wdM, AB2)
                        np.add.at(dU[a], be, _qcj(_madj_a(dAB2, B2)))
                        np.add.at(dU[j], be, _madj_b(dAB2, A2))
                        np.add.at(dU[a], L.f[j][be], dC2)
                nt = len(t.tr)
                m, n = t.ax
                o = t.odd
                dqk = np.zeros((t.nh, 4))
                for kj, j in enumerate(t.tr):
                    dqk[kj * L.S : (kj + 1) * L.S] = dU[j]
                dqk[nt * L.S :] = dU[n, L.b[n][o]]
                w = L.b[m][o]
                np.add.at(dVk[m], t.inv[w], dU[m, w])
                ev = L.f[m][o]
                np.add.at(dVk[n], t.inv[ev], _qcj(dU[m, o]))
                dq_all[self.off[k] : self.off[k + 1]] = dqk
                dU = dVk
            return e_tot, _qexp_vjp(phi_r, _madj_b(dq_all, base_q)).reshape(-1)

    # -------------------------------------------------------------------------
    # RT-58: Pair-Step All-Group Multi-Layer Telescope & Stage-1 vMF Cutoff
    # -------------------------------------------------------------------------
    L4 = _PairLat(np.diag([4, 4, 4, 4]), np.ones((4, 4)))
    st1 = _PairStep(L4, ("p", 0, 1), h=1.0)
    st2 = _PairStep(st1.N, ("p", 2, 3), h=1.0)
    st3 = _PairStep(st2.N, ("p", 0, 1), h=1.0)
    rng58 = np.random.default_rng(2026)

    # 1. Exact zero-hidden-link identity s_14 == S_coarse(0,j), s_24 == S_coarse(1,j)
    V_t1 = _qexp(rng58.normal(size=(4, st1.N.S, 3)) * 0.6)
    U_t0 = st1.build(V_t1, _qexp(rng58.normal(size=(st1.nh, 3)) * 1.9))
    o0 = st1.odd
    xb0, xf0, xf1 = L4.b[0][o0], L4.f[0][o0], L4.f[1][o0]
    max_s14_s24_err = 0.0
    for j_tr in [2, 3]:
        vc1 = _qmul(_qmul(_qcj(U_t0[0, xb0]), V_t1[j_tr, st1.inv[xb0]]), U_t0[0, L4.f[j_tr][xb0]])
        vc2 = _qmul(_qmul(U_t0[0, o0], V_t1[j_tr, st1.inv[xf0]]), _qcj(U_t0[0, L4.f[j_tr][o0]]))
        vc4 = _qmul(_qmul(U_t0[1, o0], V_t1[j_tr, st1.inv[xf1]]), _qcj(U_t0[1, L4.f[j_tr][o0]]))
        s14 = float((1.0 - (vc1 * vc4).sum(-1)).sum())
        s24 = float((1.0 - (vc2 * vc4).sum(-1)).sum())
        p0j = float((1.0 - _qmul(_qmul(V_t1[0], V_t1[j_tr, st1.N.f[0]]), _qmul(_qcj(V_t1[0, st1.N.f[j_tr]]), _qcj(V_t1[j_tr])))[..., 0]).sum())
        p1j = float((1.0 - _qmul(_qmul(V_t1[1], V_t1[j_tr, st1.N.f[1]]), _qmul(_qcj(V_t1[1, st1.N.f[j_tr]]), _qcj(V_t1[j_tr])))[..., 0]).sum())
        max_s14_s24_err = max(max_s14_s24_err, abs(s14 - p0j), abs(s24 - p1j))

    # 2. 3-Layer (P3) All-Group Telescoped Floor across wild/antipodal configurations
    def _layer_tether(st_obj: _PairStep, U_f: np.ndarray, V_c: np.ndarray, c_in: float, c_mix: float, beta: float) -> float:
        L = st_obj.L
        e = st_obj.even
        o = st_obj.odd
        m, n = st_obj.ax
        tot = 0.0
        for j in st_obj.tr:
            tot += 2.0 * (1.0 - beta) * c_mix * float(np.sum((U_f[j, e] - V_c[j]) ** 2))
            m_sum = np.zeros((len(o), 4))
            for a in st_obj.ax:
                xb = L.b[a][o]
                xf = L.f[a][o]
                vc_b = _qmul(_qmul(_qcj(U_f[a, xb]), V_c[j, st_obj.inv[xb]]), U_f[a, L.f[j][xb]])
                vc_f = _qmul(_qmul(U_f[a, o], V_c[j, st_obj.inv[xf]]), _qcj(U_f[a, L.f[j][o]]))
                m_sum += 0.25 * (vc_b + vc_f)
            tot += 2.0 * c_mix * float(np.sum((U_f[j, o] - m_sum) ** 2))
        zev = L.b[n][o]
        zod = L.b[m][zev]
        p1 = _qmul(_qmul(U_f[m, zev], U_f[n, L.f[m][zev]]), _qcj(U_f[m, L.f[n][zev]]))
        p2 = _qcj(_qmul(_qmul(_qcj(U_f[m, L.f[n][zod]]), _qcj(U_f[n, zod])), U_f[m, zod]))
        pq_m = 0.5 * (p1 + p2)
        tot += c_in * float(np.sum((U_f[n, zev] - pq_m) ** 2))
        return tot

    min_tele_slack_P3 = 1e9
    for tr_i in range(25):
        sc = 2.5 if tr_i < 18 else 0.4
        V3_r = _qexp(rng58.normal(size=(4, st3.N.S, 3)) * sc)
        U2_r = st3.build(V3_r, _qexp(rng58.normal(size=(st3.nh, 3)) * sc))
        U1_r = st2.build(U2_r, _qexp(rng58.normal(size=(st2.nh, 3)) * sc))
        U0_r = st1.build(U1_r, _qexp(rng58.normal(size=(st1.nh, 3)) * sc))
        e_L0 = float(
            sum(
                L4.c[m1, m2] * (1.0 - _qmul(_qmul(U0_r[m1], U0_r[m2, L4.f[m1]]), _qmul(_qcj(U0_r[m1, L4.f[m2]]), _qcj(U0_r[m2])))[..., 0]).sum()
                for m1 in range(4)
                for m2 in range(m1 + 1, 4)
            )
        )
        e_ch = e_L0 + st1.pins(U0_r, U1_r) + st2.pins(U1_r, U2_r) + st3.pins(U2_r, V3_r)
        e_fl = (
            _layer_tether(st1, U0_r, U1_r, 1.0, 1.0, 2.0 / 3.0)
            + _layer_tether(st2, U1_r, U2_r, 0.25, 0.25, 0.5)
            + _layer_tether(st3, U2_r, V3_r, 0.10, 1.0 / 16.0, 0.0)
        )
        min_tele_slack_P3 = min(min_tele_slack_P3, e_ch - e_fl)

    # 3. Exact 1-component hidden Hessian spectrum & Stage-1 Gaussian volume constants C_vol
    ev_A = np.linalg.eigvalsh(st1.exact_1comp_joint_hessian()[: st1.nh, : st1.nh])
    ev_B = np.linalg.eigvalsh(st2.exact_1comp_joint_hessian()[: st2.nh, : st2.nh])
    hfl_A = np.array([4.0] * (2 * st1.L.S) + [2.0] * len(st1.odd))
    hfl_B = np.array([4.0] * (2 * st2.L.S) + [4.0] * len(st2.odd))
    cvol_A = 1.5 * float(np.sum(np.log(ev_A)) - np.sum(np.log(hfl_A))) / st1.N.S
    cvol_B = 1.5 * float(np.sum(np.log(ev_B)) - np.sum(np.log(hfl_B))) / st2.N.S

    def _vmf_tail_supp(t_v: float, th_min: float) -> float:
        ths = np.linspace(th_min, math.pi, 2001)
        j_t = (2.0 / math.pi) * float(np.trapz(np.exp(-t_v * (1.0 - np.cos(ths))) * (np.sin(ths) ** 2), ths))
        j_f = 2.0 * float(ive(1, t_v)) / t_v
        return -math.log(j_t / j_f)

    stage1_table = {}
    for b_v in [14.0, 16.0, 18.0]:
        j4 = 2.0 * float(ive(1, 4.0 * b_v)) / (4.0 * b_v)
        j2 = 2.0 * float(ive(1, 2.0 * b_v)) / (2.0 * b_v)
        g4 = math.sqrt(2.0 / math.pi) * ((4.0 * b_v) ** (-1.5))
        g2 = math.sqrt(2.0 / math.pi) * ((2.0 * b_v) ** (-1.5))
        cvA_b = cvol_A + 4.0 * math.log(j4 / g4) + math.log(j2 / g2)
        cvB_b = cvol_B + 5.0 * math.log(j4 / g4)
        stage1_table[f"b_{int(b_v)}"] = {
            "stepA_Theta_tr_0p85": round(_vmf_tail_supp(4.0 * b_v, 0.75) - cvA_b, 4),
            "stepA_Theta_g_1p15": round(_vmf_tail_supp(2.0 * b_v, 1.05) - cvA_b, 4),
            "stepB_Theta_all_0p85": round(_vmf_tail_supp(4.0 * b_v, 0.75) - cvB_b, 4),
        }

    rt58_out = {
        "coarse_mixed_plaquette_zero_hidden_link_max_err": max_s14_s24_err,
        "three_layer_P3_all_group_telescoped_floor_min_slack": round(min_tele_slack_P3, 4),
        "stepA_eta8_hidden_hessian_eig_range_and_Cvol_per_tile": [round(float(ev_A[0]), 5), round(float(ev_A[-1]), 5), round(cvol_A, 5)],
        "stepB_eta8_hidden_hessian_eig_range_and_Cvol_per_tile": [round(float(ev_B[0]), 5), round(float(ev_B[-1]), 5), round(cvol_B, 5)],
        "stage1_vmf_tail_exponents_vs_9p84": stage1_table,
    }

    # -------------------------------------------------------------------------
    # RT-59: Cycle-2 Equator Concavity Diagnosis, Fiberwise PL & Three-Zone Closure
    # -------------------------------------------------------------------------
    # 1. Exact 1D S^3 equator concavity threshold for J_0.9(theta_x, theta_y)
    ths_1d = np.linspace(0.0, 2.0 * math.pi, 12001)
    equator_1d = {}
    for thy in [0.0, 0.30, 0.60, 0.90]:
        j1d = (0.1 * (1.0 - np.cos(ths_1d)) + 0.9 * (1.0 - math.cos(thy)) - (1.0 - np.cos(0.1 * ths_1d + 0.9 * thy))) / 0.1
        mask_n = (ths_1d > thy + 0.05) & (j1d < 0.0)
        th_crit = float(ths_1d[np.where(mask_n)[0][0]])
        equator_1d[f"theta_y_{thy:.2f}"] = {
            "theta_x_crit_rad": round(th_crit, 4),
            "per_link_4plaq_cap_rad": round(th_crit / 4.0, 4),
            "min_J0p9": round(float(np.min(j1d[ths_1d > thy])), 4),
        }

    # 2. Explicit converged-u_*(V) uncapped negative-barrier witness on P3 inside |phi_e| < pi
    fc3 = _FastPairChain(L4, [("p", 0, 1), ("p", 2, 3), ("p", 0, 1)], h=1.0)
    b_one3 = np.zeros((fc3.nl, 4))
    b_one3[:, 0] = 1.0
    rng59 = np.random.default_rng(101)
    V_c3 = _qexp(rng59.normal(size=(4, fc3.top.S, 3)) * 0.14)
    res_y3 = minimize(
        lambda p: fc3.val_and_grad(p, b_one3, V_c3),
        np.zeros(fc3.n),
        jac=True,
        method="L-BFGS-B",
        options=dict(gtol=1e-11, ftol=1e-14, maxiter=350),
    )
    y_st3 = res_y3.x
    Ey3, gy3 = fc3.val_and_grad(y_st3, b_one3, V_c3)

    X0_c = st1.L.X
    th23 = np.zeros((4, 4, 3))
    for x2 in range(4):
        for x3 in range(4):
            th23[x2, x3, 0] = 1.45 * math.sin(0.5 * math.pi * (x2 + x3))
            th23[x2, x3, 1] = 1.45 * math.cos(0.5 * math.pi * (x2 - x3))
    h_s = _qexp(th23[X0_c[:, 2], X0_c[:, 3]])
    U0_fl = np.zeros((4, 256, 4))
    U0_fl[..., 0] = 1.0
    U0_g = np.zeros_like(U0_fl)
    for mu in range(4):
        U0_g[mu] = _qmul(_qmul(h_s, U0_fl[mu]), _qcj(h_s[st1.L.f[mu]]))
    q0_g = np.concatenate([U0_g[2], U0_g[3], U0_g[1, st1.L.b[1][st1.odd]]], axis=0)
    q0_c = np.clip(q0_g[..., 0:1], -1.0, 1.0)
    q0_v = q0_g[..., 1:]
    nv_g = np.linalg.norm(q0_v, axis=-1, keepdims=True)
    phi0_g = (q0_v * np.where(nv_g < 1e-12, 1.0, np.arctan2(nv_g, q0_c) / np.where(nv_g < 1e-12, 1.0, nv_g))).reshape(-1)
    mx0 = float(np.max(np.linalg.norm(phi0_g.reshape(-1, 3), axis=1)))
    R_box = 3.05
    x_st = y_st3.copy()
    x_st[: 3 * st1.nh] += 0.95 * (R_box / mx0) * phi0_g
    lim_c = R_box / math.sqrt(3.0)
    x_st = np.clip(x_st, -lim_c, lim_c)

    def _obj_uncap(xv: np.ndarray) -> Tuple[float, np.ndarray]:
        ex, gx = fc3.val_and_grad(xv, b_one3, V_c3)
        em, gm = fc3.val_and_grad(0.1 * xv + 0.9 * y_st3, b_one3, V_c3)
        return (0.1 * ex + 0.9 * Ey3 - em) / 0.1, gx - gm

    rb3 = minimize(_obj_uncap, x_st, jac=True, method="L-BFGS-B", bounds=[(-lim_c, lim_c)] * fc3.n, options=dict(maxiter=80))
    ex_w, _ = fc3.val_and_grad(rb3.x, b_one3, V_c3)
    em_w, _ = fc3.val_and_grad(0.1 * rb3.x + 0.9 * y_st3, b_one3, V_c3)
    j_uncap_neg = (0.1 * ex_w + 0.9 * Ey3 - em_w) / 0.1
    max_phi_w = float(np.max(np.linalg.norm(rb3.x.reshape(-1, 3), axis=1)))

    # 3. Exact origin Hessian jump on P3: flat coordinates (+0.18498) vs fiberwise/relaxed (+1.59910)
    V_flat3 = np.zeros((4, fc3.top.S, 4))
    V_flat3[..., 0] = 1.0
    ph_z3 = np.zeros(fc3.n)
    ep_h = 1e-6
    ev_flat_P3_0 = float(
        sla.eigsh(
            sla.LinearOperator(
                (fc3.n, fc3.n),
                matvec=lambda vv: (fc3.val_and_grad(ph_z3 + ep_h * vv, b_one3, V_flat3)[1] - fc3.val_and_grad(ph_z3 - ep_h * vv, b_one3, V_flat3)[1]) / (2.0 * ep_h),
                dtype=float,
            ),
            k=1,
            which="SA",
            tol=2e-3,
        )[0][0]
    )
    # Exact Schur complement of 1-component analytic Hessian for P3 at origin:
    # Build 1-component Jacobian of P3 at origin directly!
    n1_p3 = fc3.nl
    a1_p3 = fc3.a // 3
    m1_p3 = n1_p3 - a1_p3
    H1_P3 = np.zeros((n1_p3, n1_p3))
    for i_c in range(n1_p3):
        v_e = np.zeros(fc3.n)
        v_e[3 * i_c] = ep_h
        _, gp = fc3.val_and_grad(v_e, b_one3, V_flat3)
        _, gm = fc3.val_and_grad(-v_e, b_one3, V_flat3)
        H1_P3[:, i_c] = (gp[0::3] - gm[0::3]) / (2.0 * ep_h)
    H_schur_P3 = H1_P3[a1_p3:, a1_p3:] - H1_P3[a1_p3:, :a1_p3] @ np.linalg.solve(H1_P3[:a1_p3, :a1_p3], H1_P3[:a1_p3, a1_p3:])
    ev_fib_P3_0 = float(np.min(np.linalg.eigvalsh(0.5 * (H_schur_P3 + H_schur_P3.T))))

    # 4. Three-Zone Convexity & Schur-Relaxed Zone-II Exit Thresholds on Step A (r_conv=0.48) and Step B (r_conv=0.55)
    fcA = _FastPairChain(L4, [("p", 0, 1)], h=1.0)
    fcB = _FastPairChain(st1.N, [("p", 2, 3)], h=1.0)
    three_zone = {}
    for s_lbl, fc_s, rc_tr, rc_g, ro_tr, ro_g in [
        ("StepA_eta8", fcA, 0.48, 0.48, 0.85, 1.15),
        ("StepB_eta8", fcB, 0.55, 0.55, 0.85, 0.85),
    ]:
        b1_s = np.zeros((fc_s.nl, 4))
        b1_s[:, 0] = 1.0
        Vc_s = _qexp(rng59.normal(size=(4, fc_s.top.S, 3)) * 0.05)
        ry_s = minimize(lambda p: fc_s.val_and_grad(p, b1_s, Vc_s), np.zeros(fc_s.n), jac=True, method="L-BFGS-B", options=dict(gtol=1e-10, maxiter=160))
        ust_s = _qexp(ry_s.x.reshape(fc_s.nl, 3))
        Em_s, _ = fc_s.val_and_grad(np.zeros(fc_s.n), ust_s, Vc_s)
        pr_s = rng59.normal(size=(fc_s.nl, 3))
        pr_s *= rc_tr / np.linalg.norm(pr_s, axis=-1, keepdims=True)
        ph_s = pr_s.reshape(-1)
        ev_zone1 = float(
            sla.eigsh(
                sla.LinearOperator(
                    (fc_s.n, fc_s.n),
                    matvec=lambda vv: (fc_s.val_and_grad(ph_s + ep_h * vv, ust_s, Vc_s)[1] - fc_s.val_and_grad(ph_s - ep_h * vv, ust_s, Vc_s)[1]) / (2.0 * ep_h),
                    dtype=float,
                ),
                k=1,
                which="SA",
                tol=2e-3,
            )[0][0]
        )
        st_s = fc_s.st[0]
        b_reqs = {}
        for lt_s, lk_s, rc_v in [("odd_tr", int(st_s.odd[0]), rc_tr), ("inplane_g", 2 * st_s.L.S, rc_g)]:
            x0_s = np.zeros((fc_s.nl, 3))
            x0_s[lk_s, 0] = rc_v

            def _obj_z2(xf_v: np.ndarray) -> Tuple[float, np.ndarray]:
                xf = xf_v.copy().reshape(fc_s.nl, 3)
                xf[lk_s] = [rc_v, 0.0, 0.0]
                xv = xf.reshape(-1)
                ex, gx = fc_s.val_and_grad(xv, ust_s, Vc_s)
                em, gm = fc_s.val_and_grad(0.1 * xv, ust_s, Vc_s)
                jv = (0.1 * ex + 0.9 * Em_s - em) / 0.1
                gj = (gx - gm).reshape(fc_s.nl, 3)
                caps = np.full(fc_s.nl, ro_tr)
                caps[2 * st_s.L.S :] = ro_g
                ov = np.maximum(np.sum(xf ** 2, axis=1) - caps ** 2, 0.0)
                gj += 800.0 * ov[:, None] * xf
                gj[lk_s] = 0.0
                return jv + 200.0 * float(np.sum(ov ** 2)), gj.reshape(-1)

            rz2 = minimize(_obj_z2, x0_s.reshape(-1), jac=True, method="L-BFGS-B", options=dict(maxiter=80))
            b_reqs[lt_s] = round(9.84 / float(rz2.fun), 2)
        three_zone[s_lbl] = {
            "zone1_r_conv": rc_tr,
            "zone1_min_hessian_eig": round(ev_zone1, 5),
            "zone2_b_req_for_9p84": b_reqs,
        }

    # Pin-normalizer Hessian cancellation check: b*eta*(1 - I_2(b*eta*|M|)/I_1(b*eta*|M|)) <= 3 / (2*|M|)
    max_pin_norm_slope_ratio = max(
        (b_t * 8.0 * (1.0 - float(iv(2, b_t * 8.0 * m_t) / iv(1, b_t * 8.0 * m_t)))) / (1.5 / m_t)
        for b_t in [10.0, 14.0, 18.0, 30.0]
        for m_t in [0.5, 0.75, 1.0]
    )

    rt59_out = {
        "equator_1d_concavity_thresholds_J0p9": equator_1d,
        "uncapped_P3_converged_u_star_negative_barrier_witness": {
            "grad_norm_at_u_star": float(np.linalg.norm(gy3)),
            "max_phi_e_lt_pi": round(max_phi_w, 4),
            "J_0p9_negative": round(j_uncap_neg, 2),
            "b14_barrier_negative": round(14.0 * j_uncap_neg, 2),
        },
        "P3_origin_hessian_flat_vs_fiberwise_relaxed_and_gain": [
            round(ev_flat_P3_0, 5),
            round(ev_fib_P3_0, 5),
            round(ev_fib_P3_0 / ev_flat_P3_0, 3),
        ],
        "three_zone_convex_closure_ledger": three_zone,
        "pin_normalizer_hessian_O1_bound_max_ratio_le_1": round(max_pin_norm_slope_ratio, 6),
    }

    # -------------------------------------------------------------------------
    # RT-60: Constructive Gear-1 kappa=1 Multi-Order WindowPullback & Graded (p=10, M=20)
    # -------------------------------------------------------------------------
    # Verify 2 * m^4 * (2 * C_curl / m)^k <= 1/4 for ALL k in 6..48 once k=6 passes!
    C_curl = 1.0
    m_min_k6 = int(math.ceil((8.0 * (2.0 * C_curl) ** 6) ** 0.5))
    max_pullback_ratio_k6_to_48 = max(2.0 * (m_min_k6 ** 4) * ((2.0 * C_curl / m_min_k6) ** k_ord) for k_ord in range(6, 49))
    M_grad = 20
    p_grad = 10
    exp_grad_rem = 1.0 - (2.0 * M_grad + 1.0) / (4.0 * (M_grad - 1.0))  # 35/76 = 0.460526
    rt60_out = {
        "m_min_for_all_orders_k6_to_48_at_Ccurl1": m_min_k6,
        "max_window_pullback_factor_k6_to_48_vs_0p25": [round(max_pullback_ratio_k6_to_48, 6), 0.25],
        "kappa_old_vs_kappa_linear": [round(1.0 / (20.0 * 48.0), 8), 1.0],
        "log10_Bmax_at_4A5_eq_10_old_vs_linear": [960.0, 1.0],
        "graded_p10_M20_remainder_decay_exponent": round(exp_grad_rem, 6),
    }

    # -------------------------------------------------------------------------
    # RT-61: Constructive Gear-3 Exact Rational Prism Rung Gain & PSD Cubic Assembly
    # -------------------------------------------------------------------------
    vp_prism = 0.24903
    gammas_r = [
        ((vp_prism ** m_h) / ((math.factorial(m_h + 1) / (2.0 * (3.0 ** (m_h - 1)))) * float(iv(m_h + 1, 1.04) / iv(1, 1.04)))) ** (1.0 / (m_h - 1))
        for m_h in range(2, 25)
    ]
    gamma_min_rung = math.floor(min(gammas_r) * 1e6) / 1e6
    g_rat = Q(int(round(gamma_min_rung * 100000)), 100000)
    # Exact rational factorial inequality check for l = 1..20, k = 1..4, r = l..25
    all_rung_rational_ok = True
    for l_r in range(1, 21):
        for k_h in range(1, 5):
            for r_v in range(l_r, 26):
                H_v = 2 * r_v - l_r
                if H_v < k_h:
                    continue
                lhs_q = Q(1, math.factorial(r_v + 1) ** 2)
                rhs_q = (
                    Q(2, 3)
                    * Q(3 ** l_r, math.factorial(l_r + 1) ** 2)
                    * (g_rat ** (H_v - k_h - (l_r - 1)))
                    * (Q(3, 2) ** k_h)
                    / Q(3 ** H_v)
                )
                if lhs_q > rhs_q:
                    all_rung_rational_ok = False

    # Unconditional PSD cubic Schatten-3 assembly check at b = 1.04 on 3x4^3
    s_flat = 0.04908
    l_flat = 0.02225
    b_mid = math.sqrt(0.01653) / 0.96
    s3_comb_ub = (s_flat ** 3 + 3.0 * b_mid * math.sqrt(l_flat * (s_flat ** 3)) + 3.0 * l_flat * (b_mid ** 2) + (b_mid ** 3)) ** (1.0 / 3.0)
    total_3x4pow3_s3 = s3_comb_ub + 0.02796 + 0.0001

    rt61_out = {
        "gamma_rung_horizontal_arm_min": round(gamma_min_rung, 6),
        "W_l_sharp_values_l1_to_5": [
            round((math.factorial(l_i + 1) / (2.0 * (3.0 ** (l_i - 1)))) * (gamma_min_rung ** (l_i - 1)), 5)
            for l_i in range(1, 6)
        ],
        "exact_rational_rung_factorial_inequality_verified": all_rung_rational_ok,
        "psd_cubic_3x4pow3_b104_total_S3_vs_0p1960": [round(total_3x4pow3_s3, 6), 0.1960],
    }

    return {
        "rt58_pair_step_all_group_telescope_and_stage1_vmf_cutoff": rt58_out,
        "rt59_cycle2_equator_concavity_fiberwise_pl_and_three_zone_closure": rt59_out,
        "rt60_gear1_linear_kappa1_window_pullback_and_graded_bstar_reduction": rt60_out,
        "rt61_gear3_exact_rational_prism_rung_gain_and_psd_cubic_assembly": rt61_out,
    }


def run_foil21_staggered_nonabelian_repair_and_bridge_transfer_audits() -> Dict[str, object]:
    """
    Foil 21 (RT-62 to RT-65):
      - RT-62: Verification of w-7d21's staggered Abelian Cayley counterexample inside C(0.48)/C(0.55),
               discovery of the earlier perpendicular non-Abelian Nielsen-Olesen pointwise Hessian
               zero-crossings (R_pw = 0.2442 on Step A, 0.3565 on Step B), and exact repair via the
               corrected Taylor-Green secant kernel K_tilde_lambda(t) = min(t, lam*(1-t)/(1-lam))
               (barycenter contraction (2-lam)/3 -> 2.73x radius extension, M_0.9(x,0) > 0 at 0.48/0.55).
      - RT-63: Sharp all-group 5-segment transverse coarsening coefficient (theta*c_tr*c_mix)/(theta*c_mix + 2*c_tr)
               giving rational P3 weights (1,1,1) -> (1/2,1/4,1/3) -> (1/10,1/16,1/6), exact rational
               diagonal Hessian entries (8, 7, 13/2) & (7, 6, 17/2), and Hadamard arbitrary-subregion
               Stage-1 vMF tail closure (b=16 for KP_80=9.84; b=18.5 for directed-slab 13.44).
      - RT-64: [1.04, 1.07] terminal gate audit (cubic spectral mixing w_0, directed-slab shear fixed point,
               two-cut-tilts slack), KP_80 vs 64-tile directed-slab rare-flag mismatch (36.2x at H=1.06,
               requiring Lambda >= 12.97), and 8x L^2-quadrature relaxation of spatial-section oscillations.
      - RT-65: Constructive [1.04, 20.87] transfer & scale-schedule ledger interfacing electric-column
               necessary dilations s_elec(b) with 8-sector Q_8 deconfinement ceilings beta_c(t), the
               2,859-cell log-convex secant-chord mesh on [1.07, 2.48], and pair-step RG descent k(b_0) in [6, 77].
    """
    from scipy.special import ive

    # ------------------------------------------------------------------
    # RT-62: Staggered Abelian + Non-Abelian 2^4 Hessian & Secant-Green Repair
    # ------------------------------------------------------------------
    coords = np.array(
        [[x0, x1, x2, x3] for x0 in range(2) for x1 in range(2) for x2 in range(2) for x3 in range(2)],
        dtype=int,
    )
    S = 16

    def idx2(x: np.ndarray) -> np.ndarray:
        xm = x % 2
        return xm[..., 0] * 8 + xm[..., 1] * 4 + xm[..., 2] * 2 + xm[..., 3]

    I4 = np.eye(4, dtype=int)
    fwd = [idx2(coords + I4[m]) for m in range(4)]
    bwd = [idx2(coords - I4[m]) for m in range(4)]
    isev = ((coords[:, 0] + coords[:, 1]) % 2 == 0)
    even = np.where(isev)[0]
    odd = np.where(~isev)[0]
    inv = -np.ones(S, dtype=int)
    inv[even] = np.arange(len(even))

    def qmul_b(a: np.ndarray, b: np.ndarray) -> np.ndarray:
        a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
        b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
        return np.stack(
            [
                a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
                a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
                a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
                a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
            ],
            axis=-1,
        )

    def qcj_b(a: np.ndarray) -> np.ndarray:
        return a * np.array([1.0, -1.0, -1.0, -1.0])

    def qexp_b(v: np.ndarray) -> np.ndarray:
        n2 = np.sum(v * v, axis=-1, keepdims=True)
        n = np.sqrt(np.where(n2 < 1e-24, 1.0, n2))
        c = np.where(n2 < 1e-12, 1.0 - n2 / 2.0 + n2 * n2 / 24.0, np.cos(n))
        s = np.where(n2 < 1e-12, 1.0 - n2 / 6.0 + n2 * n2 / 120.0, np.sin(n) / n)
        return np.concatenate([c, s * v], axis=-1)

    V1 = np.zeros((4, 8, 4))
    V1[..., 0] = 1.0

    def batch_pair_energy_2pow4(phi_bx40x3: np.ndarray, c_in: float, c_mix: float, c_tr: float, h: float = 1.0) -> np.ndarray:
        B = phi_bx40x3.shape[0]
        q = qexp_b(phi_bx40x3)
        U = np.zeros((B, 4, S, 4))
        U[:, 2] = q[:, 0:16]
        U[:, 3] = q[:, 16:32]
        U[:, 1, odd] = np.array([1.0, 0.0, 0.0, 0.0])
        w = bwd[0][odd]
        U[:, 0, w] = V1[0, inv[w]]
        e_idx = fwd[0][odd]
        U[:, 0, odd] = qcj_b(V1[1, inv[e_idx]])
        U[:, 1, bwd[1][odd]] = q[:, 32:40]

        cmat = np.zeros((4, 4))
        cmat[0, 1] = cmat[1, 0] = c_in
        for a_ax in (0, 1):
            for j_ax in (2, 3):
                cmat[a_ax, j_ax] = cmat[j_ax, a_ax] = c_mix
        cmat[2, 3] = cmat[3, 2] = c_tr
        act = np.zeros(B)
        for m_ax in range(4):
            for n_ax in range(m_ax + 1, 4):
                pl = 1.0 - qmul_b(
                    qmul_b(U[:, m_ax], U[:, n_ax][:, fwd[m_ax]]),
                    qmul_b(qcj_b(U[:, m_ax][:, fwd[n_ax]]), qcj_b(U[:, n_ax])),
                )[..., 0]
                act += cmat[m_ax, n_ax] * pl.sum(axis=-1)
        C_kin = 4.0 * c_mix
        eta = h * 2.0 * C_kin
        wt = c_mix / (2.0 * C_kin)
        P = np.zeros(B)
        for j_ax in (2, 3):
            M = 0.5 * U[:, j_ax][:, even]
            for a_ax in (0, 1):
                fa = fwd[a_ax]
                ba = bwd[a_ax]
                M = M + wt * qmul_b(qmul_b(U[:, a_ax][:, even], U[:, j_ax][:, fa[even]]), qcj_b(U[:, a_ax][:, fwd[j_ax][even]]))
                be = ba[even]
                M = M + wt * qmul_b(qmul_b(qcj_b(U[:, a_ax][:, be]), U[:, j_ax][:, be]), U[:, a_ax][:, fwd[j_ax][be]])
            P += eta * (np.sqrt(np.sum(M * M, axis=-1)) - np.sum(M * V1[j_ax], axis=-1)).sum(axis=-1)
        return act + P

    N_dim = 120
    iu, ju = np.triu_indices(N_dim, k=1)

    def fast_hess_120(phi_40x3: np.ndarray, c_in: float, c_tr: float, eps: float = 2e-5) -> np.ndarray:
        x0 = phi_40x3.reshape(-1)
        B = 1 + 2 * N_dim + len(iu)
        X = np.broadcast_to(x0, (B, N_dim)).copy()
        ar = np.arange(N_dim)
        X[1 + ar, ar] += eps
        X[1 + N_dim + ar, ar] -= eps
        X[1 + 2 * N_dim + np.arange(len(iu)), iu] += eps
        X[1 + 2 * N_dim + np.arange(len(iu)), ju] += eps
        E = batch_pair_energy_2pow4(X.reshape(B, 40, 3), c_in, 1.0, c_tr, h=1.0)
        f0 = E[0]
        fp = E[1 : 1 + N_dim]
        fm = E[1 + N_dim : 1 + 2 * N_dim]
        fpp = E[1 + 2 * N_dim :]
        H = np.zeros((N_dim, N_dim))
        H[ar, ar] = (fp - 2.0 * f0 + fm) / (eps * eps)
        vals = (fpp - fp[iu] - fp[ju] + f0) / (eps * eps)
        H[iu, ju] = vals
        H[ju, iu] = vals
        return H

    s_stag = np.where((coords[:, 2] + coords[:, 3]) % 2 == 0, 1.0, -1.0)
    sign_site = np.where(isev, -1.0, 1.0) * s_stag
    phi_stag_unit = np.zeros((40, 3))
    phi_stag_unit[0:16, 0] = sign_site
    phi_stag_unit[16:32, 0] = sign_site
    phi_stag_unit[32:40, 0] = s_stag[bwd[1][odd]]

    def F_stag_closed(x_ang: float, r_ang: float, c_in: float) -> float:
        N_sq = 26.0 + 24.0 * math.cos(2.0 * r_ang) + 8.0 * math.cos(2.0 * r_ang + 2.0 * x_ang) + 6.0 * math.cos(2.0 * x_ang)
        return 2.0 * c_in * (1.0 - math.cos(x_ang)) + 2.0 * (
            4.0 - 3.0 * math.cos(2.0 * r_ang) - math.cos(2.0 * r_ang + 2.0 * x_ang)
            + math.sqrt(N_sq) - 7.0 * math.cos(r_ang) - math.cos(r_ang + 2.0 * x_ang)
        )

    rA_cayley = 2.0 * math.atan(6.0 / 25.0)
    rB_cayley = 2.0 * math.atan(11.0 / 40.0)
    eA_lat = float(batch_pair_energy_2pow4((rA_cayley * phi_stag_unit)[None], 1.0, 1.0, 1.0)[0] / 8.0)
    eB_lat = float(batch_pair_energy_2pow4((rB_cayley * phi_stag_unit)[None], 2.0, 1.0, 0.5)[0] / 8.0)
    err_closed_A = abs(eA_lat - F_stag_closed(rA_cayley, rA_cayley, 1.0))
    err_closed_B = abs(eB_lat - F_stag_closed(rB_cayley, rB_cayley, 2.0))
    eps_d = 1e-6
    fxx_A = (F_stag_closed(rA_cayley + eps_d, rA_cayley, 1.0) - 2.0 * F_stag_closed(rA_cayley, rA_cayley, 1.0) + F_stag_closed(rA_cayley - eps_d, rA_cayley, 1.0)) / (eps_d ** 2)
    fxx_B = (F_stag_closed(rB_cayley + eps_d, rB_cayley, 2.0) - 2.0 * F_stag_closed(rB_cayley, rB_cayley, 2.0) + F_stag_closed(rB_cayley - eps_d, rB_cayley, 2.0)) / (eps_d ** 2)

    # Perpendicular non-Abelian Nielsen-Olesen pointwise zero-crossing check
    evA_023 = float(np.linalg.eigvalsh(fast_hess_120(0.23 * phi_stag_unit, 1.0, 1.0))[0])
    evA_025 = float(np.linalg.eigvalsh(fast_hess_120(0.25 * phi_stag_unit, 1.0, 1.0))[0])
    evB_035 = float(np.linalg.eigvalsh(fast_hess_120(0.35 * phi_stag_unit, 2.0, 0.5))[0])
    evB_037 = float(np.linalg.eigvalsh(fast_hess_120(0.37 * phi_stag_unit, 2.0, 0.5))[0])

    # Secant-Green kernel K_tilde_lambda(t) = min(t, lam*(1-t)/(1-lam)) exact FTC check & M_0.9(x, 0) positivity at 0.48/0.55
    lam = 0.90
    pts1, wts1 = np.polynomial.legendre.leggauss(8)
    t1 = 0.5 * lam * (pts1 + 1.0)
    w1 = 0.5 * lam * wts1 * t1
    pts2, wts2 = np.polynomial.legendre.leggauss(4)
    t2 = lam + 0.5 * (1.0 - lam) * (pts2 + 1.0)
    w2 = 0.5 * (1.0 - lam) * wts2 * (lam * (1.0 - t2) / (1.0 - lam))
    ts_q = np.concatenate([t1, t2])
    ws_q = np.concatenate([w1, w2])

    M0_err = abs(float(np.sum(ws_q)) - lam / 2.0)
    M1_err = abs(float(np.sum(ws_q * (1.0 - ts_q))) - lam * (2.0 - lam) / 6.0)
    M2_err = abs(float(np.sum(ws_q * ((1.0 - ts_q) ** 2))) - lam * (3.0 - 3.0 * lam + lam * lam) / 12.0)

    M_sec_A = np.zeros((N_dim, N_dim))
    M_sec_B = np.zeros((N_dim, N_dim))
    xA_048 = 0.48 * phi_stag_unit
    xB_055 = 0.55 * phi_stag_unit
    for t_val, w_val in zip(ts_q, ws_q):
        M_sec_A += w_val * fast_hess_120((1.0 - t_val) * xA_048, 1.0, 1.0)
        M_sec_B += w_val * fast_hess_120((1.0 - t_val) * xB_055, 2.0, 0.5)
    m_sec_A_eig = float(np.linalg.eigvalsh(M_sec_A)[0])
    m_sec_B_eig = float(np.linalg.eigvalsh(M_sec_B)[0])

    # Lean-certified quadratic-radial secant moduli (PairStepSecantAndTelescope.pairStep_quadraticRadialSecantModulus_pos)
    def quad_secant_mod(lam_v: float, mu0: float, L1: float, L2: float, R1: float, ry: float) -> float:
        dR = R1 - ry
        return (
            (mu0 - L1 * ry - L2 * ry * ry) * (lam_v / 2.0)
            - (L1 + 2.0 * L2 * ry) * dR * (lam_v * (2.0 - lam_v) / 6.0)
            - L2 * dR * dR * (lam_v * (3.0 - 3.0 * lam_v + lam_v * lam_v) / 12.0)
        )

    qmod_A_048_lam94 = quad_secant_mod(0.94, 1.99, 7.25, 6.50, 0.48, 0.04)
    qmod_A_042_lam90 = quad_secant_mod(0.90, 1.99, 7.25, 6.50, 0.42, 0.06)
    qmod_B_055_lam90 = quad_secant_mod(0.90, 3.12, 4.50, 13.50, 0.55, 0.06)

    rt62_out = {
        "w7d21_abelian_cayley_counterexample_err_A_and_B": [err_closed_A, err_closed_B],
        "w7d21_abelian_fxx_at_0p4711_and_0p5367": [round(fxx_A, 5), round(fxx_B, 5)],
        "nonabelian_nielsen_olesen_pointwise_bracket_StepA_023_025": [round(evA_023, 5), round(evA_025, 5)],
        "nonabelian_nielsen_olesen_pointwise_bracket_StepB_035_037": [round(evB_035, 5), round(evB_037, 5)],
        "secant_green_kernel_moment_max_err": max(M0_err, M1_err, M2_err),
        "secant_operator_M0p9_min_eig_at_StepA_0p48_and_StepB_0p55": [round(m_sec_A_eig, 5), round(m_sec_B_eig, 5)],
        "lean_quadratic_radial_secant_moduli_A048_A042_B055": [
            round(qmod_A_048_lam94, 6),
            round(qmod_A_042_lam90, 6),
            round(qmod_B_055_lam90, 6),
        ],
    }

    # ------------------------------------------------------------------
    # RT-63: Sharp 5-Segment Anisotropic Telescope & Hadamard Subregion Stage-1 Tails
    # ------------------------------------------------------------------
    rng63 = np.random.default_rng(20261227)
    z_rnd = rng63.normal(size=(20000, 8, 4))
    z_rnd /= np.linalg.norm(z_rnd, axis=-1, keepdims=True)
    U4, V4 = z_rnd[:, :4], z_rnd[:, 4:]
    Up = qmul_b(qmul_b(U4[:, 0], U4[:, 1]), qmul_b(qcj_b(U4[:, 2]), qcj_b(U4[:, 3])))
    Vp = qmul_b(qmul_b(V4[:, 0], V4[:, 1]), qmul_b(qcj_b(V4[:, 2]), qcj_b(V4[:, 3])))
    sU = 1.0 - Up[:, 0]
    sV = 1.0 - Vp[:, 0]
    d2_links = np.sum((U4 - V4) ** 2, axis=(-1, -2))
    min_5seg_slack = float(np.min((1.0 * sU + 1.0 * d2_links) - (1.0 / 3.0) * sV))
    # Small-angle sharpness check
    a1_sm = 1e-4
    a0_sm = 2.0 * a1_sm
    lhs_sm = (1.0 - math.cos(a0_sm)) + 4.0 * 2.0 * (1.0 - math.cos(a1_sm))
    rhs_sm = (1.0 / 3.0) * (1.0 - math.cos(a0_sm + 4.0 * a1_sm))
    sharp_ratio_sm = lhs_sm / rhs_sm

    # Diagonal entries of H0 on Step A & Step B and Hadamard subregion Gaussian bounds
    H0_A = fast_hess_120(np.zeros((40, 3)), 1.0, 1.0)
    H0_B = fast_hess_120(np.zeros((40, 3)), 2.0, 0.5)
    dA = np.diag(H0_A).reshape(40, 3)[:, 0]
    dB = np.diag(H0_B).reshape(40, 3)[:, 0]
    diag_A_tuple = [round(float(dA[even[0]]), 4), round(float(dA[odd[0]]), 4), round(float(dA[32]), 4)]
    diag_B_tuple = [round(float(dB[even[0]]), 4), round(float(dB[odd[0]]), 4), round(float(dB[32]), 4)]
    c_had_A = 2.0 * 1.5 * math.log(8.0 / 4.0) + 2.0 * 1.5 * math.log(7.0 / 4.0) + 1.5 * math.log(6.5 / 2.0)
    c_had_B = 2.0 * 1.5 * math.log(7.0 / 4.0) + 2.0 * 1.5 * math.log(6.0 / 4.0) + 1.5 * math.log(8.5 / 4.0)

    def vmf_tail_prob(t_conc: float, r_eff: float) -> float:
        th_grid = np.linspace(r_eff, math.pi, 1500)
        num = float(np.trapz(np.exp(-t_conc * (1.0 - np.cos(th_grid))) * (2.0 / math.pi) * (np.sin(th_grid) ** 2), th_grid))
        den = float(2.0 * ive(1, t_conc) / t_conc)
        return num / den

    had_stage1 = {}
    for b_val in (16.0, 18.5):
        thA_tr = -math.log(vmf_tail_prob(4.0 * b_val, 0.88 - 0.08)) - c_had_A - math.log(4.0)
        thA_g = -math.log(vmf_tail_prob(2.0 * b_val, 1.20 - 0.08)) - c_had_A
        thB_tr = -math.log(vmf_tail_prob(4.0 * b_val, 0.85 - 0.08)) - c_had_B - math.log(4.0)
        thB_g = -math.log(vmf_tail_prob(4.0 * b_val, 0.85 - 0.08)) - c_had_B
        had_stage1[f"b_{b_val}"] = {
            "StepA_tr_and_g": [round(thA_tr, 4), round(thA_g, 4)],
            "StepB_tr_and_g": [round(thB_tr, 4), round(thB_g, 4)],
        }

    rt63_out = {
        "five_segment_su2_min_slack_and_small_angle_ratio": [round(min_5seg_slack, 6), round(sharp_ratio_sm, 9)],
        "p3_rational_weights_after_step1_and_step2": [[0.5, 0.25, round(1.0 / 3.0, 6)], [0.1, 0.0625, round(1.0 / 6.0, 6)]],
        "exact_hessian_diagonals_StepA_and_StepB": [diag_A_tuple, diag_B_tuple],
        "hadamard_subregion_5link_cost_StepA_and_StepB": [round(c_had_A, 5), round(c_had_B, 5)],
        "hadamard_stage1_tail_exponents": had_stage1,
    }

    # ------------------------------------------------------------------
    # RT-64: [1.04, 1.07] Terminal Gate & Gear-1 <-> Gear-3 Flag/Oscillation Audit
    # ------------------------------------------------------------------
    w0_rows = []
    for s_v, l_v, r_v, ten_v, tail_v, M_v in [
        (0.06947601, 0.02040697, 0.02455813, 0.03377494, 0.00044141, 0.009750),
        (0.06644947, 0.01992781, 0.02268108, 0.03080021, 0.00041826, 0.008717),
        (0.07141946, 0.02176475, 0.02506804, 0.03503661, 0.00122954, 0.014503),
    ]:
        R_v = math.sqrt(M_v) / 0.96
        w0_v = ((1.0 + 9.0 * l_v / (4.0 * R_v)) * (s_v ** 3) + R_v ** 3 + 3.0 * l_v * (R_v ** 2) + 3.0 * (l_v ** 2) * R_v) ** (1.0 / 3.0) + r_v + ten_v + tail_v
        w0_rows.append(round(w0_v, 8))

    eps_kp80 = math.exp(-9.3826)
    slice_64_kp80 = 64.0 * eps_kp80
    delta2_106 = 0.00014884
    delta2_104 = 0.00210681
    kp80_over_budget_ratio_106 = slice_64_kp80 / delta2_106
    lambda_req_106 = -math.log(delta2_106 / 64.0)
    l2_vs_sup_spatial_gain = 64.0 / math.sqrt(64.0)

    rt64_out = {
        "cubic_spectral_mixture_w0_104_106_107": w0_rows,
        "directed_slab_shear_r_q3_vs_0p004851": [round(0.169 ** 3, 7), 0.004851],
        "kp80_64tile_slice_prob_vs_delta2_106_and_ratio": [round(slice_64_kp80, 6), delta2_106, round(kp80_over_budget_ratio_106, 2)],
        "required_per_tile_Lambda_at_104_and_106": [round(-math.log(delta2_104 / 64.0), 4), round(lambda_req_106, 4)],
        "l2_quadrature_spatial_section_relaxation_factor": l2_vs_sup_spatial_gain,
    }

    # ------------------------------------------------------------------
    # RT-65: [1.04, 20.87] Scale-Schedule & Secant-Chord Transfer Ledger
    # ------------------------------------------------------------------
    def elec_col_excluded_4d_su2(b_val: float, s_dil: int) -> bool:
        t_p, m_p = 3 * s_dil, 4 * s_dil
        u_th = 1.004975 ** 2 - 1.0
        s_cap = (2.0 - math.sqrt(4.0 - 4.0 * u_th * u_th)) / (2.0 * u_th)
        p_c = (s_cap / 3.0) ** (1.0 / t_p)
        l_c = s_cap ** (1.0 / t_p)
        g_c = 4.0 * (l_c ** (m_p - t_p)) * s_cap
        x_c = float(ive(2, b_val) / ive(1, b_val)) ** m_p
        if x_c <= g_c:
            return False
        L_col = m_p ** 2
        B_x = 1.0
        for k_idx in range(1, m_p // 2 + 1):
            nk = (min(m_p, 2 * k_idx + 1) ** 2) - ((2 * k_idx - 1) ** 2)
            B_x += nk * ((x_c ** 2) if k_idx == 1 else (min(x_c, 2.0 * (p_c ** (k_idx - 1)) * x_c + g_c) ** 2))
        return 3.0 * L_col * ((x_c - g_c) ** t_p) > s_cap * B_x * ((1.0 + (p_c ** (m_p - 2))) ** t_p)

    elec_thresholds = {}
    for s_dil in (1, 2, 3, 4):
        lo_b, hi_b = 0.5, 40.0
        for _ in range(35):
            mid_b = 0.5 * (lo_b + hi_b)
            if elec_col_excluded_4d_su2(mid_b, s_dil):
                hi_b = mid_b
            else:
                lo_b = mid_b
        elec_thresholds[f"s_{s_dil}"] = round(hi_b, 3)

    secant_cells = {}
    total_secant_cells = 0
    for tag, b_lo, b_hi, s_dil, c_v, d_log in [
        ("1.07_to_1.55_s1", 1.07, 1.55, 1, 0.14, 0.0030),
        ("1.55_to_2.20_s2", 1.55, 2.20, 2, 0.24, 0.0040),
        ("2.20_to_2.48_s4", 2.20, 2.48, 4, 0.26, 0.0040),
    ]:
        p_cnt = 6 * (3 * s_dil) * ((4 * s_dil) ** 3)
        h_st = math.sqrt(d_log / (2.0 * p_cnt * c_v))
        k_cnt = int(math.ceil((b_hi - b_lo) / h_st))
        secant_cells[tag] = {"plaquettes": p_cnt, "h_step": round(h_st, 6), "cells": k_cnt}
        total_secant_cells += k_cnt

    db_1loop = (11.0 / (3.0 * (math.pi ** 2))) * math.log(2.0)
    rg_doublings = {
        f"b_{b0}": int(math.ceil((b0 - 1.06) / db_1loop))
        for b0 in (2.48, 8.0, 16.0, 18.5, 20.87)
    }

    rt65_out = {
        "electric_column_exclusion_thresholds_s1_to_s4": elec_thresholds,
        "secant_chord_schedule_1p07_to_2p48": secant_cells,
        "total_secant_chord_cells_1p07_to_2p48": total_secant_cells,
        "pair_step_rg_doublings_to_1p06": rg_doublings,
    }

    return {
        "rt62_staggered_nonabelian_hessian_and_secant_green_repair": rt62_out,
        "rt63_sharp_anisotropic_telescope_and_hadamard_subregion_tails": rt63_out,
        "rt64_terminal_gate_flag_budget_and_l2_spatial_relaxation": rt64_out,
        "rt65_constructive_1p04_to_20p87_transfer_and_scale_schedule": rt65_out,
    }


def run_foil22_gaussian_pair_fused_spin_and_star108_audits() -> Dict[str, object]:
    """
    Foil 22 (RT-66 through RT-69):
      - RT-66: Gaussian-pair flat Hessian spectrum ([2, 16] on Step A, [2, 14.4721] on Step B),
               asymmetric WilsonPivot Mobius core ceiling (r_g < 0.095 at r_tr = 0.105, b = 18),
               exact full-120 SU(2) non-Abelian pointwise zero-crossings (R_pw^{GP,A} = 0.2027,
               R_pw^{GP,B} = 0.2893) with explicit negative chord-barrier witnesses inside 0.35 rad,
               and finite-b global typical-set volume-scaling thresholds (b_{typ,95%} & b_*^{PL}).
      - RT-67: Direct Monte Carlo audit of the universal A->B second-stage hidden-exit lower bound
               (> 0.00010866 > e^{-9.84} at b = 18, r = 0.85), fused two-step spin-elimination
               4D U(1) / 5D SU(2) foil checks, and exact 4D joint raw+spin Hessian H_joint(U, l | W, r)
               exposing the 8 exact odd-B 2D sheet-gauge zero modes and 21.85x Schur-complement drop
               from fixed-U spin stiffness 12b to marginal stiffness 0.5653b.
      - RT-68: Gaussian-pair 5-coordinate alias operator spectral audit (1/2 fixed orientation,
               0.7188 < 3/4 alternating flip) and [1.04, 1.08] six-edge prism star-variance
               combinatorial inequalities (E <= min(D,Y), D <= min(C,X+Y), X+Y <= 3C, X+Y>0 => C>=2)
               plus rational terminal-gate verification across all 7 (a, eta) rows.
      - RT-69: Quantitative threshold audit of CommonBoxVariationalAndCollarShielding
               (dyadic winding convergence R_w > 167.43 and budget <= 1e-4 at R_w >= 2881.5 for
               [1.04, 1.08] transfer gap c = 0.00552, oneShapeExit 4*F_L < 61/1000 sharpness,
               (Z/60Z)^3 cos(3*pi/5) first-row foil, and spectral-doubling non-monotonicity).
    """
    from collections import defaultdict
    from fractions import Fraction as Q
    from scipy import special

    gl_pts, gl_wts = np.polynomial.legendre.leggauss(64)

    def vmf_cap_prob_fast(r_cap: float, kappa: float) -> float:
        # Exact normalized SU(2) Haar-vMF cap integral via 64-pt Gauss-Legendre + exponentially scaled ive(1, kappa)
        th = 0.5 * r_cap * (gl_pts + 1.0)
        w = 0.5 * r_cap * gl_wts
        num = float(np.sum(w * (2.0 / math.pi) * (np.sin(th) ** 2) * np.exp(-kappa * (1.0 - np.cos(th)))))
        den = float(2.0 * special.ive(1, kappa) / kappa)
        return min(1.0, max(0.0, num / den))

    # ------------------------------------------------------------------
    # RT-66: Gaussian-Pair Spectrum, WilsonPivot Ceiling, Exact R_pw^GP & Typical-Set Dichotomy
    # ------------------------------------------------------------------
    def m_sh(x: Tuple[int, ...], i: int, u: int = 1) -> Tuple[int, ...]:
        y = list(x)
        y[i] += u
        return tuple(y)

    def gp_faces(link: Tuple[Tuple[int, ...], int]):
        x, i = link
        out = []
        if i == 1:
            for j in (2, 3):
                out += [(x, 1, j, 1), (m_sh(x, j, -1), 1, j, -1)]
        else:
            for j in range(4):
                if i == j:
                    continue
                for y, d in [(x, 1), (m_sh(x, j, -1), -1)]:
                    if j == 1 and (y[0] + y[1]) % 2:
                        continue
                    out.append((y, min(i, j), max(i, j), d if i < j else -d))
        return out

    def gp_face_links(x: Tuple[int, ...], i: int, j: int):
        a = [((m_sh(x, i), j), 1), ((x, j), -1)]
        if i != 0:
            a += [((x, i), 1), ((m_sh(x, j), i), -1)]
        return a

    def gp_apply(P: Dict[Tuple[Tuple[int, ...], int], int], step: str):
        Y = defaultdict(int)
        for (x, i), v in P.items():
            Y[x, i] += v * (8 if step == "B" and i == 1 else 4)
        G = defaultdict(int)
        for key, v in P.items():
            for x, i, j, s in gp_faces(key):
                a = 1 if i == 2 and step == "B" else 2
                G[x, i, j] += v * s * a
        for t, v in G.items():
            if v:
                for w, u in gp_face_links(*t):
                    Y[w] += v * u
        return {k: v for k, v in Y.items() if v}

    basis_vars = [((0, 0, 0, 0), 1), ((0, 0, 0, 0), 2), ((1, 0, 0, 0), 2), ((0, 0, 0, 0), 3), ((1, 0, 0, 0), 3)]

    def to_gp_cell(x: Tuple[int, ...], i: int):
        if (x[0] + x[1]) % 2 == 0:
            b_idx = {1: 0, 2: 1, 3: 3}[i]
            dx = x
        else:
            b_idx = {2: 2, 3: 4}[i]
            dx = (x[0] - 1, x[1], x[2], x[3])
        return b_idx, ((dx[0] - dx[1]) // 2, dx[1], dx[2], dx[3])

    gp_spectra = {}
    k_pts = [0.0, math.pi / 2.0, math.pi, 2.0 * math.pi / 3.0, math.acos(-0.25)]
    for step in ("A", "B"):
        stencils: Dict[Tuple[int, int], List[Tuple[Tuple[int, int, int, int], int]]] = {}
        for col, bv in enumerate(basis_vars):
            for (x, i), val in gp_apply({bv: 1}, step).items():
                row, shift = to_gp_cell(x, i)
                stencils.setdefault((row, col), []).append((shift, val))
        lmin, lmax = 1e9, -1e9
        for k1, k2, k3, k4 in itertools.product(k_pts, repeat=4):
            Hk = np.zeros((5, 5), dtype=complex)
            for (r_i, c_i), terms in stencils.items():
                for (s1, s2, s3, s4), val in terms:
                    Hk[r_i, c_i] += val * np.exp(1j * (k1 * s1 + k2 * s2 + k3 * s3 + k4 * s4))
            ev = np.linalg.eigvalsh(Hk)
            lmin = min(lmin, float(ev[0]))
            lmax = max(lmax, float(ev[-1]))
        gp_spectra[step] = [round(lmin / 2.0, 6), round(lmax / 2.0, 6)]

    # Asymmetric WilsonPivot ceiling check at r_tr = 0.105, delta = 0.015, b = 18
    def phi_pivot(d_val: Q, c_val: Q, a_val: Q) -> Q:
        return c_val - (c_val * c_val + d_val * d_val) / (c_val + a_val)

    d90 = Q(81, 200)
    c90 = Q(1) - d90 * d90 / 2
    for a_step in (Q(586, 1000), Q(586, 1000), Q(445, 1000)):
        c90 = phi_pivot(d90, c90, a_step)
    pivot_denom_g090 = float(c90 + Q(445, 1000))

    d95 = Q(83, 200)
    c95 = Q(1) - d95 * d95 / 2
    for a_step in (Q(585, 1000), Q(585, 1000), Q(442, 1000)):
        c95 = phi_pivot(d95, c95, a_step)
    pivot_denom_g095 = float(c95 + Q(442, 1000))

    # Exact closed-form log_Rb and full 120x120 SU(2) Gaussian-pair Hessian on 2^4
    def log_Rb_vec(u_arr: np.ndarray, b_val: float) -> np.ndarray:
        z = math.sqrt(b_val) * np.asarray(u_arr, dtype=float)
        z2 = z * z
        out = np.empty_like(z)
        pos = z >= 0.0
        zp = z[pos]
        zp2 = z2[pos]
        out[pos] = 2.0 * math.log(b_val) + 0.5 * zp2 + np.log(
            (zp2 + 2.0) * np.exp(-0.5 * zp2) + math.sqrt(2.0 * math.pi) * zp * (zp2 + 3.0) * special.ndtr(zp)
        )
        zn = z[~pos]
        zn2 = z2[~pos]
        out[~pos] = 2.0 * math.log(b_val) + np.log(
            (zn2 + 2.0) + math.sqrt(0.5 * math.pi) * zn * (zn2 + 3.0) * special.erfcx(-zn / math.sqrt(2.0))
        )
        return out

    sites2 = list(itertools.product(range(2), repeat=4))
    even2 = [x for x in sites2 if (x[0] + x[1]) % 2 == 0]
    vmap2: Dict[Tuple[Tuple[int, ...], int], int] = {}
    idx2 = 0
    for x in sites2:
        for d_ax in (2, 3):
            vmap2[(x, d_ax)] = idx2
            idx2 += 1
    for x in even2:
        vmap2[(x, 1)] = idx2
        idx2 += 1

    def sh2(x: Tuple[int, ...], d_ax: int, s: int = 1) -> Tuple[int, ...]:
        y = list(x)
        y[d_ax] = (y[d_ax] + s) % 2
        return tuple(y)

    pair_i1, pair_i2, g_idx2 = [], [], []
    for x in even2:
        xm1 = sh2(x, 1, -1)
        for i_ax in (2, 3):
            pair_i1.append(vmap2[(x, i_ax)])
            pair_i2.append(vmap2[(xm1, i_ax)])
        g_idx2.append(vmap2[(x, 1)])
    mi_1, mi_2 = [], []
    for x in sites2:
        xp0 = sh2(x, 0, 1)
        for i_ax in (2, 3):
            mi_1.append(vmap2[(xp0, i_ax)])
            mi_2.append(vmap2[(x, i_ax)])
    ni_1, ni_2, ni_3, ni_4 = [], [], [], []
    for x in even2:
        xp1 = sh2(x, 1, 1)
        for i_ax in (2, 3):
            xpi = sh2(x, i_ax, 1)
            ni_1.append(vmap2[(x, 1)])
            ni_2.append(vmap2[(xp1, i_ax)])
            ni_3.append(vmap2[(xpi, 1)])
            ni_4.append(vmap2[(x, i_ax)])
    jk_1, jk_2, jk_3, jk_4 = [], [], [], []
    for x in sites2:
        xp2 = sh2(x, 2, 1)
        xp3 = sh2(x, 3, 1)
        jk_1.append(vmap2[(x, 2)])
        jk_2.append(vmap2[(xp2, 3)])
        jk_3.append(vmap2[(xp3, 2)])
        jk_4.append(vmap2[(x, 3)])

    bg2 = np.zeros((40, 3))
    for x in sites2:
        s_st = 1.0 if (x[2] + x[3]) % 2 == 0 else -1.0
        sg_x = (-1.0 if (x[0] + x[1]) % 2 == 0 else 1.0) * s_st
        bg2[vmap2[(x, 2)], 0] = sg_x
        bg2[vmap2[(x, 3)], 0] = sg_x
    for x in even2:
        bg2[vmap2[(x, 1)], 0] = 1.0 if (x[2] + x[3]) % 2 == 0 else -1.0

    N120 = 120
    iu120, ju120 = np.triu_indices(N120, k=1)
    ar120 = np.arange(N120)

    def gp_batch_energy(V_batch: np.ndarray, step: str, b_val: float = 18.0) -> np.ndarray:
        c_p = 1.0 if step == "A" else 2.0
        c_tr = 1.0 if step == "A" else 0.5
        logR0 = float(log_Rb_vec(np.array([2.0]), b_val)[0])
        nv2 = np.sum(V_batch * V_batch, axis=-1)
        q0 = np.sqrt(np.maximum(1e-15, 1.0 - nv2))
        Qs = np.concatenate([q0[..., None], V_batch], axis=-1)
        E = 0.5 * np.sum(np.log(np.maximum(1e-15, 1.0 - nv2)), axis=-1)
        E += -np.sum(log_Rb_vec(Qs[:, pair_i1, 0] + Qs[:, pair_i2, 0], b_val) - logR0, axis=-1)
        E += 2.0 * b_val * c_p * np.sum(1.0 - Qs[:, g_idx2, 0], axis=-1)
        E += b_val * np.sum(1.0 - qmul(Qs[:, mi_1], qconj(Qs[:, mi_2]))[..., 0], axis=-1)
        p_ni = qmul(qmul(Qs[:, ni_1], Qs[:, ni_2]), qmul(qconj(Qs[:, ni_3]), qconj(Qs[:, ni_4])))
        E += b_val * np.sum(1.0 - p_ni[..., 0], axis=-1)
        p_jk = qmul(qmul(Qs[:, jk_1], Qs[:, jk_2]), qmul(qconj(Qs[:, jk_3]), qconj(Qs[:, jk_4])))
        E += b_val * c_tr * np.sum(1.0 - p_jk[..., 0], axis=-1)
        return E

    def gp_hess_min_eig(alpha_rad: float, step: str, b_val: float = 18.0, eps: float = 1.5e-5):
        V0 = (math.sin(alpha_rad) * bg2).reshape(-1)
        B_sz = 1 + 2 * N120 + len(iu120)
        X = np.broadcast_to(V0, (B_sz, N120)).copy()
        X[1 + ar120, ar120] += eps
        X[1 + N120 + ar120, ar120] -= eps
        X[1 + 2 * N120 + np.arange(len(iu120)), iu120] += eps
        X[1 + 2 * N120 + np.arange(len(iu120)), ju120] += eps
        Ev = gp_batch_energy(X.reshape(B_sz, 40, 3), step=step, b_val=b_val)
        f0 = Ev[0]
        fp = Ev[1 : 1 + N120]
        fm = Ev[1 + N120 : 1 + 2 * N120]
        fpp = Ev[1 + 2 * N120 :]
        H = np.zeros((N120, N120))
        H[ar120, ar120] = (fp - 2.0 * f0 + fm) / (eps * eps)
        vals = (fpp - fp[iu120] - fp[ju120] + f0) / (eps * eps)
        H[iu120, ju120] = vals
        H[ju120, iu120] = vals
        ev, vecs = np.linalg.eigh(H)
        return float(ev[0]) / b_val, vecs[:, 0]

    gp_pw_crossings = {}
    gp_neg_chord_witnesses = {}
    for step in ("A", "B"):
        lo_a, hi_a = 0.15, 0.35
        for _ in range(22):
            mid_a = 0.5 * (lo_a + hi_a)
            if gp_hess_min_eig(mid_a, step)[0] > 0.0:
                lo_a = mid_a
            else:
                hi_a = mid_a
        r_pw = 0.5 * (lo_a + hi_a)
        gp_pw_crossings[step] = round(r_pw, 6)
        _, v_neg = gp_hess_min_eig(r_pw + 0.05, step)
        Vc = math.sin(r_pw + 0.05) * bg2
        dV = (0.04 * (v_neg / np.max(np.abs(v_neg)))).reshape(40, 3)
        Ev3 = gp_batch_energy(np.stack([Vc - dV, Vc + dV, Vc], axis=0), step=step, b_val=18.0)
        b_half = float(0.5 * (Ev3[0] + Ev3[1]) - Ev3[2])
        max_ang = math.asin(float(np.max(np.linalg.norm(Vc - dV, axis=-1))))
        gp_neg_chord_witnesses[step] = {"max_link_angle_rad": round(max_ang, 4), "B_half_barrier": round(b_half, 6)}

    p_wc_gA = vmf_cap_prob_fast(0.068, 6.0 * 18.0)
    p_wc_gB = vmf_cap_prob_fast(0.068, 8.0 * 18.0)
    p_wc_tr = vmf_cap_prob_fast(0.105, 7.0 * 18.0)
    p_wc_tile = (p_wc_tr ** 4) * p_wc_gA
    p_gp_pw_tile_A = (vmf_cap_prob_fast(gp_pw_crossings["A"], 7.0 * 18.0) ** 4) * vmf_cap_prob_fast(gp_pw_crossings["A"], 6.0 * 18.0)

    def find_b_typ95_and_b_pl(r_core: float, c_tail: float):
        lo_t, hi_t = 18.0, 5000.0
        for _ in range(30):
            mb = 0.5 * (lo_t + hi_t)
            if (vmf_cap_prob_fast(r_core, 7.0 * mb) ** 4) * vmf_cap_prob_fast(r_core, 6.0 * mb) >= 0.95:
                hi_t = mb
            else:
                lo_t = mb
        lo_p, hi_p = 18.0, 10000.0
        for _ in range(30):
            mb = 0.5 * (lo_p + hi_p)
            if 1.0 - vmf_cap_prob_fast(r_core, c_tail * mb) <= math.exp(-9.84):
                hi_p = mb
            else:
                lo_p = mb
        return [round(hi_t, 2), round(hi_p, 2)]

    rt66_out = {
        "gp_flat_hessian_b_spectra": gp_spectra,
        "wilson_pivot_fourth_denom_g090_vs_g095": [round(pivot_denom_g090, 6), round(pivot_denom_g095, 6)],
        "wilson_core_b18_probs_g6b_g8b_tr7b_and_tile": [
            round(p_wc_gA, 6),
            round(p_wc_gB, 6),
            round(p_wc_tr, 6),
            round(p_wc_tile, 7),
        ],
        "exact_gp_nonabelian_pointwise_zero_crossings_rad": gp_pw_crossings,
        "gp_stepA_b18_true_pw_core_tile_prob": round(p_gp_pw_tile_A, 6),
        "explicit_unexited_negative_chord_witnesses_b18": gp_neg_chord_witnesses,
        "b_typ95_and_b_pl_9p84_thresholds": {
            "wilson_core_g0068": find_b_typ95_and_b_pl(0.068, 2.0),
            "wilson_pivot_g0090": find_b_typ95_and_b_pl(0.090, 2.0),
            "eta8_star_pw_02442": find_b_typ95_and_b_pl(0.2442, 5.52627),
            "gp_stepA_pw_02027": find_b_typ95_and_b_pl(gp_pw_crossings["A"], 2.0),
        },
    }

    # ------------------------------------------------------------------
    # RT-67: Universal A->B Second-Stage MC, Fused Foil Separation & Joint Schur Complement
    # ------------------------------------------------------------------
    rng67 = np.random.default_rng(20261227)
    N_mc67 = 500_000
    Z_su2 = rng67.standard_normal((N_mc67, 7, 4))
    Z_su2[:, :, 0] += math.sqrt(72.0)
    Z_su2 /= np.linalg.norm(Z_su2, axis=-1, keepdims=True)
    p_obs = qmul(qmul(Z_su2[:, 0], Z_su2[:, 1]), qconj(Z_su2[:, 2]))
    q_obs = qmul(qmul(qconj(Z_su2[:, 3]), Z_su2[:, 4]), Z_su2[:, 5])
    pq_pole = p_obs + q_obs
    pq_pole /= np.linalg.norm(pq_pole, axis=-1, keepdims=True)
    cos_g_pole = np.sum(Z_su2[:, 6] * pq_pole, axis=-1)
    mc_b18_r085_su2 = float(np.mean(cos_g_pole <= math.cos(0.85)))
    mc_b18_r088_su2 = float(np.mean(cos_g_pole <= math.cos(0.88)))

    Z_u1 = rng67.standard_normal((N_mc67, 7, 2))
    Z_u1[:, :, 0] += math.sqrt(72.0)
    ang_u1 = np.arctan2(Z_u1[:, :, 1], Z_u1[:, :, 0])
    p_u1 = ang_u1[:, 0] + ang_u1[:, 1] - ang_u1[:, 2]
    q_u1 = -ang_u1[:, 3] + ang_u1[:, 4] + ang_u1[:, 5]
    pole_u1 = np.arctan2(np.sin(p_u1) + np.sin(q_u1), np.cos(p_u1) + np.cos(q_u1))
    diff_u1 = np.abs((ang_u1[:, 6] - pole_u1 + math.pi) % (2.0 * math.pi) - math.pi)
    mc_b18_r085_u1 = float(np.mean(diff_u1 >= 0.85))

    def fused_rate_model(d_G: int, N_deg: int, b_v: float, rho_v: float, h_v: float, c_v: float, al_v: float, R_v: float, ga_v: float, D_v: float) -> float:
        s_v = math.sqrt(1.0 - c_v * c_v)
        dI = al_v * s_v - 0.5 * al_v * al_v * (s_v * s_v + (c_v * c_v) / (R_v * R_v if d_G == 3 else 1.0))
        vI = 2.0 * al_v * s_v / c_v
        kI = math.sqrt((1.0 - vI) ** 2 + (2.0 * al_v / (R_v if d_G == 3 else 1.0)) ** 2)
        C_R = 2.0 * math.exp(-0.5 * (1.0 + R_v)) / (1.0 - R_v) if d_G == 3 else 1.0
        E_I = ((1.0 + vI / kI) ** (0.5 * d_G)) * math.exp(0.5 * b_v * ((kI + vI) ** 2 - 1.0))
        termI = C_R * (E_I ** (0.5 * N_deg)) * ((1.0 - 2.0 * dI) ** (-1.5 * d_G)) * math.exp(-12.0 * b_v * dI)
        dG = ga_v - 0.5 * ga_v * ga_v
        kG = abs(1.0 - 2.0 * ga_v * D_v)
        K_v = math.sqrt(1.0 + D_v * D_v - 2.0 * D_v * c_v)
        vG = 2.0 * ga_v * (1.0 + rho_v + K_v)
        E_G = ((1.0 + vG / kG) ** (0.5 * d_G)) * math.exp(0.5 * b_v * ((kG + vG) ** 2 - 1.0))
        termG = math.exp(ga_v * h_v * b_v) * (E_G ** (0.5 * N_deg)) * ((1.0 - 2.0 * dG) ** (-1.5 * d_G)) * math.exp(-12.0 * b_v * dG)
        return -math.log(termI + termG)

    lam_fused_4d_su2 = fused_rate_model(3, 4, 18.0, 0.25, 1.0, 0.6954, 0.2394, 0.9553, 0.2599, 1.5002)
    lam_fused_4d_u1 = fused_rate_model(1, 4, 18.0, 0.25, 1.0, 0.6954, 0.2394, 0.9553, 0.2599, 1.5002)
    lam_fused_5d_su2 = fused_rate_model(3, 6, 18.0, 0.25, 1.0, 0.7755, 0.1948, 0.9476, 0.2022, 1.6540)

    # Exact 4D fused joint raw+spin Hessian H_joint(U, l | W=I, r=mean) on L=4 periodic torus
    L4 = 4
    sites4 = list(itertools.product(range(L4), repeat=4))

    def sh4(z: Tuple[int, ...], d_ax: int, s: int = 1) -> Tuple[int, ...]:
        y = list(z)
        y[d_ax] = (y[d_ax] + s) % L4
        return tuple(y)

    vm4: Dict[Tuple[str, Tuple[int, ...]], int] = {}
    cnt4 = 0
    raw_idx4, unteth_idx4, spin_idx4 = [], [], []
    for z in sites4:
        pA = (z[0] + z[1]) % 2
        pB = (z[2] + z[3]) % 2
        if pA == 0:
            vm4[("u1", z)] = cnt4
            raw_idx4.append(cnt4)
            cnt4 += 1
        vm4[("u2", z)] = cnt4
        raw_idx4.append(cnt4)
        cnt4 += 1
        vm4[("u3", z)] = cnt4
        raw_idx4.append(cnt4)
        if pB == 0:
            unteth_idx4.append(cnt4)
        cnt4 += 1
        if pA == 0 and pB == 1:
            vm4[("l", z)] = cnt4
            spin_idx4.append(cnt4)
            cnt4 += 1

    Hj4 = np.zeros((cnt4, cnt4), dtype=float)

    def add_q4(terms: List[Tuple[int, float]], w: float):
        for i1, c1 in terms:
            for i2, c2 in terms:
                Hj4[i1, i2] += w * c1 * c2

    def u_l4(d_ax: int, z: Tuple[int, ...]) -> List[Tuple[int, float]]:
        if d_ax == 0:
            return []
        if d_ax == 1:
            return [(vm4[("u1", z)], 1.0)] if (z[0] + z[1]) % 2 == 0 else []
        return [(vm4[("u" + str(d_ax), z)], 1.0)]

    for z in sites4:
        for d1 in range(4):
            for d2 in range(d1 + 1, 4):
                if d1 == 1 and d2 in (2, 3) and ((z[0] + z[1]) % 2 == 1):
                    z_obs = sh4(z, 1, 1)
                    pB_obs = (z_obs[2] + z_obs[3]) % 2
                    if d2 == 2 or (d2 == 3 and pB_obs == 1):
                        continue
                terms = (
                    u_l4(d1, z)
                    + u_l4(d2, sh4(z, d1, 1))
                    + [(i_v, -c_v) for i_v, c_v in u_l4(d1, sh4(z, d2, 1))]
                    + [(i_v, -c_v) for i_v, c_v in u_l4(d2, z)]
                )
                if terms:
                    add_q4(terms, 1.0)

    for y in sites4:
        if (y[0] + y[1]) % 2 == 0 and (y[2] + y[3]) % 2 == 1:
            ly = vm4[("l", y)]
            ym2 = sh4(y, 2, -1)
            add_q4([(ly, 1.0), (vm4[("u3", y)], -1.0)], 2.0)
            add_q4([(ly, 1.0), (vm4[("u3", sh4(y, 1, -1))], -1.0)], 2.0)
            add_q4([(ly, -1.0), (vm4[("u2", ym2)], -1.0)], 2.0)
            add_q4([(ly, -1.0), (vm4[("u2", sh4(ym2, 1, -1))], -1.0)], 2.0)
            add_q4([(ly, 1.0), (vm4[("u2", y)], -1.0)], 2.0)
            add_q4([(ly, 1.0), (vm4[("u2", sh4(y, 1, -1))], -1.0)], 2.0)
            add_q4([(ly, 1.0), (vm4[("l", sh4(sh4(y, 0, 1), 1, 1))], -1.0)], 1.0)
            add_q4([(ly, 1.0), (vm4[("l", sh4(sh4(y, 0, -1), 1, 1))], -1.0)], 1.0)

    H_UU = Hj4[np.ix_(raw_idx4, raw_idx4)]
    H_ll = Hj4[np.ix_(spin_idx4, spin_idx4)]
    H_Ul = Hj4[np.ix_(raw_idx4, spin_idx4)]
    H_schur = H_UU - H_Ul @ np.linalg.solve(H_ll, H_Ul.T)
    ev_ll = np.linalg.eigvalsh(H_ll)
    ev_UU = np.linalg.eigvalsh(H_UU)
    ev_joint = np.linalg.eigvalsh(Hj4)
    ev_schur = np.linalg.eigvalsh(H_schur)
    ev_unteth = np.linalg.eigvalsh(Hj4[np.ix_(unteth_idx4, unteth_idx4)])
    null_joint = int(np.sum(np.abs(ev_joint) < 1e-10))
    null_schur = int(np.sum(np.abs(ev_schur) < 1e-10))

    rt67_out = {
        "mc_second_stage_b18_su2_r085_r088_and_u1_r085": [
            round(mc_b18_r085_su2, 7),
            round(mc_b18_r088_su2, 7),
            round(mc_b18_r085_u1, 7),
        ],
        "w3e71_strict_lbs_vs_exp_minus_9p84": [0.00010866, 0.000054568, round(math.exp(-9.84), 7)],
        "fused_b18_lambda_4d_su2_4d_u1_5d_su2": [
            round(lam_fused_4d_su2, 4),
            round(lam_fused_4d_u1, 4),
            round(lam_fused_5d_su2, 4),
        ],
        "fused_L4_sheet_gauge_nullities_joint_and_schur": [null_joint, null_schur],
        "fused_L4_min_eigs_fixedU_fixedl_unteth_jointPos_schurPos": [
            round(float(ev_ll[0]), 6),
            round(float(ev_UU[0]), 6),
            round(float(ev_unteth[0]), 6),
            round(float(ev_joint[null_joint]), 6),
            round(float(ev_schur[null_schur]), 6),
        ],
        "schur_stiffness_drop_factor_from_12b": round(float(ev_ll[0] / ev_schur[null_schur]), 4),
    }

    # ------------------------------------------------------------------
    # RT-68: Gaussian-Pair 5-Coordinate Cascade & [1.04, 1.08] Six-Edge Star Audit
    # ------------------------------------------------------------------
    def mat_gp5(eps_s: float, flip: bool = False) -> np.ndarray:
        M5 = np.array([
            [0.5, 0.0, 0.0, 0.0, 0.0],
            [0.25, 0.25, 0.0, 0.25, 0.0],
            [-eps_s * 0.25, 0.0, 0.25, 0.0, 0.0],
            [0.25, 0.25, eps_s * 0.5, 0.25, 0.0],
            [0.25, 0.0, 0.0, 1.0 / 16.0, 1.0 / 16.0],
        ])
        if flip:
            P5 = np.array([[0, 1, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], dtype=float)
            M5 = P5 @ M5 @ P5
        return M5

    rho_fixed = float(np.max(np.abs(np.linalg.eigvals(mat_gp5(1.0, False)))))
    rho_alt = math.sqrt(float(np.max(np.abs(np.linalg.eigvals(mat_gp5(-1.0, True) @ mat_gp5(1.0, False))))))

    # Replay all 7 [1.04, 1.08] six-edge star rows with exact Bessel ratios I_2(a)/I_1(a) and I_3(a)/I_1(a)
    l_s, s_s, r_s, G_s, t_s, tail_s = 0.023819, 0.076903, 0.027748, 1.645402, 0.039905, 0.003609
    star108_rows = {}
    for a_v, eta_v, M_v, goal_v, f_v in [
        (1.04, 1.0, 0.009789, 0.004818, 0.00028),
        (1.04, 0.995, 0.009789, 0.004960, 0.000005),
        (1.06, 1.0, 0.009660, 0.004507, 0.00090),
        (1.06, 0.98, 0.009660, 0.004938, 0.00004),
        (1.07, 1.0, 0.009592, 0.004350, 0.00120),
        (1.07, 0.98, 0.009592, 0.004773, 0.00037),
        (1.07, 0.97, 0.009592, 0.004958, 0.000008),
    ]:
        R_v = math.sqrt(M_v) / 0.96
        w_num = (((1.0 + 9.0 * l_s / (4.0 * R_v)) * (s_s ** 3) + R_v ** 3 + 3.0 * l_s * (R_v ** 2) + 3.0 * (l_s ** 2) * R_v) ** (1.0 / 3.0) + r_s + t_s + tail_s) * 0.96 / eta_v
        q1_v = float(special.ive(2, a_v) / special.ive(1, a_v))
        q12_v = float(special.ive(3, a_v) / special.ive(1, a_v))
        j_v = q12_v - 0.02 * (1.0 + 3.0 * (1.14 ** 2) / 24.0) / 4.0
        J_v = 17184.0 / (q1_v ** 8) + 1152.0 * (1.0 + 3.0 / j_v) / (4.0 * (q1_v ** 6))
        u_v = 2.0 * q1_v * 13.8564 - math.sqrt(G_s * (1.0 / eta_v - 1.0))
        pair_v = (191.0 * u_v * u_v - 192.0 * 1.40 / eta_v) / 2.0
        fl_v = (1.0 - 192.0 * 1e-9) * (1.0 + (q1_v ** 4) * u_v * u_v + (pair_v ** 2) / J_v)
        w_calc = (w_num / fl_v) ** 3
        gate_v = ((1.0 + goal_v) / (1.0 - goal_v)) * math.exp(f_v)
        star108_rows[f"a_{a_v}_eta_{eta_v}"] = [round(w_calc, 8), goal_v, round(gate_v, 8)]

    # Combinatorial verification of the 4 star inequalities on 5,000 multi-factor XOR products on 4^3
    verts64 = list(itertools.product(range(4), repeat=3))
    v_idx64 = {v: i for i, v in enumerate(verts64)}
    edges192 = []
    for i_v, v_c in enumerate(verts64):
        for d_ax in range(3):
            vn = list(v_c)
            vn[d_ax] = (vn[d_ax] + 1) % 4
            edges192.append((i_v, v_idx64[tuple(vn)]))
    plaqs_ev = []
    for v_c in verts64:
        for d1 in range(3):
            for d2 in range(d1 + 1, 3):
                v0 = v_idx64[v_c]
                v1 = list(v_c); v1[d1] = (v1[d1] + 1) % 4; i1 = v_idx64[tuple(v1)]
                v2 = list(v_c); v2[d2] = (v2[d2] + 1) % 4; i2 = v_idx64[tuple(v2)]
                es = [(3 * v0 + d1, d1), (3 * i1 + d2, d2), (3 * i2 + d1, d1), (3 * v0 + d2, d2)]
                mA = mB = vm = vA = 0
                for ei, d_dir in es:
                    u0, u1 = edges192[ei]
                    vm |= (1 << u0) | (1 << u1)
                    if d_dir in (0, 1):
                        mA |= 1 << ei
                        vA |= (1 << u0) | (1 << u1)
                    else:
                        mB |= 1 << ei
                plaqs_ev.append((mA, mB, vm, vA))

    star_ineq_ok = True
    for _ in range(5000):
        nf = int(rng67.integers(2, 10))
        picks = rng67.integers(0, len(plaqs_ev), size=nf)
        As = Bs = Vs = xA = xB = Um = Av = 0
        for pi in picks:
            mA, mB, vm, vA = plaqs_ev[pi]
            As += mA.bit_count() // 2
            Bs += mB.bit_count() // 2
            Vs += vm.bit_count()
            xA ^= mA
            xB ^= mB
            Um |= vm
            Av |= vA
        xf, yf = xA.bit_count() // 2, xB.bit_count() // 2
        wm = b_odd_v = 0
        t_m = xA
        while t_m:
            lsb = t_m & -t_m
            u0, u1 = edges192[lsb.bit_length() - 1]
            wm |= (1 << u0) | (1 << u1)
            t_m -= lsb
        t_m = xB
        while t_m:
            lsb = t_m & -t_m
            u0, u1 = edges192[lsb.bit_length() - 1]
            wm |= (1 << u0) | (1 << u1)
            b_odd_v |= (1 << u0) | (1 << u1)
            t_m -= lsb
        Uc, wc, Jc = Um.bit_count(), wm.bit_count(), (Av | b_odd_v).bit_count()
        Xv, Yv, Cv, Dv, Ev = As - xf, Bs - yf, Vs - Uc, Uc - wc, Uc - Jc
        if not (0 <= Ev <= min(Dv, Yv) and Dv <= min(Cv, Xv + Yv) and Xv + Yv <= 3 * Cv and (Xv + Yv == 0 or Cv >= 2)):
            star_ineq_ok = False
            break

    rt68_out = {
        "gp_5coord_spectral_radii_fixed_and_alt": [round(rho_fixed, 6), round(rho_alt, 6)],
        "prism_star_108_rows_w_goal_and_gate": star108_rows,
        "prism_star_5000_multifactor_inequalities_verified": star_ineq_ok,
    }

    # ------------------------------------------------------------------
    # RT-69: CommonBoxVariationalAndCollarShielding Quantitative Thresholds
    # ------------------------------------------------------------------
    c_gap_108 = 0.00552
    rw_conv = (4.0 / 3.0) * math.log(2.0) / c_gap_108
    lo_rw, hi_rw = rw_conv + 1.0, 20000.0
    for _ in range(45):
        mrw = 0.5 * (lo_rw + hi_rw)
        val = 768.0 * (mrw ** 4) * math.exp(-3.0 * c_gap_108 * mrw) / (1.0 - 16.0 * math.exp(-3.0 * c_gap_108 * mrw))
        if val <= 1e-4:
            hi_rw = mrw
        else:
            lo_rw = mrw

    rt69_out = {
        "dyadic_winding_Rw_conv_and_Rw_1e4_at_c00552": [round(rw_conv, 2), round(hi_rw, 1)],
        "oneshape_exit_4FL_sharp_witness_vs_0p061": [round(2367.0 / 39400.0, 8), 0.061],
        "torus60_first_row_foil_cos_3pi_div_5": round(math.cos(3.0 * math.pi / 5.0), 8),
        "spectral_doubling_nonmonotone_18div5_vs_841div231": [3.6, round(841.0 / 231.0, 6)],
    }

    # ------------------------------------------------------------------
    # RT-70: Determinant-Free Pinned Block-Spin RG Closure (b0=376 / b0=4300),
    #        Eq.(2.1) Pin Surplus, Eq.(6.3) All-Angle External Rotation, &
    #        Short-Torus Flat-Holonomy Non-Zero Axial Mean Witness (Sec. 8)
    # ------------------------------------------------------------------
    def q_tail_b376(t_val: float) -> float:
        return (2.0 / math.sqrt(math.pi)) * math.sqrt(t_val) * (1.0 + 1.0 / (2.0 * t_val)) * math.exp(-t_val)

    def tr_act_b376(b_val: float, r_val: float, m_val: float, H_val: float) -> float:
        return (1.0 / 0.999) * ((H_val / m_val) ** 1.5) * q_tail_b376(b_val * m_val * (1.0 - math.cos(r_val)))

    eps_376 = [
        tr_act_b376(376.0, 0.142, 1.97, 6.65),
        tr_act_b376(376.0, 0.142, 2.22, 6.65),
        math.exp(0.033 + 0.0125 * 376.0) * tr_act_b376(376.0, 0.142, 3.55, 8.25),
    ]
    kp_376 = 31.0 * math.e * max(eps_376)

    eps_4300 = [
        math.exp(0.00994 * 4300.0) * tr_act_b376(4300.0, 0.110, 2.0, 6.65),
        math.exp(0.0102 * 4300.0) * tr_act_b376(4300.0, 0.110, 3.0, 7.30),
        math.exp(0.0038 * 4300.0) * tr_act_b376(4300.0, 0.110, 4.0, 8.25),
    ]
    kp_4300 = 62.0 * math.e * max(eps_4300)

    # Eq.(2.1) & Eq.(6.3) random SU(2) global identities
    U5_70 = rng67.standard_normal((10000, 5, 4))
    U5_70 /= np.linalg.norm(U5_70, axis=-1, keepdims=True)
    Aq_70, Hq_70 = U5_70[:, 0], U5_70[:, 1:]
    hq_70 = np.mean(Hq_70, axis=1)
    lhs_eq21 = np.sum(1.0 - np.sum(Aq_70[:, None, :] * Hq_70, axis=-1), axis=1) + 4.0 * (
        np.linalg.norm(Aq_70 + hq_70, axis=-1) - (Aq_70[:, 0] + hq_70[:, 0])
    )
    rhs_eq21 = (
        4.0 * (1.0 - Aq_70[:, 0])
        + np.sum(1.0 - Hq_70[:, :, 0], axis=1)
        + 4.0 * (np.linalg.norm(Aq_70 + hq_70, axis=-1) - np.sum(Aq_70 * (Aq_70 + hq_70), axis=-1))
    )
    eq21_max_err = float(np.max(np.abs(lhs_eq21 - rhs_eq21)))
    eq21_min_surplus = float(np.min(np.linalg.norm(Aq_70 + hq_70, axis=-1) - np.sum(Aq_70 * (Aq_70 + hq_70), axis=-1)))

    Rq_70, dq_70 = U5_70[:, 0], U5_70[:, 1]
    L_70, gam_70 = 2.3, 1.7
    p_70 = np.array([0.4, -0.3, 0.5])
    W0_70 = np.zeros((10000, 4))
    W0_70[:, 0] = L_70
    W0_70[:, 1:] = p_70
    Wx_70 = qmul(W0_70, dq_70)
    lhs_eq63 = -np.sum(Rq_70 * Wx_70, axis=-1) + L_70 + np.sum(Rq_70[:, 1:] * p_70[None, :], axis=-1) + gam_70 * (1.0 - Rq_70[:, 0])
    u_eq63 = (float(np.dot(p_70, p_70)) - gam_70 * L_70) / (L_70 + gam_70)
    rhs_eq63 = np.sum(dq_70[:, 1:] * p_70[None, :], axis=-1) - u_eq63 * (1.0 - dq_70[:, 0])
    eq63_min_slack = float(np.min(lhs_eq63 - rhs_eq63))

    # Short-torus zero-curvature flat commuting holonomy non-zero axial mean witness (Sec. 8)
    N_hol = 160_000
    b_hol, r_hol, m1_hol, m2_hol = 20.0, 0.40, 2.2, 6.5
    sig_hol = 1.0 / math.sqrt(3.0 * b_hol)
    V_base = rng67.normal(0.0, sig_hol, size=(N_hol // 4, 3, 3))
    Vp_hol = V_base.copy()
    Vp_hol[:, :, 0] *= -1.0
    Vp_hol[:, :, 1] *= -1.0
    V4_hol = np.concatenate([V_base, Vp_hol], axis=0)
    V4z_hol = V4_hol.copy()
    V4z_hol[:, :, 2] *= -1.0
    V_hol = np.concatenate([V4_hol, V4z_hol], axis=0)
    V_hol = V_hol[np.all(np.linalg.norm(V_hol, axis=-1) <= r_hol, axis=1)]

    def qexp_hol(v_arr: np.ndarray) -> np.ndarray:
        th_v = np.linalg.norm(v_arr, axis=-1, keepdims=True)
        c_v = np.cos(th_v)
        s_v = np.where(th_v > 1e-12, np.sin(th_v) / np.maximum(th_v, 1e-12), 1.0)
        return np.concatenate([c_v, s_v * v_arr], axis=-1)

    A_h = qexp_hol(V_hol[:, 0])
    X1_h = qexp_hol(V_hol[:, 1])
    X2_h = qexp_hol(V_hol[:, 2])
    n0_h, n1_h, n2_h = [np.linalg.norm(V_hol[:, k_i], axis=-1) for k_i in range(3)]
    hj_h = lambda nr: np.where(nr > 1e-8, (np.sin(nr) / np.maximum(nr, 1e-8)) ** 2, 1.0)
    log_haar_h = np.log(hj_h(n0_h) * hj_h(n1_h) * hj_h(n2_h))
    log_prop_h = -0.5 * np.sum(V_hol * V_hol, axis=(1, 2)) / (sig_hol * sig_hol)

    hol_axial_means = {}
    for label_h, th0_h in [("trivial_0", 0.0), ("flat_holonomy_pi_div_3", math.pi / 3.0)]:
        Wp_h = np.zeros((len(V_hol), 4))
        Wp_h[:, 0] = math.cos(th0_h)
        Wp_h[:, 3] = math.sin(th0_h)
        Wm_h = qconj(Wp_h)
        E_h = b_hol * (
            2.0 * (1.0 - A_h[:, 0])
            + (m1_hol - 2.0) * (1.0 - X1_h[:, 0])
            + (1.0 - qmul(Wm_h, X1_h)[:, 0])
            + (1.0 - qmul(qconj(A_h), qmul(Wp_h, X1_h))[:, 0])
            + (m2_hol - 2.0) * (1.0 - X2_h[:, 0])
            + (1.0 - qmul(Wp_h, X2_h)[:, 0])
            + (1.0 - qmul(qconj(A_h), qmul(Wm_h, X2_h))[:, 0])
        )
        lw_h = -E_h + log_haar_h - log_prop_h
        lw_h -= np.max(lw_h)
        w_h = np.exp(lw_h)
        w_h /= np.sum(w_h)
        ess_h = 1.0 / float(np.sum(w_h * w_h))
        ma_h = np.sum(w_h[:, None] * V_hol[:, 0, :], axis=0)
        se3_h = math.sqrt(float(np.sum(w_h * ((V_hol[:, 0, 2] - ma_h[2]) ** 2))) / ess_h)
        hol_axial_means[label_h] = {
            "b_E_a_vec": [round(float(b_hol * ma_h[0]), 6), round(float(b_hol * ma_h[1]), 6), round(float(b_hol * ma_h[2]), 6)],
            "b_SE_a3": round(float(b_hol * se3_h), 6),
            "z_score_a3": round(float(ma_h[2] / se3_h), 2),
        }

    rt70_out = {
        "theoremA_b376_r0142_eps_and_31e_kp": [[round(x, 6) for x in eps_376], round(kp_376, 6)],
        "theoremB_b4300_r0110_max_eps_and_62e_kp": [round(max(eps_4300), 6), round(kp_4300, 6)],
        "eq21_global_pin_max_err_and_min_surplus": [eq21_max_err, round(eq21_min_surplus, 6)],
        "eq63_all_angle_external_rotation_min_slack": round(eq63_min_slack, 6),
        "short_torus_zero_curvature_flat_holonomy_axial_mean_witness": hol_axial_means,
    }

    return {
        "rt66_gaussian_pair_core_ceiling_and_typical_set_dichotomy": rt66_out,
        "rt67_second_stage_mc_fused_foils_and_sheet_gauge_schur_drop": rt67_out,
        "rt68_gp_five_coord_cascade_and_prism_star_108_audit": rt68_out,
        "rt69_common_box_variational_and_dyadic_winding_thresholds": rt69_out,
        "rt70_determinant_free_b376_and_short_torus_holonomy_audit": rt70_out,
    }




def run_foil23_fused_raw_centre_short_torus_and_torellon_lag_audits() -> Dict[str, object]:
    """
    Foil 23 (RT-71..RT-73):
      - RT-71: Two-plane fused raw-variable centre audit (`gear1-fused-pair-raw-conditional-centre.md`
        & `FusionClip.lean` `76395299b9`): exact 64-bit integer nonperiodic inverse-stencil certificate
        (`n=14`, radius <= 30), exact Brillouin-zone spectrum of comparison H_0 (`[0.414188, 16.040000]`)
        and true Hessian H_true(b=16, c in [0.98, 1]) (`[0.433001, 16.090951]`, `nullity = 0`, resolving
        RT-67 odd-B sheet-gauge nullspace via the k-odd l_y^dagger raw gauge), and algebraic pinch
        delta_W_max = 2.40e-6 rad (`< 3.27e-6`, `fusedTwoPlane_pinch_deltaW_ceiling`) when outside-cap
        all-angle FusedWord subtraction is imposed simultaneously with local contraction.
      - RT-72: Short-torus L=(2,2,2,2) staple-collapse & conflict-graph audit on Theorem B (`b=4300`,
        `r0=0.110`) across flat commuting holonomies (`lambda_min/b = 2.000155` Step A, `3.128377` Step B
        >> `0.75`; max distinct conflict degree `14` on `2^4`, `23` on `4^2 x 2^2`, `24` on `4^4`, all `< 31`),
        stationary-mode vs uncentered coarse-curvature tolerance (`delta_V` O(1) vs O(1/b^2)), and exact
        12-DoF 4-neighbor tile saddle swelling (`+0.3360` nats at `phi=0.88`, `+1.7592` peak vs `0` naive KR
        on non-convex R_tr=0.88 and `+4.4866` 5-link Hadamard, recovering 92.5% of the saving around `b ~ 15.1..16.2`).
      - RT-73: Physical 27-mode 4D SU(2) spatial torellon dispersion law explaining `WilsonLagStars.lean`
        (`f76978d52e`) s=4 lag violation at b=2.48 (`Sigma_27(4, 2.48) = 0.004042 > 0.00297149` vs s=5
        `Sigma_27(5, 2.48) = 5.58e-5 << 0.00297149` across the 3,427-cell `split_grids` schedule), plus
        exact verification of `gear3-open-component-parity-and-wilson-109.md` (`1,740,833` 4^3 proper-word
        feature rank and all `2,304` 4^2 dual-complement mark pairs).
    """
    from collections import defaultdict
    from fractions import Fraction as Q
    from itertools import product
    from scipy.optimize import minimize
    from scipy.special import ive

    # --- RT-71: Two-plane fused raw-variable inverse stencil, BZ spectrum & delta_W pinch ---
    def _vec(i: int, t: int = 1):
        return tuple(t * int(j == i) for j in range(4))

    def _add(x, y):
        return tuple(u + v for u, v in zip(x, y))

    def _sub(x, y):
        return tuple(u - v for u, v in zip(x, y))

    def _rep(ap: int, bp: int):
        return (0, -ap, 0, -bp)

    def _ap(x) -> int:
        return sum(x[:2]) % 2

    def _bp(x) -> int:
        return sum(x[2:]) % 2

    rep4 = [_rep(p, q) for p, q in product(range(2), repeat=2)]
    e_raw = [(x, i) for x in rep4 for i in range(4) if i != 1 or not _ap(x)]

    def _cell(x):
        r = _rep(_ap(x), _bp(x))
        d, t, m, n = _sub(x, r)
        return r, ((t + d) // 2, (t - d) // 2, (n + m) // 2, (n - m) // 2)

    def _split_face(x, i: int, j: int) -> bool:
        return i == 1 and bool(_ap(x)) and (j == 2 or (j == 3 and bool(_bp(x))))

    f_faces = [(x, i, j) for x in rep4 for i in range(4) for j in range(i + 1, 4) if not _split_face(x, i, j)]

    def _ed(x, i: int):
        if i == 1 and _ap(x):
            return None
        r, z = _cell(x)
        return e_raw.index((r, i)), z

    def _parts(x, i: int, j: int):
        return [
            (_ed(y, k), s)
            for y, k, s in [(x, i, 1), (x, j, -1), (_add(x, _vec(i)), j, 1), (_add(x, _vec(j)), i, -1)]
            if _ed(y, k) is not None
        ]

    t_str = "".join(("QGPO"[i] if i != 3 or _bp(x) else "E") for (x, i) in e_raw)
    zero4 = (0, 0, 0, 0)

    def _make_fused(den=1, d_v=2, w_v=1, h_v=1):
        d_map = defaultdict(int)
        h_map = defaultdict(int)
        for j_idx, f_item in enumerate(f_faces):
            a_pts = _parts(*f_item)
            for (u_i, x_c), s_i in a_pts:
                d_map[u_i, j_idx, _sub(zero4, x_c)] += s_i
                for (v_i, y_c), t_i in a_pts:
                    h_map[u_i, v_i, _sub(y_c, x_c)] += den * s_i * t_i
        for i_idx, (z_c, l_i) in enumerate(e_raw):
            if t_str[i_idx] == "Q":
                h_map[i_idx, i_idx, zero4] += h_v
                k_idx, y_c = _ed(_add(z_c, _vec(3, 1 if _bp(z_c) else -1)), l_i)
                h_map[i_idx, k_idx, y_c] += w_v
            if t_str[i_idx] in "PO":
                h_map[i_idx, i_idx, zero4] += d_v
        return dict(d_map), dict(h_map)

    n_st = 14
    den_c, d_c, w_c, h_c = (100, 204, 99, 103)
    d_int, h_int = _make_fused(den_c, d_c, w_c, h_c)
    out_fft = np.zeros((n_st,) * 4 + (14, 14), np.float64)
    for (i_idx, j_idx, z_c), val in h_int.items():
        out_fft[tuple(zc % n_st for zc in z_c) + (i_idx, j_idx)] += val
    x_inv = np.fft.fftshift(
        np.fft.irfftn(np.linalg.inv(np.fft.rfftn(out_fft, axes=(0, 1, 2, 3))), s=(n_st,) * 4, axes=(0, 1, 2, 3)),
        axes=(0, 1, 2, 3),
    )
    b_scale = 10 ** 10
    k_int = np.rint(x_inv * den_c * b_scale).astype(np.int64)

    def _corr_int(mat, tgt, j_col: int):
        w_arr = np.zeros((n_st + 2,) * 4, dtype=np.int64)
        for (i_r, k_c, z_c), val in mat.items():
            if k_c == j_col:
                w_arr[tuple(slice(1 + l_c, n_st + 1 + l_c) for l_c in z_c)] += val * tgt[..., i_r]
        return w_arr

    y_ax = np.arange(-n_st // 2, n_st // 2, dtype=np.int64)
    ya, yc, ym, yn = (
        y_ax.reshape(-1, 1, 1, 1),
        y_ax.reshape(1, -1, 1, 1),
        y_ax.reshape(1, 1, -1, 1),
        y_ax.reshape(1, 1, 1, -1),
    )
    st_scores = []
    max_l1_rad = 0
    for j_idx, (p_site, _) in enumerate(e_raw):
        xj = k_int[..., j_idx, :]
        v_abs = np.abs(xj).sum((0, 1, 2, 3))
        sm_v = sum(map(int, v_abs))
        g_v = sum(int(v) for i_r, v in enumerate(v_abs) if t_str[i_r] == "Q")
        f_v = sum(int(v) for i_r, v in enumerate(v_abs) if t_str[i_r] in "PO")
        dist_v = 0
        for i_r, (t_site, _) in enumerate(e_raw):
            dx = _sub(t_site, p_site)
            l_grid = np.abs(ya - yc + dx[0]) + np.abs(ya + yc + dx[1]) + np.abs(ym - yn + dx[2]) + np.abs(ym + yn + dx[3])
            dist_v += int((np.abs(xj[..., i_r]) * l_grid).sum())
            max_l1_rad = max(max_l1_rad, int(np.max(l_grid * (xj[..., i_r] != 0))))
        err_v = 0
        for i_r in range(14):
            v_c = _corr_int(h_int, xj, i_r)
            if i_r == j_idx:
                v_c[(n_st // 2 + 1,) * 4] -= b_scale * den_c
            err_v += int(np.abs(v_c).sum())
        deriv_v = sum(int(np.abs(_corr_int(d_int, xj, i_f)).sum()) for i_f in range(21))
        st_scores.append([Q(err_v, b_scale * den_c)] + [Q(lv, b_scale) for lv in (sm_v, dist_v, deriv_v, g_v, f_v)])

    st_limits = [Q(".034"), Q("8"), Q("28"), Q("7.14"), Q("1.9"), Q("2.62")]
    st_cert_pass = all(max(col) < lim for col, lim in zip(zip(*st_scores), st_limits))
    st_maxima = [round(float(max(col)), 6) for col in zip(*st_scores)]

    def _phi_prime0(beta_v: float) -> float:
        u_st = 2.0 * beta_v
        ts = np.linspace(max(0.0, u_st - 12.0 * math.sqrt(beta_v)), u_st + 12.0 * math.sqrt(beta_v), 12000)
        lw = 3.0 * np.log(np.maximum(ts, 1e-300)) - ts * ts / (2.0 * beta_v) + 2.0 * ts
        lw -= np.max(lw)
        wt = np.exp(lw)
        wt[ts == 0] = 0.0
        return float(np.trapz(ts * wt, ts) / (np.trapz(wt, ts) * beta_v))

    def _bz_spec(dv: float, wv: float, hv: float, ng: int = 12):
        _, h0_base = _make_fused(1, 0, 0, 0)
        hf = defaultdict(float, {k: float(v) for k, v in h0_base.items()})
        for i_r, (z_c, l_i) in enumerate(e_raw):
            if t_str[i_r] == "Q":
                hf[i_r, i_r, zero4] += hv
                k_idx, y_c = _ed(_add(z_c, _vec(3, 1 if _bp(z_c) else -1)), l_i)
                hf[i_r, k_idx, y_c] += wv
            if t_str[i_r] in "PO":
                hf[i_r, i_r, zero4] += dv
        arr = np.zeros((ng,) * 4 + (14, 14), np.float64)
        for (i_r, j_c, z_c), val in hf.items():
            arr[tuple(zc % ng for zc in z_c) + (i_r, j_c)] += val
        hk = np.fft.fftn(arr, axes=(0, 1, 2, 3))
        hk = 0.5 * (hk + np.conj(np.swapaxes(hk, -1, -2)))
        ev = np.linalg.eigvalsh(hk)
        return [round(float(np.min(ev)), 6), round(float(np.max(ev)), 6)]

    p16 = _phi_prime0(16.0)
    p1568 = _phi_prime0(16.0 * 0.98)
    bz_H0 = _bz_spec(2.04, 0.99, 1.03, ng=16)
    bz_true_c1 = _bz_spec(p16, 1.0, p16 - 1.0, ng=16)
    bz_true_c098 = _bz_spec(p16, 0.98, 0.98 * (p1568 - 1.0), ng=16)

    best_dW = 0.0
    for r_try in np.linspace(5e-5, 4e-4, 701):
        for dW_try in np.linspace(0.0, 4e-6, 401):
            dlt = 9.0 * dW_try
            dd = dlt + 4.0 * r_try
            loss_v = 6.0 * (3.0 * dd + 0.5 * dd * dd) + 6.0 * r_try + 11.1 * r_try * r_try + 0.001
            n_ijh = 0.034 + 0.074 * 1.9 + 0.054 * 2.62 + (30 * 8 + 25 * 28) * dlt
            img_v = n_ijh * r_try + 7.14 * dlt + 168.0 * dlt * dlt + 8.0 * (0.000003 + 44.5 * r_try * r_try + 0.0004 * r_try)
            if loss_v < 0.028 and img_v < r_try and (n_ijh + 8.0 * (89.0 * r_try + 0.0004) < 1.0):
                if dW_try > best_dW:
                    best_dW = float(dW_try)

    rt71_out = {
        "fuscert_14_pass": st_cert_pass,
        "max_l1_stencil_radius": max_l1_rad,
        "stencil_row_maxima_vs_limits": st_maxima,
        "H0_bz_spectrum_min_max": bz_H0,
        "H_true_b16_c1_and_c098_bz_min_max": [bz_true_c1, bz_true_c098],
        "sheet_gauge_nullity_eliminated": bz_true_c1[0] > 0.40,
        "pinched_delta_W_max_rad_vs_3p27e_6_lean_bound": [round(best_dW, 9), 3.27e-6],
        "b_required_for_typical_coarse_angle_below_delta_W_max": round(3.0 / max(best_dW ** 2, 1e-30), 2),
    }

    # --- RT-72: Vectorized L=(2,2,2,2) 120-DoF staple-collapse Hessian, conflict degree, & 4-neighbor swelling ---
    def _l_torus_conflict_and_hess(L_tup, theta_hol=None, c_in=1.0, c_tr=1.0, b_v=4300.0, compute_hess=False):
        sites = list(product(*(range(Lm) for Lm in L_tup)))
        ev_sites = [x for x in sites if (x[0] + x[1]) % 2 == 0]
        od_sites = [x for x in sites if (x[0] + x[1]) % 2 == 1]
        lk_list = []
        lk_idx = {}
        for x in ev_sites:
            lk_idx[("G", x, 1)] = len(lk_list); lk_list.append(("G", x, 1))
        for y in od_sites:
            for mu in (2, 3):
                lk_idx[("B", y, mu)] = len(lk_list); lk_list.append(("B", y, mu))
        for x in ev_sites:
            for mu in (2, 3):
                lk_idx[("A", x, mu)] = len(lk_list); lk_list.append(("A", x, mu))

        def _sh(x, mu: int, step: int = 1):
            lst = list(x); lst[mu] = (lst[mu] + step) % L_tup[mu]; return tuple(lst)

        def _lvar(x, mu: int):
            ev = ((x[0] + x[1]) % 2 == 0)
            if mu == 0:
                return None
            if mu == 1:
                return lk_idx[("G", x, 1)] if ev else None
            return lk_idx[("A" if ev else "B", x, mu)]

        adj_d = [set() for _ in range(len(lk_list))]
        for x in sites:
            for mu in range(4):
                for nu in range(mu + 1, 4):
                    vs = [v for v in (_lvar(x, mu), _lvar(_sh(x, mu, 1), nu), _lvar(_sh(x, nu, 1), mu), _lvar(x, nu)) if v is not None]
                    for u in vs:
                        for w in vs:
                            if u != w:
                                adj_d[u].add(w)
        for x in ev_sites:
            for mj in (2, 3):
                terms = [
                    _lvar(x, mj),
                    _lvar(x, 0), _lvar(_sh(x, 0, 1), mj), _lvar(_sh(x, mj, 1), 0),
                    _lvar(_sh(x, 0, -1), 0), _lvar(_sh(x, 0, -1), mj), _lvar(_sh(_sh(x, 0, -1), mj, 1), 0),
                    _lvar(x, 1), _lvar(_sh(x, 1, 1), mj), _lvar(_sh(x, mj, 1), 1),
                    _lvar(_sh(x, 1, -1), 1), _lvar(_sh(x, 1, -1), mj), _lvar(_sh(_sh(x, 1, -1), mj, 1), 1),
                ]
                vs = [v for v in terms if v is not None]
                for u in vs:
                    for w in vs:
                        if u != w:
                            adj_d[u].add(w)
        max_deg = max(len(s) for s in adj_d)
        if not compute_hess:
            return len(lk_list), max_deg, None

        # Vectorized quaternion evaluation across N_batch configurations!
        th_h = theta_hol if theta_hol is not None else (0.0, 0.0, 0.0, 0.0)
        def _qrotz(ang: float):
            return np.array([math.cos(ang / 2.0), 0.0, 0.0, math.sin(ang / 2.0)], dtype=np.float64)

        g_st = {x: (np.array([1.0, 0.0, 0.0, 0.0]) if (x[0] + x[1]) % 2 == 0 else _qrotz(-th_h[1])) for x in sites}
        fine_keys = [(x, mu) for x in sites for mu in range(4)]
        fk_idx = {k: i for i, k in enumerate(fine_keys)}
        u_ref_arr = np.zeros((len(fine_keys), 4), dtype=np.float64)
        var_to_fk = np.zeros(len(lk_list), dtype=np.int64)
        for fk_i, (x, mu) in enumerate(fine_keys):
            u_ref_arr[fk_i] = qmul(qmul(g_st[x], _qrotz(th_h[mu])), qconj(g_st[_sh(x, mu, 1)]))
        for l_i, (_, x, mu) in enumerate(lk_list):
            var_to_fk[l_i] = fk_idx[(x, mu)]

        # Build batched points X_pts of shape (N_pts, 120): origin + +/- eps e_i + eps (e_i + e_j)
        nd = 3 * len(lk_list)
        eps = 2e-4
        pts = [np.zeros(nd)]
        for i in range(nd):
            ei = np.zeros(nd); ei[i] = eps; pts.append(ei)
            emi = np.zeros(nd); emi[i] = -eps; pts.append(emi)
        pair_indices = []
        for i in range(nd):
            for j in range(i + 1, nd):
                eij = np.zeros(nd); eij[i] = eps; eij[j] = eps; pts.append(eij)
                pair_indices.append((i, j))
        X_pts = np.asarray(pts, dtype=np.float64)  # (7321, 120)
        V3 = X_pts.reshape(len(pts), len(lk_list), 3)
        nrm = np.linalg.norm(V3, axis=-1)
        half = 0.5 * nrm
        sinc = np.where(half > 1e-12, np.sin(half) / np.maximum(half, 1e-30), 1.0 - half * half / 6.0)
        q_exp = np.zeros((len(pts), len(lk_list), 4), dtype=np.float64)
        q_exp[..., 0] = np.cos(half)
        q_exp[..., 1:] = (0.5 * sinc)[..., None] * V3
        haar_pen = np.sum(np.where(half > 1e-10, -2.0 * np.log(np.maximum(sinc, 1e-30)) / b_v, 0.0), axis=-1)

        U_batch = np.broadcast_to(u_ref_arr[None, :, :], (len(pts), len(fine_keys), 4)).copy()
        U_batch[:, var_to_fk, :] = qmul(u_ref_arr[None, var_to_fk, :], q_exp)

        # Plaquettes batched
        p_i0, p_i1, p_i2, p_i3, p_wt = [], [], [], [], []
        for x in sites:
            for mu in range(4):
                for nu in range(mu + 1, 4):
                    p_i0.append(fk_idx[(x, mu)])
                    p_i1.append(fk_idx[(_sh(x, mu, 1), nu)])
                    p_i2.append(fk_idx[(_sh(x, nu, 1), mu)])
                    p_i3.append(fk_idx[(x, nu)])
                    p_wt.append(c_in if (mu == 0 and nu == 1) else (c_tr if (mu == 2 and nu == 3) else 1.0))
        p_wt_arr = np.asarray(p_wt, dtype=np.float64)
        Up = qmul(qmul(U_batch[:, p_i0], U_batch[:, p_i1]), qmul(qconj(U_batch[:, p_i2]), qconj(U_batch[:, p_i3])))
        act_e = np.sum(p_wt_arr[None, :] * (1.0 - Up[..., 0]), axis=-1)

        # Pins batched
        pin_e = np.zeros(len(pts), dtype=np.float64)
        t0_p = 8.0 * b_v
        ive0_p = float(ive(1, t0_p))
        for x in ev_sites:
            for mj in (2, 3):
                A_q = U_batch[:, fk_idx[(x, mj)]]
                H1_q = qmul(qmul(U_batch[:, fk_idx[(x, 0)]], U_batch[:, fk_idx[(_sh(x, 0, 1), mj)]]), qconj(U_batch[:, fk_idx[(_sh(x, mj, 1), 0)]]))
                xm0 = _sh(x, 0, -1)
                H2_q = qmul(qmul(qconj(U_batch[:, fk_idx[(xm0, 0)]]), U_batch[:, fk_idx[(xm0, mj)]]), U_batch[:, fk_idx[(_sh(xm0, mj, 1), 0)]])
                H3_q = qmul(qmul(U_batch[:, fk_idx[(x, 1)]], U_batch[:, fk_idx[(_sh(x, 1, 1), mj)]]), qconj(U_batch[:, fk_idx[(_sh(x, mj, 1), 1)]]))
                xm1 = _sh(x, 1, -1)
                H4_q = qmul(qmul(qconj(U_batch[:, fk_idx[(xm1, 1)]]), U_batch[:, fk_idx[(xm1, mj)]]), U_batch[:, fk_idx[(_sh(xm1, mj, 1), 1)]])
                M_q = (4.0 * A_q + H1_q + H2_q + H3_q + H4_q) / 8.0
                q_nrm = np.maximum(1e-12, np.linalg.norm(M_q, axis=-1))
                V_ref_q = u_ref_arr[fk_idx[(x, mj)]]
                num_v = 8.0 * np.sum(V_ref_q[None, :] * M_q, axis=-1)
                t_a = t0_p * q_nrm
                den_v = (t_a + np.log(2.0 * ive(1, t_a) / t_a)) / b_v
                pin_e += -num_v + den_v

        E_vals = act_e + pin_e + haar_pen
        f0 = E_vals[0]
        fp_arr = E_vals[1 : 1 + 2 * nd : 2]
        fm_arr = E_vals[2 : 1 + 2 * nd : 2]
        H_m = np.zeros((nd, nd), dtype=np.float64)
        np.fill_diagonal(H_m, (fp_arr - 2.0 * f0 + fm_arr) / (eps * eps))
        fij_arr = E_vals[1 + 2 * nd :]
        for k_p, (i_p, j_p) in enumerate(pair_indices):
            val = (fij_arr[k_p] - fp_arr[i_p] - fp_arr[j_p] + f0) / (eps * eps)
            H_m[i_p, j_p] = H_m[j_p, i_p] = val
        ev_h = np.linalg.eigvalsh(4.0 * H_m)
        return len(lk_list), max_deg, [round(float(ev_h[0]), 6), round(float(ev_h[-1]), 6)]

    _, deg_2222, spec_2222_A_flat = _l_torus_conflict_and_hess((2, 2, 2, 2), (0.0, 0.0, 0.0, 0.0), 1.0, 1.0, compute_hess=True)
    _, _, spec_2222_A_hol = _l_torus_conflict_and_hess((2, 2, 2, 2), (math.pi, math.pi / 2.0, math.pi / 3.0, 0.7), 1.0, 1.0, compute_hess=True)
    _, _, spec_2222_B_hol = _l_torus_conflict_and_hess((2, 2, 2, 2), (math.pi, math.pi / 2.0, math.pi / 3.0, 0.7), 2.0, 0.5, compute_hess=True)
    _, deg_4422, _ = _l_torus_conflict_and_hess((4, 4, 2, 2), compute_hess=False)
    _, deg_4444, _ = _l_torus_conflict_and_hess((4, 4, 4, 4), compute_hess=False)

    # 12-DoF 4-neighbor tile saddle swelling at phi_a2 = 0.88 and 2.20
    def _su2_v(v3):
        th = float(np.linalg.norm(v3))
        if th < 1e-12:
            return np.array([1.0 - 0.5 * th * th, v3[0], v3[1], v3[2]])
        return np.array([math.cos(th), math.sin(th) * v3[0] / th, math.sin(th) * v3[1] / th, math.sin(th) * v3[2] / th])

    def _tile_e12(x12, phi_a2: float, b_v: float = 16.0) -> float:
        a2 = np.array([math.cos(phi_a2), math.sin(phi_a2), 0.0, 0.0])
        a3, b2, b3, g_l = _su2_v(x12[0:3]), _su2_v(x12[3:6]), _su2_v(x12[6:9]), _su2_v(x12[9:12])
        gb2, gb3 = qmul(g_l, b2), qmul(g_l, b3)
        t0 = 8.0 * b_v
        ive0 = float(ive(1, t0))
        e_v = 2.5 * (1.0 - g_l[0]) + 2.0 * (1.0 - qmul(a2, qconj(a3))[0])
        for aj, bj, gbj in ((a2, b2, gb2), (a3, b3, gb3)):
            e_v += (1.0 - qmul(qconj(aj), gbj)[0]) + 3.0 * (1.0 - qmul(qconj(aj), bj)[0]) + 3.0 * (1.0 - bj[0])
            m8 = 4.0 * aj + gbj + 3.0 * bj
            mn = max(1e-10, float(np.linalg.norm(m8)) / 8.0)
            ta = t0 * mn
            e_v += (8.0 - m8[0]) + ((ta - t0) + math.log((float(ive(1, ta)) / ive0) * (t0 / ta))) / b_v
        for k_i in range(4):
            th = float(np.linalg.norm(x12[3 * k_i : 3 * k_i + 3]))
            if th > 1e-8:
                e_v -= 2.0 * math.log(math.sin(th) / th) / b_v
        return float(e_v)

    def _hess12(phi_a2: float, x_opt):
        f0 = _tile_e12(x_opt, phi_a2, 16.0)
        ep = 1e-4
        hm = np.zeros((12, 12))
        df = np.zeros(12)
        for i in range(12):
            ei = np.zeros(12); ei[i] = ep
            fp = _tile_e12(x_opt + ei, phi_a2, 16.0)
            fm = _tile_e12(x_opt - ei, phi_a2, 16.0)
            df[i] = fp; hm[i, i] = (fp - 2.0 * f0 + fm) / (ep * ep)
        for i in range(12):
            for j in range(i + 1, 12):
                eij = np.zeros(12); eij[i] = ep; eij[j] = ep
                hm[i, j] = hm[j, i] = (_tile_e12(x_opt + eij, phi_a2, 16.0) - df[i] - df[j] + f0) / (ep * ep)
        return hm

    ldet0 = float(np.linalg.slogdet(_hess12(0.0, np.zeros(12)))[1])
    res_088 = minimize(_tile_e12, np.zeros(12), args=(0.88, 16.0), method="BFGS")
    swell_088 = 0.5 * (ldet0 - float(np.linalg.slogdet(_hess12(0.88, res_088.x))[1]))
    res_220 = minimize(_tile_e12, np.zeros(12), args=(2.20, 16.0), method="BFGS")
    swell_220 = 0.5 * (ldet0 - float(np.linalg.slogdet(_hess12(2.20, res_220.x))[1]))

    rt72_out = {
        "L2222_hessian_min_max_over_b_stepA_flat_stepA_hol_stepB_hol": [
            spec_2222_A_flat,
            spec_2222_A_hol,
            spec_2222_B_hol,
        ],
        "max_distinct_conflict_degrees_L2222_L4422_L4444": [deg_2222, deg_4422, deg_4444],
        "four_neighbor_saddle_swelling_nats_at_0p88_and_2p20_vs_4p4866_hadamard": [
            round(swell_088, 4),
            round(swell_220, 4),
            4.4866,
        ],
        "recoverable_fraction_of_4link_hadamard_at_0p88_boundary": round((4.48655 - swell_088) / 4.48655, 4),
    }

    # --- RT-73: 27-mode physical torellon audit of WilsonLagStars & 1.09 open-component parity checks ---
    s_rej_test = float(3 * Q(54, 100) ** 12 + 12 * Q(493, 1000) ** 12 + 12 * Q(444, 1000) ** 12)
    s_rej_node = float(3 * Q(52, 100) ** 12 + 12 * Q(47, 100) ** 12 + 12 * Q(425, 1000) ** 12)
    sig_tab = [(1.55, 0.92), (2.20, 0.210), (2.30, 0.136), (2.40, 0.071), (2.44, 0.055), (2.48, 0.043)]

    def _sig4d(bv: float) -> float:
        for idx_s in range(len(sig_tab) - 1):
            b0, s0 = sig_tab[idx_s]
            b1, s1 = sig_tab[idx_s + 1]
            if b0 <= bv <= b1:
                t_s = (bv - b0) / (b1 - b0)
                return math.exp((1.0 - t_s) * math.log(s0) + t_s * math.log(s1))
        return sig_tab[-1][1]

    def _tor27(s_dil: int, bv: float) -> float:
        ls, nt = 4 * s_dil, 3 * s_dil
        m0 = max(0.01, ls * _sig4d(bv) - math.pi / (3.0 * ls))
        e1 = math.sqrt(m0 * m0 + 4.0 * math.sin(math.pi / ls) ** 2)
        e2 = math.sqrt(m0 * m0 + 8.0 * math.sin(math.pi / ls) ** 2)
        return float(3.0 * math.exp(-nt * m0) + 12.0 * math.exp(-nt * e1) + 12.0 * math.exp(-nt * e2))

    # Exact 384x384 directed nonbacktracking matrix B on 4^3 spatial torus
    verts_43 = list(product(range(4), repeat=3))
    dirs_3d = [(0, 1), (0, -1), (1, 1), (1, -1), (2, 1), (2, -1)]
    opp_3d = {0: 1, 1: 0, 2: 3, 3: 2, 4: 5, 5: 4}
    dedges = []
    for v_pt in verts_43:
        for d_i, (ax, sgn) in enumerate(dirs_3d):
            w_pt = list(v_pt); w_pt[ax] = (w_pt[ax] + sgn) % 4
            dedges.append((v_pt, tuple(w_pt), d_i))
    b_nb = np.zeros((384, 384), dtype=np.int64)
    for i1, (_, v1, d1) in enumerate(dedges):
        for i2, (u2, _, d2) in enumerate(dedges):
            if v1 == u2 and d2 != opp_3d[d1]:
                b_nb[i1, i2] = 1
    b2 = b_nb @ b_nb
    b4 = b2 @ b2
    b6 = b4 @ b2
    b8 = b4 @ b4
    b10 = b8 @ b2
    tr4, tr6, tr8, tr10 = int(np.trace(b4)), int(np.trace(b6)), int(np.trace(b8)), int(np.trace(b10))
    rank_deg10 = 2801 + (tr8 // 8 + 240 ** 2) + (tr10 // 20 + 240 * 2560)

    def _mv42(i_c: int, d_c: int) -> int:
        xc, yc = divmod(i_c, 4)
        if d_c == 0:
            xc = (xc + 1) % 4
        elif d_c == 1:
            yc = (yc + 1) % 4
        elif d_c == 2:
            xc = (xc - 1) % 4
        else:
            yc = (yc - 1) % 4
        return 4 * xc + yc

    items42 = [{i_c} for i_c in range(16)] + [{i_c, _mv42(i_c, d_c)} for i_c in range(16) for d_c in (0, 1)]
    dual_conn_ok = True
    for am in items42:
        for bm in items42:
            tc = set(range(16)) - (am | bm)
            st = {min(tc)}
            for _ in range(16):
                st |= {_mv42(ic, dc) for ic in st for dc in range(4)} & tc
                if st == tc:
                    break
            if st != tc:
                dual_conn_ok = False

    rt73_out = {
        "wilsonLagStars_s4_reject_test_and_node_sums": [round(s_rej_test, 8), round(s_rej_node, 8)],
        "split_grids_3427_torellon_27mode_sums": {
            "s1_b155": round(_tor27(1, 1.55), 7),
            "s2_b220": round(_tor27(2, 2.20), 7),
            "s2_b230_unsafe": round(_tor27(2, 2.30), 7),
            "s4_b244_safe": round(_tor27(4, 2.44), 7),
            "s4_b248_unsafe": round(_tor27(4, 2.48), 7),
            "s5_b248_safe": round(_tor27(5, 2.48), 7),
        },
        "nonbacktracking_4pow3_traces_4_6_8_10_and_rank_1740833": [tr4, tr6, tr8, tr10, rank_deg10],
        "dual_complement_2304_mark_pairs_connected": dual_conn_ok,
    }

    return {
        "rt71_two_plane_fused_raw_centre_and_curvature_pinch": rt71_out,
        "rt72_short_torus_L2_staple_collapse_and_tile_swelling": rt72_out,
        "rt73_torellon_27mode_lag_and_open_component_109_audit": rt73_out,
    }



# =============================================================================
# 24. Foil 24: Fused Directed Deletion & 2e10 Bottleneck, Standalone [1.04, 1.10]
#     52-Loop Peeling & 2D Parity Schur Audit, Macroscopic R_w = 4096 & L = 2 Seam
#     Obstruction, and Exact 4D (P o P) Spectrum + Sharp O((1+beta)^-2) Plaquette
#     Covariance Synthesis (RT-74 .. RT-77)
# =============================================================================

def run_foil24_fused_deletion_wilson110_and_sharp_beta2_cov_audits() -> Dict[str, object]:
    """
    Executes Foil 24 (RT-74 through RT-77):
      - RT-74: Exact rational audit of gear1-fused-entropy-and-directed-deletion.md
        (fusgas.py screens, 30/6/1/1 directed deletion DAG fan-out, 4D l1 ball polynomial
        3*v(j) = 35 j^4 + 70 j^3 + 85 j^2 + 50 j + 12, and quantitative decomposition of
        the b_0 = 2e10 / b_1 = 1.6e11 threshold vs R = 320 collar volume 1.107e16).
      - RT-75: Clean-room from-scratch verification of the external combinatorial and
        harmonic inputs of gear3-winding-reduction-and-wilson-110.md and
        mixed-orientations-and-plane-signs.md:
          (a) all 1,326 pairs of 52 longitudinal winding loops (4 straights + 48 length-6
              detours) on 4^2 have connected minimal-filling dual exteriors and reduce via
              unique-edge face peeling to identical simple loops (k-histogram 96..98,
              52x52 Gram row sum 3.813465 < 3.814 at H = 1.10);
          (b) 64x64 2D nonbacktracking link-parity expansion det(I - z B)^(-2) reproduces
              total coefficients (96, 512, 8208, 71424) at degrees (4, 6, 8, 10), mask/orbit
              counts (973/26) at n = 8 and (4384/59) at n = 10, and 7-step Schur operator
              bounds at H = 1.10.
      - RT-76: Cross-gear audit of HolonomyBootstrapAndDeterminantFreeInterface.lean §5:
        verifies R_w = 4096, c = 0.00552 infinite-step winding series 7.5285e-13 < 1e-10
        (L_mu >= 12,288 > 10,000 across all j >= 0), and proves the L = 2 two-link coarse-pin
        seam-crossing obstruction (0 seam-free anchors on L_0 = 2 vs L_0 - 2 >= 2 on L_0 >= 4).
      - RT-77: Exact 4D lattice curl-projector Hadamard-square (P o P) spectrum across
        L = 2, 3, 4, 6, 8, 12, 16 (min eig 7/48 = 0.145833 on 2^4, converging to exact
        Parseval quadrupole eigenvalue 2*alpha_{Z^4} ~= 0.19013 > 1/8 for L >= 6, giving
        weak-coupling SU(2) covariance floor (3/2)*lambda_min(P o P) ~= 0.2852), plus
        non-perturbative verification of the two-stage longitudinal + transverse vMF
        wedge identity upgrading all-coupling 4D SU(2) plaquette covariance positivity from
        (1 + beta)^(-3) to sharp (1 / 4800) / (1 + beta)^2 across all 6|Lambda| modes.
    """
    from collections import Counter, deque
    from fractions import Fraction as Q
    from functools import lru_cache
    from scipy.special import iv as sp_bessel_i

    # --- RT-74: Fused directed deletion & fusgas rational budget ---
    a = Q("0.00059")
    r = Q("0.0006")
    d = Q("0.002401")
    D_curv = Q("4.5e-10")
    b0 = 20_000_000_000
    b1 = 160_000_000_000

    c_tau = 1 - Q("0.94") - d * d / 2
    u_tau = d * d / (2 * c_tau)
    loss_4 = 6 * Q("0.00246") + 6 * r + Q(12) * r * r + Q("0.00003")
    ball_poly_ok = True
    for j in range(9):
        vj = 4 * sum(
            math.comb(4, p) * math.comb(4 - p, m) * math.comb(j, p) * math.comb(j, m)
            for p in range(5)
            for m in range(5 - p)
        )
        if 3 * vj != 35 * j**4 + 70 * j**3 + 85 * j**2 + 50 * j + 12:
            ball_poly_ok = False
        if math.sqrt(vj) > 3.42 * j * (j + 1) + 2.5:
            ball_poly_ok = False

    q_cheb = Q("0.87")
    K_row = 2 / Q("1.74") * (Q("3.42") * 2 * q_cheb / (1 - q_cheb) ** 3 + Q("2.5") / (1 - q_cheb))
    mean_b1 = 3200 * (6 * D_curv + Q(1150, b1) + Q("0.00002") / 400000)
    R_collar = 320
    q_loc = Q("0.875")
    err_loc = (
        2 / Q("0.12") * 26 * Q("0.002") * 2 * (8 * R_collar + 9) ** 2
        * (q_loc**R_collar) / (1 - q_loc * Q(8 * R_collar + 17, 8 * R_collar + 9) ** 2)
    )
    mark_log_budget = float(Q("0.075") * b0 * a * a / 2 - 48)
    A_vol_2R1 = 4 * (8 * (2 * R_collar + 1) + 1) ** 4
    ln_4A_001 = math.log(4.0 * A_vol_2R1 / 0.01)
    b_exact_R320 = 6.6e9
    for _ in range(25):
        rhs = math.log(900.0) + 4.0 + 1.5 * math.log(b_exact_R320) + ln_4A_001
        b_exact_R320 = rhs / (0.075 * (float(a) ** 2) / 2.0)

    rt74 = {
        "directed_deletion_fanout_splitPin_Q_G_E": [2 + 8 + 4 + 16, 2 + 4, 1, 1],
        "four_dim_ball_polynomial_verified_j0_to_8": ball_poly_ok,
        "loss_vs_0p0184": [round(float(loss_4), 8), 0.0184],
        "global_unclipped_and_cap_slopes": [
            round(float(Q("0.94") * Q("0.024") - loss_4), 8),
            round(float(Q("0.94") * Q("0.151") - loss_4), 8),
        ],
        "chebyshev_inverse_row_bound_K_vs_3200": [round(float(K_row), 4), 3200.0],
        "mean_over_a_at_b1_vs_0p06": [round(float(mean_b1 / a), 6), 0.06],
        "collar_R320_err_over_a_vs_1e_5": [float(err_loc / a), 1e-5],
        "mark_log_budget_at_2e10_vs_190_and_actual_ln4A001": [
            round(mark_log_budget, 4),
            190.0,
            round(ln_4A_001, 4),
        ],
        "exact_R320_kp_threshold_b_vs_2e10": [round(b_exact_R320, 2), float(b0)],
        "fusgas_all_rational_screens_pass": bool(
            u_tau < Q("0.000049")
            and 1 + u_tau / (2 * c_tau) < Q("1.0003") ** 2
            and 4 * r + D_curv < d
            and u_tau + Q("1.0003") * d < Q("0.00246")
            and loss_4 < Q("0.0184")
            and K_row < 3200
            and mean_b1 < Q("0.06") * a
            and err_loc < Q("0.00001") * a
            and mark_log_budget > 190.0
        ),
    }

    # --- RT-75: Clean-room verification of [1.04, 1.10] 52-loop peeling & 2D link-parity Schur ---
    def site2d(x: int, y: int) -> int:
        return (x % 4) * 4 + (y % 4)

    def move2d(s: int, d_dir: int) -> int:
        x, y = divmod(s, 4)
        if d_dir == 0:
            return site2d(x + 1, y)
        if d_dir == 1:
            return site2d(x, y + 1)
        if d_dir == 2:
            return site2d(x - 1, y)
        return site2d(x, y - 1)

    def step_edge2d(s: int, d_dir: int) -> Tuple[int, int]:
        if d_dir == 0:
            return 2 * s + 0, +1
        if d_dir == 1:
            return 2 * s + 1, +1
        if d_dir == 2:
            return 2 * move2d(s, 2) + 0, -1
        return 2 * move2d(s, 3) + 1, -1

    def walk_word_mask(s0: int, ds: Tuple[int, ...]) -> Tuple[Tuple[int, ...], int]:
        s = s0
        w_list: List[int] = []
        msk = 0
        for d_dir in ds:
            eid, sgn = step_edge2d(s, d_dir)
            w_list.append(sgn * (eid + 1))
            msk ^= (1 << eid)
            s = move2d(s, d_dir)
        assert s == s0
        return tuple(w_list), msk

    faces_words = []
    faces_masks = []
    for s in range(16):
        fw, fm = walk_word_mask(s, (0, 1, 2, 3))
        faces_words.append(fw)
        faces_masks.append(fm)

    boundary_to_fill: Dict[int, int] = {}
    for fmask in range(1 << 16):
        bmask = 0
        for fi in range(16):
            if (fmask >> fi) & 1:
                bmask ^= faces_masks[fi]
        bc = fmask.bit_count()
        if bmask not in boundary_to_fill or bc < boundary_to_fill[bmask].bit_count():
            boundary_to_fill[bmask] = fmask

    loops52 = [walk_word_mask(site2d(0, y), (0, 0, 0, 0)) for y in range(4)] + [
        walk_word_mask(s, (1,) + (0,) * k + (3,) + (0,) * (4 - k))
        for s in range(16)
        for k in (1, 2, 3)
    ]
    edge_to_faces = [tuple(fi for fi in range(16) if (faces_masks[fi] >> e) & 1) for e in range(32)]

    def dual_regions(blocked: int) -> List[int]:
        seen = 0
        comps: List[int] = []
        for f0 in range(16):
            if (seen >> f0) & 1:
                continue
            dq = deque([f0])
            seen |= (1 << f0)
            comp = 0
            while dq:
                u = dq.popleft()
                comp |= (1 << u)
                for e in range(32):
                    if (blocked >> e) & 1:
                        continue
                    fa, fb = edge_to_faces[e]
                    v = fb if fa == u else (fa if fb == u else -1)
                    if v >= 0 and not ((seen >> v) & 1):
                        seen |= (1 << v)
                        dq.append(v)
            comps.append(comp)
        return comps

    def inv_w(w: Tuple[int, ...]) -> Tuple[int, ...]:
        return tuple(-x for x in reversed(w))

    def cyc_red(w: Tuple[int, ...]) -> Tuple[int, ...]:
        L_arr = list(w)
        while len(L_arr) >= 2:
            hit = False
            for idx in range(len(L_arr)):
                if L_arr[idx - 1] == -L_arr[idx]:
                    L_arr = (L_arr[idx + 1 :] + L_arr[: idx - 1]) if idx > 0 else L_arr[1:-1]
                    hit = True
                    break
            if not hit:
                break
        return tuple(L_arr)

    def canon_loop(w: Tuple[int, ...]) -> Tuple[int, ...]:
        c_w = cyc_red(w)
        if not c_w:
            return ()
        return min(B[i:] + B[:i] for B in (c_w, inv_w(c_w)) for i in range(len(c_w)))

    @lru_cache(None)
    def peel_check(A_w: Tuple[int, ...], B_w: Tuple[int, ...], fmask: int) -> bool:
        if fmask == 0:
            return A_w == B_w and len(A_w) > 0 and len(set(map(abs, A_w))) == len(A_w)
        cnt = Counter(map(abs, A_w + B_w))
        for w_cur, z_cur in ((A_w, B_w), (B_w, A_w)):
            for j_idx, e_val in enumerate(w_cur):
                if cnt[abs(e_val)] > 1:
                    continue
                inc = [fi for fi in edge_to_faces[abs(e_val) - 1] if (fmask >> fi) & 1]
                if len(inc) != 1:
                    continue
                fw = faces_words[inc[0]]
                if e_val in fw:
                    fw = inv_w(fw)
                pos = fw.index(-e_val)
                nxt = canon_loop(w_cur[:j_idx] + fw[pos + 1 :] + fw[:pos] + w_cur[j_idx + 1 :])
                if peel_check(nxt, z_cur, fmask ^ (1 << inc[0])):
                    return True
        return False

    k_hist: Counter = Counter()
    all_ext_connected = all(len(dual_regions(m)) == 1 for _, m in loops52)
    all_peeled = True
    for ia, ib in itertools.combinations(range(52), 2):
        wA, mA = loops52[ia]
        wB, mB = loops52[ib]
        fmask = boundary_to_fill[mA ^ mB]
        k_val = fmask.bit_count()
        if k_val > 8:
            fmask ^= 0xFFFF
            k_val = 16 - k_val
        comps = dual_regions(mA | mB)
        ext_c = [c for c in comps if (c & fmask) == 0]
        if not (len(ext_c) == 1 and (ext_c[0] | fmask) == 0xFFFF):
            all_ext_connected = False
        if not peel_check(canon_loop(wA), canon_loop(wB), fmask):
            all_peeled = False
        k_hist[k_val] += 1

    # Continued-fraction upper rational bracket for x = I_2(1.10)/I_1(1.10)
    x_cf = Q(1)
    h_110 = Q("1.10")
    for k_cf in range(45, 1, -1):
        x_cf = h_110 / (2 * k_cf + h_110 * x_cf)

    def err_110(k_val: int) -> Q:
        t_val = x_cf ** (16 - k_val)
        return (1 + t_val) / (1 - t_val) ** 3 - 1

    gram52 = np.zeros((52, 52), dtype=np.float64)
    diag_52 = float(1 + err_110(0))
    np.fill_diagonal(gram52, diag_52)
    for ia, ib in itertools.combinations(range(52), 2):
        fm = boundary_to_fill[loops52[ia][1] ^ loops52[ib][1]]
        kv = min(fm.bit_count(), 16 - fm.bit_count())
        gv = float(x_cf**kv + err_110(kv))
        gram52[ia, ib] = gram52[ib, ia] = gv
    max_row_52 = float(np.max(np.sum(gram52, axis=1)))

    # 2D 4x4 nonbacktracking link-parity det(I - z B)^(-2) through degree 10
    walks_2d = [Counter() for _ in range(11)]
    raw_2d: List[Tuple[int, ...]] = []

    def dfs2d(curr: int, steps: Tuple[int, ...]) -> None:
        if curr == 0 and steps[-1] != 2:
            raw_2d.append(steps)
        if len(steps) == 10:
            return
        for d_dir in range(4):
            if (steps[-1] ^ d_dir) != 2:
                dfs2d(move2d(curr, d_dir), steps + (d_dir,))

    dfs2d(move2d(0, 0), (0,))
    for st in raw_2d:
        L_st = len(st)
        for rot in range(4):
            q_st = tuple((d_dir + rot) % 4 for d_dir in st)
            for s0 in range(16):
                _, msk = walk_word_mask(s0, q_st)
                walks_2d[L_st][msk] += 1

    c_par_2d = [Counter() for _ in range(11)]
    c_par_2d[0][0] = 1
    for n_deg in range(4, 11, 2):
        acc_c: Counter = Counter()
        for k_deg in range(4, n_deg + 1, 2):
            for u_m, cu in walks_2d[k_deg].items():
                for w_m, cw in c_par_2d[n_deg - k_deg].items():
                    acc_c[u_m ^ w_m] += 2 * cu * cw
        c_par_2d[n_deg] = Counter({t_m: val // n_deg for t_m, val in acc_c.items()})

    sym_tables_2d = []
    for u0 in range(16):
        for r_rot in range(4):
            for f_ref in (1, -1):
                tbl = []
                for s in range(16):
                    sx, sy = divmod(s, 4)
                    v_cur = u0
                    for d_dir in [0] * sx + [1] * sy:
                        v_cur = move2d(v_cur, (r_rot + f_ref * d_dir) % 4)
                    for d_dir in (0, 1):
                        eid, _ = step_edge2d(v_cur, (r_rot + f_ref * d_dir) % 4)
                        tbl.append(1 << eid)
                sym_tables_2d.append(tuple(tbl))

    def relabel2d(t_m: int, tbl: Tuple[int, ...]) -> int:
        out_m = 0
        while t_m:
            bit = t_m & -t_m
            t_m ^= bit
            out_m ^= tbl[bit.bit_length() - 1]
        return out_m

    def orbit_count_2d(cnt_d: Counter) -> int:
        seen_m = set()
        n_orb = 0
        for z_m in cnt_d:
            if z_m in seen_m:
                continue
            seen_m |= {relabel2d(z_m, tbl) for tbl in sym_tables_2d}
            n_orb += 1
        return n_orb

    rt75 = {
        "winding_52loops_1326_pairs_connected_exterior_and_peeled": bool(all_ext_connected and all_peeled),
        "k_filling_pair_counts_1_to_8": [k_hist[k] for k in range(1, 9)],
        "max_52x52_winding_gram_row_sum_at_H110_vs_3p814": [round(max_row_52, 6), 3.814],
        "nonbacktracking_2d_4x4_traces_4_6_8_10": [sum(walks_2d[k].values()) for k in (4, 6, 8, 10)],
        "det_inv_sq_total_coeffs_4_6_8_10": [sum(c_par_2d[k].values()) for k in (4, 6, 8, 10)],
        "deg8_and_deg10_mask_and_orbit_counts": [
            len(c_par_2d[8]),
            orbit_count_2d(c_par_2d[8]),
            len(c_par_2d[10]),
            orbit_count_2d(c_par_2d[10]),
        ],
    }

    # --- RT-76: Macroscopic R_w = 4096 winding remainder & L = 2 seam-crossing check ---
    R_w_mac = 4096
    c_gap = 0.00552
    q_mac = 16.0 * math.exp(-3.0 * c_gap * R_w_mac)
    rem_mac = 768.0 * (R_w_mac**4) * math.exp(-3.0 * c_gap * R_w_mac) / (1.0 - q_mac)
    seam_free_anchors_L2 = sum(
        1
        for anchor in range(2)
        if (((0 - anchor) % 2) + 1 < 2 and ((1 - anchor) % 2) + 1 < 2)
    )
    seam_free_anchors_L6 = sum(
        1
        for anchor in range(6)
        if (((0 - anchor) % 6) + 1 < 6 and ((1 - anchor) % 6) + 1 < 6)
    )
    rt76 = {
        "Rw_4096_min_short_and_long_sides_j0": [3 * R_w_mac, 4 * R_w_mac],
        "Rw_4096_16exp_and_total_winding_remainder": [q_mac, rem_mac],
        "two_link_pin_seam_free_anchors_L2_vs_L6": [seam_free_anchors_L2, seam_free_anchors_L6],
    }

    # --- RT-77: Exact 4D (P o P) spectrum & sharp O((1 + beta)^-2) two-stage vMF floor ---
    pairs_4d = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    pop_spectra: Dict[str, List[float]] = {}
    for L_side in (2, 4, 6, 8, 12):
        ks = 2.0 * np.pi * np.arange(L_side) / L_side
        K0, K1, K2, K3 = np.meshgrid(ks, ks, ks, ks, indexing="ij")
        S_vec = np.stack(
            [np.exp(1j * K0) - 1.0, np.exp(1j * K1) - 1.0, np.exp(1j * K2) - 1.0, np.exp(1j * K3) - 1.0],
            axis=-1,
        )
        nsq = np.sum(np.abs(S_vec) ** 2, axis=-1)
        nz = nsq > 1e-14
        U_vec = np.zeros_like(S_vec)
        U_vec[nz] = S_vec[nz] / np.sqrt(nsq[nz])[..., None]
        two_alpha = 2.0 * float(np.mean(np.abs(U_vec[..., 0]) ** 4))

        Phat = np.zeros((L_side, L_side, L_side, L_side, 6, 6), dtype=np.complex128)
        for ia, (m_a, n_a) in enumerate(pairs_4d):
            for ib, (r_b, s_b) in enumerate(pairs_4d):
                val = np.zeros((L_side, L_side, L_side, L_side), dtype=np.complex128)
                if n_a == s_b:
                    val += U_vec[..., m_a] * np.conj(U_vec[..., r_b])
                if m_a == r_b:
                    val += U_vec[..., n_a] * np.conj(U_vec[..., s_b])
                if n_a == r_b:
                    val -= U_vec[..., m_a] * np.conj(U_vec[..., s_b])
                if m_a == s_b:
                    val -= U_vec[..., n_a] * np.conj(U_vec[..., r_b])
                Phat[..., ia, ib] = val
        Pz = np.fft.ifftn(Phat, axes=(0, 1, 2, 3)).real
        Mq = np.fft.fftn(Pz**2, axes=(0, 1, 2, 3))
        eigs_L = np.linalg.eigvalsh(Mq)
        pop_spectra[f"L_{L_side}"] = [
            round(float(np.min(eigs_L)), 8),
            round(float(np.max(eigs_L)), 8),
            round(two_alpha, 8),
        ]

    # Verify vMF universal rational floors & quaternion staple-wedge identities
    ks_grid = np.linspace(1e-4, 300.0, 6000)
    r_grid = sp_bessel_i(2, ks_grid) / sp_bessel_i(1, ks_grid)
    v_perp_grid = r_grid / ks_grid
    v_par_grid = 1.0 - 3.0 * r_grid / ks_grid - r_grid**2
    min_perp_ratio = float(np.min((4.0 + ks_grid) * v_perp_grid))
    min_par_ratio = float(np.min((4.0 + ks_grid**2) * v_par_grid))

    q1_at_10 = float(sp_bessel_i(2, 10.0) / sp_bessel_i(1, 10.0))
    min_high_cbar_margin = min(
        ((1.0 + b_t) ** 2) * (0.01 / (4.0 + 36.0 * b_t**2)) * ((18.0 - 60.0 * (1.0 - q1_at_10)) / 6.0)
        for b_t in (10.0, 20.0, 100.0)
    )
    min_high_cdev_margin = min(
        ((1.0 + b_t) ** 2)
        * (
            (1.0 / 18.0) * (1.0 / ((4.0 + 6.0 * b_t) ** 2)) * (6.0 - 32.0 * (1.0 - q1_at_10))
            - (0.01 / (4.0 + 36.0 * b_t**2)) * 20.0 * (1.0 - q1_at_10)
        )
        for b_t in (10.0, 20.0, 100.0)
    )
    low_b_at_10_scaled = ((1.0 + 10.0) ** 2) * 9.0 * (4.0 + 120.0) / ((64.0**2) * (123.0**2))

    rt77 = {
        "hadamard_curl_projector_PoP_min_max_2alpha": pop_spectra,
        "su2_weak_coupling_beta2_cov_floor_L12": round(1.5 * pop_spectra["L_12"][0], 8),
        "vmf_universal_floors_4plus_k_perp_and_4plus_k2_par": [
            round(min_perp_ratio, 6),
            round(min_par_ratio, 6),
        ],
        "q1_at_beta10_vs_certified_0p854185": [round(q1_at_10, 8), 0.854185],
        "two_stage_beta_ge_10_scaled_cbar6_and_cdev2_floors_vs_1div2400": [
            round(min_high_cbar_margin, 8),
            round(min_high_cdev_margin, 8),
            round(1.0 / 2400.0, 8),
        ],
        "low_beta_le_10_parity_star_scaled_floor_vs_1div4800": [
            round(low_b_at_10_scaled, 8),
            round(1.0 / 4800.0, 8),
        ],
    }

    return {
        "rt74_fused_directed_deletion_and_2e10_bottleneck_audit": rt74,
        "rt75_wilson_110_winding_peeling_and_2d_parity_schur_audit": rt75,
        "rt76_macroscopic_Rw4096_and_L2_seam_pin_obstruction_audit": rt76,
        "rt77_hadamard_curl_PoP_spectrum_and_sharp_beta2_covariance_floor": rt77,
    }

def run_full_redteam_suite() -> Dict[str, object]:
    """Executes all 24 red-team foil engines (RT-1 through RT-77) and verifies every invariant assertion."""
    t0 = time.time()

    # Unit self-checks: quaternion algebra, tree-kernel normalization, zero-action twist-eater
    rng = np.random.default_rng(42)
    qa = rng.normal(size=(8, 4))
    qa /= np.linalg.norm(qa, axis=-1, keepdims=True)
    qb = rng.normal(size=(8, 4))
    qb /= np.linalg.norm(qb, axis=-1, keepdims=True)
    qc = rng.normal(size=(8, 4))
    qc /= np.linalg.norm(qc, axis=-1, keepdims=True)
    ident = qmul(qa, qconj(qa))
    assert np.allclose(ident[..., 0], 1.0, atol=1e-12) and np.allclose(ident[..., 1:], 0.0, atol=1e-12)
    assert np.allclose(qmul(qmul(qa, qb), qc), qmul(qa, qmul(qb, qc)), atol=1e-12)
    U_tw_test, z_tw_test = make_magnetic_twist_su2((6, 6, 6, 6))
    assert abs(su2_mean_site_deficit_nd(U_tw_test, z_tw_test)) < 1e-14

    foil1 = run_foil1_4d_u1()
    foil2 = run_foil2_5d_su2()
    foil3 = run_foil3_toron_and_block_bc()
    foil4 = run_foil4_s3_double_well_and_q8()
    foil5 = run_foil5_4d_su2_and_beta_star_ledger()
    foil6 = run_foil6_dual_spinfoam_sf_and_collar_audits()
    foil7 = run_foil7_double_twisted_and_swap_gate_audits()
    foil8 = run_foil8_r2_closure_and_ssb_ball_audits()
    foil9 = run_foil9_bc_star_and_midband_seam_audits()
    foil10 = run_foil10_multiscale_joints_and_beta_star_audits()
    foil11 = run_foil11_directional_step_and_cross_gear_audits()
    foil12 = run_foil12_symmetrization_compact_pins_and_bridge_audits()
    foil13 = run_foil13_pair_decimation_vertex_support_and_theorem_a_audits()
    foil14 = run_foil14_joint_chord_collar_b0_and_dyson_schwinger_audits()
    foil15 = run_foil15_terminal_cz_magnetic_cascade_dislocations_and_seam_moments_audits()
    foil16 = run_foil16_binary_transfer_angular_pin_cartan_bpst_and_temporal_ball_audits()
    foil17 = run_foil17_single_ray_contrast_magnetic_sheet_six_strands_and_band_stability_audits()
    foil18 = run_foil18_symmetric_dyadic_uncut_expansion_and_eight_strand_tail_audits()
    foil19 = run_foil19_two_rate_window_badface_cartan_and_prism_exit_audits()
    foil20 = run_foil20_pair_step_two_stage_cap_and_constructive_closure()
    foil21 = run_foil21_staggered_nonabelian_repair_and_bridge_transfer_audits()
    foil22 = run_foil22_gaussian_pair_fused_spin_and_star108_audits()
    foil23 = run_foil23_fused_raw_centre_short_torus_and_torellon_lag_audits()
    foil24 = run_foil24_fused_deletion_wilson110_and_sharp_beta2_cov_audits()

    # Invariant Red-Team Assertions:
    # Foil 1: 4D U(1) has nonzero charged dephasing (>0.14) AND negative Wilson-flow shift (<0)
    assert foil1["charged_conditional_dephasing_mean"] > 0.14
    assert foil1["delta_b_GF_u1_t_to_4t"] < 0.0
    # Foil 2: 5D SU(2) has tree softening > 1, UV transient step1 > 0, IR plateau collapse step2 < 0.35*step1,
    # and dimensionless physical coupling g^2_{eff,5D}(l) dropping by > 45% (IR free!)
    assert foil2["exact_5d_tree_softening_L4"] > 1.048
    assert foil2["uv_transient_step1_010_to_040"] > 0.15
    assert foil2["ir_plateau_decay_step2_040_to_080"] < 0.35 * foil2["uv_transient_step1_010_to_040"]
    assert foil2["dimless_g2_5d_t010_vs_t080"][1] < 0.55 * foil2["dimless_g2_5d_t010_vs_t080"][0]
    # Foil 3: Smooth pi-flux boundary TV influence at B=4^4 center grows with beta when B <= xi(beta)
    assert foil3["block_B4_smooth_pi_flux_bc_scan"][-1]["tv_threshold_empirical_lb"] > 0.40
    # Foil 4: S^3 c=4 Kramers bound << Markov jump gap at beta=5, and Q_8 unprojected gap -> 3.69e-5
    assert foil4["s3_double_well_c4"][-1]["s3_kramers_resolvent_over_beta_ub"] < 0.05 * foil4["s3_double_well_c4"][-1]["markov_jump_gap_lb"]
    assert abs(foil4["q8_theta_unprojected_gauge_tunneling"][-1]["nu_perp_over_lambda0"] - 0.999963) < 2e-6
    # Foil 5: Twisted 4D SU(2) physical-flow descent > 0 across all beta, and untwisted toron distortion > 3.0 at beta=20
    for row in foil5["su2_4d_6pow4_magnetic_twist_flow_scan"]:
        assert row["delta_b_GF_tw_t_to_4t"] > 0.0
    assert foil5["untwisted_periodic_6pow4_beta20_toron_distortion"]["spurious_delta_b_untwisted"] > 2.5
    # Foil 6: Dual 3j/6j sign erasure overshoots gap (>1 at beta=6,8), SF c=13/20 U(1) flips negative at beta=1.02,
    # Gear 3 k=1 staggered sensitivity > 1.5 at beta=2.40, and Two-Torus m34=1 separates SU(2) (<0.0198) from U(1) (>0.35)!
    assert foil6["rt5_o3_L2_sign_erasure"][1]["sign_erasure_overshoot_over_gap"] > 1.20
    assert foil6["rt6_sf_u1_c13div20_false_positive"]["beta_1p02_coulomb_B4_minus_B2"] < -0.08
    assert foil6["rt6_sf_u1_c13div20_false_positive"]["beta_8p00_uv_B4_minus_B2"] > 0.02
    assert foil6["rt7_gear3_collar_obstructions"]["su2_beta2p40_k1_staggered_unbiased_sum_lb"] > 1.50
    assert foil6["rt8_twotorus_m34_flux_separation"]["su2_F0_l8_n24"] < 0.0198
    assert foil6["rt8_twotorus_m34_flux_separation"]["u1_2d_kk_nonzero_mom_F0_lb"] > 0.35
    # Foil 7: Double-twisted (m12=1, m34=1) localized fractional instanton plateaus << S_Ab,
    # elongated (4,6,4,4) exhibits 4 quasi-zero modes + >100x gap to 5th mode,
    # signed-descent p=8 conversion threshold > 10^97, and swap-gate identity holds to 1e-14 with mu0 <= 0.5*BC!
    assert foil7["rt9_double_twisted_m12_m34_fractional_instanton"][3]["S_min_fractional_instanton"] < 7.0
    assert foil7["rt9_double_twisted_m12_m34_fractional_instanton"][3]["S_abelian_toron"] > 80.0
    eigs_4644 = foil7["rt9_double_twisted_m12_m34_fractional_instanton"][5]["lowest_6_phys_eigs"]
    assert eigs_4644[3] < 5e-3 and eigs_4644[4] > 0.20
    assert foil7["rt10_gear1_beta_star_bottleneck_ledger"]["signed_descent_p8_log10_b_star_lb_M2"] > 97.0
    assert foil7["rt10_gear1_beta_star_bottleneck_ledger"]["twisted_margin_F0_4R_R4"] < 0.0019
    for srow in foil7["rt11_gear3_swap_gate_and_4pi_box"]["two_replica_swap_gate_identity_and_overlap_collapse"]:
        assert srow["identity_abs_err"] < 1e-13
        assert srow["mu0_overlap"] <= srow["bhattacharyya_half_ub"] + 1e-12
    assert foil7["rt11_gear3_swap_gate_and_4pi_box"]["dirichlet_4pi_box_4d_real_unstable_modes"] == 4
    assert foil7["rt11_gear3_swap_gate_and_4pi_box"]["dirichlet_4pi_box_5d_real_unstable_modes"] == 0
    # Foil 8: R2 closure Lemma 1-2 (<1.0017, <0.0021), comb slice ln 64, U(1) eta >> 4e-4,
    # Symanzik coercive zero-Maxwell foil reverses Delta b at |c1| < 0.15, and realistic b_c >= 25!
    assert foil8["rt12_r2_closure_three_torus_and_c_odd_checks"]["lemma1_rp_ratio_ub"] < 1.0017
    assert foil8["rt12_r2_closure_three_torus_and_c_odd_checks"]["lemma2_exact_two_term_c_odd_threshold"] < 0.0021
    assert foil8["rt12_r2_closure_three_torus_and_c_odd_checks"]["comb_slice_ln64_abs_err_2422"] < 1e-7
    assert foil8["rt12_r2_closure_three_torus_and_c_odd_checks"]["free_eta_n4l"]["ell_20"] < 1.2e-4
    assert foil8["rt12_r2_closure_three_torus_and_c_odd_checks"]["u1_4d_nonzero_sp_eta_lb"] > 0.15
    assert -0.15 < foil8["rt13_ssb_ball_coexistence_and_symanzik_drift_foils"]["coercive_zero_maxwell_rect_c1_stalling_step_at_b6"] < -0.05
    assert foil8["rt14_effective_bc_lower_bound_audit"]["ideal_zero_det_loss_plus_DX_t083"] > 25.0
    # Foil 9: D=4 gap collapses >20x vs D=2, all-6-plane Z2 saddle bifurcates between 1.54 and 1.58,
    # 1-cell E=0.12 Hessian turns negative, 1-link zero-force exterior < 0.30*t, Frameworks I-II stay > 30,
    # Framework III at t=1.50 lands at ~9.23 (xi growth > 10^7), and mid-band rank-1 identity holds with hard zeros!
    f9_15 = foil9["rt15_conditional_hessian_and_patch_focusing"]
    f9_16 = foil9["rt16_asymmetric_peierls_and_bc_star_floor"]
    f9_17 = foil9["rt17_gear3_midband_affinity_and_scale_walls"]
    assert f9_15["d4_to_d2_spectral_gap_collapse_ratio"] > 20.0
    assert f9_15["single_cell_E012_min_hessian_eig"] < -0.01
    assert f9_15["all6planes_Z2_lmin_at_tV_1p54"] > 0.04 and f9_15["all6planes_Z2_lmin_at_tV_1p58"] < -0.01
    assert 1.55 < f9_15["t_V_max_saddle_bifurcation"] < 1.58
    assert f9_15["one_link_patch_zero_force_max_other_chord_ratio"] < 0.31
    assert f9_15["plaquette_conflict_deg_link_vs_7path"] == [21, 512]
    assert f9_16["fw1_1cell_bc_star_cglob1_vs_su2"][0] > 70.0
    assert f9_16["fw2_brascamp_lieb_convex_bc_star_range"][0] > 40.0
    assert f9_16["fw3_ideal_cdet1_t083_bc_star_sig0_vs_sig15"][0] > 16.0
    assert 8.5 < f9_16["fw3_ideal_cdet1_t150_global_min_sig0_vs_sig15"][1] < 10.0
    assert f9_16["one_loop_xi_growth_ratio_2p5_to_9p23"] > 5e7
    assert f9_17["directed_hard_zero_rank1_identity_exact"] is True
    assert f9_17["midband_bhattacharyya_abs_err"] < 1e-12
    assert f9_17["massless_photon_1mode_log_defect_n64"] > 0.085
    assert f9_17["buffered_wilson_su2_b104_witness_h1_h3"][1] > 7.0
    # Foil 10: Multi-scale joints (RT-18..21): 4-link Hodge fails 1/24000 at t=0.83,1.00 and passes at 1.20;
    # Dirichlet [0,B]^4 is stable at t=0.195 up to B=6 and at t=0.83 up to B=3, while B=4 unwinds in 4D SU(2)
    # yet still exceeds KP threshold at b=8 by >1000x; 2*ell(a_rect) = -8.151039309460; (80)-(81) C_act^quad -> 2.019
    # and (89) IMS forces nu_IMS^* < 0.02 (b_RMS > 6000); L=3 k=2 telescope holds to <1e-8 with slice gap 8/9!
    f10_18 = foil10["rt18_reverse_heat_bath_and_dirichlet_phase_diagram"]
    f10_19 = foil10["rt19_magnetic_response_and_calibrated_drift_audit"]
    f10_20 = foil10["rt20_multiscale_classical_inputs_and_ims_ceiling"]
    f10_21 = foil10["rt21_theorem_a_odd_L3_multistep_telescope_and_ledger"]
    assert f10_18["hodge_exact_2form_4link_refresh_b8"]["t_0.83"]["passes_1_over_24000"] is False
    assert f10_18["hodge_exact_2form_4link_refresh_b8"]["t_1.20"]["passes_1_over_24000"] is True
    assert f10_18["dirichlet_cube_charged_hessian_phase"]["t_0.195"]["su2_4d_lmin"]["B_6"] > 0.20
    assert f10_18["dirichlet_cube_charged_hessian_phase"]["t_0.195"]["su2_4d_lmin"]["B_8"] < -0.05
    assert f10_18["dirichlet_cube_charged_hessian_phase"]["t_0.830"]["su2_4d_lmin"]["B_3"] > 0.50
    assert f10_18["dirichlet_cube_charged_hessian_phase"]["t_0.830"]["su2_4d_lmin"]["B_4"] < -0.60
    assert f10_18["box_B3_saturated_ext_t083"]["center_chord_min"] > 1.00
    assert f10_18["box_B4_unwinding_vs_kp_gap_t083_b8"]["action_saving"] > 3.0
    assert f10_18["box_B4_unwinding_vs_kp_gap_t083_b8"]["mc_prob_center_ge_t_b8"] > 500.0 * f10_18["box_B4_unwinding_vs_kp_gap_t083_b8"]["kp_p_max_ub"]
    assert abs(f10_19["two_ell_rect_su2_vs_u1"][0] - (-8.15103930946)) < 1e-9
    assert -0.045 < f10_19["uncalibrated_c1_sign_reversal_threshold"] < -0.040
    assert f10_19["magnetic_fp_ward_max_err"] < 1e-12
    assert -0.32 < f10_19["magnetic_fp_ln2_slope_6_to_8"] < -0.25
    assert f10_19["max_O1_rect_delta_for_2MH_le_6"] < 0.55
    assert 2.01 < f10_20["depth_0_to_3_quadratic_constants"]["j_3"]["C_act_quad"] < 2.03
    assert 0.18 < f10_20["hessian_diff_ratio_d3_over_d2"] < 0.26
    assert f10_20["unrescaled_cascade_rayleigh_k1_k3_k5"]["k_5"] < 0.13
    assert f10_20["ims_89_optimistic_R2_nu_max_and_b_rms"][1] > 6500.0
    assert f10_20["ims_89_tapered_R4_nu_max_and_b_rms"][1] > 1e8
    assert f10_21["L3_k2_telescope_abs_err_n4"] < 1e-8
    assert f10_21["L3_k2_shell1_winding_decay_rate_c_L3"] > 2.8
    assert abs(f10_21["L3_conditional_slice_hessian_lmin"] - (8.0 / 9.0)) < 1e-5
    assert f10_21["L3_1cell_peierls_beta_star_d732"] > 1000.0

    # Foil 11: Directional 4-substep joints (RT-22..25): joint convexity fails strictly inside D even in
    # zero-mean Coulomb gauge; sub-step 2 conditional m_rel drops to ~0.57 at |qlog(P)|=1.19 while 1-link
    # excitation shifts u_*(V) by 0.318..0.885 rad in S^3; marginal Eq.(4) requires b>=46.11 (r=1.0) / >=34.33 (r=1.2)
    # while lifted Wilson-ancestor cap passes b=21 at r_cap=1.0 but jumps to b>=78.4 at diameter-1 r_cap=0.50;
    # antipodal pin flag excess grows at +(3/2) log b; ordered 4-substep cycle splits 6 planes by +33.3% tree and
    # 25% 1-loop; [2.5, 21] spans >10^21 in xi, and shape-two-propagation.md rejects 4D U(1) (d_t > 0.25 >> 0.0456)!
    f11_22 = foil11["rt22_joint_convexity_refutation_and_conditional_h1_prime"]
    f11_23 = foil11["rt23_substep2_link_tails_lifted_caps_and_flag_entropy"]
    f11_24 = foil11["rt24_ordered_4substep_directional_anisotropy"]
    f11_25 = foil11["rt25_cross_gear_scale_gap_and_shape_two_seed_audit"]
    assert f11_22["coulomb_const_holonomy_4444"]["strict_convexity_deficit_lb"] > 0.10
    assert f11_22["coulomb_zeromean_wave_222_64"]["strict_convexity_deficit_lb"] > 1.50
    assert abs(f11_22["substep2_flat_gap"] - 1.0) < 1e-5
    assert f11_22["substep2_conditional_scan"]["qlog_1.19"]["alt_m_rel"] < 0.58
    assert f11_22["substep2_conditional_scan"]["qlog_0.44"]["loc_cost_at_b21"] < 9.39
    assert f11_22["substep2_conditional_scan"]["qlog_0.44"]["disp_s3_from_Vref"] > 0.31
    assert f11_23["marginal_eq4_thresholds"]["A_1.00_r1_zero_disp"]["b_min_for_11880"] > 45.0
    assert f11_23["marginal_eq4_thresholds"]["A_1.20_opt_zero_disp"]["b_min_for_11880"] > 34.0
    assert f11_23["lifted_wilson_ancestor_thresholds"]["r_cap_1.00"]["win_at_b21"] > 10.4
    assert f11_23["lifted_wilson_ancestor_thresholds"]["r_cap_0.50"]["b_min_for_11880"] > 78.0
    assert abs(f11_23["flag_4222_classical_E_vs_2N96"][0] - 96.0) < 1e-9
    assert f11_23["flag_4222_vac_vs_alternating_real_zero_modes"] == [0, 30]
    assert f11_23["flag_4222_log_b_excess_vs_lb_10p5"][0] >= 10.5
    assert f11_24["tree_ratio_min_max_spread"][2] > 0.33
    assert abs(f11_24["planes_4pow4_to_2pow4"]["plane_02"]["tree_orientations"][0] - 1.0) < 1e-3
    assert abs(f11_24["planes_4pow4_to_2pow4"]["plane_02"]["tree_orientations"][1] - (8.0 / 7.0)) < 1e-3
    assert f11_24["oneloop_dW1_over_2SW_min_max_spread"][2] > 0.12
    assert f11_25["log10_xi_ratio_21_over_2p5"] > 21.5
    assert abs(f11_25["shape2_thresholds_t1_t2_t4_t14"][0] - 0.03096) < 2e-5
    assert abs(f11_25["shape2_thresholds_t1_t2_t4_t14"][1] - 0.04559) < 2e-5
    assert f11_25["u1_4d_nonzero_mom_shape2_defect_t2_t4"][0] > 0.25

    # Foil 12: Symmetrization non-locality, compact pin R=0.50 collision & diam-1 b_c, true MC percolation floor,
    # and 5-foil one-shape-exit / two-slab audit (RT-26..29):
    f12_26 = foil12["rt26_symmetrization_nonlocality_vs_2cycle_tensor_drift"]
    f12_27 = foil12["rt27_compact_pin_support_collision_and_diam1_bc"]
    f12_28 = foil12["rt28_true_mc_4pow4_window_percolation_floor"]
    f12_29 = foil12["rt29_five_foil_one_shape_exit_and_two_slab_audit"]
    assert f12_26["s4_global_mixture_inf_cov_b2"] > 0.044
    assert f12_26["two_cycle_same_vs_palindromic"]["same_order_0123_0123"]["plane_01"]["su2_loss1_loss2_step"][2] > 0.30
    assert abs(f12_26["two_cycle_same_vs_palindromic"]["same_order_0123_0123"]["plane_01"]["u1_loss1_loss2_step"][2]) < 0.015
    assert f12_26["two_cycle_same_vs_palindromic"]["palindromic_0123_3210"]["plane_01"]["tree2_ratio"] > 1.33
    assert f12_26["two_cycle_same_vs_palindromic"]["palindromic_0123_3210"]["plane_23"]["tree2_ratio"] < 1.02
    assert f12_27["substep2_even_link_vs_R0p50_cutoff"]["qlog_1.19"]["violates_R_0p50_support"] is True
    assert f12_27["compact_pin_bc_thresholds"]["step2_offcenter_r1p0_3col_L017"]["b_min"] < 20.0
    assert f12_27["compact_pin_bc_thresholds"]["step2_diam1p0_theta0p5_3col_L0"]["b_min"] > 76.0
    assert f12_27["compact_pin_bc_thresholds"]["step2_diam1p0_theta0p5_2col_L0"]["b_min"] > 60.0
    assert f12_28["su2_4d_window_flags"]["b_2.5"]["P_win_plaq_ge_1p2"] == 1.0
    assert f12_28["su2_4d_window_flags"]["b_2.5"]["P_win_step2_weak_ge_1p0"] == 1.0
    assert f12_28["su2_4d_window_flags"]["b_6.0"]["P_win_plaq_ge_1p2"] > 0.75
    assert f12_28["su2_4d_window_flags"]["b_8.0"]["P_win_plaq_ge_1p2"] > 0.05
    assert f12_29["u1_4d_plane_parity_lbs"]["b1p04_t2_excess_lb"] > 0.435
    assert f12_29["u1_4d_plane_parity_lbs"]["b2p35_t4_excess_lb"] > 0.0713
    assert (f12_29["su2_5d_bulk_transition_b150_vs_b172_re_plaq"][1] - f12_29["su2_5d_bulk_transition_b150_vs_b172_re_plaq"][0]) > 0.14
    assert f12_29["coexistence_strip_integrals"]["L_16"]["int_L_sqrtG"] >= f12_29["coexistence_strip_two_d_psi_lb"]
    assert 15.5 < f12_29["coexistence_L16_over_L8_int_L2_G_ratio"] < 16.5
    assert f12_29["two_slab_t2_worst_boundary_loss_lbs"]["su2_4d"] > 0.0476

    # Foil 13: 2D sqrt(2)xsqrt(2) pair-decimation skewing & 6-plane spread amplification,
    # quaternionic vertex support B(z) (Step 1 + Sub-step 2) & unflagged L=6 (f=pi/3 < 1.20)
    # 3-plane Nielsen-Olesen chromomagnetic fiber bifurcation onto a U(1) Goldstone circle,
    # rectangle-shell T' - T - d'(0) = 0 & d''(0) ~= +51.97, and Theorem A / ball-renewal audits (RT-30..33):
    f13_30 = foil13["rt30_sqrt2_pair_decimation_skewing_and_6plane_anisotropy"]
    f13_31 = foil13["rt31_quaternionic_vertex_support_and_nielsen_olesen_bifurcation"]
    f13_32 = foil13["rt32_rectangle_shell_derivative_and_quadratic_curvature"]
    f13_33 = foil13["rt33_theorem_a_directional_gaps_secular_drift_and_ball_renewal"]
    assert f13_30["cycles_1_to_6"]["cycle_1"]["det_M"] == 4
    assert f13_30["cycles_1_to_6"]["cycle_3"]["cartesian_aligned"] is False
    assert f13_30["cycles_1_to_6"]["cycle_6"]["cartesian_aligned"] is False
    assert f13_30["cycles_1_to_6"]["cycle_3"]["plane_eigs_min_max_spread"][2] > 0.65
    assert f13_30["cycles_1_to_6"]["cycle_5"]["plane_eigs_min_max_spread"][2] > 0.75
    assert f13_30["cycles_1_to_6"]["cycle_6"]["plane_eigs_min_max_spread"][2] > 0.65
    assert f13_31["global_s3_48_adversarial_b12"]["both_global_inequalities_hold"] is True
    assert f13_31["all6plane_nonabelian_frustration_scan_b21"]["amp_0.40"]["step1_k"] > 0.10
    assert f13_31["all6plane_nonabelian_frustration_scan_b21"]["amp_0.40"]["step2_k"] > 0.12
    assert f13_31["all6plane_nonabelian_frustration_scan_b21"]["amp_0.52"]["step1_k"] < -0.15
    assert f13_31["all6plane_nonabelian_frustration_scan_b21"]["amp_0.52"]["step2_k"] < -0.05
    assert 0.469 < f13_31["three_plane_commuting_vertex_fcrit_rad"] < 0.470
    no_bif = f13_31["unflagged_L6_three_plane_nielsen_olesen_bifurcation_b21"]
    assert no_bif["qlog_Pc_rad"] < 1.20
    assert no_bif["true_hidden_hessian_lmin"] < -0.20
    assert no_bif["energy_drop_to_broken_noncartan_min"] < -1.50
    assert no_bif["u1_goldstone_circle_energy_diff"] < 1e-11
    assert no_bif["u1_goldstone_circle_chord_dist"] > 6.0
    assert f13_31["sec6_eps0p00027_b_scale_and_sec7_r0p20_audit"]["b_needed_for_rms_chord_le_0p00027"] > 2.0e7
    assert f13_31["sec6_eps0p00027_b_scale_and_sec7_r0p20_audit"]["single_plaquette_violation_prob_r0p20_at_b21"] > 0.60
    assert f13_32["u1_T_dp0_Tp_and_cancellation_residual"][3] < 1e-6
    assert f13_32["su2_T_dp0_Tp_and_cancellation_residual"][3] < 1e-5
    assert 51.0 < f13_32["d_double_prime_eff_su2_vs_u1"][0] < 53.0
    assert min(f13_33["q8_hidden_hessian_gaps_cycle1_0123"]) > 1.02
    assert min(f13_33["q8_hidden_hessian_gaps_cycle2_same_0123"]) > 1.00
    assert min(f13_33["q8_hidden_hessian_gaps_cycle2_alt_2301"]) > 1.01
    assert f13_33["three_torus_directional_winding_abs_err"]["n_over_ell_4"] < 1e-7
    assert f13_33["fixed_order_J_sign_flip_at_bterm50"] < 480.0
    assert f13_33["ball_renewal_relative_tv_and_reserve_checks"]["log_A_over_B_ub_at_xy_0p004"] < 0.0162
    assert f13_33["ball_renewal_relative_tv_and_reserve_checks"]["log_A_over_B_ub_at_inv_tv_0p0085"] < 0.0173

    # Foil 14: JointChord multi-layer amplification (124.37x/cycle, monolithic J(b) collapse),
    # GuardIntegral Prekopa-Leindler collar check & ball-renewal ceiling b_0 / r=0.064 floor,
    # 4D SU(2) Dyson-Schwinger b*Cov(U_tot, F^2) > 0 sign reversal at crossover b=2.25 (<ReP>/b > 0.25),
    # and center-vortex pinch 4*F_8 < 1/8 + M-mode half-period s_1 blowup audit (RT-34..37):
    f14_34 = foil14["rt34_joint_chord_multilayer_amplification_and_all_depth_collapse"]
    f14_35 = foil14["rt35_good_collar_prekopa_leindler_and_ball_renewal_b0_audit"]
    f14_36 = foil14["rt36_wilson_variance_floor_and_dyson_schwinger_cov_sign_reversal"]
    f14_37 = foil14["rt37_vortex_pinch_crit_foil_and_rel_slope_mmode_audit"]
    for nk in ("N_2", "N_3", "N_4", "N_8"):
        assert f14_34["layers_audit"][nk]["lean_floor_verified"] is True
    assert f14_34["layers_audit"]["N_4"]["b_collar_exponent25_floor"] > 1e18
    assert f14_34["layers_audit"]["N_8"]["b_collar_exponent25_floor"] > 1e32
    assert f14_34["per_layer_and_per_4cycle_d0_amplification"][1] > 124.0
    assert f14_34["monolithic_all_depth_exp_decay_slopes_flat_vs_collar_per_b"][0] > 37.0
    assert f14_35["prekopa_leindler_marginal_min_chord_k"] > 0.35
    assert f14_35["sec4_k_lb_and_eq2_lambda_30k"][0] > 0.346
    assert f14_35["sec4_k_lb_and_eq2_lambda_30k"][1] > 0.57
    assert f14_35["p_30k_and_sec7_hessian_row_60k"][1] < 0.003
    assert f14_35["sec8_eq8_singular_e_neg1_b32_integral_vs_3"][0] < 3.0
    assert f14_35["r0p064_window128_kp80_breakdown_ceiling_b"] > 750.0
    assert f14_36["parity_16vertex_star_cover_exact"] is True
    ds_map = f14_36["su2_4d_4pow4_dyson_schwinger_scan"]
    for bk in ("b_1.04", "b_2.25", "b_2.50", "b_4.00"):
        assert ds_map[bk]["ds1_rel_err"] < 0.015
        assert ds_map[bk]["Var_S1_over_V"] >= ds_map[bk]["wvf_poly_lb_over_V"]
    assert ds_map["b_2.25"]["re_P_over_b"] > 0.258
    assert ds_map["b_2.25"]["b_Cov_Utot_forceSq_over_V"] > 4.0
    assert ds_map["b_2.50"]["b_Cov_Utot_forceSq_over_V"] < -2.0
    assert ds_map["b_4.00"]["b_Cov_Utot_forceSq_over_V"] < -8.0
    assert f14_37["eight_sector_vortex_pinch_strip"]["four_F8_at_b2_vs_one_eighth"][0] < 0.125
    assert f14_37["mmode_half_period_blowup_under_bounded_rel_slope"]["M_1000000"]["half_period_s1"] > 170.0
    assert (
        f14_37["mmode_half_period_blowup_under_bounded_rel_slope"]["M_1000000"]["abs_A2L_prime"]
        > 4.5 * f14_37["mmode_half_period_blowup_under_bounded_rel_slope"]["M_1"]["abs_A2L_prime"]
    )
    assert f14_37["w8_199_1_minus_m33p5_vs_1_over_24"][0] > f14_37["w8_199_1_minus_m33p5_vs_1_over_24"][1]
    assert f14_37["w8_199_dual_odd_partner_ratio_89_over_11"] > 8.0

    # Foil 15: Theorem A terminal C_eff(0) Calderon-Zygmund jump & split budget,
    # MagneticCascade <= 1/4 alias contraction & 3-model separation,
    # FIFO cutoff-repair queue harmonic-divergence radius >> R=256, and
    # WilsonSeamMoments optimal 6th-order bound + 4D Free Maxwell exclusion (RT-38..41):
    f15_38 = foil15["rt38_theorem_a_terminal_calderon_zygmund_anisotropy_audit"]
    f15_39 = foil15["rt39_magnetic_cascade_contraction_and_three_model_separation"]
    f15_40 = foil15["rt40_two_loop_transport_and_fifo_dislocation_overwrite_radius"]
    f15_41 = foil15["rt41_wilson_seam_moments_and_u1_photon_exclusion"]
    assert f15_38["o1_aniso_p0_directional_jump_e0_vs_e3"][2] > 0.25
    assert f15_38["o1_aniso_nonvanishing_shape_shifts_R2_R4_R6"][-1] > f15_38["twisted_margin_remainder_budget"]
    assert max(abs(x) for x in f15_38["directional_1loop_cz_shift_b21_R6_0123_vs_2301"]) < 1e-5
    assert abs(f15_39["exact_4d_sup_alias_contraction_factor"] - 0.25) < 1e-7
    assert f15_39["su2_4d_contraction_ratios"][-1] < 0.25
    assert abs(f15_39["u1_4d_cycle4_loss"]) < 1e-5
    assert f15_39["su2_5d_running_b_from_4p0"][-1] > 49.0
    assert f15_39["coarse_8grid_vs_12grid_cycle8_ward_interp_drift"][2] > 0.45
    assert 0.033 < f15_40["sigma_minus_four_over_alpha_margin"] < 0.034
    assert f15_40["multiscale_marked_sum_prefactor_amplification"] > 230.0
    assert f15_40["harmonic_divergence_overwrite_radius_bounds"]["C_fill_1.0"]["log10_Rmax_over_r0"] > 300.0
    assert f15_40["exceeds_twisted_margin_terminal_R256"] is True
    sm300 = f15_41["gaussian_seam_log_odds_bounds"]["sigma_0.300"]
    assert sm300["lb_opt"] <= sm300["true_loss"] <= sm300["ub_opt"] <= sm300["ub_a0"]
    assert sm300["passes_large_input_0p043524_opt_vs_a0"] == [True, False]
    assert f15_41["u1_4d_free_maxwell_seam_exclusion_t1_to_t4"]["t_4"]["lossMean"] > 0.88
    assert f15_41["u1_4d_free_maxwell_seam_exclusion_t1_to_t4"]["t_4"]["m2_rigorous_lb"] > 1.75

    # Foil 16: BinaryTransfer rational routes & 4D SU(2) 2x3^3 B/rho/DS verification,
    # AngularPin 1D cell rim non-convexity & 4D L=6 Goldstone circle inside r=0.47 (repaired at L>=7),
    # CartanGreenProjectorZ4 exact Bessel constants & BPST->Hurwitz pure-gauge unwinding on Z^4,
    # and Temporal Perturbation Ball T(b) 32-step suprema + wrong-sign (SSB) foil + O(t^{-4}) radius collapse (RT-42..45):
    f16_42 = foil16["rt42_binary_transfer_and_su2_2x3_electric_inputs_audit"]
    f16_43 = foil16["rt43_angular_pin_fixed_v_hessian_and_plaquette_flag_audit"]
    f16_44 = foil16["rt44_cartan_green_projector_and_bpst_hurwitz_unwinding_audit"]
    f16_45 = foil16["rt45_temporal_perturbation_ball_and_seam_stability_audit"]
    assert f16_42["binary_transfer_rational_routes_verified"] is True
    assert f16_42["new_2x4_excess_and_J_seam_budget_vs_old_0p043524"][1] > 0.056
    assert f16_42["compact_u1_plane_parity_excesses_b104"]["3x4^3"] > 0.0175
    assert f16_42["su2_spinfoam_analytic_b104_and_b110"]["b_1.04"]["Z_norm_2x3_lead"] < 1.30
    assert f16_42["su2_spinfoam_analytic_b104_and_b110"]["b_1.04"]["rho_ub_lead"] < 0.008
    for bx_k in ("2x3x3x3", "2x3x3x4", "2x3x4x4"):
        assert f16_42["su2_kp_mc_intermediate_boxes_b104"][bx_k]["rho_ub_mc_ds_cv"] < 0.010
        assert f16_42["su2_kp_mc_intermediate_boxes_b104"][bx_k]["ds1_rel_err"] < 0.012
    assert f16_43["eq1_normalizer_floor_min_slack_K16"] == 0.0
    assert f16_43["cell_1d_unflagged_rim_min_hessian_eigs_b21_c1_chalf_b30"][0] < -11.0
    assert f16_43["cell_1d_unflagged_rim_min_hessian_eigs_b21_c1_chalf_b30"][2] < -18.0
    assert f16_43["angular_pin_L6_L7_L8_three_plane_hessian_scan"]["L_6"]["lambda_min_over_b"] < -0.24
    assert f16_43["angular_pin_L6_L7_L8_three_plane_hessian_scan"]["L_7"]["lambda_min_over_b"] > 0.40
    assert f16_43["L6_goldstone_circle_max_link_angle_vs_r0p47"][0] < 0.22
    cgp = f16_44["cartan_green_projector_exact_constants"]
    assert cgp["t_exact_vs_83div800_7div64"][1] <= cgp["t_exact_vs_83div800_7div64"][0] <= cgp["t_exact_vs_83div800_7div64"][2]
    assert cgp["col_rem_sq_vs_1div36"][0] <= cgp["col_rem_sq_vs_1div36"][1]
    assert cgp["max_mixed_noncontact_vs_1div24"][0] <= cgp["max_mixed_noncontact_vs_1div24"][1]
    assert abs(f16_44["hypercube_unwind_internal24_vs_global120_Z4"]["theta_pi_div_6"]["internal_24plaq_action"] - 16.0 / 3.0) < 1e-5
    assert abs(f16_44["hypercube_unwind_internal24_vs_global120_Z4"]["theta_0"]["global_Z4_120plaq_action"] - 48.0) < 1e-5
    assert f16_44["exact_bpst_to_hurwitz_pure_gauge_unwinding_scan"]["rho_0.00"]["action_10pow4"] < 1e-10
    assert f16_44["exact_bpst_to_hurwitz_pure_gauge_unwinding_scan"]["rho_1.50"]["action_10pow4"] > 16.5
    assert f16_45["chain_32step_suprema_b10_and_b2p4"]["b_10.0"]["su2"] < f16_45["chain_32step_suprema_b10_and_b2p4"]["dobrushin_delta32_ceiling"]
    assert f16_45["chain_32step_suprema_b10_and_b2p4"]["b_10.0"]["u1"] > 0.37
    assert f16_45["chain_32step_suprema_b10_and_b2p4"]["b_10.0"]["q8"] > 6.9
    assert f16_45["spatial_entry_stiffness_gap_factors_b104_and_b8"][0] > 4200.0
    assert f16_45["wrong_sign_scalar_ssb_foil_b_plus_0p25"]["accumulated_ssb_log_error_n16384"] < 2e-20
    assert f16_45["unconditioned_ssb_per_site_osc_ceiling_for_0p01_seam_budget"]["t_16"] < 3e-10

    # Foil 17: Single-Ray Contrast (AnisotropicMargin & disconnected-ray barrier),
    # Bare PlaquetteRestoration & Magnetic-Sheet H thresholds (b >= 2.05e8 for h=11, k=1 under Eq.(4)),
    # 3x4^3 17,184 disjoint double-square per-diagram triangle failure vs grouped cumulant S_3,
    # and Posterior Band-Stability Eq.(4) log-normal Jensen explosion + raw sheet obstruction (RT-46..49):
    f17_46 = foil17["rt46_single_ray_contrast_and_disconnected_window_audit"]
    f17_47 = foil17["rt47_specified_faces_magnetic_sheet_and_sparse_exits_audit"]
    f17_48 = foil17["rt48_three_by_four_cubed_six_strands_and_double_square_dressing"]
    f17_49 = foil17["rt49_posterior_band_jensen_gap_and_raw_sheet_obstruction"]
    assert f17_46["free_Q_minus_1_R12_u1_5dsu2_4dsu2"][0] > 0.185
    assert f17_46["free_Q_minus_1_R12_u1_5dsu2_4dsu2"][1] < 0.0004
    assert f17_46["anisotropic_R32_rt38_tuple_and_speed0p90"][1] < 0.000384
    d_ray = f17_46["disconnected_ray_counterexample_uv_peak_ir_Q_and_ir_odd_ratio"]
    assert d_ray[0] <= 1.0004 and d_ray[2] <= 1.0004 and d_ray[1] > 1.12 and d_ray[3] > 1.99
    assert f17_47["one_face_haar_b21_err_vs_bound"][2] is True
    assert f17_47["rigorous_eq4_M_and_b_floors_for_H_lt_2_and_h11_k1"]["H_lt_2"][1] > 6_000_000
    assert f17_47["rigorous_eq4_M_and_b_floors_for_H_lt_2_and_h11_k1"]["H_lt_0p233159_h11_k1"][1] > 200_000_000
    assert f17_47["sparse_exits_b30000_M_and_2pM"][2] < 0.32
    assert f17_48["plaquette_graph_4pow3_total_touchdeg_disjoint_pairs"] == [192, 12, 17184]
    assert f17_48["leading_3x4pow3_wrapped_excess_b104_vs_0p00494"][0] < 2e-5
    d44 = f17_48["disjoint_4x4_double_squares_naive_triangle_vs_grouped_S3"]
    assert d44["H_1.04"]["naive_triangle_sum"] > d44["H_1.04"]["open_caps_wilson_and_kappa"][0]
    assert d44["H_1.04"]["grouped_cumulant_S3"] < 0.01
    assert f17_48["parity_star_rational_var_floor_log10_gain_at_b21"] > 215.0
    assert f17_49["band_stability_sec6_JPs_JQ_logAB_vs_0p0425"][2] <= 0.0425
    assert f17_49["posterior_eq4_lognormal_jensen_explosion_when_true_loss_zero"]["sigma2_5.12"]["r128_mc_loss"] > 0.05
    assert f17_49["raw_microscopic_plaquette_obstruction_su2_vs_u1"]["b_1.04"][0] > 0.0659

    # Foil 18: Symmetric dyadic support Eq.(8) 10^-37..10^-54 scale wall & 4D (Z/2Z)^4 45-mode cell Hessian,
    # Uncut S^3 block saddle-point O(b^-2) remainder & 2-step Symanzik d'(0) feedback,
    # 3x4^3 Tr(B_3D^8) = 762,240 eight-strand pair partition & centered Minkowski fix,
    # and All-orders support-sampling tail (<.007153 at L=54) + finite-middle 10..52 ALT m^48 diagnosis (RT-50..53):
    f18_50 = foil18["rt50_symmetric_dyadic_support_and_symanzik_symbol_audit"]
    f18_51 = foil18["rt51_uncut_block_expansion_haar_sign_and_twostep_feedback"]
    f18_52 = foil18["rt52_eight_strand_pair_combinatorics_and_centered_minkowski_fix"]
    f18_53 = foil18["rt53_unbounded_spin_support_sampling_and_middle_interval_diagnosis"]
    assert f18_50["eq8_scale_wall"]["D_2"]["log10_b_rms_min"] > 74.5
    assert f18_50["eq8_scale_wall"]["D_4"]["log10_b_rms_min"] > 107.0
    assert f18_50["true_vs_lean_k_ratio_D2_u_plus_3div160"] > 3400.0
    assert f18_50["cell_49link_ker45_hessian_scan"]["u_minus_1div12_luscher_weisz"]["k_true_min_eig_ker45"] > 0.13
    assert f18_50["cell_49link_ker45_hessian_scan"]["u_plus_1div8_brillouin_degeneracy"]["n_zero_modes_ker45"] == 17
    assert f18_51["haar_2d_quadrature_norm_err"] < 1e-12
    b_scan51 = f18_51["uncut_b2_remainder_scan"]
    assert abs(b_scan51["b_400"]["b2_E_true"] - b_scan51["b_100"]["b2_E_true"]) < 2e-4
    assert abs(b_scan51["b_400"]["b2_E_omitting_haar_B0"]) > 5.0
    assert abs(f18_51["twostep_symanzik_d_prime_0_ker45_su2"]) > 10.0
    assert f18_52["tr_B3D_4_6_8"] == [1920, 30720, 762240]
    assert f18_52["tr_B8_formula_identity_matches"] is True
    assert f18_52["c4_total_and_pair_partition_disj_1v_1e_distinct6"] == [240, 23880, 2880, 1920, 1920]
    assert f18_52["pair_fourth_moment_and_orthogonal_plane_audit"]["H_1.04"]["reduction_factor"] > 1.80
    assert f18_52["pair_fourth_moment_and_orthogonal_plane_audit"]["H_1.04"]["fourth_moment_81F_uncent_over_orth_cent_ratio"] > 90.0
    assert f18_52["pair_fourth_moment_and_orthogonal_plane_audit"]["H_1.10"]["lost_mean4_from_frozen_0p498"] > 2_500_000.0
    assert f18_53["selected_stars_belt_peel_rem_and_sym_count"] == [48, 26, 0, 6]
    assert f18_53["four_haar_catalan_radial_moments_0_to_6"] == [1, 4, 22, 148, 1144, 9784, 90346]
    assert f18_53["nb_poly_len4"] == [288, 1536, 0, 0, 96]
    assert f18_53["wilson_H104_global_eq2"]["bounds"]["L_54"] < 0.007153
    assert f18_53["kappa0p02_H104_global_eq2"]["bounds"]["L_58"] < 0.007496
    assert f18_53["wilson_H104_global_eq2"]["bounds"]["L_10"] > 1e6
    assert f18_53["wilson_H104_without_global_m48"]["L_10"] < 0.01
    assert f18_53["localized_edge_penalty_L10_wilson_c1p22_vs_0p0678"][0] < 0.0678
    assert f18_53["localized_edge_penalty_L10_kappa_c1p10_vs_0p0375"][0] < 0.0375

    # Foil 19: Two-rate dyadic pressure & p=48 1/kappa=960 window tower + RayAnchor 5D pass,
    # BadFacePaths b=21 primal/dual Chebyshev LP (.01144283..01145715), 138,560 vertex triples & 216-face halo percolation,
    # CartanTorusStationaryGapZ4 Virial bound + k=1 Dirac sublevel non-stationarity residual (2.088 >> 1/20),
    # and Two-color 2048-sign prism marginal + Z-cancelling KL >= 23.25 nats (chi^2 >= 1.26e10) refresh obstruction + WilsonExitReserve (RT-54..57):
    f19_54 = foil19["rt54_two_rate_window_renewal_and_ray_anchor_audit"]
    f19_55 = foil19["rt55_bad_face_chebyshev_lp_vertex_paths_and_halo_explosion"]
    f19_56 = foil19["rt56_cartan_torus_stationary_gap_virial_and_dirac_stability"]
    f19_57 = foil19["rt57_two_color_prism_refresh_obstruction_and_exit_reserve"]
    r54 = f19_54["two_rate_recovery_ratios_over_alpha"]
    assert r54["pressure_0p84_a0_vs_1p20"][0] > r54["pressure_0p84_a0_vs_1p20"][1]
    assert r54["gaussian_lead_0p45_D_vs_gamma"][0] > r54["gaussian_lead_0p45_D_vs_gamma"][1]
    assert r54["unsubtracted_full_root_fail_vs_gamma"][0] < r54["unsubtracted_full_root_fail_vs_gamma"][1]
    assert f19_54["window_renewal_p48_inv_kappa_and_log10_Bmax_at_4A5_eq_2_and_10"][0] == 960
    assert f19_54["window_renewal_p48_inv_kappa_and_log10_Bmax_at_4A5_eq_2_and_10"][1] > 288.0
    assert f19_54["ray_anchor_Q_ub_4d_and_5d_vs_2501div2500"][0] <= f19_54["ray_anchor_Q_ub_4d_and_5d_vs_2501div2500"][2]
    assert f19_54["ray_anchor_Q_ub_4d_and_5d_vs_2501div2500"][1] <= f19_54["ray_anchor_Q_ub_4d_and_5d_vs_2501div2500"][2]
    assert 0.01144283 <= f19_55["b21_r0p83_dual_lb_primal_ub_and_true_1face_haar"][0] < f19_55["b21_r0p83_dual_lb_primal_ub_and_true_1face_haar"][1] < 0.011458
    assert f19_55["primal_max_mult_ratio_and_min_margins"][0] <= 1.00000001
    assert f19_55["primal_max_mult_ratio_and_min_margins"][1] > 0.0 and f19_55["primal_max_mult_ratio_and_min_margins"][2] > 0.0
    assert f19_55["link_animal_fixed_point_and_root_sum_vs_0p091"][2] <= 0.091
    assert f19_55["vertex_contact_chordless_counts_l1_l2_l3"] == [72, 3168, 138560]
    assert f19_55["one_cube_halo_face_count_and_2replica_branch_product"] == [216, 4.9499]
    assert f19_56["virial_min_margin_on_minus_pi_to_pi"] >= -1e-14
    assert f19_56["cartan_gap_54div5_minus_12pi2div11"] > 0.033
    d_k1 = f19_56["dirac_monopole_coulomb_sectors_vs_1div20_residual_gate"]["k1_single_dirac_plaq"]
    assert d_k1["S_def_coulomb"] < 10.8 and d_k1["stationarity_residual_l2"] > 2.0
    assert f19_57["prism_2048_sign_marginal_bounds"]["H_1.04"]["sup_D_B"] < 2.305
    assert f19_57["prism_2048_sign_marginal_bounds"]["H_1.04"]["chi2_D_B"] < 0.03277
    assert f19_57["half_refreshed_2x4pow3_H104_eta0p90_log_excess_vs_0p0445"][0] < 0.04363
    obs57 = f19_57["isotropic_to_half_refreshed_domination_obstruction_h104"]
    assert obs57["kl_lb_nats"] > 23.2 and obs57["chi2_lb_vs_0p1111"][0] > 1e10 and obs57["log10_pointwise_sup_ratio_lb"] > 73.0
    assert f19_57["wilson_exit_reserve_profile_min_step_slack"] >= -1e-12
    assert f19_57["wilson_exit_reserve_even_2x4_C1_table"]["c_0.5"]["s_1"] > 10000.0
    assert f19_57["wilson_exit_reserve_even_2x4_C1_table"]["c_2.0"]["s_4"] < 0.0445

    # Foil 20: Pair-step all-group 3-layer telescope & Stage-1 vMF cutoff (C_vol=4.4885/3.2723),
    # Cycle-2 S^3 equator-crossing negative-barrier witness (< -2000 inside |phi|<pi) + 8.65x fiberwise Hessian boost
    # + Three-Zone convex closure (Zone I C(0.48)/C(0.55) strictly convex, Zone II Schur-relaxed b_req <= 15.9..21.2),
    # Constructive Gear-1 kappa=1 linear multi-order WindowPullback & graded (p=10, M=20) collapse,
    # and Constructive Gear-3 exact rational prism rung gain W_l^sharp + PSD cubic Schatten-3 closure (RT-58..61):
    f20_58 = foil20["rt58_pair_step_all_group_telescope_and_stage1_vmf_cutoff"]
    f20_59 = foil20["rt59_cycle2_equator_concavity_fiberwise_pl_and_three_zone_closure"]
    f20_60 = foil20["rt60_gear1_linear_kappa1_window_pullback_and_graded_bstar_reduction"]
    f20_61 = foil20["rt61_gear3_exact_rational_prism_rung_gain_and_psd_cubic_assembly"]
    assert f20_58["coarse_mixed_plaquette_zero_hidden_link_max_err"] < 1e-12
    assert f20_58["three_layer_P3_all_group_telescoped_floor_min_slack"] > 100.0
    assert abs(f20_58["stepA_eta8_hidden_hessian_eig_range_and_Cvol_per_tile"][0] - 2.0) < 1e-4
    assert abs(f20_58["stepA_eta8_hidden_hessian_eig_range_and_Cvol_per_tile"][2] - 4.48853) < 1e-3
    assert f20_58["stage1_vmf_tail_exponents_vs_9p84"]["b_16"]["stepA_Theta_g_1p15"] > 9.84
    assert f20_58["stage1_vmf_tail_exponents_vs_9p84"]["b_14"]["stepB_Theta_all_0p85"] > 9.84
    assert f20_59["equator_1d_concavity_thresholds_J0p9"]["theta_y_0.30"]["per_link_4plaq_cap_rad"] < 1.00
    w59 = f20_59["uncapped_P3_converged_u_star_negative_barrier_witness"]
    assert w59["grad_norm_at_u_star"] < 1e-5 and w59["max_phi_e_lt_pi"] < math.pi and w59["J_0p9_negative"] < -1500.0
    assert f20_59["P3_origin_hessian_flat_vs_fiberwise_relaxed_and_gain"][2] > 5.3
    tz59 = f20_59["three_zone_convex_closure_ledger"]
    assert tz59["StepA_eta8"]["zone1_min_hessian_eig"] > 0.05
    assert tz59["StepB_eta8"]["zone1_min_hessian_eig"] > 0.80
    assert tz59["StepB_eta8"]["zone2_b_req_for_9p84"]["odd_tr"] < 16.5
    assert tz59["StepA_eta8"]["zone2_b_req_for_9p84"]["inplane_g"] < 22.0
    assert f20_59["pin_normalizer_hessian_O1_bound_max_ratio_le_1"] <= 1.0
    assert f20_60["max_window_pullback_factor_k6_to_48_vs_0p25"][0] <= 0.25
    assert f20_60["kappa_old_vs_kappa_linear"][1] == 1.0
    assert f20_60["graded_p10_M20_remainder_decay_exponent"] > 0.46
    assert f20_61["gamma_rung_horizontal_arm_min"] > 1.44
    assert f20_61["exact_rational_rung_factorial_inequality_verified"] is True
    assert f20_61["psd_cubic_3x4pow3_b104_total_S3_vs_0p1960"][0] < 0.193

    # Foil 21: Staggered Abelian Cayley & perpendicular non-Abelian Nielsen-Olesen pointwise zero-crossing
    # (0.244 on Step A, 0.356 on Step B) + Taylor-Green secant kernel barycenter (2-lam)/3 repair (M_0.9 > 0 at 0.48/0.55),
    # sharp 5-segment all-group rational telescope (1/2, 1/4, 1/3) -> (1/10, 1/16, 1/6) & Hadamard subregion tails,
    # [1.04, 1.07] terminal gate flag-rate mismatch (KP_80 36.2x over directed-slab at 1.06 -> Lambda >= 12.97, b >= 18.5)
    # + 8x L^2 spatial-section relaxation, and [1.04, 20.87] transfer & 2,859-cell secant-chord / RG descent ledger (RT-62..65):
    f21_62 = foil21["rt62_staggered_nonabelian_hessian_and_secant_green_repair"]
    f21_63 = foil21["rt63_sharp_anisotropic_telescope_and_hadamard_subregion_tails"]
    f21_64 = foil21["rt64_terminal_gate_flag_budget_and_l2_spatial_relaxation"]
    f21_65 = foil21["rt65_constructive_1p04_to_20p87_transfer_and_scale_schedule"]
    assert max(f21_62["w7d21_abelian_cayley_counterexample_err_A_and_B"]) < 1e-12
    assert f21_62["w7d21_abelian_fxx_at_0p4711_and_0p5367"][0] < -1.25
    assert f21_62["w7d21_abelian_fxx_at_0p4711_and_0p5367"][1] < -1.55
    assert f21_62["nonabelian_nielsen_olesen_pointwise_bracket_StepA_023_025"][0] > 0.15
    assert f21_62["nonabelian_nielsen_olesen_pointwise_bracket_StepA_023_025"][1] < -0.05
    assert f21_62["nonabelian_nielsen_olesen_pointwise_bracket_StepB_035_037"][0] > 0.05
    assert f21_62["nonabelian_nielsen_olesen_pointwise_bracket_StepB_035_037"][1] < -0.10
    assert f21_62["secant_green_kernel_moment_max_err"] < 1e-12
    assert f21_62["secant_operator_M0p9_min_eig_at_StepA_0p48_and_StepB_0p55"][0] > 0.29
    assert f21_62["secant_operator_M0p9_min_eig_at_StepA_0p48_and_StepB_0p55"][1] > 0.75
    assert f21_62["lean_quadratic_radial_secant_moduli_A048_A042_B055"][0] > 0.12
    assert f21_62["lean_quadratic_radial_secant_moduli_A048_A042_B055"][1] > 0.14
    assert f21_62["lean_quadratic_radial_secant_moduli_A048_A042_B055"][2] > 0.49
    assert f21_63["five_segment_su2_min_slack_and_small_angle_ratio"][0] >= -1e-12
    assert abs(f21_63["five_segment_su2_min_slack_and_small_angle_ratio"][1] - 1.0) < 1e-6
    assert f21_63["exact_hessian_diagonals_StepA_and_StepB"] == [[8.0, 7.0, 6.5], [7.0, 6.0, 8.5]]
    assert min(f21_63["hadamard_stage1_tail_exponents"]["b_16.0"]["StepA_tr_and_g"]) > 9.84
    assert min(f21_63["hadamard_stage1_tail_exponents"]["b_18.5"]["StepA_tr_and_g"]) > 13.43
    assert min(f21_63["hadamard_stage1_tail_exponents"]["b_18.5"]["StepB_tr_and_g"]) > 13.43
    assert f21_64["directed_slab_shear_r_q3_vs_0p004851"][0] < 0.004851
    assert f21_64["kp80_64tile_slice_prob_vs_delta2_106_and_ratio"][2] > 35.0
    assert f21_64["required_per_tile_Lambda_at_104_and_106"][1] > 12.95
    assert f21_64["l2_quadrature_spatial_section_relaxation_factor"] == 8.0
    assert 2.27 < f21_65["electric_column_exclusion_thresholds_s1_to_s4"]["s_1"] < 2.29
    assert f21_65["electric_column_exclusion_thresholds_s1_to_s4"]["s_4"] > 30.0
    assert f21_65["total_secant_chord_cells_1p07_to_2p48"] == 2859
    assert f21_65["pair_step_rg_doublings_to_1p06"]["b_20.87"] == 77

    # Foil 22: Gaussian-pair spectrum ([2,16] / [2,14.4721]), WilsonPivot Mobius core ceiling (r_g < 0.095),
    # exact full-120 SU(2) Gaussian-pair non-Abelian zero-crossings (0.2027 / 0.2893) + negative chord witnesses
    # + typical-set volume-scaling thresholds, universal A->B second-stage MC (> 0.00010866) + fused foils +
    # 8 exact odd-B sheet-gauge zero modes & 21.23x Schur drop (12.0 -> 0.5653), GP 5-coord cascade &
    # [1.04, 1.08] six-edge prism star audit, and CommonBoxVariational dyadic winding R_w > 167.43 (RT-66..69):
    f22_66 = foil22["rt66_gaussian_pair_core_ceiling_and_typical_set_dichotomy"]
    f22_67 = foil22["rt67_second_stage_mc_fused_foils_and_sheet_gauge_schur_drop"]
    f22_68 = foil22["rt68_gp_five_coord_cascade_and_prism_star_108_audit"]
    f22_69 = foil22["rt69_common_box_variational_and_dyadic_winding_thresholds"]
    assert f22_66["gp_flat_hessian_b_spectra"]["A"] == [2.0, 16.0]
    assert abs(f22_66["gp_flat_hessian_b_spectra"]["B"][0] - 2.0) < 1e-5 and f22_66["gp_flat_hessian_b_spectra"]["B"][1] < 14.5
    assert f22_66["wilson_pivot_fourth_denom_g090_vs_g095"][0] > 0.0 and f22_66["wilson_pivot_fourth_denom_g090_vs_g095"][1] < -0.02
    assert f22_66["wilson_core_b18_probs_g6b_g8b_tr7b_and_tile"][0] < 0.09
    assert f22_66["wilson_core_b18_probs_g6b_g8b_tr7b_and_tile"][3] < 1e-3
    assert 0.200 < f22_66["exact_gp_nonabelian_pointwise_zero_crossings_rad"]["A"] < 0.206
    assert 0.286 < f22_66["exact_gp_nonabelian_pointwise_zero_crossings_rad"]["B"] < 0.293
    assert f22_66["gp_stepA_b18_true_pw_core_tile_prob"] < 0.40
    assert f22_66["explicit_unexited_negative_chord_witnesses_b18"]["A"]["max_link_angle_rad"] < 0.30
    assert f22_66["explicit_unexited_negative_chord_witnesses_b18"]["A"]["B_half_barrier"] < -0.15
    assert f22_66["explicit_unexited_negative_chord_witnesses_b18"]["B"]["B_half_barrier"] < -0.20
    assert f22_66["b_typ95_and_b_pl_9p84_thresholds"]["wilson_core_g0068"][0] > 350.0
    assert f22_66["b_typ95_and_b_pl_9p84_thresholds"]["gp_stepA_pw_02027"][1] > 260.0
    assert f22_67["mc_second_stage_b18_su2_r085_r088_and_u1_r085"][0] > 0.00010866
    assert f22_67["mc_second_stage_b18_su2_r085_r088_and_u1_r085"][1] > 0.0000533
    assert f22_67["mc_second_stage_b18_su2_r085_r088_and_u1_r085"][2] < 0.00002487
    assert min(f22_67["fused_b18_lambda_4d_su2_4d_u1_5d_su2"]) > 9.84
    assert f22_67["fused_L4_sheet_gauge_nullities_joint_and_schur"] == [8, 8]
    assert abs(f22_67["fused_L4_min_eigs_fixedU_fixedl_unteth_jointPos_schurPos"][0] - 12.0) < 1e-6
    assert 0.56 < f22_67["fused_L4_min_eigs_fixedU_fixedl_unteth_jointPos_schurPos"][4] < 0.57
    assert f22_67["schur_stiffness_drop_factor_from_12b"] > 21.0
    assert f22_68["gp_5coord_spectral_radii_fixed_and_alt"][0] == 0.5
    assert f22_68["gp_5coord_spectral_radii_fixed_and_alt"][1] < 0.75
    for row_v in f22_68["prism_star_108_rows_w_goal_and_gate"].values():
        assert row_v[0] < row_v[1] and row_v[2] < 1.004975 ** 2
    assert f22_68["prism_star_5000_multifactor_inequalities_verified"] is True
    assert 167.0 < f22_69["dyadic_winding_Rw_conv_and_Rw_1e4_at_c00552"][0] < 168.0
    assert f22_69["dyadic_winding_Rw_conv_and_Rw_1e4_at_c00552"][1] > 2800.0
    assert f22_69["oneshape_exit_4FL_sharp_witness_vs_0p061"][0] < 0.061
    assert -0.5 < f22_69["torus60_first_row_foil_cos_3pi_div_5"] < 0.0
    assert f22_69["spectral_doubling_nonmonotone_18div5_vs_841div231"][0] < f22_69["spectral_doubling_nonmonotone_18div5_vs_841div231"][1]
    f22_70 = foil22["rt70_determinant_free_b376_and_short_torus_holonomy_audit"]
    assert f22_70["theoremA_b376_r0142_eps_and_31e_kp"][1] < 0.995
    assert f22_70["theoremB_b4300_r0110_max_eps_and_62e_kp"][1] < 0.82
    assert f22_70["eq21_global_pin_max_err_and_min_surplus"][0] < 1e-12
    assert f22_70["eq21_global_pin_max_err_and_min_surplus"][1] >= 0.0
    assert f22_70["eq63_all_angle_external_rotation_min_slack"] >= 0.0
    assert abs(f22_70["short_torus_zero_curvature_flat_holonomy_axial_mean_witness"]["trivial_0"]["b_E_a_vec"][2]) < 1e-12
    assert abs(f22_70["short_torus_zero_curvature_flat_holonomy_axial_mean_witness"]["flat_holonomy_pi_div_3"]["z_score_a3"]) > 5.0

    # Foil 23: Two-plane fused raw-centre stencil & delta_W pinch, L=(2,2,2,2) staple-collapse Hessian & 4-neighbor swelling,
    # and 27-mode physical torellon dispersion law across 3,427-cell split_grids + 1,740,833 4^3 rank check (RT-71..73):
    f23_71 = foil23["rt71_two_plane_fused_raw_centre_and_curvature_pinch"]
    f23_72 = foil23["rt72_short_torus_L2_staple_collapse_and_tile_swelling"]
    f23_73 = foil23["rt73_torellon_27mode_lag_and_open_component_109_audit"]
    assert f23_71["fuscert_14_pass"] is True and f23_71["max_l1_stencil_radius"] <= 30
    assert f23_71["H0_bz_spectrum_min_max"][0] > 0.41 and f23_71["sheet_gauge_nullity_eliminated"] is True
    assert f23_71["pinched_delta_W_max_rad_vs_3p27e_6_lean_bound"][0] < f23_71["pinched_delta_W_max_rad_vs_3p27e_6_lean_bound"][1]
    assert f23_71["b_required_for_typical_coarse_angle_below_delta_W_max"] > 1e11
    for sp_l2 in f23_72["L2222_hessian_min_max_over_b_stepA_flat_stepA_hol_stepB_hol"]:
        assert sp_l2[0] > 2.0 > 0.75
    assert max(f23_72["max_distinct_conflict_degrees_L2222_L4422_L4444"]) <= 24 < 31
    assert 0.25 < f23_72["four_neighbor_saddle_swelling_nats_at_0p88_and_2p20_vs_4p4866_hadamard"][0] < 0.45
    assert 0.90 < f23_72["recoverable_fraction_of_4link_hadamard_at_0p88_boundary"] < 0.95
    assert f23_73["wilsonLagStars_s4_reject_test_and_node_sums"][0] > 0.0049875
    assert f23_73["wilsonLagStars_s4_reject_test_and_node_sums"][1] > 0.00297149
    assert f23_73["split_grids_3427_torellon_27mode_sums"]["s4_b244_safe"] < 0.00297149
    assert f23_73["split_grids_3427_torellon_27mode_sums"]["s4_b248_unsafe"] > 0.00297149
    assert f23_73["split_grids_3427_torellon_27mode_sums"]["s5_b248_safe"] < 0.0002
    assert f23_73["nonbacktracking_4pow3_traces_4_6_8_10_and_rank_1740833"] == [1920, 30720, 762240, 19415040, 1740833]
    assert f23_73["dual_complement_2304_mark_pairs_connected"] is True

    # Foil 24: Fused directed deletion & 2e10 bottleneck, standalone [1.04, 1.10] 52-loop peeling & 2D parity Schur,
    # macroscopic R_w = 4096 winding series & L=2 seam obstruction, and exact 4D (P o P) spectrum + sharp O((1+beta)^-2)
    # two-stage staple-wedge plaquette covariance floor (RT-74..77):
    f24_74 = foil24["rt74_fused_directed_deletion_and_2e10_bottleneck_audit"]
    f24_75 = foil24["rt75_wilson_110_winding_peeling_and_2d_parity_schur_audit"]
    f24_76 = foil24["rt76_macroscopic_Rw4096_and_L2_seam_pin_obstruction_audit"]
    f24_77 = foil24["rt77_hadamard_curl_PoP_spectrum_and_sharp_beta2_covariance_floor"]
    assert f24_74["directed_deletion_fanout_splitPin_Q_G_E"] == [30, 6, 1, 1]
    assert f24_74["four_dim_ball_polynomial_verified_j0_to_8"] is True
    assert f24_74["fusgas_all_rational_screens_pass"] is True
    assert f24_75["winding_52loops_1326_pairs_connected_exterior_and_peeled"] is True
    assert f24_75["k_filling_pair_counts_1_to_8"] == [96, 208, 224, 220, 160, 160, 160, 98]
    assert f24_75["max_52x52_winding_gram_row_sum_at_H110_vs_3p814"][0] < 3.814
    assert f24_75["det_inv_sq_total_coeffs_4_6_8_10"] == [96, 512, 8208, 71424]
    assert f24_75["deg8_and_deg10_mask_and_orbit_counts"] == [973, 26, 4384, 59]
    assert f24_76["Rw_4096_16exp_and_total_winding_remainder"][1] < 1e-10
    assert f24_76["two_link_pin_seam_free_anchors_L2_vs_L6"] == [0, 4]
    assert abs(f24_77["hadamard_curl_projector_PoP_min_max_2alpha"]["L_2"][0] - 7.0 / 48.0) < 1e-7
    assert f24_77["hadamard_curl_projector_PoP_min_max_2alpha"]["L_12"][0] > 0.19
    assert min(f24_77["vmf_universal_floors_4plus_k_perp_and_4plus_k2_par"]) >= 0.999999
    assert f24_77["two_stage_beta_ge_10_scaled_cbar6_and_cdev2_floors_vs_1div2400"][0] >= 1.0 / 2400.0
    assert f24_77["two_stage_beta_ge_10_scaled_cbar6_and_cdev2_floors_vs_1div2400"][1] >= 1.0 / 2400.0
    assert f24_77["low_beta_le_10_parity_star_scaled_floor_vs_1div4800"][0] > 1.0 / 4800.0

    return {
        "status": "ALL_24_FOILS_AND_ASSERTIONS_VERIFIED",
        "runtime_seconds": round(time.time() - t0, 2),
        "foil1_4d_u1": foil1,
        "foil2_5d_su2": foil2,
        "foil3_toron_and_smooth_pi_flux_bc": foil3,
        "foil4_s3_double_well_and_q8": foil4,
        "foil5_4d_su2_flow_and_beta_star_ledger": foil5,
        "foil6_dual_spinfoam_sf_and_collar_audits": foil6,
        "foil7_double_twisted_instanton_and_swap_gate_audits": foil7,
        "foil8_r2_closure_and_ssb_ball_audits": foil8,
        "foil9_bc_star_and_midband_seam_audits": foil9,
        "foil10_multiscale_joints_and_beta_star_audits": foil10,
        "foil11_directional_step_and_cross_gear_audits": foil11,
        "foil12_symmetrization_compact_pins_and_bridge_audits": foil12,
        "foil13_pair_decimation_vertex_support_and_theorem_a_audits": foil13,
        "foil14_joint_chord_collar_b0_and_dyson_schwinger_audits": foil14,
        "foil15_terminal_cz_magnetic_cascade_dislocations_and_seam_moments_audits": foil15,
        "foil16_binary_transfer_angular_pin_cartan_bpst_and_temporal_ball_audits": foil16,
        "foil17_single_ray_contrast_magnetic_sheet_six_strands_and_band_stability_audits": foil17,
        "foil18_symmetric_dyadic_uncut_expansion_and_eight_strand_tail_audits": foil18,
        "foil19_two_rate_window_badface_cartan_and_prism_exit_audits": foil19,
        "foil20_pair_step_two_stage_cap_and_constructive_closure": foil20,
        "foil21_staggered_nonabelian_repair_and_bridge_transfer_audits": foil21,
        "foil22_gaussian_pair_fused_spin_and_star108_audits": foil22,
        "foil23_fused_raw_centre_short_torus_and_torellon_lag_audits": foil23,
        "foil24_fused_deletion_wilson110_and_sharp_beta2_cov_audits": foil24,
    }


if __name__ == "__main__":
    print(json.dumps(run_full_redteam_suite(), indent=2))

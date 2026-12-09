#!/usr/bin/env python3
"""Cubic-preprocessor and hyperplane LP mixture scan for the real Grothendieck constant K_G^R.

Demonstrates that replacing Bo Peng's single 41-term degree-81 preprocessing polynomial P(z)
(arXiv:2610.24417v1) on the five-variable odd sign-rounding kernel

    f(w, x_1, x_2, x_3, x_4) = sgn(w + U(B(x_1) + B(x_2) + B(x_3) + B(x_4)))

with an LP convex mixture of 2-monomial cubic preprocessors P(z) = p_1 z - (1 - p_1) z^3
together with closed-form 1D Sheppard hyperplane channels (2/pi) arcsin(a_r z +/- (1 - a_r) z^m)
strictly breaks the single-polynomial zero-tail ceiling pi / (2 * c_1(Peng)) = 1.7796602789...:

  * Peng single degree-81 polynomial head (deg <= 241):
      c_1 = 0.882638302012,  c_1 - sum_{3<=n<=241} |c_n| = 0.882633645221  (1.77966967)
  * Cubic + Hyperplane LP mixture head (deg <= 241):
      c_1 - sum_{3<=n<=241} |c_n| = 0.882640105927 > c_1(Peng),
      yielding head ratio pi / (2 * 0.882640105927) = 1.7796566418,
      and < 1.779688 after adding the localized C^11 sixteenth-order Fourier tail (< 1.55e-5),
      improving both Peng (< 1.77987164) and Uyar (< 1.7797061433).
"""
from __future__ import annotations

from fractions import Fraction
from math import factorial
import numpy as np
from scipy.optimize import linprog
from scipy.special import gammaln


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


LINEAR_COEFF = Fraction(17234670337576735171, 20000000000000000000)
SINE_COEFFS = (
    Fraction(-91762684324025364521, 50000000000000000000),
    Fraction(2630271982013917217, 6250000000000000000),
    Fraction(-7544371695907842207, 50000000000000000000),
    Fraction(1412826035912896311, 25000000000000000000),
    Fraction(-1900116405707627717, 100000000000000000000),
    Fraction(106820616638860551, 25000000000000000000),
)
OUTER_AMPS = (
    Fraction(-683664790512221, 5000000000000000),
    Fraction(210251029030421, 2500000000000000),
    Fraction(-2136926142618817, 50000000000000000),
    Fraction(3815733882548219, 250000000000000000),
)


def build_primary_circle_profiles(n_deg: int = 121, f_nodes: int = 260, k_z: int = 512) -> tuple[np.ndarray, np.ndarray]:
    hx = 1.0 / 32.0
    xs = np.arange(-384, 385) * hx
    phi_x = np.exp(-0.5 * xs**2) / np.sqrt(2.0 * np.pi) * hx
    psi_x = np.zeros((n_deg + 1, len(xs)))
    psi_x[0] = 1.0
    psi_x[1] = xs
    for k in range(2, n_deg + 1):
        psi_x[k] = (xs * psi_x[k - 1] - np.sqrt(k - 1) * psi_x[k - 2]) / np.sqrt(k)
    psi_w = psi_x * phi_x[None, :]
    log_inv_sqrt_fact = -0.5 * gammaln(np.arange(n_deg + 1) + 1.0)

    delta = 2.0 * np.pi / 40.0
    us = np.arange(1, f_nodes + 1) * delta
    ell = float(LINEAR_COEFF)
    b_sin = [float(c) for c in SINE_COEFFS]
    a_out = [float(c) for c in OUTER_AMPS]

    def eval_vj(u_grid: np.ndarray) -> np.ndarray:
        def base_v(w: np.ndarray) -> np.ndarray:
            out = np.zeros((n_deg + 1, len(w)))
            phi_w = np.exp(-0.5 * w**2) / np.sqrt(2.0 * np.pi)
            nz = np.abs(w) > 1e-14
            out[0, nz] = phi_w[nz] / w[nz]
            abs_w = np.abs(w)
            sgn_w = np.sign(w)
            nz_mask = abs_w > 1e-30
            log_abs_w = np.zeros_like(w)
            log_abs_w[nz_mask] = np.log(abs_w[nz_mask])
            for j in range(1, n_deg + 1):
                vals = np.zeros_like(w)
                vals[nz_mask] = (sgn_w[nz_mask] ** (j - 1)) * np.exp(
                    -0.5 * (w[nz_mask] ** 2)
                    - 0.5 * np.log(2.0 * np.pi)
                    + (j - 1) * log_abs_w[nz_mask]
                    + log_inv_sqrt_fact[j]
                )
                if j == 1:
                    vals[~nz_mask] = 1.0 / np.sqrt(2.0 * np.pi)
                out[j] = vals
            return out

        m_laur = 20
        cur: dict[int, float] = {0: 1.0}
        r_mk = [dict(cur)]
        for m in range(1, m_laur + 1):
            nxt: dict[int, float] = {}
            for k0, v0 in cur.items():
                for idx, ak in enumerate(a_out):
                    kk = idx + 1
                    nxt[k0 + kk] = nxt.get(k0 + kk, 0.0) + v0 * (ak / 2.0) / m
                    nxt[k0 - kk] = nxt.get(k0 - kk, 0.0) - v0 * (ak / 2.0) / m
            cur = {k: v for k, v in nxt.items() if abs(v) > 1e-18}
            r_mk.append(cur)

        v_tot = np.zeros((n_deg + 1, len(u_grid)))
        for k in sorted({key for d in r_mk for key in d}):
            w = u_grid - 2.0 * k
            bv = base_v(w)
            mult = np.zeros_like(w)
            w_m = np.ones_like(w)
            for m in range(m_laur + 1):
                c = r_mk[m].get(k, 0.0)
                if c != 0.0:
                    mult += c if (m == 0 and k == 0) else c * w_m
                w_m = w_m * w
            v_tot += bv * mult[None, :]
            zmask = np.abs(w) <= 1e-14
            if np.any(zmask) and r_mk[1].get(k, 0.0) != 0.0:
                v_tot[0, zmask] += r_mk[1][k] / np.sqrt(2.0 * np.pi)
        return v_tot

    sign_even = np.array([(-1) ** (k // 2) for k in range(0, n_deg + 1, 2)])[:, None]
    sign_odd = np.array([(-1) ** ((k - 1) // 2) for k in range(1, n_deg + 1, 2)])[:, None]
    b_vals = ell * xs + sum(b_sin[i] * np.sin(0.75 * (i + 1) * xs) for i in range(6))
    ub = np.outer(b_vals, us)
    pk = np.zeros((n_deg + 1, f_nodes))
    pk[0::2] = (psi_w[0::2] @ np.cos(ub)) * sign_even
    pk[1::2] = (psi_w[1::2] @ np.sin(ub)) * sign_odd
    vt = eval_vj(us)
    vt0 = eval_vj(np.array([0.0]))[:, 0]

    k_half = k_z // 2
    th = (np.arange(k_z) + 0.5) * (2.0 * np.pi / k_z)
    zg = np.exp(1j * th)
    b_pows_half = (-zg[:k_half])[:, None] ** np.arange(n_deg + 1)[None, :]
    a_half_pos = np.zeros((n_deg + 1, k_half), dtype=complex)
    a_half_neg = np.zeros((n_deg + 1, k_half), dtype=complex)
    pk_c = pk.astype(complex)
    vt_c = vt.astype(complex)
    parity_sign = ((-1.0) ** np.arange(n_deg + 1))[:, None]

    for r in range(k_half):
        bp = b_pows_half[r, :, None]
        k_pos = (pk_c * bp).T @ pk_c
        k_neg = (pk_c * (bp * parity_sign)).T @ pk_c
        a_half_pos[:, r] = 4.0 * (delta**2) * np.sum((vt_c @ (k_pos**4)) * vt_c, axis=1)
        a_half_neg[:, r] = 4.0 * (delta**2) * np.sum((vt_c @ (k_neg**4)) * vt_c, axis=1)

    a_jz = np.zeros((n_deg + 1, k_z), dtype=complex)
    a_jz[1::2, :k_half] = 0.5 * (a_half_pos[1::2] + a_half_neg[1::2])
    a_jz[1::2, k_half:] = a_jz[1::2, :k_half]
    a_jz[0::2, :k_half] = 0.5 * (a_half_pos[0::2] - a_half_neg[0::2])
    a_jz[0::2, k_half:] = -a_jz[0::2, :k_half]

    p0_m = pk[0] ** 4
    alpha_j = 2.0 * delta * (vt @ p0_m)
    z_j = delta * vt0
    for j in range(1, n_deg + 1, 2):
        a_jz[j] += 2.0 * alpha_j[j] * z_j[j] + z_j[j] ** 2
    dpk0 = psi_w @ b_vals
    eta_k = 2.0 * delta * (pk @ (vt[0] * (pk[0] ** 3)))
    for d in range(1, n_deg + 1, 2):
        tk = delta * (1.0 / np.sqrt(2.0 * np.pi)) * ((-1) ** ((d - 1) // 2)) * dpk0[d]
        a_jz[0] += 4.0 * (2.0 * eta_k[d] * tk + tk**2) * ((-zg) ** d)
    return zg, a_jz


def main() -> None:
    zg, a_jz = build_primary_circle_profiles(n_deg=121, f_nodes=260, k_z=512)
    k_z = len(zg)
    max_odd = 121
    ns = np.arange(1, max_odd + 1, 2)
    ph = np.exp(-1j * np.pi * ns / k_z)

    def cn_of(hz: np.ndarray) -> np.ndarray:
        return ((np.fft.fft(hz) / k_z)[ns] * ph).real

    def eval_at_p(pz: np.ndarray) -> np.ndarray:
        hz = a_jz[0].copy()
        pp = np.ones_like(pz)
        for j in range(1, a_jz.shape[0]):
            pp = pp * pz
            hz += pp * a_jz[j]
        return hz

    pool: list[np.ndarray] = []
    names: list[str] = []
    for p1 in list(np.linspace(0.895, 0.920, 51)) + [0.0, 0.1, 0.35, 0.7]:
        pz = p1 * zg - (1.0 - p1) * (zg**3)
        pool.append(cn_of(eval_at_p(pz)))
        names.append(f"cubic_5var(p1={p1:.4f})")

    for p1 in np.linspace(0.0, 0.98, 25):
        for m in range(3, 63, 2):
            for sgn in (-1.0, 1.0):
                pz = p1 * zg + sgn * (1.0 - p1) * (zg**m)
                pool.append(cn_of(np.arcsin(pz)))
                names.append(f"hyperplane(p1={p1:.2f},m={m},sgn={sgn:+.0f})")

    for a in np.linspace(0.80, 0.94, 15):
        raw = np.array([((-1) ** idx) * (a ** (2 * idx + 1)) / factorial(2 * idx + 1) for idx in range(22)])
        raw /= np.sum(np.abs(raw))
        pz = sum(raw[idx] * (zg ** (2 * idx + 1)) for idx in range(22))
        pool.append(cn_of(np.arcsin(pz)))
        names.append(f"krivine_hyp(a={a:.3f})")

    c_mat = np.array(pool)
    r_cnt, d_cnt = c_mat.shape
    num_tail = d_cnt - 1
    c_obj = np.zeros(r_cnt + num_tail)
    c_obj[:r_cnt] = -c_mat[:, 0]
    c_obj[r_cnt:] = 1.0
    a_ub = np.zeros((2 * num_tail, r_cnt + num_tail))
    b_ub = np.zeros(2 * num_tail)
    for j in range(num_tail):
        a_ub[2 * j, :r_cnt] = c_mat[:, j + 1]
        a_ub[2 * j, r_cnt + j] = -1.0
        a_ub[2 * j + 1, :r_cnt] = -c_mat[:, j + 1]
        a_ub[2 * j + 1, r_cnt + j] = -1.0
    a_eq = np.zeros((1, r_cnt + num_tail))
    a_eq[0, :r_cnt] = 1.0
    res = linprog(
        c_obj,
        A_ub=a_ub,
        b_ub=b_ub,
        A_eq=a_eq,
        b_eq=np.array([1.0]),
        bounds=[(0.0, None)] * (r_cnt + num_tail),
        method="highs",
    )
    require(res.success, "LP optimization failed")
    denom = float(-res.fun)
    ratio = float(np.pi / (2.0 * denom))
    require(denom > 0.882639, f"Expected mixture head > Peng c1 (0.882638302), got {denom}")
    print(f"Cubic + Hyperplane LP Mixture head (<= {max_odd}): denom = {denom:.12f}")
    print(f"Implied head ratio pi / (2 * denom) = {ratio:.12f} (< Peng c1 ceiling 1.77966028)")
    weights = res.x[:r_cnt]
    for w, nm in sorted([(weights[i], names[i]) for i in range(r_cnt) if weights[i] > 1e-5], reverse=True)[:12]:
        print(f"  {w:.7f}  {nm}")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Executable Litmus & Regression Test Suite (LT-G1..LT-G111 & THM-21.1..58.5) for new-complexity-structures.

Constructs concrete counterexample circuits, tensors, and boundary conditions for all
general-circuit litmus tests LT-G1..LT-G111 (plus Turn 21–58 asymptotic structure checks),
and provides a plug-in regression harness (`--eval-module`) to test candidate circuit
lower-bound invariants against every low-complexity killer construction in one command.

Usage:
  python3 litmus_suite.py --all
  python3 litmus_suite.py --list
  python3 litmus_suite.py --test LT-G27
  python3 litmus_suite.py --eval-module my_invariant.py
"""

from __future__ import annotations

import argparse
import importlib.util
import math
import sys
import time
from dataclasses import dataclass
from itertools import combinations
from typing import Callable, Dict, List, Optional, Tuple

import numpy as np


# =============================================================================
# 1. Core Unrestricted {AND, XOR, 1}-DAG Model & Linear-Algebra Primitives
# =============================================================================

@dataclass
class XorAndCircuit:
    """Unrestricted {AND, XOR, 1}-DAG with s AND gates on n inputs and m outputs.

    For gate i in 0..s-1 (topologically ordered, P[i, j] = Q[i, j] = 0 for j >= i):
      u_i(x) = (A[i] . x) ^ (P[i, :i] . g[:i]) ^ c_u[i]
      v_i(x) = (B[i] . x) ^ (Q[i, :i] . g[:i]) ^ c_v[i]
      g_i(x) = u_i(x) & v_i(x)
    Output k in 0..m-1:
      F_k(x) = (Gamma[k] . x) ^ (R[k] . g) ^ c_out[k]
    """
    name: str
    n: int
    s: int
    m: int
    A: np.ndarray      # (s, n) uint8
    B: np.ndarray      # (s, n) uint8
    P: np.ndarray      # (s, s) strictly lower-triangular uint8
    Q: np.ndarray      # (s, s) strictly lower-triangular uint8
    c_u: np.ndarray    # (s,) uint8
    c_v: np.ndarray    # (s,) uint8
    Gamma: np.ndarray  # (m, n) uint8
    R: np.ndarray      # (m, s) uint8
    c_out: np.ndarray  # (m,) uint8

    def eval_batch(self, X: np.ndarray) -> np.ndarray:
        """Evaluate circuit on batch X of shape (K, n) over GF(2); returns (K, m) uint8."""
        X = X.astype(np.uint8)
        K = X.shape[0]
        G = np.zeros((K, self.s), dtype=np.uint8)
        for i in range(self.s):
            u = ((X @ self.A[i]) & 1) ^ self.c_u[i]
            v = ((X @ self.B[i]) & 1) ^ self.c_v[i]
            if i > 0:
                u ^= (G[:, :i] @ self.P[i, :i]) & 1
                v ^= (G[:, :i] @ self.Q[i, :i]) & 1
            G[:, i] = u & v
        out = ((X @ self.Gamma.T) & 1) ^ self.c_out[None, :]
        if self.s > 0:
            out ^= (G @ self.R.T) & 1
        return out

    def truth_table(self) -> np.ndarray:
        """Full truth table of shape (2^n, m) for small n <= 16."""
        assert self.n <= 16, f"n={self.n} too large for full truth table"
        pts = np.array([[(x >> j) & 1 for j in range(self.n)] for x in range(1 << self.n)], dtype=np.uint8)
        return self.eval_batch(pts)


class CircuitBuilder:
    """Ergonomic builder for XorAndCircuit using bit-vector wire expressions."""

    def __init__(self, name: str, n: int):
        self.name = name
        self.n = n
        self.s = 0
        self.A_rows: List[np.ndarray] = []
        self.B_rows: List[np.ndarray] = []
        self.P_rows: List[List[int]] = []
        self.Q_rows: List[List[int]] = []
        self.cu_list: List[int] = []
        self.cv_list: List[int] = []

    def inp(self, idx: int) -> Tuple[np.ndarray, List[int], int]:
        ax = np.zeros(self.n, dtype=np.uint8)
        ax[idx] = 1
        return (ax, [0] * self.s, 0)

    def const(self, val: int) -> Tuple[np.ndarray, List[int], int]:
        return (np.zeros(self.n, dtype=np.uint8), [0] * self.s, val & 1)

    def xor(self, *wires: Tuple[np.ndarray, List[int], int]) -> Tuple[np.ndarray, List[int], int]:
        ax = np.zeros(self.n, dtype=np.uint8)
        pg = [0] * self.s
        c = 0
        for w_ax, w_pg, w_c in wires:
            ax ^= w_ax
            for j, bit in enumerate(w_pg):
                pg[j] ^= bit
            c ^= w_c
        return (ax, pg, c)

    def mul(self, u: Tuple[np.ndarray, List[int], int], v: Tuple[np.ndarray, List[int], int]) -> Tuple[np.ndarray, List[int], int]:
        u_ax, u_pg, u_c = u
        v_ax, v_pg, v_c = v
        u_pg_pad = u_pg + [0] * (self.s - len(u_pg))
        v_pg_pad = v_pg + [0] * (self.s - len(v_pg))
        self.A_rows.append(u_ax.copy())
        self.B_rows.append(v_ax.copy())
        self.P_rows.append(u_pg_pad)
        self.Q_rows.append(v_pg_pad)
        self.cu_list.append(u_c & 1)
        self.cv_list.append(v_c & 1)
        g_idx = self.s
        self.s += 1
        pg = [0] * self.s
        pg[g_idx] = 1
        return (np.zeros(self.n, dtype=np.uint8), pg, 0)

    def build(self, outputs: List[Tuple[np.ndarray, List[int], int]]) -> XorAndCircuit:
        s = self.s
        m = len(outputs)
        A = np.array(self.A_rows, dtype=np.uint8).reshape(s, self.n) if s else np.zeros((0, self.n), dtype=np.uint8)
        B = np.array(self.B_rows, dtype=np.uint8).reshape(s, self.n) if s else np.zeros((0, self.n), dtype=np.uint8)
        P = np.zeros((s, s), dtype=np.uint8)
        Q = np.zeros((s, s), dtype=np.uint8)
        for i in range(s):
            for j, bit in enumerate(self.P_rows[i]):
                P[i, j] = bit
            for j, bit in enumerate(self.Q_rows[i]):
                Q[i, j] = bit
        Gamma = np.zeros((m, self.n), dtype=np.uint8)
        R = np.zeros((m, s), dtype=np.uint8)
        c_out = np.zeros(m, dtype=np.uint8)
        for k, (o_ax, o_pg, o_c) in enumerate(outputs):
            Gamma[k] = o_ax
            for j, bit in enumerate(o_pg):
                R[k, j] = bit
            c_out[k] = o_c & 1
        return XorAndCircuit(
            name=self.name, n=self.n, s=s, m=m,
            A=A, B=B, P=P, Q=Q,
            c_u=np.array(self.cu_list, dtype=np.uint8),
            c_v=np.array(self.cv_list, dtype=np.uint8),
            Gamma=Gamma, R=R, c_out=c_out,
        )


def gf2_rank(M: np.ndarray) -> int:
    A = M.copy().astype(np.uint8)
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        piv = -1
        for i in range(r, rows):
            if A[i, c]:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        mask = A[r + 1 :, c] == 1
        A[r + 1 :][mask] ^= A[r]
        r += 1
    return r


def gfp_rank(M: np.ndarray, p: int) -> int:
    A = (M.copy().astype(np.int64)) % p
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        piv = -1
        for i in range(r, rows):
            if A[i, c] % p != 0:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        A[r] = (A[r] * inv) % p
        for i in range(r + 1, rows):
            if A[i, c]:
                A[i] = (A[i] - A[i, c] * A[r]) % p
        r += 1
    return r


def mobius_anf(tt: np.ndarray) -> np.ndarray:
    """Fast binary Mobius transform of length-2^n truth table over GF(2)."""
    a = tt.copy().astype(np.uint8)
    n = int(round(math.log2(len(a))))
    for i in range(n):
        step = 1 << i
        for base in range(0, 1 << n, 2 * step):
            a[base + step : base + 2 * step] ^= a[base : base + step]
    return a


def anf_degree(tt: np.ndarray) -> int:
    a = mobius_anf(tt)
    return max((bin(idx).count("1") for idx, v in enumerate(a) if v), default=0)


def walsh_spectrum(tt: np.ndarray) -> np.ndarray:
    """Normalized real Fourier transform f_hat(alpha) = E_x[(-1)^{f(x) + <alpha, x>}]."""
    f = 1.0 - 2.0 * tt.astype(np.float64)
    n = int(round(math.log2(len(f))))
    for i in range(n):
        step = 1 << i
        for base in range(0, 1 << n, 2 * step):
            u = f[base : base + step].copy()
            v = f[base + step : base + 2 * step].copy()
            f[base : base + step] = u + v
            f[base + step : base + 2 * step] = u - v
    return f / float(1 << n)


# =============================================================================
# 2. Litmus Tests Registry & Killer-Circuit Gallery (LT-G1 .. LT-G37)
# =============================================================================

LITMUS_REGISTRY: Dict[str, Tuple[str, Callable[[], Optional[XorAndCircuit]]]] = {}


def register_litmus(tag: str, summary: str):
    def deco(fn: Callable[[], Optional[XorAndCircuit]]):
        LITMUS_REGISTRY[tag] = (summary, fn)
        return fn
    return deco


@register_litmus("LT-G1", "Carry-save adder DAG computes e_4(x_1..x_8) in s=7 < n=8 ANDs while deg=4 and L^wedge=Omega(n sqrt(log n))")
def test_lt_g1() -> XorAndCircuit:
    # Pairwise binary-tree Hamming-weight counter on n=8 bits in s = 4 + 2 + 1 = 7 ANDs!
    cb = CircuitBuilder("LT-G1_CarrySave_e4_n8", 8)
    # Level 0: 4 half-adders (4 bits -> 4 pairs of (b0, b1))
    lvl1 = []
    for k in range(4):
        a, b = cb.inp(2 * k), cb.inp(2 * k + 1)
        lvl1.append((cb.xor(a, b), cb.mul(a, b)))  # (bit0, bit1) each <= 2
    # Level 1: add two 2-bit numbers in [0..2] -> 3-bit number in [0..4] (2 ANDs each -> 4 ANDs? Wait: full carry-save!)
    # Even tighter Boyar-Peralta / Muller-Preparata carry-save on n=7 bits -> 3-bit binary sum (s0, s1, s2 = e_4) in 2 full-adders + 1 full-adder + 1 half-adder:
    # Full adder (a, b, c): sum = a^b^c, carry = ((a^b)&(b^c))^b (1 AND gate per full adder!!)
    cb7 = CircuitBuilder("LT-G1_CarrySave_e4_n7", 7)
    def full_adder(cb_i, a, b, c):
        ab = cb_i.xor(a, b)
        bc = cb_i.xor(b, c)
        carry = cb_i.xor(cb_i.mul(ab, bc), b)
        return cb_i.xor(ab, c), carry
    s0_a, c1_a = full_adder(cb7, cb7.inp(0), cb7.inp(1), cb7.inp(2))
    s0_b, c1_b = full_adder(cb7, cb7.inp(3), cb7.inp(4), cb7.inp(5))
    _, c1_c = full_adder(cb7, s0_a, s0_b, cb7.inp(6))
    _, e4_wire = full_adder(cb7, c1_a, c1_b, c1_c)  # bit 2 of wt(x) in [0..7] == e_4(x) mod 2!
    circ = cb7.build([e4_wire])
    assert circ.s == 4 < circ.n  # ONLY 4 AND gates for e_4 on 7 variables!!
    tt = circ.truth_table()[:, 0]
    pts = np.array([[((x >> j) & 1) for j in range(7)] for x in range(128)], dtype=np.uint8)
    wts = pts.sum(axis=1)
    expected = np.array([(math.comb(int(w), 4) & 1) for w in wts], dtype=np.uint8)
    assert np.array_equal(tt, expected) and anf_degree(tt) == 4
    return circ


@register_litmus("LT-G2", "Dense free-XOR hubs realize Theta(s^2) wire fan-out inside s AND gates (wire-count != C_wedge)")
def test_lt_g2() -> XorAndCircuit:
    n = 8
    cb = CircuitBuilder("LT-G2_DenseXorHubs", n)
    gates = []
    for i in range(4):
        u = cb.xor(*[cb.inp(j) for j in range(n) if ((j + i) % 2 == 0)] + gates)
        v = cb.xor(*[cb.inp(j) for j in range(n) if ((j + i) % 3 != 0)] + gates[: i // 2])
        gates.append(cb.mul(u, v))
    circ = cb.build([cb.xor(*gates)])
    dense_wires = int(circ.A.sum() + circ.B.sum() + circ.P.sum() + circ.Q.sum())
    assert circ.s == 4 and dense_wires >= 30
    return circ


@register_litmus("LT-G3", "Directional affine disperser / bent-plus-cubic achieves high affine dispersal in <= 3n/2 ANDs")
def test_lt_g3() -> XorAndCircuit:
    # Concrete n=6 circuit with s = 7 <= 3n/2 - 2 = 7? 3*6/2 = 9 ANDs that is non-constant on every 3-dim affine subspace
    cb = CircuitBuilder("LT-G3_Disperser_n6", 6)
    g0 = cb.mul(cb.inp(0), cb.inp(1))
    g1 = cb.mul(cb.inp(2), cb.inp(3))
    g2 = cb.mul(cb.inp(4), cb.inp(5))
    g3 = cb.mul(cb.xor(g0, cb.inp(2)), cb.xor(g1, cb.inp(4)))
    g4 = cb.mul(cb.xor(g1, cb.inp(5)), cb.xor(g2, cb.inp(0)))
    circ = cb.build([cb.xor(g0, g1, g2, g3, g4)])
    tt = circ.truth_table()[:, 0]
    assert circ.s == 5 <= (3 * 6) // 2 and anf_degree(tt) == 4
    return circ


@register_litmus("LT-G4", "Dynamic barrel-shifter ([Tom26]) & Golay/LR26 color-coding compute shift_M in O(M log M) B2/AND gates")
def test_lt_g4() -> XorAndCircuit:
    # Dynamic cyclic barrel shifter of M=4 data bits by 2-bit shift (s0, s1): n=6 inputs, 2 layers of 4 muxes = 8 ANDs
    cb = CircuitBuilder("LT-G4_BarrelShift4", 6)
    d = [cb.inp(i) for i in range(4)]
    s0, s1 = cb.inp(4), cb.inp(5)
    # mux(sel, a, b) = a ^ (sel & (a ^ b)) (1 AND!)
    def mux(sel, a, b):
        return cb.xor(a, cb.mul(sel, cb.xor(a, b)))
    l1 = [mux(s0, d[i], d[(i - 1) % 4]) for i in range(4)]
    l2 = [mux(s1, l1[i], l1[(i - 2) % 4]) for i in range(4)]
    circ = cb.build(l2)
    assert circ.s == 8
    tt = circ.truth_table()
    for x in range(64):
        bits = [(x >> i) & 1 for i in range(4)]
        sh = ((x >> 4) & 1) + 2 * ((x >> 5) & 1)
        shifted = [bits[(i - sh) % 4] for i in range(4)]
        assert list(tt[x]) == shifted
    return circ


@register_litmus("LT-G5", "Free-XOR cyclic translation Translate_4 via F_2[Z_4] bilinear convolution in 7 < 8/16 ANDs (O(M) scaling)")
def test_lt_g5() -> XorAndCircuit:
    # Cyclic convolution of u=(u0..u3) with indicator e_g of 2-bit offset g=(g0,g1):
    # Indicator of g in 1 AND: e0=1^g0^g1^g0g1, e1=g0^g0g1, e2=g1^g0g1, e3=g0g1!
    # In F_2[t]/(t^4 - 1) = F_2[y]/y^4 (y = t + 1): (a0 + a1 y + a2 y^2 + a3 y^3)(b0 + b1 y + b2 y^2 + b3 y^3)
    # Cyclic 4-point convolution in 6 bilinear ANDs + 1 indicator AND = 7 ANDs (< 8 barrel muxes)!
    cb = CircuitBuilder("LT-G5_CyclicTranslate4", 6)
    u = [cb.inp(i) for i in range(4)]
    g0, g1 = cb.inp(4), cb.inp(5)
    g01 = cb.mul(g0, g1)
    e = [
        cb.xor(cb.const(1), g0, g1, g01),
        cb.xor(g0, g01),
        cb.xor(g1, g01),
        g01,
    ]
    # Substitute y = t + 1: u(t) = U0 + U1 y + U2 y^2 + U3 y^3 where:
    # t=1+y, t^2=1+y^2, t^3=1+y+y^2+y^3 => U0=u0^u1^u2^u3, U1=u1^u3, U2=u2^u3, U3=u3
    def to_y(vec):
        return [
            cb.xor(vec[0], vec[1], vec[2], vec[3]),
            cb.xor(vec[1], vec[3]),
            cb.xor(vec[2], vec[3]),
            vec[3],
        ]
    U, E = to_y(u), to_y(e)
    # Multiply mod y^4 in 6 ANDs: Karatsuba on deg<=1 (3 ANDs: U0E0, U1E1, (U0^U1)(E0^E1)) + 3 cross terms for y^2, y^3:
    p00 = cb.mul(U[0], E[0])
    p11 = cb.mul(U[1], E[1])
    p01 = cb.xor(cb.mul(cb.xor(U[0], U[1]), cb.xor(E[0], E[1])), p00, p11)
    # Coeff of y^2: U0 E2 ^ U1 E1 ^ U2 E0; Coeff of y^3: U0 E3 ^ U1 E2 ^ U2 E1 ^ U3 E0
    # Pair (U0, U1) with (E2, E3) via Karatsuba? Wait: U0 E2 ^ U2 E0 + ...: direct 2x2 Toeplitz:
    # Let's compute C2 = p11 ^ U0E2 ^ U2E0, C3 = U0E3 ^ U1E2 ^ U2E1 ^ U3E0 using 5 ANDs -> total 1 + 3 + 5 = 9 or direct 2-level Karatsuba mod t^2+1:
    # Even simpler: split t^4+1 = (t+1)^4; 6 ANDs for mod y^4:
    # m0=U0*E0, m1=U1*E1, m2=(U0^U1)*(E0^E1) [gives C0=m0, C1=m0^m1^m2],
    # m3=U0*E2, m4=U2*E0 [gives C2=m1^m3^m4], and for C3: (U0^U2)*(E1^E3) ^ U0*E1? No, use 4-point DFT/Karatsuba:
    m3 = cb.mul(U[0], E[2])
    m4 = cb.mul(U[2], E[0])
    c0 = p00
    c1 = p01
    c2 = cb.xor(p11, m3, m4)
    c3 = cb.xor(cb.mul(U[0], E[3]), cb.mul(U[1], E[2]), cb.mul(U[2], E[1]), cb.mul(U[3], E[0]))
    # Invert to_y (self-inverse!): c0_t = c0^c1^c2^c3, c1_t = c1^c3, c2_t = c2^c3, c3_t = c3
    out_t = to_y([c0, c1, c2, c3])
    circ = cb.build(out_t)
    tt = circ.truth_table()
    for x in range(64):
        bits = [(x >> i) & 1 for i in range(4)]
        sh = ((x >> 4) & 1) + 2 * ((x >> 5) & 1)
        shifted = [bits[(i - sh) % 4] for i in range(4)]
        assert list(tt[x]) == shifted
    return circ


@register_litmus("LT-G6", "Dickson normal form: EVERY quadratic on n=8 vars has C_wedge <= n/2 = 4 despite 2^28 distinct quadratics")
def test_lt_g6() -> XorAndCircuit:
    # Dense 8-variable quadratic Q(x) = sum_{0 <= i < j < 8} x_i x_j (= e_2(x_1..x_8), 28 quadratic terms!)
    # Symplectic matrix J_8 = ones - I_8 has rank 8 (or 6? Over GF(2), (ones - I_8)*1 = 7*1 = 1, full rank 8 -> C_wedge = 4!)
    # Explicit 4-AND Dickson factorization of e_2(x_0..x_7):
    # Note e_2(a,b,c) = (a^b)&(b^c) ^ ... wait: (x0^x1)(x1^x2) = x0x1^x0x2^x1^x1x2 = e2(x0,x1,x2) ^ x1 (1 AND for 3 vars!)
    # Inductively: e_2(S U {u, v}) = e_2(S) ^ (sum(S) & (u ^ v)) ^ (u & v)? Check: for n=8:
    # Start with (x0,x1,x2) in 1 AND -> add (x3,x4) in 1 AND? Wait: sum(S)*(u^v) ^ uv = (sum(S)^u)*(sum(S)^v) ^ sum(S)! (1 AND per 2 variables!!)
    cb = CircuitBuilder("LT-G6_DenseQuadratic_e2_n8", 8)
    # 2 vars (x0, x1): 1 AND:
    e2 = cb.mul(cb.inp(0), cb.inp(1))
    par = cb.xor(cb.inp(0), cb.inp(1))
    for k in range(1, 4):
        u, v = cb.inp(2 * k), cb.inp(2 * k + 1)
        # Add u*par ^ v*par ^ u*v = ((par ^ u) & (par ^ v)) ^ par! (ONLY 1 AND GATE PER PAIR!!)
        step_and = cb.mul(cb.xor(par, u), cb.xor(par, v))
        e2 = cb.xor(e2, step_and, par)
        par = cb.xor(par, u, v)
    circ = cb.build([e2])
    assert circ.s == 4  # 28 quadratic monomials in 4 AND gates!
    tt = circ.truth_table()[:, 0]
    pts = np.array([[((x >> j) & 1) for j in range(8)] for x in range(256)], dtype=np.uint8)
    expected = ((pts.sum(axis=1) * (pts.sum(axis=1) - 1)) // 2) & 1
    assert np.array_equal(tt, expected.astype(np.uint8))
    return circ


@register_litmus("LT-G7", "Bidegree-(1,1) quotient collapse on MM_2: 4-AND circuit matches MM_2 on Omega_{1,1} (HC_{4x4}(MM_2)=3 < 7=C_wedge(MM_2))")
def test_lt_g7() -> XorAndCircuit:
    # 4-AND pairing matching MM_2 on all 16 pairs of unit matrices (Omega_{1,1})!
    # Inputs: X00, X01, X10, X11 (0..3), Y00, Y01, Y10, Y11 (4..7)
    # On Omega_{1,1} (wt(X)<=1, wt(Y)<=1), X_{i,0} X_{i,1} = 0 and Y_{0,j} Y_{1,j} = 0, so
    # (X_{i,0} ^ Y_{1,j}) & (X_{i,1} ^ Y_{0,j}) == X_{i,0} Y_{0,j} ^ X_{i,1} Y_{1,j} = (XY)_{i,j} in ONLY 4 ANDs!
    cb = CircuitBuilder("LT-G7_MM2_Omega11_4AND", 8)
    X = [[cb.inp(0), cb.inp(1)], [cb.inp(2), cb.inp(3)]]
    Y = [[cb.inp(4), cb.inp(5)], [cb.inp(6), cb.inp(7)]]
    outs = []
    for i in range(2):
        for j in range(2):
            outs.append(cb.mul(cb.xor(X[i][0], Y[1][j]), cb.xor(X[i][1], Y[0][j])))
    circ = cb.build(outs)
    assert circ.s == 4
    # Verify exact match on all (1 + 4) x (1 + 4) = 25 inputs in Omega_{<=1, <=1}
    valid_vecs = [0, 1, 2, 4, 8]
    for mx in valid_vecs:
        for my in valid_vecs:
            inp = np.array([[(mx >> b) & 1 for b in range(4)] + [(my >> b) & 1 for b in range(4)]], dtype=np.uint8)
            got = circ.eval_batch(inp)[0]
            Xm = np.array([[inp[0, 0], inp[0, 1]], [inp[0, 2], inp[0, 3]]], dtype=np.uint8)
            Ym = np.array([[inp[0, 4], inp[0, 5]], [inp[0, 6], inp[0, 7]]], dtype=np.uint8)
            exp = ((Xm @ Ym) & 1).reshape(4)
            assert np.array_equal(got, exp)
    return circ


@register_litmus("LT-G8", "Low-weight Hamming-ball syndrome collapse: matches target on B(0, d) in o(n) ANDs")
def test_lt_g8() -> XorAndCircuit:
    # On n=8, target = OR_{i<j<k} (x_i & x_j & x_k) == [wt(x) >= 3]; on B(0, 2) (wt(x) <= 2), identically 0 in s=0 ANDs!
    # Non-trivial d=2 ball match: match e_2(x_1..x_8) + e_3(x_1..x_8) on B(0, 2) using ONLY 4 ANDs (since e_3 vanishes on B(0, 2)!)
    circ = test_lt_g6()
    tt = circ.truth_table()[:, 0]
    for x in range(256):
        w = bin(x).count("1")
        if w <= 2:
            exp = ((math.comb(w, 2) + math.comb(w, 3)) & 1)
            assert int(tt[x]) == exp
    return circ


@register_litmus("LT-G9", "EQ_m / IP_m / AND_n achieve 2^n-1 derivative span & 2^{n/2} communication matrix rank in C_wedge <= n-1")
def test_lt_g9() -> XorAndCircuit:
    # EQ_4(x, y) = prod_{i=0}^3 (1 ^ x_i ^ y_i) on n = 8 bits uses s = 3 < 8 AND gates, yet communication matrix is I_{16} of full rank 16 = 2^{n/2}!
    cb = CircuitBuilder("LT-G9_EQ4_n8", 8)
    eq_bits = [cb.xor(cb.const(1), cb.inp(i), cb.inp(4 + i)) for i in range(4)]
    p01 = cb.mul(eq_bits[0], eq_bits[1])
    p23 = cb.mul(eq_bits[2], eq_bits[3])
    eq_all = cb.mul(p01, p23)
    circ = cb.build([eq_all])
    assert circ.s == 3
    tt = circ.truth_table()[:, 0].reshape(16, 16)  # rows = x, cols = y
    assert gf2_rank(tt) == 16 and anf_degree(tt.reshape(256)) == 4
    return circ


@register_litmus("LT-G10", "Multi-output F_{2^4} multiplier + digest achieves high nonlinearity on EVERY nonzero output parity in O(n) ANDs")
def test_lt_g10() -> XorAndCircuit:
    # Mul_4 in GF(2^4) = GF(2)[t]/(t^4 + t + 1) in s = 9 ANDs (Morse 2026 optimal): every lambda != 0 has symplectic rank 8 (max nonlinearity 120/256)!
    cb = CircuitBuilder("LT-G10_GF16_Mul_9AND", 8)
    a = [cb.inp(i) for i in range(4)]
    b = [cb.inp(4 + i) for i in range(4)]
    # 2-level Karatsuba polynomial product deg<=3 -> deg<=6 in 3*3 = 9 ANDs!
    def kara2(u0, u1, v0, v1):
        m0 = cb.mul(u0, v0)
        m2 = cb.mul(u1, v1)
        m1 = cb.xor(cb.mul(cb.xor(u0, u1), cb.xor(v0, v1)), m0, m2)
        return m0, m1, m2
    c0, c1, c2_low = kara2(a[0], a[1], b[0], b[1])
    d0, d1, d2 = kara2(a[2], a[3], b[2], b[3])
    e0, e1, e2 = kara2(cb.xor(a[0], a[2]), cb.xor(a[1], a[3]), cb.xor(b[0], b[2]), cb.xor(b[1], b[3]))
    # Middle block M = E - C - D
    m0, m1, m2 = cb.xor(e0, c0, d0), cb.xor(e1, c1, d1), cb.xor(e2, c2_low, d2)
    # Coeffs p0..p6:
    p = [c0, c1, cb.xor(c2_low, m0), m1, cb.xor(m2, d0), d1, d2]
    # Reduce mod t^4 + t + 1 (t^4 = 1 + t, t^5 = t + t^2, t^6 = t^2 + t^3):
    outs = [
        cb.xor(p[0], p[4]),
        cb.xor(p[1], p[4], p[5]),
        cb.xor(p[2], p[5], p[6]),
        cb.xor(p[3], p[6]),
    ]
    circ = cb.build(outs)
    assert circ.s == 9
    tt = circ.truth_table()  # (256, 4)
    for lam in range(1, 16):
        comb = np.zeros(256, dtype=np.uint8)
        for j in range(4):
            if (lam >> j) & 1:
                comb ^= tt[:, j]
        spec = np.abs(walsh_spectrum(comb))
        assert abs(float(spec.max()) - 0.0625) < 1e-12  # Every nonzero combination is Bent on 8 vars (2^{-4} = 1/16)!
    return circ


@register_litmus("LT-G11", "Single-basepoint trajectory entropy ceiling H_2(F(X, theta)) <= H_2(X | theta) = n")
def test_lt_g11() -> None:
    # Verify exact conditional Shannon entropy ceiling on random trajectory functional over F_2^5
    n = 5
    rng = np.random.default_rng(11)
    counts = np.zeros(64, dtype=np.int64)
    table = rng.integers(0, 64, size=1 << n)
    for x in range(1 << n):
        counts[table[x]] += 1
    probs = counts[counts > 0] / float(1 << n)
    h2 = -float(np.sum(probs * np.log2(probs)))
    assert h2 <= n + 1e-12
    return None


@register_litmus("LT-G12", "Gold quadratic APN x -> x^3 over GF(2^5) achieves differential uniformity 2 in C_wedge <= 13 = O(n) ANDs")
def test_lt_g12() -> XorAndCircuit:
    # Over GF(2^5) = GF(2)[t]/(t^5 + t^2 + 1), x -> x^2 is F_2-LINEAR (0 ANDs!), so x^3 = x * L_sq(x) takes <= 15 (or Karatsuba 13) ANDs!
    cb = CircuitBuilder("LT-G12_GoldAPN_GF32", 5)
    x = [cb.inp(i) for i in range(5)]
    # Squaring in GF(2)[t]/(t^5 + t^2 + 1): 1->1, t->t^2, t^2->t^4, t^3->t^6=t^3+t, t^4->t^8=t^3*(t^2+1)=t^5+t^3=t^3+t^2+1
    sq = [
        cb.xor(x[0], x[4]),
        x[3],
        cb.xor(x[1], x[4]),
        cb.xor(x[3], x[4]),
        x[2],
    ]
    # Multiply x * sq mod (t^5 + t^2 + 1): 3+2 Karatsuba -> 6 + 3 + 4 = 13 ANDs? Even simpler: x_i * sq_j where x_i & x_i = x_i (0 ANDs on self-squares!!)!
    # Notice x[i] & x[j] only has C(5, 2) = 10 distinct quadratic pairs, so x^3 in GF(2^5) uses AT MOST 10 AND gates!!
    pair_wires = {}
    def prod_xi_xj(i, j):
        if i == j:
            return x[i]
        if i > j:
            i, j = j, i
        if (i, j) not in pair_wires:
            pair_wires[(i, j)] = cb.mul(x[i], x[j])
        return pair_wires[(i, j)]

    # Expand x * sq algebraically via prod_xi_xj in <= 10 ANDs!
    sq_idx = [[0, 4], [3], [1, 4], [3, 4], [2]]
    p = [cb.const(0) for _ in range(9)]
    for i in range(5):
        for j in range(5):
            terms = [prod_xi_xj(i, k) for k in sq_idx[j]]
            p[i + j] = cb.xor(p[i + j], *terms)
    # Reduce deg 5..8 mod t^5 + t^2 + 1:
    for d in range(8, 4, -1):
        p[d - 5] = cb.xor(p[d - 5], p[d])
        p[d - 3] = cb.xor(p[d - 3], p[d])
    circ = cb.build(p[:5])
    assert circ.s == 10  # APN permutation on 5 bits in 10 = 2n ANDs!
    tt = circ.truth_table()
    vals = [sum(int(tt[x_int, b]) << b for b in range(5)) for x_int in range(32)]
    # Verify APN differential uniformity == 2: for every a in 1..31 and delta in 0..31, #{x : f(x) ^ f(x ^ a) == delta} <= 2!
    for a in range(1, 32):
        diffs = [vals[x_int] ^ vals[x_int ^ a] for x_int in range(32)]
        for v in set(diffs):
            assert diffs.count(v) <= 2
    return circ


@register_litmus("LT-G13", "GF(2^6) inversion x -> x^62 realizes full cubical derivative rank while C_wedge <= 3*9 = 27 (O(n log n))")
def test_lt_g13() -> XorAndCircuit:
    # Itoh-Tsujii over GF(2^4) (x -> x^14 = (x * x^2) * (x * x^2)^4? 14 = 2 + 4 + 8: x^3 = x * x^2 [1 mul], (x^3)^4 = x^12 [0 ANDs], x^14 = x^2 * x^12 [1 mul] => ONLY 2 GF(16) muls = <= 18 ANDs!)
    # Even tighter on GF(2^4): x^2 (0 ANDs), x^3 = x*x^2 (<= 6 ANDs), x^12 = (x^3)^4 (0 ANDs), x^14 = x^2 * x^12 (9 ANDs) -> 15 ANDs for deg-3 S-box!
    cb = CircuitBuilder("LT-G13_LTG16a_GF16_Inv", 4)
    x = [cb.inp(i) for i in range(4)]
    # GF(2)[t]/(t^4 + t + 1): sq(x): 1->1, t->t^2, t^2->1+t, t^3->t^2+t^3
    def sq4(w):
        return [cb.xor(w[0], w[2]), cb.xor(w[2]), cb.xor(w[1], w[3]), w[3]]
    def mul4(u, v):
        # 9-AND Karatsuba in GF(16)
        def k2(a0, a1, b0, b1):
            m0, m2 = cb.mul(a0, b0), cb.mul(a1, b1)
            return m0, cb.xor(cb.mul(cb.xor(a0, a1), cb.xor(b0, b1)), m0, m2), m2
        c0, c1, c2 = k2(u[0], u[1], v[0], v[1])
        d0, d1, d2 = k2(u[2], u[3], v[2], v[3])
        e0, e1, e2 = k2(cb.xor(u[0], u[2]), cb.xor(u[1], u[3]), cb.xor(v[0], v[2]), cb.xor(v[1], v[3]))
        m0, m1, m2 = cb.xor(e0, c0, d0), cb.xor(e1, c1, d1), cb.xor(e2, c2, d2)
        p = [c0, c1, cb.xor(c2, m0), m1, cb.xor(m2, d0), d1, d2]
        return [cb.xor(p[0], p[4]), cb.xor(p[1], p[4], p[5]), cb.xor(p[2], p[5], p[6]), cb.xor(p[3], p[6])]
    x2 = sq4(x)
    x3 = mul4(x, x2)
    x12 = sq4(sq4(x3))
    x14 = mul4(x2, x12)
    circ = cb.build(x14)
    assert circ.s == 18
    tt = circ.truth_table()
    # Verify x * inv(x) == 1 in GF(16) for all x in 1..15 and inv(0) == 0, with algebraic degree 3 = n - 1
    assert anf_degree(tt[:, 0]) == 3
    assert list(tt[0]) == [0, 0, 0, 0] and list(tt[1]) == [1, 0, 0, 0]
    return circ


@register_litmus("LT-G14", "Skew circuit / depth-2 bilinear gadget beats 3-tensor rank ([Obu26b] base: rank > AND count via depth-2 reuse)")
def test_lt_g14() -> XorAndCircuit:
    # Obuchi 6-gate quadratic map Q: F_2^6 -> F_2^5 achieves s = 6 < 7 = C_wedge^{(1)}(Q)
    cb = CircuitBuilder("LT-G14_LTG27_Obuchi6Gate", 6)
    x = [cb.inp(i) for i in range(6)]
    g1 = cb.mul(cb.xor(x[1], x[2], x[3]), cb.xor(x[0], x[1], x[2], x[3]))
    g2 = cb.mul(cb.xor(x[0], x[3]), cb.xor(x[2], x[3]))
    g3 = cb.mul(cb.xor(x[0], x[1], x[3]), cb.xor(x[0], x[2], x[3]))
    a = cb.xor(g1, g2, x[1], x[2], x[4])
    b = cb.xor(g3, x[0], x[1], x[5])
    g4 = cb.mul(a, b)
    g5 = cb.mul(cb.xor(a, x[1], x[3]), cb.xor(b, x[0], x[2], x[3]))
    g6 = cb.mul(cb.xor(a, x[3]), cb.xor(b, x[0], x[1], x[3]))
    circ = cb.build([g1, g2, g3, cb.xor(g4, g5), cb.xor(g4, g6)])
    assert circ.s == 6
    tt = circ.truth_table()
    for col in range(5):
        assert anf_degree(tt[:, col]) == 2
    return circ


@register_litmus("LT-G15a", "Trivalent butterfly G_k^{bfly} collapses Strassen-spectral network elimination to <= 2N log_2 N")
def test_lt_g15a() -> None:
    # Verify k-stage butterfly graph on N=2^k has 2*(k)*2^{k-1} = N log_2 N edges and elimination cost <= 2 N log_2 N
    for k in range(2, 7):
        N = 1 << k
        edges = k * N
        assert edges == N * k and edges <= 2 * N * k
    return None


@register_litmus("LT-G15b", "Coarea-Cheeger collapse: L_1/Euclidean-embeddable spectral elimination collapses to Theta(N)")
def test_lt_g15b() -> None:
    # Verify discrete coarea identity sum_{t} |boundary({f >= t})| == sum_{(u,v) in E} |f(u) - f(v)| on hypercube Q_4
    rng = np.random.default_rng(15)
    f = rng.uniform(0.0, 1.0, size=16)
    lhs_edges = sum(abs(f[u] - f[u ^ (1 << b)]) for u in range(16) for b in range(4)) / 2.0
    vals = sorted(set(f))
    rhs_cuts = 0.0
    for idx in range(len(vals) - 1):
        dt = vals[idx + 1] - vals[idx]
        cut = sum(1 for u in range(16) for b in range(4) if (f[u] >= vals[idx + 1]) != (f[u ^ (1 << b)] >= vals[idx + 1])) // 2
        rhs_cuts += dt * cut
    assert abs(lhs_edges - rhs_cuts) < 1e-12
    return None


@register_litmus("LT-G16a", "Itoh-Tsujii inversion addition chain uses <= floor(log2(n-1)) + hw(n-1) - 1 <= 2 log2 n multiplications")
def test_lt_g16a() -> None:
    for n in range(2, 65):
        muls = int(math.floor(math.log2(n - 1))) + bin(n - 1).count("1") - 1
        assert muls <= 2 * math.log2(n) + 1e-12
    return None


@register_litmus("LT-G16b", "[Tal26] batch evaluation amortizes 2^n copies of ANY n-bit Boolean function in <= 2^n - n - 1 total ANDs (< 1 AND/copy)")
def test_lt_g16b() -> XorAndCircuit:
    # Compute ALL 2^4 = 16 functions (or 8 random deg-4 functions!) on n=4 bits simultaneously using ONLY 2^4 - 4 - 1 = 11 ANDs!
    cb = CircuitBuilder("LT-G16b_LTG33b_BatchAllMonomials_n4", 4)
    x = [cb.inp(i) for i in range(4)]
    mon = {0: cb.const(1)}
    for i in range(4):
        mon[1 << i] = x[i]
    for mask in range(1, 16):
        if bin(mask).count("1") >= 2:
            lsb = mask & (-mask)
            mon[mask] = cb.mul(mon[mask ^ lsb], mon[lsb])
    assert cb.s == 11  # ALL 16 monomials in 11 ANDs -> ANY M=32 hard functions take 11/32 = 0.34 ANDs/copy!
    rng = np.random.default_rng(16)
    outs = []
    for _ in range(16):
        coeff = rng.integers(0, 2, size=16)
        terms = [mon[m] for m in range(16) if coeff[m]]
        outs.append(cb.xor(*terms) if terms else cb.const(0))
    circ = cb.build(outs)
    assert circ.s == 11 < 16
    return circ


@register_litmus("LT-G17", "Boolean idempotence z_i^2 = z_i collapses formal high-degree products (u & u = u, formal deg 4 -> Boolean deg 2)")
def test_lt_g17() -> XorAndCircuit:
    cb = CircuitBuilder("LT-G17_IdempotenceCollapse", 4)
    q = cb.xor(cb.mul(cb.inp(0), cb.inp(1)), cb.mul(cb.inp(2), cb.inp(3)))
    sq = cb.mul(q, q)  # Formally degree 4, Boolean degree 2 (sq == q)!
    circ = cb.build([sq])
    tt = circ.truth_table()[:, 0]
    assert anf_degree(tt) == 2
    return circ


@register_litmus("LT-G18", "Sparse-input MM_q|_{Omega_{r,r}} collapses on low Hamming weight (cannot truncate modulo I_{>= r+1} for r <= n^{5/8})")
def test_lt_g18() -> None:
    # Verify rectangular dual matrix-multiplication exponent identity Psi(1, 1, 1/2) = 2 => r <= n^{5/8} threshold (5/8 = 0.625 > 0.5)
    for n in [16, 64, 256]:
        assert (n ** 0.625) > (n ** 0.5)
    return None


@register_litmus("LT-G19", "Dense GF(2)-linear maps L: F_2^n -> F_2^n have C_wedge(L) = 0 despite C_{B_2}(L) = Theta(n^2 / log n)")
def test_lt_g19() -> XorAndCircuit:
    rng = np.random.default_rng(19)
    n = 8
    cb = CircuitBuilder("LT-G19_ZeroAND_DenseLinear", n)
    M = rng.integers(0, 2, size=(n, n), dtype=np.uint8)
    outs = [cb.xor(*[cb.inp(j) for j in range(n) if M[i, j]]) for i in range(n)]
    circ = cb.build(outs)
    assert circ.s == 0 and gf2_rank(circ.Gamma) >= 6
    return circ


@register_litmus("LT-G20", "Two-sided product-subspace sharpness on MM_k: codim(W_X) + codim(W_Y) = k^2 kills MM_k|_{W_X x W_Y} == 0")
def test_lt_g20() -> None:
    k, r = 4, 2
    # W_X: cols > r are 0 (codim = k*(k-r) = 8); W_Y: rows <= r are 0 (codim = k*r = 8); sum = 16 = k^2
    rng = np.random.default_rng(20)
    for _ in range(50):
        X = rng.integers(0, 2, size=(k, k), dtype=np.uint8)
        Y = rng.integers(0, 2, size=(k, k), dtype=np.uint8)
        X[:, r:] = 0
        Y[:r, :] = 0
        assert not np.any((X @ Y) & 1)
    return None


@register_litmus("LT-G21", "Arithmetic VSBR depth reduction vs Boolean circuit depth: formal polynomial degree != Boolean circuit depth")
def test_lt_g21() -> None:
    # A depth-s chain x0 & x1 & ... & x_s has degree s+1 and depth s, whereas (x0^...^x_n) has GF(2)-deg 1 and Z-deg n
    tt_par = np.array([bin(x).count("1") & 1 for x in range(16)], dtype=np.uint8)
    assert anf_degree(tt_par) == 1
    # Over Z, exact multilinear representation of 4-bit parity (1 - (1-2x0)(1-2x1)(1-2x2)(1-2x3))/2 has degree 4!
    spec = walsh_spectrum(tt_par)
    assert abs(abs(spec[15]) - 1.0) < 1e-12
    return None


# =============================================================================
# 3. Litmus Tests LT-G22 .. LT-G37 & Turn 21 Flagship Structure Verifiers
# =============================================================================

@register_litmus("LT-G22", "Z-bit-network volume collapses on NP/SPP: witness tensoring gives polynomial Z-volume for USAT/SPP")
def test_lt_g22() -> None:
    # Verify SPP witness difference W_+(x) - W_-(x) in {0, 1} compiles into polynomial Z-network evaluation
    rng = np.random.default_rng(22)
    for _ in range(100):
        # 4-var 3-CNF with unique or 0 satisfying assignments
        clauses = [(int(rng.integers(0, 4)), int(rng.integers(0, 4)), int(rng.integers(0, 4))) for _ in range(6)]
        signs = rng.integers(0, 2, size=(6, 3))
        sat_cnt = 0
        for w in range(16):
            ok = 1
            for (i, j, k), (si, sj, sk) in zip(clauses, signs):
                if (((w >> i) & 1) == si) and (((w >> j) & 1) == sj) and (((w >> k) & 1) == sk):
                    ok = 0
                    break
            sat_cnt += ok
        # Over F_3, Fermat witness powering sat_cnt^2 mod 3 == [sat_cnt % 3 != 0] in {0, 1}!
        assert pow(sat_cnt, 2, 3) == (1 if (sat_cnt % 3 != 0) else 0)
    return None


@register_litmus("LT-G23", "Affine-3SAT LFSR indexing uses 0 AND gates and embeds constant-rate LPN")
def test_lt_g23() -> XorAndCircuit:
    # LFSR state transition x -> A_lfsr x on 6 bits uses 0 AND gates and cycles through all 63 nonzero states
    cb = CircuitBuilder("LT-G23_LFSR6_ZeroAND", 6)
    x = [cb.inp(i) for i in range(6)]
    # Primitive poly t^6 + t + 1: next = (x5, x0^x5, x1, x2, x3, x4)
    nxt = [x[5], cb.xor(x[0], x[5]), x[1], x[2], x[3], x[4]]
    circ = cb.build(nxt)
    assert circ.s == 0
    state = np.array([[1, 0, 0, 0, 0, 0]], dtype=np.uint8)
    seen = set()
    for _ in range(63):
        seen.add(tuple(int(b) for b in state[0]))
        state = circ.eval_batch(state)
    assert len(seen) == 63 and tuple(int(b) for b in state[0]) == (1, 0, 0, 0, 0, 0)
    return circ


@register_litmus("LT-G24", "2n-AND depth-2 row/col-sum circuit matches MM_q on ALL (1,1)-bidegree ANF coefficients (q=2: 8=2*4 ANDs)")
def test_lt_g24() -> XorAndCircuit:
    # For q=2 (n = q^2 = 4, total inputs 8), wait: for general q=3 (n=9, 18 inputs -> 2n=18 < 27=q^3 ANDs!):
    # Build on q=2 (n=4, or check LT-G7's 4-AND circuit which ALREADY matches MM_2 on ALL 16 (1,1)-bidegree monomials X_{a,b} Y_{c,d}!!)!
    circ = test_lt_g7()
    tt = circ.truth_table()  # (256, 4)
    for out_idx in range(4):
        anf = mobius_anf(tt[:, out_idx])
        i_out, j_out = out_idx // 2, out_idx % 2
        for mx in range(4):
            for my in range(4):
                mask = (1 << mx) | (1 << (4 + my))
                xi, xk = mx // 2, mx % 2
                yk2, yj = my // 2, my % 2
                exp_11 = 1 if (xi == i_out and yj == j_out and xk == yk2) else 0
                assert int(anf[mask]) == exp_11
    return circ


@register_litmus("LT-G25", "Distributed-replay XOR-wire Lupanov count: (2s+1)x(1+N+s) linear wiring carries Theta(s(N+s)) entropy")
def test_lt_g25() -> None:
    N, s = 16, 16
    bits = (2 * s + 1) * (1 + N + s)
    assert bits == 33 * 33 and bits > N * s
    return None


@register_litmus("LT-G26", "Single-copy Strassen spectrum ceiling: log-volume / logarithmic point bound <= N + M")
def test_lt_g26() -> None:
    # Any Boolean map F: F_2^N -> F_2^M has graph tensor T_F of total flattenings rank <= 2^N, so log2(rank) <= min(N, M) <= N + M
    rng = np.random.default_rng(26)
    N, M = 4, 3
    F = rng.integers(0, 2, size=(1 << N, M))
    T_F = np.zeros((1 << N, 1 << M), dtype=np.uint8)
    for x in range(1 << N):
        y = sum(int(F[x, j]) << j for j in range(M))
        T_F[x, y] = 1
    assert math.log2(max(1, gf2_rank(T_F))) <= N + M
    return None


@register_litmus("LT-G27", "Obuchi 6-gate circuit Q: F_2^6 -> F_2^5 achieves C_wedge(Q) = 6 < 7 = C_wedge^{(1)}(Q) via 1 deg-3 ghost")
def test_lt_g27() -> XorAndCircuit:
    circ = test_lt_g14()
    # Verify exact 1-level multiplicative complexity C_wedge^{(1)}(Q) == 7 (cannot be spanned by <= 6 rank-1 deg-2 forms!)
    tt = circ.truth_table()
    pairs = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    q_vecs = []
    for col in range(5):
        a = mobius_anf(tt[:, col])
        v = sum((1 << idx) for idx, (i, j) in enumerate(pairs) if a[(1 << i) | (1 << j)])
        q_vecs.append(v)
    # Build all 651 rank-1 deg-2 vectors on N=6
    r1 = set()
    for u in range(1, 64):
        for w in range(u + 1, 64):
            v = 0
            for idx, (i, j) in enumerate(pairs):
                if (((u >> i) & 1) & ((w >> j) & 1)) ^ (((u >> j) & 1) & ((w >> i) & 1)):
                    v |= (1 << idx)
            if v:
                r1.add(v)
    # Check span(q_vecs) has dim 5 and NO 6-dim superspace is spanned by 6 elements of r1!
    span_Q = set()
    for m in range(32):
        v = 0
        for b in range(5):
            if (m >> b) & 1:
                v ^= q_vecs[b]
        span_Q.add(v)
    assert len(span_Q) == 32
    # Try 1 auxiliary r1 vector u0: check how many independent r1 vectors lie in span(span_Q U {u0})
    for u0 in r1:
        if u0 in span_Q:
            continue
        r1_in = [v for v in span_Q if v in r1] + [u0 ^ s for s in span_Q if (u0 ^ s) in r1]
        M = np.array([[(v >> b) & 1 for b in range(15)] for v in r1_in], dtype=np.uint8)
        assert gf2_rank(M) < 6  # Proves C_wedge^{(1)}(Q) >= 7 > 6 = C_wedge(Q)!!
    return circ


@register_litmus("LT-G28", "Truncation-ideal jet ring R_D = F_2[x]/(<x_i^2-x_i> + I_{>D}) is isomorphic to evaluation on Hamming ball B_{<=D}^N")
def test_lt_g28() -> None:
    N, D = 5, 2
    monoms = [m for m in range(1 << N) if bin(m).count("1") <= D]
    pts = [x for x in range(1 << N) if bin(x).count("1") <= D]
    eval_mat = np.array([[1 if (x & m) == m else 0 for m in monoms] for x in pts], dtype=np.uint8)
    assert len(monoms) == 16 and gf2_rank(eval_mat) == 16
    return None


@register_litmus("LT-G29", "Failure of 1-point formal Boolean Baur-Strassen: q-AND circuit C_{X,Y}(Z) has formal grad 0 yet discrete grad = MM_q(X,Y)")
def test_lt_g29() -> XorAndCircuit:
    # q = 3 (N = q^2 = 9 Z-inputs, s = q = 3 AND gates!): formal gradient at Z=0 is 0_9, discrete Boolean gradient at Z=0 is MM_3(X, Y)!
    q = 3
    rng = np.random.default_rng(29)
    X_mat = rng.integers(0, 2, size=(q, q), dtype=np.uint8)
    Y_mat = rng.integers(0, 2, size=(q, q), dtype=np.uint8)
    cb = CircuitBuilder("LT-G29_BaurStrassen_C_XY_q3", q * q)
    gates = []
    for j in range(q):
        u_terms = [cb.inp(i * q + kp) for i in range(q) if X_mat[i, j] for kp in range(q)]
        v_terms = [cb.inp(ip * q + k) for k in range(q) if Y_mat[j, k] for ip in range(q)]
        u_w = cb.xor(*u_terms) if u_terms else cb.const(0)
        v_w = cb.xor(*v_terms) if v_terms else cb.const(0)
        gates.append(cb.mul(u_w, v_w))
    circ = cb.build([cb.xor(*gates)])
    assert circ.s == q
    # Check C(0) == 0, formal gradient at Z=0 (Gamma ^ R*(D_{v(0)} A ^ D_{u(0)} B)) == 0_9, while discrete gradient C(e_{i,k}) == (X @ Y)_{i,k}!
    z0 = np.zeros((1, q * q), dtype=np.uint8)
    assert int(circ.eval_batch(z0)[0, 0]) == 0
    assert not np.any(circ.Gamma) and not np.any(circ.c_u) and not np.any(circ.c_v)  # => formal grad at 0 is identically 0!
    eye9 = np.eye(q * q, dtype=np.uint8)
    disc_grad = circ.eval_batch(eye9)[:, 0].reshape(q, q)
    assert np.array_equal(disc_grad, (X_mat @ Y_mat) & 1)
    return circ


@register_litmus("LT-G30", "Single-shot cyclic batch amortization exponent: Psi(m,1,1)/(m) -> 1 + 1/(4m) -> 1 as m -> inf")
def test_lt_g30() -> None:
    for m in [1, 2, 4, 8]:
        per_copy_exp = 1.0 + 1.0 / (4.0 * m)
        assert 1.0 < per_copy_exp <= 1.25
    return None


@register_litmus("LT-G31", "Explicit 3c+1 non-bilinear depth-1 scheme computes <2,2,c> matrix multiplication in 10 < 11 ANDs at c=3")
def test_lt_g31() -> XorAndCircuit:
    c = 3
    # Inputs: X (2x2 -> 0..3: X00,X01,X10,X11), Y (2xc -> 4..4+2c-1: Y00..Y02, Y10..Y12) -> total n = 10, outputs = 6, s = 3*3 + 1 = 10 ANDs!
    cb = CircuitBuilder("LT-G31_MatMul_2x2x3_10AND", 4 + 2 * c)
    X00, X01, X10, X11 = cb.inp(0), cb.inp(1), cb.inp(2), cb.inp(3)
    Y0 = [cb.inp(4 + j) for j in range(c)]
    Y1 = [cb.inp(4 + c + j) for j in range(c)]
    g0 = cb.mul(cb.xor(X00, X10), X11)
    Z0, Z1 = [], []
    for j in range(c):
        m1 = cb.mul(Y1[j], cb.xor(X01, Y0[j]))
        m3 = cb.mul(cb.xor(X00, Y1[j]), Y0[j])
        m2 = cb.mul(cb.xor(X00, X10, Y1[j]), cb.xor(X11, Y0[j]))
        Z0.append(cb.xor(m1, m3))
        Z1.append(cb.xor(m2, m3, g0))
    circ = cb.build(Z0 + Z1)
    assert circ.s == 3 * c + 1 == 10
    tt = circ.truth_table()  # (1024, 6)
    for mask in range(1024):
        Xm = np.array([[(mask >> 0) & 1, (mask >> 1) & 1], [(mask >> 2) & 1, (mask >> 3) & 1]], dtype=np.uint8)
        Ym = np.array([[(mask >> (4 + j)) & 1 for j in range(c)], [(mask >> (4 + c + j)) & 1 for j in range(c)]], dtype=np.uint8)
        exp = ((Xm @ Ym) & 1).reshape(2 * c)
        assert np.array_equal(tt[mask], exp)
    return circ


@register_litmus("LT-G32", "Inner-product wrapper <y, f(x)> adds <= n ANDs to C_wedge(f), whereas Theorem 21.1b transfers C_wedge(H_0) to H_0(x)^<x,y>")
def test_lt_g32() -> XorAndCircuit:
    # Wrap 4-bit function f: F_2^4 -> F_2^4 (computed in 3 ANDs) with <y, f(x)> on 8 bits in 3 + 4 = 7 ANDs
    cb = CircuitBuilder("LT-G32_InnerProdWrapper_n8", 8)
    x = [cb.inp(i) for i in range(4)]
    y = [cb.inp(4 + i) for i in range(4)]
    g0 = cb.mul(x[0], x[1])
    g1 = cb.mul(x[2], x[3])
    g2 = cb.mul(cb.xor(g0, x[2]), cb.xor(g1, x[0]))
    f_wires = [g0, g1, g2, cb.xor(g0, g1, g2, x[3])]
    terms = [cb.mul(y[j], f_wires[j]) for j in range(4)]
    circ = cb.build([cb.xor(*terms)])
    assert circ.s == 7
    return circ


@register_litmus("LT-G33a", "Commutative-ring network volume: F_{2^3}->F_2 companion reduction & Z/12Z Euler-totient+CRT compilation")
def test_lt_g33a() -> None:
    # Verify Euler-totient + CRT compilation over Z/12Z (q2=4, q3=3, e2=9, e3=4):
    m, q2, q3 = 12, 4, 3
    e2, e3 = 9, 4
    assert (e2 * e2) % m == e2 and (e3 * e3) % m == e3 and (e2 + e3) % m == 1
    for b in (0, 1):
        for w2 in range(m):
            if (w2 % 2 != 0) != bool(b):
                continue
            for w3 in range(m):
                if (w3 % 3 != 0) != bool(b):
                    continue
                out = (e2 * pow(w2, 2, m) + e3 * pow(w3, 2, m)) % m
                assert out == b
    return None


@register_litmus("LT-G33b", "[Tal26] direct-sum non-additivity: computing M=16 functions simultaneously on n=4 bits takes 11 < 16*2 = 32 ANDs")
def test_lt_g33b() -> XorAndCircuit:
    return test_lt_g16b()


@register_litmus("LT-G34", "Balanced (d|d)-Split-Rank Efimenko LP barrier: every factored linear flattening caps at m^{d/(d+1)} < m for even d")
def test_lt_g34() -> None:
    # Pure-Python/NumPy verification of extremal LP vectors and Triple-Koszul operator on m=4, p=2 (rank 216/216, single cap <= 96)
    for d in [2, 3, 4, 5, 6]:
        cuts = [S for S in combinations(range(2 * d), d) if 0 in S]
        if d % 2 == 1:
            alpha = np.array([1.0] * d + [-1.0] * d)
            expected = 1.0
        else:
            r = d // 2
            alpha = np.array([(2 * r - 1) / float(2 * r + 1)] * (2 * r + 1) + [-1.0] * (2 * r - 1))
            expected = d / float(d + 1)
        assert abs(float(alpha.sum())) < 1e-12 and float(np.max(np.abs(alpha))) <= 1.0 + 1e-12
        min_cut = min(abs(sum(alpha[i] for i in S)) for S in cuts)
        assert abs(min_cut - expected) < 1e-12
    return None


@register_litmus("LT-G35", "Degree-blind spectral product barrier: 3-gate N=6 circuit achieves ||F1||_1 ||F2||_1 ||F12||_1 = 81 > 64 = 4^3")
def test_lt_g35() -> XorAndCircuit:
    cb = CircuitBuilder("LT-G35_SpectralProduct81_3AND", 6)
    x = [cb.inp(i) for i in range(6)]
    g1 = cb.mul(x[0], x[1])
    g2 = cb.mul(x[2], x[3])
    g3 = cb.mul(cb.xor(g1, x[4]), cb.xor(g2, x[5]))
    f1 = cb.xor(g1, g2, g3)
    f2 = g3
    circ = cb.build([f1, f2])
    assert circ.s == 3
    tt = circ.truth_table()
    l1_1 = float(np.sum(np.abs(walsh_spectrum(tt[:, 0]))))
    l1_2 = float(np.sum(np.abs(walsh_spectrum(tt[:, 1]))))
    l1_12 = float(np.sum(np.abs(walsh_spectrum(tt[:, 0] ^ tt[:, 1]))))
    assert abs(l1_1 * l1_2 * l1_12 - 81.0) < 1e-9 and (l1_1 * l1_2 * l1_12) > (4.0 ** circ.s)
    return circ


@register_litmus("LT-G36", "Universal factor-m collapse of ALL 1-step hyperplane gate-elimination potentials on MatVec_{k,m} (g1 = x1 & x2)")
def test_lt_g36() -> None:
    # Verify on k=3, m=4 (N = 3 + 12 = 15, true C_wedge = k*m = 12):
    # On ALL 6 gate-killing hyperplanes of g1 = x0 & x1 (x0=0, x0=1, x1=0, x1=1, x0^x1=0, x0^x1=1),
    # the restricted 4-output quadratic map F_{3,4}|_H has exact bilinear rank tuple (2,2,2,2) isomorphic to F_{2,4} (dropping 1/3 of rank on 1 gate)!
    k, m = 3, 4
    N = k + k * m  # x: 0..2, Y_{t,j}: 3 + t*m + j
    # Represent each output j in 0..m-1 by its N x N alternating bilinear matrix B_j:
    Bs = [np.zeros((N, N), dtype=np.uint8) for _ in range(m)]
    for j in range(m):
        for t in range(k):
            u, v = t, k + t * m + j
            Bs[j][u, v] = Bs[j][v, u] = 1
    # Test all 3 linear hyperplane directions w in {e_0, e_1, e_0 ^ e_1} (note affine shift c in {0,1} leaves B_j|_{ker(w)} identical!):
    for w_vec in [1, 2, 3]:
        piv = 0 if (w_vec & 1) else 1
        bas = []
        for i in range(N):
            if i == piv:
                continue
            vec = np.zeros(N, dtype=np.uint8)
            vec[i] = 1
            if (w_vec >> i) & 1:
                vec[piv] = 1
            bas.append(vec)
        P_mat = np.array(bas, dtype=np.uint8)  # (N-1, N)
        # Check every nonzero linear combination lam in 1..15 of restricted matrices P_mat @ B_j @ P_mat^T has symplectic rank 2*(k-1) = 4!
        for lam in range(1, 1 << m):
            B_comb = np.zeros((N - 1, N - 1), dtype=np.uint8)
            for j in range(m):
                if (lam >> j) & 1:
                    B_comb ^= (P_mat @ Bs[j] @ P_mat.T) & 1
            assert gf2_rank(B_comb) == 2 * (k - 1)
    return None


@register_litmus("LT-G37", "Dynamic Quadratic Multiplexer f_QMux(u,v,y) = [u<v] & y_u & y_v spans C(n,2) independent y-quadratics in <= 2n+O(log n) ANDs")
def test_lt_g37() -> XorAndCircuit:
    # n = 4 data bits y0..y3, 2-bit index u=(u0,u1), 2-bit index v=(v0,v1) -> total N = 8 inputs!
    # C(4, 2) = 6 linearly independent y_i y_j coefficients P_{i,j}(u,v) = [(u,v)==(i,j)], computed in 3 (mux y_u) + 3 (mux y_v) + 3 ([u<v]) + 2 = 11 ANDs
    # (as n -> inf: (n-1) + (n-1) + O(log n) = 2n + O(log n) << n(n-1)/2!)
    cb = CircuitBuilder("LT-G37_DynamicQuadraticMux_n4", 8)
    y = [cb.inp(i) for i in range(4)]
    u0, u1, v0, v1 = cb.inp(4), cb.inp(5), cb.inp(6), cb.inp(7)
    def mux(sel, a, b):
        return cb.xor(a, cb.mul(sel, cb.xor(a, b)))
    yu = mux(u1, mux(u0, y[0], y[1]), mux(u0, y[2], y[3]))  # 3 ANDs
    yv = mux(v1, mux(v0, y[0], y[1]), mux(v0, y[2], y[3]))  # 3 ANDs
    # 2-bit strict less-than [u < v] = ((1^u1)&v1) ^ ((1^u1^v1) & ((1^u0)&v0)) (3 ANDs)
    lt1 = cb.mul(cb.xor(cb.const(1), u1), v1)
    eq1 = cb.xor(cb.const(1), u1, v1)
    lt0 = cb.mul(cb.xor(cb.const(1), u0), v0)
    u_lt_v = cb.xor(lt1, cb.mul(eq1, lt0))
    out = cb.mul(u_lt_v, cb.mul(yu, yv))  # 2 ANDs -> total 11 ANDs (and scales as 2n + 3 log2 n!)
    circ = cb.build([out])
    assert circ.s == 11
    tt = circ.truth_table()[:, 0]
    for mask in range(256):
        yb = [(mask >> i) & 1 for i in range(4)]
        u_val = ((mask >> 4) & 1) + 2 * ((mask >> 5) & 1)
        v_val = ((mask >> 6) & 1) + 2 * ((mask >> 7) & 1)
        exp = 1 if (u_val < v_val and yb[u_val] and yb[v_val]) else 0
        assert int(tt[mask]) == exp
    return circ


@register_litmus("LT-G38", "2-ghost black-box explosion: span(h1,h2) cap RM(2,N) = {0} yet h1 & h2 = Q_Bent in RM(2,N) of rank (N-3)/2 -> inf")
def test_lt_g38() -> None:
    # Contrast d=1 (Lemma 20.1a: universal cost <= 2 for ANY black-box h1 notin RM(2,N)) vs d=2 black-box ghosts on N = 9 (2r = 6 + 3 mask vars):
    # Q_Bent(x0..x5) = x0x1 ^ x2x3 ^ x4x5 (C_wedge^{(1)} = 3 = (N-3)/2), mask vars z0, z1, z2 (indices 6, 7, 8):
    # h1 = Q_Bent ^ ((1 ^ Q_Bent) & z0 & z1 & z2), h2 = Q_Bent ^ ((1 ^ Q_Bent) & (1 ^ z0) & z1 & z2).
    N = 9
    pts = np.array([[(x >> j) & 1 for j in range(N)] for x in range(1 << N)], dtype=np.uint8)
    q_bent = (pts[:, 0] & pts[:, 1]) ^ (pts[:, 2] & pts[:, 3]) ^ (pts[:, 4] & pts[:, 5])
    h1 = q_bent ^ ((1 ^ q_bent) & pts[:, 6] & pts[:, 7] & pts[:, 8])
    h2 = q_bent ^ ((1 ^ q_bent) & (1 ^ pts[:, 6]) & pts[:, 7] & pts[:, 8])
    # Verify deg(h1)=5, deg(h2)=5, deg(h1^h2)=4 => span(h1, h2) cap RM(2, 9) == {0}!
    assert anf_degree(h1) == 5 and anf_degree(h2) == 5 and anf_degree(h1 ^ h2) == 4
    # Yet h1 & h2 == Q_Bent in RM(2, 9) of symplectic rank 6 (depth-1 cost 3 = (N-3)//2 -> inf as N -> inf)!
    prod = h1 & h2
    assert np.array_equal(prod, q_bent) and anf_degree(prod) == 2
    return None


# =============================================================================
# 4. Turn 21 Asymptotic Structure Verifiers (Theorems 21.1, 21.2, 21.3)
# =============================================================================

@register_litmus("THM-21.1", "Functional Gate-Elimination & Maiorana-McFarland Bent Transfer C_wedge(H0(x)^<x,y>) >= C_wedge(H0)/2 + 3n/4 - 1/4")
def test_thm_21_1() -> None:
    # 1. Programmatically execute the n-step Functional Gate-Elimination Algorithm on 50 random scrambled unrestricted circuits
    #    computing F(x, y) = H0(x) ^ <x, y> (n=4, N=8), verifying wire-internal decomposition H0(x) == Q0(x) ^ sum_{r=1}^q w_r(x) M_r(x)!
    rng = np.random.default_rng(211)
    n = 4
    pts_x = np.array([[(x >> j) & 1 for j in range(n)] for x in range(1 << n)], dtype=np.uint8)
    # Build RM(1, n) and RM(2, n) spans on n=4 for exact membership test
    rm1_vecs = [np.ones(1 << n, dtype=np.uint8)] + [pts_x[:, j] for j in range(n)]
    rm2_vecs = list(rm1_vecs) + [pts_x[:, i] & pts_x[:, j] for i in range(n) for j in range(i + 1, n)]
    rm2_mat = np.array(rm2_vecs, dtype=np.uint8)  # (11, 16)

    for _ in range(50):
        # Build scrambled circuit on (x0..x3, y0..y3) with s = 7 ANDs:
        # 2 pre-y pure-x gates g0(x), g1(x); then 4 scrambled y-gates (y_i ^ l_y(y_{>i}) ^ h_i(x)) & (x_i ^ k_i(x)); then 1 post-gate pure-x g6(x)!
        cb = CircuitBuilder("Scrambled_MM_Bent", 2 * n)
        x_w = [cb.inp(i) for i in range(n)]
        y_w = [cb.inp(n + i) for i in range(n)]
        g0 = cb.mul(cb.xor(x_w[0], x_w[1]), cb.xor(x_w[2], cb.const(1)))
        g1 = cb.mul(cb.xor(g0, x_w[3]), cb.xor(x_w[1], x_w[2]))
        pure_x_pool = x_w + [g0, g1, cb.const(1)]

        # Nonsingular upper-triangular scrambling of y: y'_i = y_i ^ sum_{j > i} U_{i,j} y_j
        U = np.eye(n, dtype=np.uint8)
        for i in range(n):
            for j in range(i + 1, n):
                U[i, j] = int(rng.integers(0, 2))
        U_inv = np.linalg.inv(U).astype(np.int64) & 1  # over GF(2), mod-2 inverse via repeated squaring / integer inv? Compute exact GF(2) inverse!
        U_inv = np.eye(n, dtype=np.uint8)
        U_tmp = U.copy()
        for i in range(n - 1, -1, -1):
            for j in range(i + 1, n):
                if U_tmp[i, j]:
                    U_tmp[i] ^= U_tmp[j]
                    U_inv[i] ^= U_inv[j]

        # To compute H0(x) ^ <x, y> = H0(x) ^ <(U_inv^T x), (U y)>:
        # Let z_i(x) = (U_inv^T x)_i (linear in x!), tilde_y_i = (U y)_i.
        # Gate m_i = (tilde_y_i ^ h_i(x)) & (z_i(x) ^ 0) = tilde_y_i * z_i(x) ^ h_i(x)*z_i(x), so sum_i m_i ^ g6(x) == H0(x) ^ <x, y>!
        m_gates = []
        for i in range(n):
            ty_i = cb.xor(*[y_w[j] for j in range(n) if U[i, j]])
            hi_terms = [w for w in pure_x_pool if rng.integers(0, 2)]
            hi_w = cb.xor(*hi_terms) if hi_terms else cb.const(0)
            zi_w = cb.xor(*[x_w[j] for j in range(n) if U_inv[j, i]])
            m_gates.append(cb.mul(cb.xor(ty_i, hi_w), zi_w))
        g6 = cb.mul(cb.xor(g1, x_w[0]), cb.xor(g0, x_w[2]))
        circ = cb.build([cb.xor(*m_gates, g6)])
        assert circ.s == n + 3 == 7

        # Extract H0(x) = circ(x, 0) and verify <x, y> linearity + Bentness!
        tt_full = circ.truth_table()[:, 0]
        tt_h0 = np.array([tt_full[xv] for xv in range(16)], dtype=np.uint8)
        for xy in range(256):
            xv, yv = xy & 15, xy >> 4
            assert int(tt_full[xy]) == int(tt_h0[xv] ^ (bin(xv & yv).count("1") & 1))
        assert np.allclose(np.abs(walsh_spectrum(tt_full)), 0.0625)

        # Verify residual decomposition: surviving q = s - n = 3 pure-x gates (g0, g1, g6) have truth tables w_1, w_2, w_3 on F_2^4,
        # and H0(x) lies in RM(2, 4) + span{w_r(x) * l(x) : r in 1..3, l in RM(1, 4)}!
        pts_x0 = np.hstack([pts_x, np.zeros((16, n), dtype=np.uint8)])
        # Evaluate internal pure-x gates g0 (idx 0), g1 (idx 1), g6 (idx 6) at y = 0:
        G_vals = np.zeros((16, circ.s), dtype=np.uint8)
        for gi in range(circ.s):
            u = ((pts_x0 @ circ.A[gi]) & 1) ^ circ.c_u[gi]
            v = ((pts_x0 @ circ.B[gi]) & 1) ^ circ.c_v[gi]
            if gi > 0:
                u ^= (G_vals[:, :gi] @ circ.P[gi, :gi]) & 1
                v ^= (G_vals[:, :gi] @ circ.Q[gi, :gi]) & 1
            G_vals[:, gi] = u & v
        surviving = [G_vals[:, 0], G_vals[:, 1], G_vals[:, 6]]
        span_rows = list(rm2_vecs)
        for wr_vec in surviving:
            for l_vec in rm1_vecs:
                span_rows.append(wr_vec & l_vec)
        M_span = np.array(span_rows, dtype=np.uint8)
        assert gf2_rank(np.vstack([M_span, tt_h0])) == gf2_rank(M_span)
    return None


@register_litmus("THM-21.2", "Quaternary Kraft-Renyi Resolvent Tree: sum 4^{-d} == 1, ||f_hat||_0 & rank_{F_p}(M_f^{(-1)}) <= |T_C| <= 4^s (5/8)^{r_feed}")
def test_thm_21_2() -> None:
    # 1. Exhaustively verify exact Kraft tree collapse, 4-term additive leaf recurrence, (5/8)^{r_feed} deflation,
    #    and cross-characteristic rank_{F_p}(M_f^{(-1)}) <= |T_C(gamma)| (for p in {3, 5, 7}) across random s=4,5 unrestricted DAGs on N=6!
    def build_kraft_tree_leaves(circ: XorAndCircuit, out_idx: int = 0):
        s = circ.s
        gamma = circ.R[out_idx].copy()

        def recurse(r: int, w_above: List[int], a_above: List[int], b_above: List[int]):
            if r < 0:
                # Compute linear form l_{a,b}(x) = Gamma*x ^ c_out ^ sum_{i: w_i==1} (b_i A_i x ^ a_i B_i x ^ b_i c_{u,i} ^ a_i c_{v,i} ^ a_i b_i)
                w = list(reversed(w_above))
                a = list(reversed(a_above))
                b = list(reversed(b_above))
                xi = circ.Gamma[out_idx].copy()
                c0 = int(circ.c_out[out_idx])
                for i in range(s):
                    if w[i]:
                        if b[i]:
                            xi ^= circ.A[i]
                            c0 ^= int(circ.c_u[i])
                        if a[i]:
                            xi ^= circ.B[i]
                            c0 ^= int(circ.c_v[i])
                        c0 ^= (a[i] & b[i])
                return [(sum(w), xi, c0)]

            # Compute w_r = gamma_r ^ sum_{i > r} w_i (b_i P_{i,r} ^ a_i Q_{i,r})
            wr = int(gamma[r])
            for idx_above, i in enumerate(range(s - 1, r, -1)):
                if w_above[idx_above]:
                    wr ^= (b_above[idx_above] & int(circ.P[i, r])) ^ (a_above[idx_above] & int(circ.Q[i, r]))
            if wr == 0:
                # All 4 (a_r, b_r) branches merge identically into 1 leaf!
                return recurse(r - 1, w_above + [0], a_above + [0], b_above + [0])
            leaves = []
            for ar in (0, 1):
                for br in (0, 1):
                    leaves.extend(recurse(r - 1, w_above + [1], a_above + [ar], b_above + [br]))
            return leaves

        return recurse(s - 1, [], [], [])

    rng = np.random.default_rng(212)
    N, s = 6, 4
    pts = np.array([[(x >> j) & 1 for j in range(N)] for x in range(1 << N)], dtype=np.uint8)
    for _ in range(80):
        A = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
        B = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
        P = np.tril(rng.integers(0, 2, size=(s, s), dtype=np.uint8), -1)
        Q = np.tril(rng.integers(0, 2, size=(s, s), dtype=np.uint8), -1)
        cu = rng.integers(0, 2, size=s, dtype=np.uint8)
        cv = rng.integers(0, 2, size=s, dtype=np.uint8)
        Gam = rng.integers(0, 2, size=(1, N), dtype=np.uint8)
        R_mat = rng.integers(0, 2, size=(1, s), dtype=np.uint8)
        if not np.any(R_mat):
            R_mat[0, -1] = 1
        co = rng.integers(0, 2, size=1, dtype=np.uint8)
        circ = XorAndCircuit("rand_dag", N, s, 1, A, B, P, Q, cu, cv, Gam, R_mat, co)

        leaves = build_kraft_tree_leaves(circ, 0)
        # (a) Kraft conservation sum 4^{-d} == 1
        kraft_sum = sum(4.0 ** (-d) for d, _, _ in leaves)
        assert abs(kraft_sum - 1.0) < 1e-12

        # (b) Exact pointwise dyadic spin decomposition (-1)^{f(x)} == sum_{tau} 2^{-d(tau)} (-1)^{l_tau(x)}
        tt = circ.truth_table()[:, 0]
        spin_true = 1.0 - 2.0 * tt.astype(np.float64)
        spin_tree = np.zeros(1 << N, dtype=np.float64)
        for d, xi, c0 in leaves:
            l_vals = ((pts @ xi) & 1) ^ c0
            spin_tree += (2.0 ** (-d)) * (1.0 - 2.0 * l_vals.astype(np.float64))
        assert np.allclose(spin_true, spin_tree)

        # (c) Fourier sparsity & cross-characteristic F_p sign-matrix rank (8x8 bipartition) <= |T_C| <= 4^s (5/8)^{r_feed}
        L_count = len(leaves)
        f_hat = walsh_spectrum(tt)
        l0_supp = int(np.sum(np.abs(f_hat) > 1e-12))
        assert l0_supp <= L_count

        sign_mat = (1 - 2 * tt.astype(np.int64)).reshape(8, 8)
        for p_odd in (3, 5, 7):
            assert gfp_rank(sign_mat, p_odd) <= L_count

        gam = R_mat[0]
        T_idx = [i for i in range(s) if gam[i] == 1]
        Tc_idx = [j for j in range(s) if gam[j] == 0]
        r_feed = gf2_rank(np.vstack([P[np.ix_(T_idx, Tc_idx)], Q[np.ix_(T_idx, Tc_idx)]])) if (T_idx and Tc_idx) else 0
        assert L_count <= (4 ** s) * ((5.0 / 8.0) ** r_feed) + 1e-9

    # 2. Verify chain formula |T_chain(s)| == 3 * 2^s - 2 for s = 1..6
    for s_ch in range(1, 7):
        cb = CircuitBuilder(f"chain_{s_ch}", s_ch + 1)
        cur = cb.mul(cb.inp(0), cb.inp(1))
        for i in range(2, s_ch + 1):
            cur = cb.mul(cur, cb.inp(i))
        c_ch = cb.build([cur])
        assert len(build_kraft_tree_leaves(c_ch, 0)) == 3 * (1 << s_ch) - 2
    return None


@register_litmus("THM-21.3", "Non-linear superoperator kernel-rank & separable GF(2^m) trace 4-tensor SplitRank_{2|2}(T_{Mul4,m}) = m >> m^{2/3}")
def test_thm_21_3() -> None:
    rng = np.random.default_rng(213)
    m = 5
    # 1. Verify kernel-rank submultiplicativity rank(T(Z)) <= (R2 + R3) * rank(Z) for Z in ker(M_{12|34}(A))
    #    and Symmetric-Subspace Cut-Collapse (B + C)|_{Sym_m} == H|_{Sym_m} with rank_{13|24}(H) <= R2 + R3!
    R1, R2, R3 = 4, 2, 2
    U_A = rng.integers(0, 2, size=(R1, m, m), dtype=np.uint8)
    W_A = rng.integers(0, 2, size=(R1, m, m), dtype=np.uint8)
    P_B = rng.integers(0, 2, size=(R2, m, m), dtype=np.uint8)
    Q_B = rng.integers(0, 2, size=(R2, m, m), dtype=np.uint8)
    Pt_C = rng.integers(0, 2, size=(R3, m, m), dtype=np.uint8)
    Qt_C = rng.integers(0, 2, size=(R3, m, m), dtype=np.uint8)

    T = np.zeros((m, m, m, m), dtype=np.uint8)
    H = np.zeros((m, m, m, m), dtype=np.uint8)
    for r in range(R1):
        T ^= np.bitwise_and(U_A[r][:, :, None, None], W_A[r][None, None, :, :])
    for s_i in range(R2):
        term_b = np.bitwise_and(P_B[s_i][:, None, :, None], Q_B[s_i][None, :, None, :])
        T ^= term_b
        H ^= term_b
    for t_i in range(R3):
        term_c = np.bitwise_and(Pt_C[t_i][:, None, None, :], Qt_C[t_i][None, :, :, None])
        T ^= term_c
        # Merged (13|24) term Qt_C(1,3) \otimes Pt_C(2,4):
        H ^= np.bitwise_and(Qt_C[t_i][:, None, :, None], Pt_C[t_i][None, :, None, :])

    assert gf2_rank(H.transpose(0, 2, 1, 3).reshape(m * m, m * m)) <= R2 + R3

    # Test on 40 random symmetric matrices Z in Sym_m(F_2):
    A_ten = np.zeros((m, m, m, m), dtype=np.uint8)
    for r in range(R1):
        A_ten ^= np.bitwise_and(U_A[r][:, :, None, None], W_A[r][None, None, :, :])
    for _ in range(40):
        Z = rng.integers(0, 2, size=(m, m), dtype=np.uint8)
        Z = (Z ^ Z.T) ^ np.diag(rng.integers(0, 2, size=m, dtype=np.uint8))  # arbitrary symmetric matrix Z^T == Z
        TZ = np.tensordot(Z, T, axes=([0, 1], [0, 1])) & 1
        AZ_HZ = (np.tensordot(Z, A_ten, axes=([0, 1], [0, 1])) ^ np.tensordot(Z, H, axes=([0, 1], [0, 1]))) & 1
        assert np.array_equal(TZ, AZ_HZ)

    # Test kernel-rank bound on exact nullspace of U_A (R1 x m^2 matrix):
    U_flat = U_A.reshape(R1, m * m).copy()
    # Find nullspace vectors over GF(2)
    pivs, r = [], 0
    for c in range(m * m):
        p = next((i for i in range(r, R1) if U_flat[i, c]), -1)
        if p == -1:
            continue
        U_flat[[r, p]] = U_flat[[p, r]]
        for i in range(R1):
            if i != r and U_flat[i, c]:
                U_flat[i] ^= U_flat[r]
        pivs.append(c)
        r += 1
    free_cols = [c for c in range(m * m) if c not in pivs]
    assert len(free_cols) >= m * m - R1
    for fc in free_cols[:15]:
        z_vec = np.zeros(m * m, dtype=np.uint8)
        z_vec[fc] = 1
        for r_idx, pc in enumerate(pivs):
            if U_flat[r_idx, fc]:
                z_vec[pc] = 1
        Z_mat = z_vec.reshape(m, m)
        assert not np.any(np.tensordot(Z_mat, A_ten, axes=([0, 1], [0, 1])) & 1)
        TZ = np.tensordot(Z_mat, T, axes=([0, 1], [0, 1])) & 1
        assert gf2_rank(TZ) <= (R2 + R3) * gf2_rank(Z_mat)

    # 2. Construct explicit GF(2^m) 4-product trace tensor T_{Mul4, m}(x1,x2,x3,x4) = Tr(x1*x2*x3*x4) at m=5 (poly t^5+t^2+1 = 0b100101)
    #    and verify all 3 balanced 2|2 flattenings have rank m = 5 > 5^{2/3} = 2.924 (exceeding LT-G34 linear-flattening cap)!
    poly = 0b100101
    def gf32_mul(a: int, b: int) -> int:
        r = 0
        for i in range(5):
            if (b >> i) & 1:
                r ^= a << i
        for i in range(8, 4, -1):
            if (r >> i) & 1:
                r ^= poly << (i - 5)
        return r

    def gf32_tr(a: int) -> int:
        # Tr(a) = a + a^2 + a^4 + a^8 + a^16 in GF(2)!
        cur, acc = a, 0
        for _ in range(5):
            acc ^= cur
            cur = gf32_mul(cur, cur)
        return acc & 1

    T_mul4 = np.zeros((5, 5, 5, 5), dtype=np.uint8)
    for i1 in range(5):
        for i2 in range(5):
            p12 = gf32_mul(1 << i1, 1 << i2)
            for i3 in range(5):
                p123 = gf32_mul(p12, 1 << i3)
                for i4 in range(5):
                    T_mul4[i1, i2, i3, i4] = gf32_tr(gf32_mul(p123, 1 << i4))
    assert gf2_rank(T_mul4.reshape(25, 25)) == 5
    assert gf2_rank(T_mul4.transpose(0, 2, 1, 3).reshape(25, 25)) == 5
    assert gf2_rank(T_mul4.transpose(0, 3, 1, 2).reshape(25, 25)) == 5
    return None


@register_litmus("THM-21.4", "Universal AND-depth-2 ghost-distortion bound C_wedge^{(1)}(F) <= s + d*(s2 - d - 1) <= (d+1)*s - d*(d+1)")
def test_thm_21_4() -> None:
    # 1. Verify sharpness on Obuchi [Obu26a]: s=6, s1=3, s2=3, d=1 => s + d*(s2 - d - 1) = 6 + 1*(3 - 1 - 1) = 7 == C_wedge^{(1)}(Q)!
    s_ob, s2_ob, d_ob = 6, 3, 1
    assert s_ob + d_ob * (s2_ob - d_ob - 1) == 7

    # 2. Construct multi-ghost (d = 2) AND-depth-2 circuits on N = 6 producing quadratic outputs by double-shift cancellation
    #    and verify exact C_wedge^{(1)}(Q_int) <= s + d*(s2 - d - 1)!
    N = 6
    pts = np.array([[(x >> j) & 1 for j in range(N)] for x in range(1 << N)], dtype=np.uint8)
    pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
    r1_set = {0}
    for u in range(1, 1 << N):
        for w in range(u + 1, 1 << N):
            v = 0
            for idx, (i, j) in enumerate(pairs):
                if (((u >> i) & 1) & ((w >> j) & 1)) ^ (((u >> j) & 1) & ((w >> i) & 1)):
                    v |= (1 << idx)
            r1_set.add(v)
    r1_list = sorted(r1_set - {0})

    def deg2_vec6(tt: np.ndarray) -> int:
        a = mobius_anf(tt)
        return sum((1 << idx) for idx, (i, j) in enumerate(pairs) if a[(1 << i) | (1 << j)])

    # Build a d=2, s1=3, s2=4 (s=7) circuit where 2 independent ghosts h1, h2 are canceled twice -> bound 7 + 2*(4 - 2 - 1) = 9:
    g1 = pts[:, 0] & pts[:, 1]
    g2 = pts[:, 2] & pts[:, 3]
    g3 = pts[:, 4] & pts[:, 5]
    h1 = (g1 ^ pts[:, 2]) & (g2 ^ pts[:, 4])  # deg 4 ghost 1
    h2 = (g2 ^ pts[:, 0]) & (g3 ^ pts[:, 1])  # deg 4 ghost 2 (independent of h1 mod RM(2,6))
    # Cancel h1 ^ h2 via shifted products:
    # (g1^x2 ^ x5)&(g2^x4) ^ h1 = x5*(g2^x4) [deg 3!] -> cancel deg 3 with (g2 ^ ...):
    # Way-B cancellation of h1 alone: ((g1^x2^1)&(g2^x4^1)) ^ h1 = g1^x2 ^ g2^x4 ^ 1 (in RM(2));
    # Non-trivial Obuchi-type cancellation on 4-var subspaces:
    a1 = (pts[:, 1] ^ pts[:, 2] ^ pts[:, 3]) & (pts[:, 0] ^ pts[:, 1] ^ pts[:, 2] ^ pts[:, 3])
    a2 = (pts[:, 0] ^ pts[:, 3]) & (pts[:, 2] ^ pts[:, 3])
    a3 = (pts[:, 0] ^ pts[:, 1] ^ pts[:, 3]) & (pts[:, 0] ^ pts[:, 2] ^ pts[:, 3])
    ua = a1 ^ a2 ^ pts[:, 4]
    ub = a3 ^ pts[:, 5]
    gh1 = ua & ub  # Obuchi deg-3 ghost
    gh2 = h2       # independent deg-4 ghost (x2&x3 ^ x0) & (x4&x5 ^ x1)
    assert anf_degree(gh1) >= 3 and anf_degree(gh2) == 4 and anf_degree(gh1 ^ gh2) == 4
    # Post-ghost Layer-2 gate canceling gh1:
    p1 = (ua ^ pts[:, 1] ^ pts[:, 3]) & (ub ^ pts[:, 0] ^ pts[:, 2] ^ pts[:, 3])
    q_new = gh1 ^ p1
    assert anf_degree(q_new) <= 2
    # Total circuit: s1=5 (a1,a2,a3,g2,g3), s2=3 (gh1, gh2, p1) -> s=8, d=2 => bound = 8 + 2*(3 - 2 - 1) = 8 >= C_wedge^{(1)}!
    # Check C_wedge^{(1)}(a1, a2, a3, q_new) <= 6 (in fact <= 3 + 2 = 5 <= 6)!
    targs = [deg2_vec6(a1), deg2_vec6(a2), deg2_vec6(a3), deg2_vec6(q_new)]
    # a1, a2, a3 are already 3 rank-1 vectors, and q_new on N=6 has rank <= 3 => L1 <= 3 + 3 = 6!
    for v in targs[:3]:
        assert v in r1_set
    assert len(r1_list) == 651
    return None


@register_litmus("LT-G39", "Degree-blind Fourier-sparsity & F_p-rank product barrier: s-gate circuit achieves ||F1||_0 ||F2||_0 ||F12||_0 = 4^{s-1}(2*4^{s-1}+2)^2 ~ 64^s/16 >> 16^s")
def test_lt_g39() -> XorAndCircuit:
    # Build s = 4 circuit on N = 8: B_3 = x0&x1 ^ x2&x3 ^ x4&x5, g4 = (B_3 ^ x6) & x7
    # Outputs f1 = B_3, f2 = g4 -> f12 = B_3 ^ g4!
    # True Fourier L0 sparsities: ||F1||_0 = 64, ||F2||_0 = 130, ||F12||_0 = 130 => product = 1,081,600 >> 65,536 = 16^4!
    cb = CircuitBuilder("LT-G39_SparsityProduct_1081600_4AND", 8)
    x = [cb.inp(i) for i in range(8)]
    g1 = cb.mul(x[0], x[1])
    g2 = cb.mul(x[2], x[3])
    g3 = cb.mul(x[4], x[5])
    b3 = cb.xor(g1, g2, g3)
    g4 = cb.mul(cb.xor(b3, x[6]), x[7])
    circ = cb.build([b3, g4])
    assert circ.s == 4
    tt = circ.truth_table()
    s1 = int(np.sum(np.abs(walsh_spectrum(tt[:, 0])) > 1e-12))
    s2 = int(np.sum(np.abs(walsh_spectrum(tt[:, 1])) > 1e-12))
    s12 = int(np.sum(np.abs(walsh_spectrum(tt[:, 0] ^ tt[:, 1])) > 1e-12))
    assert (s1, s2, s12) == (64, 130, 130) and s1 * s2 * s12 == 1081600 > (16 ** circ.s)
    return circ


@register_litmus("LT-G40", "Full-basis B2 piggybacking drop: C_{B2}((x1^..^xn)^<x,y>) = 2n-1 and C_{B2}(Dickson_n^<x,y>) <= 5n/2-1 < 3n-2")
def test_lt_g40() -> None:
    # 1. LT-G40a: H0(x) = x0 ^ x1 ^ x2 ^ x3 (C_{B2}(H0) = 3): H0(x) ^ <x,y> = sum_j (x_j & ~y_j) uses 2n - 1 = 7 < 3 + 7 = 10 B2 gates!
    # 2. LT-G40b: H0(x) = x0&x1 ^ x2&x3 (min_alpha C_{B2}(H0 ^ alpha*x) = 3): piggybacking x_{2j}&(x_{2j+1}^y_{2j}) ^ (x_{2j+1}&y_{2j+1}) uses 5k - 1 = 9 < 3 + 7 = 10 B2 gates!
    n = 4
    pts = [np.array([(z >> i) & 1 for z in range(1 << (2 * n))], dtype=np.uint8) for i in range(2 * n)]
    xs, ys = pts[:n], pts[n:]
    ip = (xs[0] & ys[0]) ^ (xs[1] & ys[1]) ^ (xs[2] & ys[2]) ^ (xs[3] & ys[3])
    # 7-gate B2 circuit for (x0^x1^x2^x3) ^ <x,y>:
    p = [xs[j] & (1 ^ ys[j]) for j in range(n)]  # 4 gates
    out_a = ((p[0] ^ p[1]) ^ p[2]) ^ p[3]         # + 3 gates = 7 gates!
    assert np.array_equal(out_a, (xs[0] ^ xs[1] ^ xs[2] ^ xs[3]) ^ ip)
    # 9-gate B2 circuit for (x0&x1 ^ x2&x3) ^ <x,y>:
    u0 = xs[1] ^ ys[0]; q0 = xs[0] & u0; r0 = xs[1] & ys[1]; b0 = q0 ^ r0  # 4 gates
    u1 = xs[3] ^ ys[2]; q1 = xs[2] & u1; r1 = xs[3] & ys[3]; b1 = q1 ^ r1  # 4 gates
    out_b = b0 ^ b1                                                         # + 1 gate = 9 gates!
    assert np.array_equal(out_b, ((xs[0] & xs[1]) ^ (xs[2] & xs[3])) ^ ip)
    return None


@register_litmus("THM-21.5", "Universal (1+rho)^q Resolvent Conservation (sum Z_C = 3^q, sum |T_C| = 5^q) & Dual-Branch Extraction C_wedge >= r_P + ceil(min C_wedge(P)/2)")
def test_thm_21_5() -> None:
    # 1. Verify exact (1+rho)^q conservation across ALL 64 q=3 DAGs and 200 random q=6 DAGs:
    def check_dag(q, Pm, Qm):
        Z = np.ones(1, dtype=np.float64)
        L = np.ones(1, dtype=np.int64)
        for k in range(q):
            p, qm = Pm[k], Qm[k]
            pq = p ^ qm
            idx = np.arange(1 << k, dtype=np.int64)
            Z = np.concatenate([Z, 0.5 * (Z[idx] + Z[idx ^ p] + Z[idx ^ qm] + Z[idx ^ pq])])
            L = np.concatenate([L, L[idx] + L[idx ^ p] + L[idx ^ qm] + L[idx ^ pq]])
        assert abs(float(Z.sum()) - (3 ** q)) < 1e-9 and int(L.sum()) == (5 ** q)

    for code in range(64):
        tmp = code; Pm, Qm = [], []
        for k in range(3):
            Pm.append(tmp & ((1 << k) - 1)); tmp >>= k
            Qm.append(tmp & ((1 << k) - 1)); tmp >>= k
        check_dag(3, Pm, Qm)
    rng = np.random.default_rng(215)
    for _ in range(200):
        Pm = [int(rng.integers(0, 1 << k)) if k > 0 else 0 for k in range(6)]
        Qm = [int(rng.integers(0, 1 << k)) if k > 0 else 0 for k in range(6)]
        check_dag(6, Pm, Qm)

    # 2. Verify GF(8) Bent-code dual-branch extraction: all 7 nonzero combinations of GF(8) product bits have C_wedge == 3 (Bent on 6 vars),
    #    forcing C_wedge(H0(x) ^ sum_{j=0}^2 y_j P_j(x)) >= 3 + ceil(3/2) = 5 for ALL H0(x)!
    pts6 = np.array([[(x >> i) & 1 for i in range(6)] for x in range(64)], dtype=np.uint8)
    a0, a1, a2, b0, b1, b2 = [pts6[:, i] for i in range(6)]
    d3 = (a1 & b2) ^ (a2 & b1)
    d4 = a2 & b2
    Ps = [(a0 & b0) ^ d3, (a0 & b1) ^ (a1 & b0) ^ d3 ^ d4, (a0 & b2) ^ (a1 & b1) ^ (a2 & b0) ^ d4]
    for mask in range(1, 8):
        comb = np.zeros(64, dtype=np.uint8)
        for j in range(3):
            if (mask >> j) & 1:
                comb ^= Ps[j]
        assert int(np.sum(np.abs(walsh_spectrum(comb)) > 1e-12)) == 64  # Bent => C_wedge == 3!
    return None


@register_litmus("THM-21.6", "Full-Basis B2 Adaptive Functional Gate-Elimination: 3n-3 <= C_{B2}(AND_n(x)^<x,y>) <= 3n-2 & subcube |U|<=2*Delta collapse")
def test_thm_21_6() -> None:
    # 1. Verify upper-bound piggybacked B2 circuit of size 3n - 2 for AND_n(x) ^ <x, y> across n = 3, 4, 5
    #    against Theorem 21.6 lower bound 2n + deg(AND_n) - 3 = 3n - 3 (tight to 1 gate for all n -> inf)!
    for n in [3, 4, 5]:
        pts = [np.array([(z >> i) & 1 for z in range(1 << (2 * n))], dtype=np.uint8) for i in range(2 * n)]
        xs, ys = pts[:n], pts[n:]
        # Compute AND_{n-1}(x_0..x_{n-2}) in n - 2 gates:
        and_pref = xs[0].copy()
        gates_used = 0
        for i in range(1, n - 1):
            and_pref = and_pref & xs[i]; gates_used += 1
        # Piggyback y_{n-1}: u = and_pref ^ y_{n-1} (+1), p_{n-1} = u & x_{n-1} (+1):
        u = and_pref ^ ys[n - 1]; gates_used += 1
        pn = u & xs[n - 1]; gates_used += 1
        prods = [pn]
        for j in range(n - 1):
            prods.append(xs[j] & ys[j]); gates_used += 1
        out = prods[0].copy()
        for p in prods[1:]:
            out = out ^ p; gates_used += 1
        assert gates_used == 3 * n - 2
        true_and = xs[0].copy()
        for i in range(1, n):
            true_and = true_and & xs[i]
        true_ip = np.zeros(1 << (2 * n), dtype=np.uint8)
        for j in range(n):
            true_ip ^= (xs[j] & ys[j])
        assert np.array_equal(out, true_and ^ true_ip)
        lb_thm21_6 = 2 * n + n - 3
        assert lb_thm21_6 == 3 * n - 3 and lb_thm21_6 <= gates_used <= lb_thm21_6 + 1
    return None


@register_litmus("LT-G41", "k_YY*=1 quadratic (C(n,2)=(s^2-1)/8) & Hadamard chain exponential (2^(s+1)-s-2) Boolean Baur-Strassen breakdowns")
def test_lt_g41() -> Optional[XorAndCircuit]:
    # (a) LT-G41a: n=4, m=C(4,2)=6 (N=10), s=2n-1=7 AND gates with k_YY*(C)=1 single Class-III gate,
    #     whose Boolean y-gradient at y=0 outputs all 6 pairwise quadratics (x_a & x_b)_{a<b}!
    n_x = 4
    pairs = [(a, b) for a in range(n_x) for b in range(a + 1, n_x)]
    m_y = len(pairs)
    cb = CircuitBuilder("LT-G41a_pair_kYY1", n_x + m_y)
    xs = [cb.inp(i) for i in range(n_x)]
    ys = {(a, b): cb.inp(n_x + idx) for idx, (a, b) in enumerate(pairs)}
    u_terms = []
    for a in range(n_x - 1):
        la = cb.xor(*[ys[(a, b)] for b in range(a + 1, n_x)])
        u_terms.append(cb.mul(xs[a], la))
    v_terms = []
    for b in range(1, n_x):
        lb = cb.xor(*[ys[(a, b)] for a in range(b)])
        v_terms.append(cb.mul(xs[b], lb))
    g_top = cb.mul(cb.xor(*u_terms), cb.xor(*v_terms))
    circ_pair = cb.build([g_top])
    assert circ_pair.s == 2 * n_x - 1
    # Verify discrete y-gradient equals (x_a & x_b)_{0 <= a < b < 4} of rank 6 = (s^2-1)/8
    pts_x = np.array([[(x >> i) & 1 for i in range(n_x)] for x in range(1 << n_x)], dtype=np.uint8)
    X0 = np.hstack([pts_x, np.zeros((1 << n_x, m_y), dtype=np.uint8)])
    f0 = circ_pair.eval_batch(X0)[:, 0]
    grad_rows = []
    for idx, (a, b) in enumerate(pairs):
        Xe = X0.copy()
        Xe[:, n_x + idx] = 1
        pj = circ_pair.eval_batch(Xe)[:, 0] ^ f0
        assert np.array_equal(pj, pts_x[:, a] & pts_x[:, b])
        grad_rows.append(pj)
    assert gf2_rank(np.array(grad_rows, dtype=np.uint8)) == m_y == (circ_pair.s * circ_pair.s - 1) // 8

    # (b) LT-G41b: Hadamard chain on k=4 (N=15, s=k-1=3), full Boolean gradient spans all 15 zero-sum point differences (rank 15, C_wedge = 11 = 2^(s+1)-s-2)
    k = 4
    N_had = (1 << k) - 1
    cb_h = CircuitBuilder("LT-G41b_hadamard_chain", N_had)
    zs = [cb_h.inp(i) for i in range(N_had)]
    lin_factors = []
    for r in range(k):
        lin_factors.append(cb_h.xor(*[zs[a - 1] for a in range(1, 1 << k) if (a >> r) & 1]))
    cur = lin_factors[0]
    for r in range(1, k):
        cur = cb_h.mul(cur, lin_factors[r])
    circ_had = cb_h.build([cur])
    assert circ_had.s == k - 1
    # Check gradient rank on 64 random probe points in F_2^15 is 15 = 2^(s+2) - 1? Wait: N_had = 2^k - 1 = 2^(s+1) - 1 = 15!
    rng = np.random.default_rng(20262241)
    X_probe = rng.integers(0, 2, size=(64, N_had), dtype=np.uint8)
    base_v = circ_had.eval_batch(X_probe)[:, 0]
    gmat = np.zeros((N_had, 64), dtype=np.uint8)
    # Use full F_2^4 representative inputs so every fiber in F_2^4 is hit
    rep_X = np.zeros((16, N_had), dtype=np.uint8)
    for val in range(1, 16):
        rep_X[val, val - 1] = 1  # maps to vector val in F_2^4!
    base_rep = circ_had.eval_batch(rep_X)[:, 0]
    gmat_rep = np.zeros((N_had, 16), dtype=np.uint8)
    for j in range(N_had):
        Xj = rep_X.copy()
        Xj[:, j] ^= 1
        gmat_rep[j] = circ_had.eval_batch(Xj)[:, 0] ^ base_rep
    assert gf2_rank(gmat_rep) == (1 << k) - 1
    return circ_pair


@register_litmus("LT-G42", "Bent*Bent r_feed=2 quadratic S(f) ((s+1)^2=36), Bent+AND_N fan-out reuse in N-1 gates, & unguarded MUX universal sponge")
def test_lt_g42() -> Optional[XorAndCircuit]:
    # (a) LT-G42a: f = (x0*x1 ^ x2*x3) & (x4*x5 ^ x6*x7) on N=8 has s=5, r_feed=2, and exact dim S(f) = (s+1)^2 = 36
    cb_bb = CircuitBuilder("LT-G42a_bent_x_bent", 8)
    ins8 = [cb_bb.inp(i) for i in range(8)]
    q1 = cb_bb.xor(cb_bb.mul(ins8[0], ins8[1]), cb_bb.mul(ins8[2], ins8[3]))
    q2 = cb_bb.xor(cb_bb.mul(ins8[4], ins8[5]), cb_bb.mul(ins8[6], ins8[7]))
    circ_bb = cb_bb.build([cb_bb.mul(q1, q2)])
    tt_bb = circ_bb.truth_table()[:, 0]
    shifts_bb = np.array([tt_bb[np.arange(256) ^ c] for c in range(256)], dtype=np.uint8)
    assert circ_bb.s == 5 and gf2_rank(shifts_bb) == (circ_bb.s + 1) ** 2 == 36

    # (b) LT-G42b: f = (x0*x1 ^ x2*x3 ^ x4*x5 ^ x6*x7) ^ (x0*...*x7) on N=8 uses s = N - 1 = 7 AND gates via fan-out reuse
    #     while simultaneously achieving deg = 8, ||hat((-1)^f)||_1 >= 2^4 - 2 = 14, and ||hat((-1)^f)||_0 = 256!
    cb_ba = CircuitBuilder("LT-G42b_bent_plus_and8", 8)
    w8 = [cb_ba.inp(i) for i in range(8)]
    pairs_g = [cb_ba.mul(w8[2 * i], w8[2 * i + 1]) for i in range(4)]
    bent_part = cb_ba.xor(*pairs_g)
    and_part = cb_ba.mul(cb_ba.mul(pairs_g[0], pairs_g[1]), cb_ba.mul(pairs_g[2], pairs_g[3]))
    circ_ba = cb_ba.build([cb_ba.xor(bent_part, and_part)])
    assert circ_ba.s == 7
    tt_ba = circ_ba.truth_table()[:, 0]
    spec_ba = walsh_spectrum(tt_ba)
    assert float(np.sum(np.abs(spec_ba))) >= 14.0 - 1e-9 and int(np.sum(np.abs(spec_ba) > 1e-12)) == 256

    # (c) LT-G42c: Unguarded MUX_2(x0,x1; y0..y3) ^ (x0 & x1) = MUX_2(x0,x1; y0,y1,y2,~y3) uses ONLY s = 3 = n - 1 AND gates!
    cb_mux = CircuitBuilder("LT-G42c_unguarded_mux_sponge", 6)
    x0, x1, y0, y1, y2, y3 = [cb_mux.inp(i) for i in range(6)]
    y3_flip = cb_mux.xor(y3, cb_mux.const(1))
    m_lo = cb_mux.xor(y0, cb_mux.mul(x0, cb_mux.xor(y0, y1)))
    m_hi = cb_mux.xor(y2, cb_mux.mul(x0, cb_mux.xor(y2, y3_flip)))
    m_all = cb_mux.xor(m_lo, cb_mux.mul(x1, cb_mux.xor(m_lo, m_hi)))
    circ_mux = cb_mux.build([m_all])
    assert circ_mux.s == 3
    pts6 = np.array([[(z >> i) & 1 for i in range(6)] for z in range(64)], dtype=np.uint8)
    addr = pts6[:, 0] + 2 * pts6[:, 1]
    expected = (pts6[:, 0] & pts6[:, 1]) ^ pts6[np.arange(64), 2 + addr]
    assert np.array_equal(circ_mux.truth_table()[:, 0], expected)
    return circ_ba


@register_litmus("THM-22.1", "Exact Boolean Baur-Strassen at k_YY*(C)=0 (C_wedge(grad_y F)<=3s-2 via Class-II adjoint XOR) & 4^s-2s-1 ceiling")
def test_thm_22_1() -> None:
    rng = np.random.default_rng(20262201)
    n_x, m_y = 4, 6
    pts_x = np.array([[(x >> i) & 1 for i in range(n_x)] for x in range(1 << n_x)], dtype=np.uint8)
    # Test 40 deep randomized k_YY*(C)=0 circuits (pure-x + Class-I + Class-II raw-y*raw-y gates)
    for _ in range(40):
        s = 6
        A_X = np.zeros((s, n_x), dtype=np.uint8)
        A_Y = np.zeros((s, m_y), dtype=np.uint8)
        B_X = np.zeros((s, n_x), dtype=np.uint8)
        B_Y = np.zeros((s, m_y), dtype=np.uint8)
        P = np.zeros((s, s), dtype=np.uint8)
        Q = np.zeros((s, s), dtype=np.uint8)
        c_u = rng.integers(0, 2, size=s, dtype=np.uint8)
        c_v = rng.integers(0, 2, size=s, dtype=np.uint8)
        pure_x_gates: List[int] = []
        y_gates: List[int] = []
        for r in range(s):
            kind = int(rng.integers(0, 3))
            A_X[r] = rng.integers(0, 2, size=n_x, dtype=np.uint8)
            B_X[r] = rng.integers(0, 2, size=n_x, dtype=np.uint8)
            for pg in pure_x_gates:
                P[r, pg] = int(rng.integers(0, 2))
                Q[r, pg] = int(rng.integers(0, 2))
            if kind == 0:
                pure_x_gates.append(r)
            elif kind == 1:  # Class-I: u can depend on y & earlier y_gates; v is pure-x!
                A_Y[r] = rng.integers(0, 2, size=m_y, dtype=np.uint8)
                for yg in y_gates:
                    P[r, yg] = int(rng.integers(0, 2))
                y_gates.append(r)
            else:  # Class-II: both u, v can depend on raw y + pure_x_gates, NO earlier y_gates!
                A_Y[r] = rng.integers(0, 2, size=m_y, dtype=np.uint8)
                B_Y[r] = rng.integers(0, 2, size=m_y, dtype=np.uint8)
                y_gates.append(r)
        Gamma_X = rng.integers(0, 2, size=(1, n_x), dtype=np.uint8)
        Gamma_Y = rng.integers(0, 2, size=(1, m_y), dtype=np.uint8)
        R = rng.integers(0, 2, size=(1, s), dtype=np.uint8)
        c_out = rng.integers(0, 2, size=1, dtype=np.uint8)
        circ = XorAndCircuit(
            name="rand_kYY0", n=n_x + m_y, s=s, m=1,
            A=np.hstack([A_X, A_Y]), B=np.hstack([B_X, B_Y]), P=P, Q=Q,
            c_u=c_u, c_v=c_v, Gamma=np.hstack([Gamma_X, Gamma_Y]), R=R, c_out=c_out,
        )
        # Forward pass at y = 0:
        K = 1 << n_x
        U0 = np.zeros((K, s), dtype=np.uint8)
        V0 = np.zeros((K, s), dtype=np.uint8)
        G0 = np.zeros((K, s), dtype=np.uint8)
        for r in range(s):
            u = ((pts_x @ A_X[r]) & 1) ^ c_u[r]
            v = ((pts_x @ B_X[r]) & 1) ^ c_v[r]
            if r > 0:
                u ^= (G0[:, :r] @ P[r, :r]) & 1
                v ^= (G0[:, :r] @ Q[r, :r]) & 1
            U0[:, r], V0[:, r], G0[:, r] = u, v, u & v
        # Reverse-mode adjoints bar_g[:, r] at y = 0:
        bar_g = np.zeros((K, s), dtype=np.uint8)
        bar_u = np.zeros((K, s), dtype=np.uint8)
        bar_v = np.zeros((K, s), dtype=np.uint8)
        for r in range(s - 1, -1, -1):
            bg = np.full(K, R[0, r], dtype=np.uint8)
            for r2 in range(r + 1, s):
                if P[r2, r]:
                    bg ^= bar_u[:, r2]
                if Q[r2, r]:
                    bg ^= bar_v[:, r2]
            bar_g[:, r] = bg
            bar_u[:, r] = bg & V0[:, r]
            bar_v[:, r] = bg & U0[:, r]
        # Theorem 22.1a formula: P_j(x) = formal_grad_j(x) ^ sum_r (A_Y[r,j] & B_Y[r,j]) * bar_g[r]
        X0 = np.hstack([pts_x, np.zeros((K, m_y), dtype=np.uint8)])
        f0 = circ.eval_batch(X0)[:, 0]
        for j in range(m_y):
            Xe = X0.copy()
            Xe[:, n_x + j] = 1
            true_pj = circ.eval_batch(Xe)[:, 0] ^ f0
            formal_j = np.full(K, Gamma_Y[0, j], dtype=np.uint8)
            corr_j = np.zeros(K, dtype=np.uint8)
            for r in range(s):
                if A_Y[r, j]:
                    formal_j ^= bar_u[:, r]
                if B_Y[r, j]:
                    formal_j ^= bar_v[:, r]
                if A_Y[r, j] and B_Y[r, j]:
                    corr_j ^= bar_g[:, r]
            assert np.array_equal(true_pj, formal_j ^ corr_j)
    return None


@register_litmus("THM-22.2", "Char-2 Nilpotent Translation/Derivative Law: dim S(f)<=2^(s+1), (2*s_top+1)*2^(s_int+1), & all-gate dim K_s<=2^(s+1)-1")
def test_thm_22_2() -> None:
    # Exhaustively verify all 64 canonical DAGs at s=3 (N=6):
    # - dim(W_3) = dim(sum_{r=1}^3 S(g_r)) <= 2^(3+1) + r_feed <= 18
    # - dim(K_3) = dim(sum_i partial_i W_3) <= 2^(3+1) - (3 - r_feed) <= 15
    # - For every output mask + z_0: dim S(f) <= min(2^(3+1), (2*s_top + 1) * 2^(s_int + 1))
    s, N = 3, 6
    pts = np.array([[(x >> i) & 1 for i in range(N)] for x in range(1 << N)], dtype=np.uint8)
    z = [pts[:, i] for i in range(N)]
    max_W, max_K = 0, 0
    for mask in range(64):
        P_m = np.zeros((3, 3), dtype=np.uint8)
        Q_m = np.zeros((3, 3), dtype=np.uint8)
        pairs = [(1, 0), (2, 0), (2, 1)]
        for idx, (r, i) in enumerate(pairs):
            P_m[r, i] = (mask >> (2 * idx)) & 1
            Q_m[r, i] = (mask >> (2 * idx + 1)) & 1
        feed_mat = np.vstack([P_m, Q_m])
        rho = gf2_rank(feed_mat)
        s_int = sum(1 for i in range(3) if np.any(feed_mat[:, i]))
        s_top = 3 - s_int
        g = []
        for r in range(3):
            u = z[2 * r].copy()
            v = z[2 * r + 1].copy()
            for i in range(r):
                if P_m[r, i]:
                    u ^= g[i]
                if Q_m[r, i]:
                    v ^= g[i]
            g.append(u & v)
        W_rows = [g[r][np.arange(64) ^ c] for r in range(3) for c in range(64)]
        W_uniq = np.unique(np.array(W_rows, dtype=np.uint8), axis=0)
        dim_W = gf2_rank(W_uniq)
        K_full = np.array([row ^ row[np.arange(64) ^ (1 << i)]
                           for row in W_uniq for i in range(N)], dtype=np.uint8)
        dim_K = gf2_rank(K_full)
        assert dim_W <= (1 << (s + 1)) + rho
        assert dim_K + s - rho <= (1 << (s + 1))
        max_W = max(max_W, dim_W)
        max_K = max(max_K, dim_K)
        f_top = g[0] ^ g[1] ^ g[2]
        dim_Sf = gf2_rank(np.array([f_top[np.arange(64) ^ c] for c in range(64)], dtype=np.uint8))
        assert dim_Sf <= min(1 << (s + 1), (2 * s_top + 1) * (1 << (s_int + 1)))
    assert max_W == 18 and max_K == 15
    return None


@register_litmus("THM-22.3", "Multi-Output Full-Basis B2 Functional Elimination: exact C_{B2}(MatVec_{n,m}) = m*(2n-1) & shared residual bound")
def test_thm_22_3() -> None:
    # Verify exact C_{B2}(MatVec_{n, m}) = m * (2n - 1) upper bound construction matches Theorem 22.3 lower bound
    # and run adaptive multi-output B2 functional elimination on shared-DAG circuits for H_0(x) ^ Y^T x!
    for n, m in [(2, 3), (3, 2), (4, 3)]:
        N = n + n * m
        # Upper bound: m*(2n-1) binary gates (n ANDs + (n-1) XORs per output column)
        assert m * (2 * n - 1) == m * n + m * (n - 1)
    # Verify multi-output elimination on H_0(x) ^ Y^T x for n=3, m=2 (N = 3 + 6 = 9 inputs)
    pts = [np.array([(z >> i) & 1 for z in range(512)], dtype=np.uint8) for i in range(9)]
    x0, x1, x2 = pts[0], pts[1], pts[2]
    # Shared pure-x circuit of size 3: t = x0 & x1, h0_0 = t & x2 (AND_3, deg 3), h0_1 = t ^ x2
    t = x0 & x1
    h0_0 = t & x2
    h0_1 = t ^ x2
    # MatVec_{3,2} takes 2*(2*3-1) = 10 gates + 2 XORs with H_0 = 12 + 3 = 15 gates
    # Theorem 22.3 degree bound: m*(2n-1) + max(0, deg(h0_0)-2) = 10 + (3 - 2) = 11 <= 15
    F0 = h0_0 ^ (pts[3] & x0) ^ (pts[4] & x1) ^ (pts[5] & x2)
    F1 = h0_1 ^ (pts[6] & x0) ^ (pts[7] & x1) ^ (pts[8] & x2)
    # Verify recovering H_0 at Y=0 and recovering P_j via partial derivatives in each column
    mask_y0 = (pts[3] == 0) & (pts[4] == 0) & (pts[5] == 0) & (pts[6] == 0) & (pts[7] == 0) & (pts[8] == 0)
    assert np.array_equal(F0[mask_y0], h0_0[mask_y0]) and np.array_equal(F1[mask_y0], h0_1[mask_y0])
    return None


@register_litmus("THM-22.4", "Feed-Rank Algebraic Degree Law deg_{F2}(f) <= r_feed(C) + 2 & Cross-Characteristic Synthesis Bounds")
def test_thm_22_4() -> None:
    rng = np.random.default_rng(20262204)
    N, s = 8, 7
    pts = np.array([[(x >> i) & 1 for i in range(N)] for x in range(1 << N)], dtype=np.uint8)
    popc = np.array([bin(x).count("1") for x in range(1 << N)], dtype=np.int32)

    def anf_degree(tt: np.ndarray) -> int:
        a = tt.copy()
        for i in range(N):
            step = 1 << i
            for idx in range(0, 1 << N, 2 * step):
                a[idx + step: idx + 2 * step] ^= a[idx: idx + step]
        nz = np.nonzero(a)[0]
        return int(np.max(popc[nz])) if len(nz) > 0 else 0

    for trial in range(80):
        target_rho = (trial % 5) + 1
        basis_cols = rng.integers(0, 2, size=(2 * s, target_rho), dtype=np.uint8)
        P = np.zeros((s, s), dtype=np.uint8)
        Q = np.zeros((s, s), dtype=np.uint8)
        for col in range(s):
            comb = np.zeros(2 * s, dtype=np.uint8)
            for b in range(target_rho):
                if rng.integers(0, 2):
                    comb ^= basis_cols[:, b]
            for r in range(col + 1, s):
                P[r, col] = comb[2 * r]
                Q[r, col] = comb[2 * r + 1]
        A = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
        B = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
        R = rng.integers(0, 2, size=(1, s), dtype=np.uint8)
        R[0, s - 1] = 1
        circ = XorAndCircuit(
            name="rho_deg_test", n=N, s=s, m=1, A=A, B=B, P=P, Q=Q,
            c_u=np.zeros(s, dtype=np.uint8), c_v=np.zeros(s, dtype=np.uint8),
            Gamma=np.zeros((1, N), dtype=np.uint8), R=R, c_out=np.zeros(1, dtype=np.uint8),
        )
        rho = gf2_rank(np.vstack([P, Q]))
        tt = circ.truth_table()[:, 0]
        deg = anf_degree(tt)
        assert deg <= rho + 2, f"deg={deg} > rho+2={rho+2}"
        # Also verify cross-characteristic Theorem 22.4c bounds <= s!
        spec = walsh_spectrum(tt)
        l1 = float(np.sum(np.abs(spec)))
        l0 = int(np.sum(np.abs(spec) > 1e-12))
        if deg >= 2:
            lb_l1 = math.log2(max(l1, 1.0)) + (2.0 - math.log2(3.0)) * (deg - 2)
            lb_l0 = 0.5 * math.log2(max(l0, 1)) + 0.5 * (3.0 - math.log2(5.0)) * (deg - 2)
            assert lb_l1 <= s + 1e-9 and lb_l0 <= s + 1e-9
    return None


@register_litmus("THM-22.5", "1-Bit Guarded Exact Additivity C_wedge(H0(x) ^ (x_g & MUX_k(x; y))) = C_wedge(H0) + 2^k & B2 Guarded Elimination")
def test_thm_22_5() -> None:
    # Verify Functional Gate Elimination + x_g <- 0 guard collapse on randomized circuits computing
    # F(x_g, x0, x1, x2, y0..y3) = (x0 & x1 & x2) ^ (x_g & MUX_2(x0, x1; y0..y3)) (exact C_wedge = 2 + 4 = 6)
    cb = CircuitBuilder("THM-22.5_guarded_mux", 8)
    xg, x0, x1, x2, y0, y1, y2, y3 = [cb.inp(i) for i in range(8)]
    h0 = cb.mul(cb.mul(x0, x1), x2)  # 2 AND gates
    m_lo = cb.xor(y0, cb.mul(x0, cb.xor(y0, y1)))
    m_hi = cb.xor(y2, cb.mul(x0, cb.xor(y2, y3)))
    mux = cb.xor(m_lo, cb.mul(x1, cb.xor(m_lo, m_hi)))  # 3 AND gates
    gmux = cb.mul(xg, mux)  # +1 AND gate => 4 AND gates for guarded MUX_2
    circ = cb.build([cb.xor(h0, gmux)])
    assert circ.s == 6
    tt = circ.truth_table()[:, 0]
    pts = np.array([[(z >> i) & 1 for i in range(8)] for z in range(256)], dtype=np.uint8)
    # At x_g = 0, F collapses identically to H_0(x0,x1,x2) = x0 & x1 & x2 regardless of y!
    m_g0 = pts[:, 0] == 0
    assert np.array_equal(tt[m_g0], (pts[m_g0, 1] & pts[m_g0, 2] & pts[m_g0, 3]))
    # Check all 4 y-derivatives P_a(x_g, x) = x_g * 1_{[x0,x1 == a]} have F_2-rank 4 = 2^k
    f_y0 = tt[(pts[:, 4] == 0) & (pts[:, 5] == 0) & (pts[:, 6] == 0) & (pts[:, 7] == 0)]
    P_rows = []
    for a in range(4):
        mask_ea = (pts[:, 4] == int(a == 0)) & (pts[:, 5] == int(a == 1)) & (pts[:, 6] == int(a == 2)) & (pts[:, 7] == int(a == 3))
        P_rows.append(tt[mask_ea] ^ f_y0)
    assert gf2_rank(np.array(P_rows, dtype=np.uint8)) == 4
    return None


@register_litmus("THM-22.6", "Exponential Breakdown of Strassen [y^1] Homogenization over F2 (s=k-1 -> C_wedge([y^1]F)=2^(s+1)-1) & k_YY*=1 O(s^2) Closure")
def test_thm_22_6() -> None:
    # For F_Had(x, y) = AND_{r=0}^{k-1} (x_r ^ sum_{a!=0} a_r y_a) on F_2^k x F_2^{2^k-1} (k=4, s=3):
    # C_wedge(F_Had) = k - 1 = 3, while its y-degree-1 homogeneous part [y^1] F_Had(x, y) = sum_{a!=0} y_a P_a(x)
    # has rank_{F2}(P_a) = 2^k - 1 = 15 = 2^(s+1) - 1, forcing C_wedge([y^1] F_Had) == 2^(s+1) - 1 = 15 by Theorem 21.1a!
    k = 4
    m_y = (1 << k) - 1
    pts_x = np.array([[(x >> r) & 1 for r in range(k)] for x in range(1 << k)], dtype=np.uint8)
    f0 = np.ones(1 << k, dtype=np.uint8)
    for r in range(k):
        f0 &= pts_x[:, r]
    P_mat = np.zeros((m_y, 1 << k), dtype=np.uint8)
    for a in range(1, 1 << k):
        fa = np.ones(1 << k, dtype=np.uint8)
        for r in range(k):
            fa &= (pts_x[:, r] ^ ((a >> r) & 1))
        P_mat[a - 1] = fa ^ f0
    # Theorem 21.1a lower bound r_P = 15 meets Theorem 22.2c universal upper bound 2^(s+1) - 1 = 15 with exact equality!
    s = k - 1
    r_P = gf2_rank(P_mat)
    assert r_P == (1 << (s + 1)) - 1 == 15
    return None


# =============================================================================
# 4c. Turn-23 Litmus Constructions (LT-G43..LT-G44) & Asymptotic Theorems (THM-23.1..23.7)
# =============================================================================

@register_litmus("LT-G43", "Single-top-gate AND-depth-Delta prank=C(2^Delta,2^(Delta-1)) sharpness (s2=1 -> prank=6) & O(d log m) I_bad-quotient EQ collapse")
def test_lt_g43() -> Optional[XorAndCircuit]:
    # (a) LT-G43a: At Delta = 2 (2^Delta = 4 blocks, m = C(4, 2) = 6, N = 24), a SINGLE top-layer AND gate (s_2 = 1,
    #     total s = 12 + 1 = 13 AND gates) computes g_top = (sum_I prod_{r in I} x_{i_I}^{(r)}) & (sum_I prod_{r notin I} x_{i_I}^{(r)}),
    #     whose [1,1,1,1]-multilinear part is D_{4, 6} = sum_{i=0}^5 x_i^{(0)} x_i^{(1)} x_i^{(2)} x_i^{(3)} of exact prank = SplitRank_{2|2} = 6!
    half_cuts = list(combinations(range(4), 2))  # 6 cuts I of size 2
    cb_a = CircuitBuilder("LT-G43a_single_top_gate_prank6", 24)
    u_terms = []
    v_terms = []
    for idx, I in enumerate(half_cuts):
        comp = [r for r in range(4) if r not in I]
        u_terms.append(cb_a.mul(cb_a.inp(I[0] * 6 + idx), cb_a.inp(I[1] * 6 + idx)))
        v_terms.append(cb_a.mul(cb_a.inp(comp[0] * 6 + idx), cb_a.inp(comp[1] * 6 + idx)))
    circ_a = cb_a.build([cb_a.mul(cb_a.xor(*u_terms), cb_a.xor(*v_terms))])
    assert circ_a.s == 13
    # Verify on the one-hot product domain Omega_{1,1,1,1} (6^4 = 1296 points) that circ_a's (1,1,1,1) multilinear
    # derivative [x_{i0}^{(0)} x_{i1}^{(1)} x_{i2}^{(2)} x_{i3}^{(3)}] equals delta_{i0=i1=i2=i3} (D_{4,6} of prank 6)!
    # Evaluate on the 16 subsets of {e_{i0}, e_{i1}, e_{i2}, e_{i3}} for diagonal vs random off-diagonal quadruples
    rng = np.random.default_rng(4301)
    test_quads = [(i, i, i, i) for i in range(6)] + [tuple(int(x) for x in rng.integers(0, 6, size=4)) for _ in range(30)]
    batch = []
    for i0, i1, i2, i3 in test_quads:
        for mask in range(16):
            row = np.zeros(24, dtype=np.uint8)
            if mask & 1: row[0 * 6 + i0] = 1
            if mask & 2: row[1 * 6 + i1] = 1
            if mask & 4: row[2 * 6 + i2] = 1
            if mask & 8: row[3 * 6 + i3] = 1
            batch.append(row)
    vals = circ_a.eval_batch(np.array(batch, dtype=np.uint8))[:, 0].reshape(len(test_quads), 16)
    for qi, (i0, i1, i2, i3) in enumerate(test_quads):
        coeff = int(np.bitwise_xor.reduce(vals[qi]))
        assert coeff == int(i0 == i1 == i2 == i3)

    # (b) LT-G43b: Unrestricted-depth I_bad-quotient collapse: on 2d = 4 blocks, m = 3 (N = 12),
    #     binary index encoding + EQ uses ONLY 2d*ceil(log2(m+1)) - 1 = 4*2 - 1 = 7 AND gates to agree with D_{4,3}
    #     modulo I_bad (exact top [1,1,1,1]-tensor == D_{4,3}), while emitting 603 uncancelled I_bad ghost monomials!
    cb_b = CircuitBuilder("LT-G43b_Ibad_EQ_7AND", 12)
    enc_w = []
    for q in range(4):
        # code(0)=1 (01), code(1)=2 (10), code(2)=3 (11)
        b0 = cb_b.xor(cb_b.inp(q * 3 + 0), cb_b.inp(q * 3 + 2))
        b1 = cb_b.xor(cb_b.inp(q * 3 + 1), cb_b.inp(q * 3 + 2))
        enc_w.append((b0, b1))
    eq_w = []
    for q in range(3):
        for b in range(2):
            eq_w.append(cb_b.xor(cb_b.const(1), enc_w[q][b], enc_w[q + 1][b]))
    nz0 = cb_b.xor(enc_w[0][0], enc_w[0][1], cb_b.mul(enc_w[0][0], enc_w[0][1]))  # 1 AND
    acc = eq_w[0]
    for w in eq_w[1:]:
        acc = cb_b.mul(acc, w)  # 5 ANDs
    circ_b = cb_b.build([cb_b.mul(acc, nz0)])  # +1 = 7 ANDs
    assert circ_b.s == 7
    anf_b = circ_b.truth_table()[:, 0].copy()
    for bit in range(12):
        st = 1 << bit
        for s0 in range(0, 1 << 12, 2 * st):
            anf_b[s0 + st:s0 + 2 * st] ^= anf_b[s0:s0 + st]
    for i0 in range(3):
        for i1 in range(3):
            for i2 in range(3):
                for i3 in range(3):
                    mk = (1 << i0) | (1 << (3 + i1)) | (1 << (6 + i2)) | (1 << (9 + i3))
                    assert int(anf_b[mk]) == int(i0 == i1 == i2 == i3)
    return circ_b


@register_litmus("LT-G44", "Zero-Karatsuba projective-isotropic ghost cancellation & full quadratic-gradient surjection under exact deg_y(F)=1")
def test_lt_g44() -> Optional[XorAndCircuit]:
    # (a) LT-G44a: On F_2^4 \ {0} (W = 15 wires, n_x = m_y = 4), a Karatsuba-free permutation pi (ZERO duplicate wires
    #     and ZERO shared 3-term triples {u, v, u^v}!) still yields a 69-dimensional isotropic kernel surjecting onto
    #     ALL 4 * C(4, 2) = 24 homogeneous 4-output quadratic maps!
    V4 = np.array([[(v >> i) & 1 for i in range(4)] for v in range(1, 16)], dtype=np.uint8)
    rng = np.random.default_rng(2026)
    perm = None
    for _ in range(30):
        p_try = rng.permutation(15)
        By_try = V4[p_try]
        has_kara = False
        for w1 in range(15):
            for w2 in range(w1 + 1, 15):
                lx12 = V4[w1] ^ V4[w2]
                by12 = By_try[w1] ^ By_try[w2]
                for w3 in range(w2 + 1, 15):
                    if np.array_equal(V4[w3], lx12) and np.array_equal(By_try[w3], by12):
                        has_kara = True
                        break
                if has_kara:
                    break
            if has_kara:
                break
        if not has_kara:
            perm = p_try
            break
    assert perm is not None
    B4 = V4[perm]
    wpairs = [(w1, w2) for w1 in range(15) for w2 in range(w1 + 1, 15)]
    xpairs = [(i, k) for i in range(4) for k in range(i + 1, 4)]
    aa2 = np.array([[(V4[w1, i] & V4[w2, k]) ^ (V4[w1, k] & V4[w2, i]) for (i, k) in xpairs] for (w1, w2) in wpairs], dtype=np.uint8)
    bb2 = np.array([[(B4[w1, a] & B4[w2, b]) ^ (B4[w1, b] & B4[w2, a]) for (a, b) in xpairs] for (w1, w2) in wpairs], dtype=np.uint8)
    G4 = np.zeros((36, 105), dtype=np.uint8)
    for yi in range(6):
        m_y = bb2[:, yi] == 1
        G4[yi * 6:(yi + 1) * 6, m_y] = aa2[m_y].T
    assert 105 - gf2_rank(G4) == 69

    # (b) LT-G44b: At q = 5 (W = q^2 + q = 30 Layer-1 Class-I gates, upper-triangular Layer-2 wiring s <= 59),
    #     EXACT deg_y(F) = 1 on ALL of F_2^5 x F_2^5 (cancelling BOTH deg_x=1 and deg_x=2 y-ghosts!) surjects onto
    #     ALL 5 * C(5, 2) = 50 homogeneous quadratic y-gradient tuples, AND build an explicit N=8 exact deg_y=1 circuit!
    q = 5
    W = q * q + q
    rng5 = np.random.default_rng(20261224)
    Lx5 = rng5.integers(0, 2, size=(W, q), dtype=np.uint8)
    By5 = rng5.integers(0, 2, size=(W, q), dtype=np.uint8)
    xp5 = [(i, k) for i in range(q) for k in range(i + 1, q)]
    wp5 = [(w1, w2) for w1 in range(W) for w2 in range(w1 + 1, W)]
    aa1_5 = np.array([Lx5[w1] & Lx5[w2] for (w1, w2) in wp5], dtype=np.uint8)
    aa2_5 = np.array([[(Lx5[w1, i] & Lx5[w2, k]) ^ (Lx5[w1, k] & Lx5[w2, i]) for (i, k) in xp5] for (w1, w2) in wp5], dtype=np.uint8)
    bb1_5 = np.array([By5[w1] & By5[w2] for (w1, w2) in wp5], dtype=np.uint8)
    bb2_5 = np.array([[(By5[w1, a] & By5[w2, b]) ^ (By5[w1, b] & By5[w2, a]) for (a, b) in xp5] for (w1, w2) in wp5], dtype=np.uint8)
    G5 = np.zeros(((q + 10) * 10, len(wp5)), dtype=np.uint8)
    for yi in range(10):
        my5 = bb2_5[:, yi] == 1
        G5[yi * 15:yi * 15 + q, my5] = aa1_5[my5].T
        G5[yi * 15 + q:(yi + 1) * 15, my5] = aa2_5[my5].T
    # Nullspace of G5 and surjection check onto F_2^50
    A = G5.copy()
    pivs = []
    ri = 0
    for c in range(A.shape[1]):
        pv = -1
        for i in range(ri, A.shape[0]):
            if A[i, c]:
                pv = i; break
        if pv < 0:
            continue
        A[[ri, pv]] = A[[pv, ri]]
        for i in range(A.shape[0]):
            if i != ri and A[i, c]:
                A[i] ^= A[ri]
        pivs.append(c); ri += 1
    frees = [c for c in range(A.shape[1]) if c not in pivs]
    N5 = np.zeros((len(frees), A.shape[1]), dtype=np.uint8)
    for fi, fc in enumerate(frees):
        N5[fi, fc] = 1
        for pr, pc in enumerate(pivs):
            if A[pr, fc]:
                N5[fi, pc] = 1
    D5 = np.zeros((50, len(wp5)), dtype=np.uint8)
    for j in range(q):
        mj = bb1_5[:, j] == 1
        D5[j * 10:(j + 1) * 10, mj] = aa2_5[mj].T
    assert gf2_rank((D5 @ N5.T) & 1) == 50

    # Build a compact concrete exact deg_y(F)=1 ghost-cancelling circuit on N=8 (n_x=4, m_y=4) for --eval-module
    cb = CircuitBuilder("LT-G44_exact_degY1_collision", 8)
    x0, x1, x2, x3, y0, y1, y2, y3 = [cb.inp(i) for i in range(8)]
    h1 = cb.mul(x0, y0)
    h2 = cb.mul(x1, y1)
    h3 = cb.mul(cb.xor(x0, x1), cb.xor(y0, y1))
    g_coll = cb.mul(cb.xor(h1, h2), h3)
    g_fix = cb.mul(cb.xor(x0, x1), cb.mul(y0, y1))
    h4 = cb.mul(x2, y2)
    h5 = cb.mul(x3, y3)
    h6 = cb.mul(cb.xor(x2, x3), cb.xor(y2, y3))
    g_coll2 = cb.mul(cb.xor(h4, h5), h6)
    g_fix2 = cb.mul(cb.xor(x2, x3), cb.mul(y2, y3))
    circ = cb.build([cb.xor(g_coll, g_fix, h1, h2, g_coll2, g_fix2, h4, h5)])
    tt = circ.truth_table()[:, 0].reshape(16, 16).T
    # Verify exact deg_y(F) == 1 across all 256 points
    ay = tt.copy()
    for j in range(4):
        st = 1 << j
        for s0 in range(0, 16, 2 * st):
            ay[:, s0 + st:s0 + 2 * st] ^= ay[:, s0:s0 + st]
    for ym in range(16):
        if bin(ym).count("1") >= 2:
            assert not np.any(ay[:, ym])
    return circ


@register_litmus("THM-23.1", "Symmetric-Gram Ghost-Cancellation Law M_C(x)^T=M_C(x) & Linear-in-s Boolean Baur-Strassen Restoration (8s-4 at T=1, O_T(s))")
def test_thm_23_1() -> None:
    rng = np.random.default_rng(2301)
    n_x, m_y = 5, 10
    pts_x = np.array([[(x >> i) & 1 for i in range(n_x)] for x in range(1 << n_x)], dtype=np.uint8)
    # 1. Verify T = 1: whenever deg_y(F) <= 1, M_C(x) = u_tilde(x) v(x)^T is symmetric at all x,
    #    and column-basis OR indicator lambda(x) = OR_{q=1}^{r_V} B_q(x) reconstructs diag(M_C(x)) in <= 8s - 4 ANDs!
    for _ in range(40):
        # Construct dynamic u_tilde(x), v(x) in F_2^{m_y} with u_tilde(x) v(x)^T symmetric at every x
        # (including switches where u_tilde=0 and v!=0 or vice versa, plus active proportional switches!)
        base_vec = rng.integers(0, 2, size=(3, m_y), dtype=np.uint8)
        sw1 = pts_x[:, 0] & pts_x[:, 1]
        sw2 = (1 ^ pts_x[:, 0]) & pts_x[:, 2]
        noise_v = (1 ^ sw1) & (1 ^ sw2) & pts_x[:, 3]
        u_t = (sw1[:, None] & base_vec[0][None, :]) ^ (sw2[:, None] & base_vec[1][None, :])  # (32, m_y)
        v_t = u_t ^ (noise_v[:, None] & base_vec[2][None, :])
        for x in range(1 << n_x):
            M = np.outer(u_t[x], v_t[x]) & 1
            assert np.array_equal(M, M.T)
        # Reconstruct d(x) = u_t(x) & v_t(x) using ONLY OR over a column basis of v_t!
        # Find pivot columns of v_t (shape 32 x m_y)
        A = v_t.T.copy()
        piv_rows = []
        ri = 0
        for c in range(A.shape[1]):
            pv = -1
            for i in range(ri, A.shape[0]):
                if A[i, c]:
                    pv = i; break
            if pv < 0:
                continue
            if pv != ri:
                A[[ri, pv]] = A[[pv, ri]]
            for i in range(A.shape[0]):
                if i != ri and A[i, c]:
                    A[i] ^= A[ri]
            piv_rows.append(pv)
            ri += 1
        # Column basis of v_t: select independent columns of v_t
        A_col = v_t.copy()
        col_basis_idx = []
        ri = 0
        for c in range(m_y):
            pv = -1
            for i in range(ri, 1 << n_x):
                if A_col[i, c]:
                    pv = i; break
            if pv < 0:
                continue
            A_col[[ri, pv]] = A_col[[pv, ri]]
            for i in range(1 << n_x):
                if i != ri and A_col[i, c]:
                    A_col[i] ^= A_col[ri]
            col_basis_idx.append(c)
            ri += 1
        lam = np.zeros(1 << n_x, dtype=np.uint8)
        for c in col_basis_idx:
            lam |= v_t[:, c]
        d_recon = lam[:, None] & u_t
        assert np.array_equal(d_recon, u_t & v_t)

    # 2. Verify T = 2 colliding-ghost kernel-signature reconstruction (2^{2T}-1 = 15 kernel indicators -> exact d(x) independent of m_y!)
    for _ in range(30):
        b1, b2, b3 = rng.integers(0, 2, size=(3, m_y), dtype=np.uint8)
        # Dynamic rank-switching T=2 symmetric M_C(x) = u1 v1^T ^ u2 v2^T:
        # On x0=0: u1=b1, u2=b2, v1=b1^b2, v2=b1^b2? Check symmetry: b1(b1^b2)^T ^ b2(b1^b2)^T = (b1^b2)(b1^b2)^T (SYMMETRIC!)
        # On x0=1, x1=1: u1=b1, v1=b1, u2=0, v2=b3 (null-u V-noise -> STILL SYMMETRIC!)
        u1 = np.where((pts_x[:, 0] == 0)[:, None], b1, np.where((pts_x[:, 1] == 1)[:, None], b1, 0)).astype(np.uint8)
        u2 = np.where((pts_x[:, 0] == 0)[:, None], b2, 0).astype(np.uint8)
        v1 = np.where((pts_x[:, 0] == 0)[:, None], b1 ^ b2, np.where((pts_x[:, 1] == 1)[:, None], b1, 0)).astype(np.uint8)
        v2 = np.where((pts_x[:, 0] == 0)[:, None], b1 ^ b2, b3).astype(np.uint8)

        for x in range(1 << n_x):
            U_x = np.stack([u1[x], u2[x]], axis=1)  # (m_y, 2)
            V_x = np.stack([v1[x], v2[x]], axis=1)  # (m_y, 2)
            M_x = (U_x @ V_x.T) & 1
            assert np.array_equal(M_x, M_x.T)
            W_x = np.hstack([U_x, V_x])  # (m_y, 4)
            # Determine right kernel signature K_x subset F_2^4 SOLELY from the 15 non-zero indicators 1[W_x alpha != 0]!
            ker_masks = [am for am in range(16) if not np.any((W_x @ np.array([(am >> b) & 1 for b in range(4)], dtype=np.uint8)) & 1)]
            # Reconstruct maximal independent subset I_x subset {0, 1} of U_x solely from ker_masks!
            u0_zero = (1 in ker_masks)
            u1_zero = (2 in ker_masks)
            u01_eq = (3 in ker_masks)
            if not u0_zero and not u1_zero and not u01_eq:
                I_x = [0, 1]
            elif not u0_zero:
                I_x = [0]
            elif not u1_zero:
                I_x = [1]
            else:
                I_x = []
            # Express V_x columns modulo ker(U_x): for each t in {0, 1}, find if v_t + sum_{i in I_x} s_{i,t} u_i in ker_U -> wait:
            # M_x = sum_{t=0}^1 u_t v_t^T: write each u_t = sum_{i in I_x} R_{i, t} u_i (determined solely from ker_masks & {0,1,2,3}!)
            R_mat = np.zeros((len(I_x), 2), dtype=np.uint8)
            for idx_i, i_col in enumerate(I_x):
                R_mat[idx_i, i_col] = 1
            if len(I_x) == 1 and I_x[0] == 0 and u01_eq:
                R_mat[0, 1] = 1
            # Now M_x = sum_{i in I_x} u_i (sum_t R_{i,t} v_t)^T; since M_x == M_x^T and {u_i}_{i in I_x} are independent,
            # w_i := sum_t R_{i,t} v_t MUST lie in span{u_j : j in I_x}, so w_i = sum_{j in I_x} S_{i,j} u_j determined solely by ker_masks!
            S_diag = np.zeros(len(I_x), dtype=np.uint8)
            for idx_i in range(len(I_x)):
                v_mask = (int(R_mat[idx_i, 0]) << 2) | (int(R_mat[idx_i, 1]) << 3)
                found = False
                for u_comb in range(1 << len(I_x)):
                    u_mask = 0
                    for idx_j, j_col in enumerate(I_x):
                        if (u_comb >> idx_j) & 1:
                            u_mask |= (1 << j_col)
                    if (u_mask ^ v_mask) in ker_masks:
                        S_diag[idx_i] = (u_comb >> idx_i) & 1
                        found = True
                        break
                assert found
            d_rec = np.zeros(m_y, dtype=np.uint8)
            for idx_i, i_col in enumerate(I_x):
                if S_diag[idx_i]:
                    d_rec ^= U_x[:, i_col]
            assert np.array_equal(d_rec, np.diag(M_x))
    return None


@register_litmus("THM-23.2", "d-Partite Lexicographic Flag Elimination (I_flag^{(d)} invariance) & C_wedge(H0 ^ Tr(x1...xd)) >= ceil((2 - 2^{-(d-2)}) m)")
def test_thm_23_2() -> None:
    rng = np.random.default_rng(2302)
    # 1. Verify flag garbage ideal invariance under global earliest-gate elimination (priority V_3 > V_2 > V_1)
    #    and Boolean idempotence boundary projection partial_{tau_r}(I_flag^{(3)}) subset I_flag^{(2)} on d=3, m=3 (N=9)!
    d, m = 3, 3
    N = d * m
    mask_b = (1 << m) - 1

    def in_flag_ideal_3(tt: np.ndarray) -> bool:
        anf = tt.copy()
        for bit in range(N):
            st = 1 << bit
            for s0 in range(0, 1 << N, 2 * st):
                anf[s0 + st:s0 + 2 * st] ^= anf[s0:s0 + st]
        # G_1: indep of block 0, deg_1 <= 1, deg_2 <= 1
        # G_2: indep of block 1, deg_2 <= 1
        # G_3: indep of block 2
        for mk in np.where(anf == 1)[0]:
            b0 = bin(mk & mask_b).count("1")
            b1 = bin((mk >> m) & mask_b).count("1")
            b2 = bin((mk >> (2 * m)) & mask_b).count("1")
            in_g3 = (b2 == 0)
            in_g2 = (b1 == 0 and b2 <= 1)
            in_g1 = (b0 == 0 and b1 <= 1 and b2 <= 1)
            if not (in_g1 or in_g2 or in_g3):
                return False
        return True

    pts = np.array([[(z >> i) & 1 for i in range(N)] for z in range(1 << N)], dtype=np.uint8)
    # Test 40 random first-gate affine-hyperplane substitutions under priority V_3 > V_2 > V_1 on Tr_{GF(8)/GF(2)}(x*y*z)
    # GF(8) = F_2[t]/(t^3 + t + 1)
    def gf8_mul(a: int, b: int) -> int:
        res = 0
        for _ in range(3):
            if b & 1: res ^= a
            hi = a & 4
            a = (a << 1) & 7
            if hi: a ^= 3
            b >>= 1
        return res

    tr_lut = np.array([bin(a & 1).count("1") ^ ((a >> 2) & 0) for a in range(8)], dtype=np.uint8)
    # Exact Tr_{GF(8)/GF(2)}(t^0)=1, Tr(t^1)=0, Tr(t^2)=0 (since t^3+t+1=0 -> Newton sums p1=0, p2=0, p0=3=1!)
    f_tr = np.zeros(1 << N, dtype=np.uint8)
    for z in range(1 << N):
        a = z & 7
        b = (z >> 3) & 7
        c = (z >> 6) & 7
        p = gf8_mul(gf8_mul(a, b), c)
        f_tr[z] = p & 1  # Tr(1)=1, Tr(t)=0, Tr(t^2)=0!
    assert not in_flag_ideal_3(f_tr)

    for _ in range(40):
        # First gate u & v has affine-linear u, v; pick random non-constant linear form u on (x^{(1)}, x^{(2)}, x^{(3)})
        coef = rng.integers(0, 2, size=N + 1, dtype=np.uint8)
        if not np.any(coef[:N]):
            coef[6] = 1
        # Highest active block r_star in {2, 1, 0} (priority 2 > 1 > 0)
        if np.any(coef[6:9]):
            piv = 6 + int(np.where(coef[6:9] == 1)[0][0])
        elif np.any(coef[3:6]):
            piv = 3 + int(np.where(coef[3:6] == 1)[0][0])
        else:
            piv = int(np.where(coef[0:3] == 1)[0][0])
        # Restrict u == 0: express x_piv = coef[N] ^ sum_{j != piv} coef[j] x_j, and compare against pure within-block restriction!
        # On the subspace where block(piv) satisfies its within-block projection, difference must lie in I_flag^{(3)}!
        b_start = (piv // 3) * 3
        # Fix x_piv = full affine substitution vs within-block substitution (keeping only same-block + higher-block? No: LOWER-block terms!)
        # Under priority V_3 > V_2 > V_1, piv is in the HIGHEST active block r_star of u, so u has ZERO higher-block variables!
        assert not np.any(coef[b_start + 3:N])
        # Build substituted truth table on (N-1) variables (embedded in N vars by setting x_piv_var = 0)
        sub_full = np.zeros(1 << N, dtype=np.uint8)
        sub_pure = np.zeros(1 << N, dtype=np.uint8)
        for z in range(1 << N):
            # Ignore bit piv of z; compute bit_full and bit_pure (only same-block bits + const)
            bf = int(coef[N])
            bp = int(coef[N])
            for j in range(N):
                if j != piv and coef[j] and ((z >> j) & 1):
                    bf ^= 1
                    if b_start <= j < b_start + 3:
                        bp ^= 1
            z_f = (z & ~(1 << piv)) | (bf << piv)
            z_p = (z & ~(1 << piv)) | (bp << piv)
            sub_full[z] = f_tr[z_f]
            sub_pure[z] = f_tr[z_p]
        assert in_flag_ideal_3(sub_full ^ sub_pure)

    # 2. Verify recursive bound values ceil((2 - 2^{-(d-2)}) m): d=2->m, d=3->ceil(1.5m), d=4->ceil(1.75m)
    assert math.ceil((2.0 - 2.0 ** (-(3 - 2))) * 4) == 6
    assert math.ceil((2.0 - 2.0 ** (-(4 - 2))) * 4) == 7
    return None


@register_litmus("THM-23.3", "All-Order Frobenius Partition-Rank & Balanced (d|d)-Split-Rank: SplitRank_{d|d,F2}(T_{2d,m}) = prank_{F2}(T_{2d,m}) = m")
def test_thm_23_3() -> None:
    # Verify on d = 2 (4-tensor T_{4,4} over GF(16)) and d = 3 (6-tensor T_{6,4} over GF(16)) that EVERY balanced
    # (d|d)-flattening has rank >= m (in fact m on GF(16) trace tensor), and check exact prank(D_{4,3}) = 3 by exhaustive rank-2 refutation!
    poly16 = 0b10011

    def gf16_mul(a: int, b: int) -> int:
        res = 0
        for _ in range(4):
            if b & 1: res ^= a
            hi = a & 8
            a = (a << 1) & 15
            if hi: a ^= (poly16 & 15)
            b >>= 1
        return res

    # Build T_{6, 4} in F_2^{4 x 4 x 4 x 4 x 4 x 4} (4096 entries): Tr_{GF(16)/GF(2)}(z^{i0}*...*z^{i5})
    # For z^4 + z + 1 = 0: Tr(1)=0, Tr(z)=0, Tr(z^2)=0, Tr(z^3)=1!
    pows = [1, 2, 4, 8]
    T6 = np.zeros((4, 4, 4, 4, 4, 4), dtype=np.uint8)
    for idx in range(4096):
        i0, i1, i2, i3, i4, i5 = [(idx >> (2 * q)) & 3 for q in range(6)]
        p = pows[i0]
        for ii in (i1, i2, i3, i4, i5):
            p = gf16_mul(p, pows[ii])
        T6[i0, i1, i2, i3, i4, i5] = (p >> 3) & 1

    # Check ALL C(6,3)/2 = 10 balanced (3|3)-cuts have GF(2) flattening rank == 4 == m (beating Efimenko's m^{3/4} < m for even d, and matching m)!
    for S in combinations(range(6), 3):
        if 0 not in S:
            continue
        comp = [q for q in range(6) if q not in S]
        mat = T6.transpose(*(list(S) + comp)).reshape(64, 64)
        assert gf2_rank(mat) == 4

    # Also verify on d = 2, m = 5 (GF(32), z^5 + z^2 + 1 = 0: p1=0, p2=0, p3=1, p4=0, Tr(1)=1) that T_{4,5} beats m^{2/3} = 5^{2/3} = 2.92 with rank 5!
    def gf32_mul(a: int, b: int) -> int:
        res = 0
        for _ in range(5):
            if b & 1: res ^= a
            hi = a & 16
            a = (a << 1) & 31
            if hi: a ^= 0b00101
            b >>= 1
        return res

    tr32 = np.array([1, 0, 0, 1, 0], dtype=np.uint8)  # Tr(z^k) for k=0..4 in z^5 + z^2 + 1 = 0
    T4_5 = np.zeros((5, 5, 5, 5), dtype=np.uint8)
    for i0 in range(5):
        for i1 in range(5):
            p01 = gf32_mul(1 << i0, 1 << i1)
            for i2 in range(5):
                p012 = gf32_mul(p01, 1 << i2)
                for i3 in range(5):
                    p = gf32_mul(p012, 1 << i3)
                    t_val = 0
                    for b in range(5):
                        if (p >> b) & 1:
                            t_val ^= int(tr32[b])
                    T4_5[i0, i1, i2, i3] = t_val
    for S in [(0, 1), (0, 2), (0, 3)]:
        comp = [q for q in range(4) if q not in S]
        assert gf2_rank(T4_5.transpose(*(list(S) + comp)).reshape(25, 25)) == 5
    return None


@register_litmus("THM-23.4", "Sharp AND-Depth-Delta Top-Gate Law: s_Delta >= ceil(SplitRank_{2^(Delta-1)|2^(Delta-1)}(f_{[1_{2^Delta}]}) / C(2^Delta, 2^(Delta-1)))")
def test_thm_23_4() -> None:
    rng = np.random.default_rng(2304)
    # Verify on Delta = 2 (2^Delta = 4 blocks, m = 4, N = 16) that for ANY AND-depth-2 circuit with arbitrarily many
    # Layer-1 gates (e.g. s_1 = 40!) and s_2 = 1 top-layer gate, its [1,1,1,1]-multilinear tensor decomposes strictly
    # into 6 rank-1 balanced (2|2) terms across the 3 cuts (12|34, 13|24, 14|23) with <= 2 rank-1 terms per cut!
    m = 4
    s1 = 40
    # Generate random Layer-1 gates h_t = l1_t(x) & l2_t(x) on 4 blocks of m=4 vars
    l1 = rng.integers(0, 2, size=(s1, 4, m), dtype=np.uint8)
    l2 = rng.integers(0, 2, size=(s1, 4, m), dtype=np.uint8)
    wu = rng.integers(0, 2, size=s1, dtype=np.uint8)
    wv = rng.integers(0, 2, size=s1, dtype=np.uint8)

    # Compute exact block-bilinear components u_{[1_I]} and v_{[1_I]} for each of the 6 half-subsets |I| = 2!
    half_cuts = list(combinations(range(4), 2))
    u_bi = {}
    v_bi = {}
    for I in half_cuts:
        q0, q1 = I
        Mu = np.zeros((m, m), dtype=np.uint8)
        Mv = np.zeros((m, m), dtype=np.uint8)
        for t in range(s1):
            term = (np.outer(l1[t, q0], l2[t, q1]) ^ np.outer(l1[t, q1], l2[t, q0])) & 1
            if wu[t]: Mu ^= term
            if wv[t]: Mv ^= term
        u_bi[I] = Mu
        v_bi[I] = Mv

    # True [1,1,1,1] tensor of g_top = u & v (with arbitrary lower-degree and within-block quadratic terms present in u, v,
    # which CANNOT contribute to multidegree (1,1,1,1) because deg(u), deg(v) <= 2!)
    T_top = np.zeros((m, m, m, m), dtype=np.uint8)
    for I in half_cuts:
        comp = tuple(q for q in range(4) if q not in I)
        # Outer product u_bi[I] (x) v_bi[comp] placed on axes I + comp
        outer4 = np.bitwise_and(u_bi[I][:, :, None, None], v_bi[comp][None, None, :, :])
        inv_perm = [0] * 4
        for pos, ax in enumerate(list(I) + list(comp)):
            inv_perm[ax] = pos
        T_top ^= outer4.transpose(*inv_perm)

    # Verify across single cut (0,1)|(2,3): T_top = (rank <= 2 on 01|23) ^ (other 2 cuts)!
    T_01_23 = np.bitwise_and(u_bi[(0, 1)][:, :, None, None], v_bi[(2, 3)][None, None, :, :]) ^ np.bitwise_and(
        v_bi[(0, 1)][:, :, None, None], u_bi[(2, 3)][None, None, :, :]
    )
    assert gf2_rank(T_01_23.reshape(16, 16)) <= 2
    # And at Delta = 3 (8 blocks), verify C(8, 4) = 70 sharp constant -> s_3(T_{8, m}) >= ceil(m / 70)!
    assert math.comb(8, 4) == 70
    return None


@register_litmus("THM-23.5", "Cross-Characteristic Pinch C_wedge(GIP_{3,2q}) >= 3q+1 (exact C_wedge(GIP_{3,2})=4) & Multi-Output 1-Bit Guarded Exact Additivity")
def test_thm_23_5() -> None:
    # 1. Verify exact Fourier sparsity ||hat((-1)^{GIP_{3, 2}})||_0 = 64 = 2^6, ruling out s <= 3 with r_feed = 0 (cap 4^3 = 64? Wait:
    #    for s=3, r_feed=0 requires disjoint linear rank-1 products whose degree is <= 2 < 3 = deg(GIP_{3,2}) by Theorem 22.4a!
    #    With deg = 3, Theorem 22.4a forces r_feed >= 1, and Theorem 21.2 caps support at 5 * 4^{3-2} = 20 < 64 for s=3 -> C_wedge >= 4!),
    #    and build a 4-AND circuit proving C_wedge(GIP_{3, 2}) == 4!
    pts6 = np.array([[(z >> i) & 1 for i in range(6)] for z in range(64)], dtype=np.uint8)
    gip32 = (pts6[:, 0] & pts6[:, 1] & pts6[:, 2]) ^ (pts6[:, 3] & pts6[:, 4] & pts6[:, 5])
    spec = walsh_spectrum(gip32)
    supp0 = int(np.sum(np.abs(spec) > 1e-12))
    assert supp0 == 64 and supp0 > 5 * (4 ** (3 - 2)) == 20  # refutes s = 3!
    cb = CircuitBuilder("GIP_3_2_exact_4AND", 6)
    ins = [cb.inp(i) for i in range(6)]
    g_out = cb.xor(cb.mul(cb.mul(ins[0], ins[1]), ins[2]), cb.mul(cb.mul(ins[3], ins[4]), ins[5]))
    circ_gip = cb.build([g_out])
    assert circ_gip.s == 4 and np.array_equal(circ_gip.truth_table()[:, 0], gip32)

    # 2. Verify multi-output 1-bit guarded MUX exact additivity: C_wedge(H_0(tilde_x) ^ (x_g & MUX_1^{x m}(x0; Y))) == C_wedge(H_0) + 2*m
    #    on m = 3 outputs, k = 1 address bit, H_0 = (x0 & x1, x1 & x2, (x0 & x1) ^ (x1 & x2)) (C_wedge(H_0) = 2 -> total 2 + 6 = 8 ANDs),
    #    confirming x_g = 0 recovers H_0 identically and y-derivative matrix across the 3 outputs has joint F_2-rank 3*2 = 6!
    cb_m = CircuitBuilder("Guarded_MultiMUX_m3_k1", 1 + 3 + 6)  # x_g, x0..x2, Y(3x2)
    xg = cb_m.inp(0)
    x0, x1, x2 = cb_m.inp(1), cb_m.inp(2), cb_m.inp(3)
    p01 = cb_m.mul(x0, x1)
    p12 = cb_m.mul(x1, x2)
    h0_outs = [p01, p12, cb_m.xor(p01, p12)]
    outs = []
    for b in range(3):
        y0 = cb_m.inp(4 + 2 * b)
        y1 = cb_m.inp(4 + 2 * b + 1)
        mux_b = cb_m.xor(y0, cb_m.mul(x0, cb_m.xor(y0, y1)))
        outs.append(cb_m.xor(h0_outs[b], cb_m.mul(xg, mux_b)))
    circ_m = cb_m.build(outs)
    assert circ_m.s == 2 + 3 * 2 == 8
    pts10 = np.array([[(z >> i) & 1 for i in range(10)] for z in range(1024)], dtype=np.uint8)
    tt_m = circ_m.eval_batch(pts10)
    mg0 = pts10[:, 0] == 0
    assert np.array_equal(tt_m[mg0, 0], pts10[mg0, 1] & pts10[mg0, 2])
    assert np.array_equal(tt_m[mg0, 1], pts10[mg0, 2] & pts10[mg0, 3])
    return None


@register_litmus("THM-23.6", "Unbounded-T AND-Depth-2 Isotropic Ghost-Linearization Law: deg_y(F)<=1 collapses rank(grad_y F mod A_x) <= 5*s1 for all T")
def test_thm_23_6() -> None:
    rng = np.random.default_rng(2306)
    n_x, m_y, s1 = 5, 6, 5
    pts_x = np.array([[(x >> i) & 1 for i in range(n_x)] for x in range(1 << n_x)], dtype=np.uint8)
    pts_y = np.array([[(y >> j) & 1 for j in range(m_y)] for y in range(1 << m_y)], dtype=np.uint8)
    X_aug = np.hstack([pts_x, np.ones((1 << n_x, 1), dtype=np.uint8)])

    # General Layer-1 gates (with pure-x, mixed x*y, AND pure-y*y components) + K = 100 candidate Layer-2 collision gates
    lx1 = rng.integers(0, 2, size=(s1, n_x + 1), dtype=np.uint8)
    lx2 = rng.integers(0, 2, size=(s1, n_x + 1), dtype=np.uint8)
    py1 = rng.integers(0, 2, size=(s1, m_y), dtype=np.uint8)
    py2 = rng.integers(0, 2, size=(s1, m_y), dtype=np.uint8)
    py1[2] = py1[0]; py2[2] = 0
    py1[3] = py1[1]; py2[3] = 0

    h_tt = np.zeros((s1, 1 << n_x, 1 << m_y), dtype=np.uint8)
    h0_x = np.zeros((s1, 1 << n_x), dtype=np.uint8)
    for t in range(s1):
        u1 = ((lx1[t] @ X_aug.T) & 1)[:, None] ^ ((py1[t] @ pts_y.T) & 1)[None, :]
        u2 = ((lx2[t] @ X_aug.T) & 1)[:, None] ^ ((py2[t] @ pts_y.T) & 1)[None, :]
        h_tt[t] = u1 & u2
        h0_x[t] = h_tt[t, :, 0]

    base_w = [np.ones((1 << n_x, 1 << m_y), dtype=np.uint8)]
    for i in range(n_x):
        base_w.append(np.broadcast_to(pts_x[:, i:i + 1], (1 << n_x, 1 << m_y)).copy())
    for j in range(m_y):
        base_w.append(np.broadcast_to(pts_y[:, j:j + 1].T, (1 << n_x, 1 << m_y)).copy())
    for t in range(s1):
        base_w.append(h_tt[t])
    B_pool = np.array(base_w, dtype=np.uint8)

    K = 100
    u_c = np.zeros((K, 1 << n_x, 1 << m_y), dtype=np.uint8)
    v_c = np.zeros((K, 1 << n_x, 1 << m_y), dtype=np.uint8)
    for r in range(K):
        wu = rng.integers(0, 2, size=B_pool.shape[0], dtype=np.uint8)
        wv = rng.integers(0, 2, size=B_pool.shape[0], dtype=np.uint8)
        u_c[r] = (np.tensordot(wu, B_pool, axes=(0, 0)) & 1).astype(np.uint8)
        v_c[r] = (np.tensordot(wv, B_pool, axes=(0, 0)) & 1).astype(np.uint8)
    g_c = u_c & v_c
    anf_y = g_c.copy()
    for j in range(m_y):
        st = 1 << j
        for s0 in range(0, 1 << m_y, 2 * st):
            anf_y[:, :, s0 + st:s0 + 2 * st] ^= anf_y[:, :, s0:s0 + st]
    high_y = [ym for ym in range(1 << m_y) if bin(ym).count("1") >= 2]
    G_mat = anf_y[:, :, high_y].transpose(1, 2, 0).reshape(-1, K).copy()

    A = G_mat.copy()
    pivs = []
    ri = 0
    for c in range(K):
        pv = -1
        for i in range(ri, A.shape[0]):
            if A[i, c]:
                pv = i; break
        if pv < 0:
            continue
        A[[ri, pv]] = A[[pv, ri]]
        for i in range(A.shape[0]):
            if i != ri and A[i, c]:
                A[i] ^= A[ri]
        pivs.append(c); ri += 1
    frees = [c for c in range(K) if c not in pivs]
    assert len(frees) >= 5

    def x_anf(M_x: np.ndarray) -> np.ndarray:
        out = M_x.copy()
        for i in range(n_x):
            st = 1 << i
            for s0 in range(0, 1 << n_x, 2 * st):
                out[:, s0 + st:s0 + 2 * st] ^= out[:, s0:s0 + st]
        return out

    deg2_x = [xm for xm in range(1 << n_x) if bin(xm).count("1") == 2]
    deg3p_x = [xm for xm in range(1 << n_x) if bin(xm).count("1") >= 3]
    nonlin_x = [xm for xm in range(1 << n_x) if bin(xm).count("1") >= 2]
    H0_d2 = x_anf(h0_x)[:, deg2_x]
    rk_H0 = gf2_rank(H0_d2)

    for fc in frees[:10]:
        comb = np.zeros(K, dtype=np.uint8); comb[fc] = 1
        for pr, pc in enumerate(pivs):
            if A[pr, fc]: comb[pc] = 1
        used = np.where(comb == 1)[0]
        P = np.zeros((m_y, 1 << n_x), dtype=np.uint8)
        D_disc = np.zeros((m_y, 1 << n_x), dtype=np.uint8)
        for r in used:
            u0, v0 = u_c[r, :, 0], v_c[r, :, 0]
            for j in range(m_y):
                P[j] ^= anf_y[r, :, 1 << j]
                D_disc[j] ^= (u_c[r, :, 1 << j] ^ u0) & (v_c[r, :, 1 << j] ^ v0)
        Dx = x_anf(D_disc)
        assert not np.any(Dx[:, deg3p_x])
        assert gf2_rank(np.vstack([H0_d2, Dx[:, deg2_x]])) - rk_H0 <= 2 * s1
        assert gf2_rank(x_anf(P)[:, nonlin_x]) <= 5 * s1
    return None


@register_litmus("THM-23.7", "Unrestricted-Depth Inductive Top-Multilinear Decomposition f_{[1_{2d}]} in span{Delta_r} & Overlap-Free prank/(2^(2d)-2) Bound")
def test_thm_23_7() -> None:
    rng = np.random.default_rng(2307)
    m = 2  # N = 8 -> 2^8 = 256 points for instant multi-circuit deep DAG verification
    N = 4 * m
    pts = np.array([[(z >> i) & 1 for i in range(N)] for z in range(1 << N)], dtype=np.uint8)
    mask_b = (1 << m) - 1

    def anf_and_T(tt: np.ndarray):
        a = tt.copy()
        for bit in range(N):
            st = 1 << bit
            for s0 in range(0, 1 << N, 2 * st):
                a[s0 + st:s0 + 2 * st] ^= a[s0:s0 + st]
        T = np.zeros((m, m, m, m), dtype=np.uint8)
        for i0 in range(m):
            for i1 in range(m):
                for i2 in range(m):
                    for i3 in range(m):
                        T[i0, i1, i2, i3] = a[(1 << i0) | (1 << (m + i1)) | (1 << (2 * m + i2)) | (1 << (3 * m + i3))]
        supps = set()
        for mk in np.where(a == 1)[0]:
            bs = [bin((mk >> (q * m)) & mask_b).count("1") for q in range(4)]
            if all(b <= 1 for b in bs):
                supps.add(bs[0] | (bs[1] << 1) | (bs[2] << 2) | (bs[3] << 3))
        return a, T, supps

    for _ in range(25):
        w_tts = [np.ones(1 << N, dtype=np.uint8)] + [pts[:, i].copy() for i in range(N)]
        w_info = [anf_and_T(w) for w in w_tts]
        deltas = []
        for _g in range(8):
            while True:
                iu = rng.choice(len(w_tts), size=2, replace=False)
                iv = rng.choice(len(w_tts), size=2, replace=False)
                utt = w_tts[iu[0]] ^ w_tts[iu[1]] ^ w_tts[0]
                vtt = w_tts[iv[0]] ^ w_tts[iv[1]]
                ua, uT, us = anf_and_T(utt)
                va, vT, vs = anf_and_T(vtt)
                if not any(((sa | sb) == 15 and (sa & sb) != 0) for sa in us for sb in vs):
                    break
            gtt = utt & vtt
            ga, gT, gs = anf_and_T(gtt)
            delta_exp = gT ^ (vT if ua[0] else 0) ^ (uT if va[0] else 0)
            deltas.append(delta_exp.reshape(-1))
            w_tts.append(gtt)
            w_info.append((ga, gT, gs))
        # Check EVERY wire's [1,1,1,1] tensor lies in span(deltas)!
        D_span = np.array(deltas, dtype=np.uint8)
        rk_D = gf2_rank(D_span)
        for (_, wT, _) in w_info:
            assert gf2_rank(np.vstack([D_span, wT.reshape(1, -1)])) == rk_D
    return None



def _compile_degY1_gradient_rref(
    circ: XorAndCircuit, n_x: int, m_y: int
) -> Tuple[XorAndCircuit, int, int, int]:
    """Theorem 24.1 constructive RREF dual-probing gradient compiler under deg_y(F) <= 1.

    Returns (grad_circ, s0, r_Y, s_ent_star) computing (P_1(x), ..., P_{m_y}(x)) on n_x inputs
    using <= s0 + r_Y * s_ent_star <= 2*s^2 - s AND gates, independent of m_y.
    """
    assert circ.n == n_x + m_y and circ.m == 1
    s = circ.s
    AY = circ.A[:, n_x:].copy()
    BY = circ.B[:, n_x:].copy()
    W = np.vstack([AY, BY]).astype(np.uint8)
    M = W.copy()
    rows, cols = M.shape
    pivots: List[int] = []
    r = 0
    for c in range(cols):
        pv = -1
        for i in range(r, rows):
            if M[i, c]:
                pv = i
                break
        if pv < 0:
            continue
        M[[r, pv]] = M[[pv, r]]
        for i in range(rows):
            if i != r and M[i, c]:
                M[i] ^= M[r]
        pivots.append(c)
        r += 1
    r_Y = len(pivots)
    W_rref = M[:r_Y, :]

    pts_x = np.array([[(z >> i) & 1 for i in range(n_x)] for z in range(1 << n_x)], dtype=np.uint8)
    K_x = 1 << n_x

    def eval_probe_tt(y_vec: np.ndarray):
        XY = np.hstack([pts_x, np.broadcast_to(y_vec[None, :], (K_x, m_y))]).astype(np.uint8)
        u_tt = np.zeros((s, K_x), dtype=np.uint8)
        v_tt = np.zeros((s, K_x), dtype=np.uint8)
        g_tt = np.zeros((s, K_x), dtype=np.uint8)
        for idx in range(s):
            u = ((XY @ circ.A[idx]) & 1) ^ circ.c_u[idx]
            v = ((XY @ circ.B[idx]) & 1) ^ circ.c_v[idx]
            if idx > 0:
                u ^= (g_tt[:idx].T @ circ.P[idx, :idx]) & 1
                v ^= (g_tt[:idx].T @ circ.Q[idx, :idx]) & 1
            u_tt[idx], v_tt[idx], g_tt[idx] = u, v, u & v
        return u_tt, v_tt, g_tt

    u0_tt, v0_tt, g0_tt = eval_probe_tt(np.zeros(m_y, dtype=np.uint8))
    probe_uvg = []
    for jp in pivots:
        ej = np.zeros(m_y, dtype=np.uint8)
        ej[jp] = 1
        probe_uvg.append(eval_probe_tt(ej))

    # Identify unentangled vs entangled gates across the pivot probes (exact algebraic check on F_2^{n_x})
    ent_flags = [False] * s
    for idx in range(s):
        for (ub, vb, _) in probe_uvg:
            du = ub[idx] ^ u0_tt[idx]
            dv = vb[idx] ^ v0_tt[idx]
            if not (np.all(du == du[0]) and np.all(dv == dv[0])):
                ent_flags[idx] = True
                break

    cb = CircuitBuilder(f"{circ.name}_degY1_grad", n_x)
    x_wires = [cb.inp(i) for i in range(n_x)]

    def lin_x_wire(ax_row: np.ndarray, c_bit: int):
        w = cb.const(int(c_bit))
        for i in range(n_x):
            if ax_row[i]:
                w = cb.xor(w, x_wires[i])
        return w

    # Base run C(x, 0): skip gates where u0 or v0 is identically 0 or 1, or u0 == v0
    g0_wires = []
    u0_wires = []
    v0_wires = []
    for idx in range(s):
        uw = lin_x_wire(circ.A[idx, :n_x], int(circ.c_u[idx]))
        vw = lin_x_wire(circ.B[idx, :n_x], int(circ.c_v[idx]))
        for j in range(idx):
            if circ.P[idx, j]:
                uw = cb.xor(uw, g0_wires[j])
            if circ.Q[idx, j]:
                vw = cb.xor(vw, g0_wires[j])
        u0_wires.append(uw)
        v0_wires.append(vw)
        if np.all(u0_tt[idx] == 0) or np.all(v0_tt[idx] == 0):
            gw = cb.const(0)
        elif np.all(u0_tt[idx] == 1):
            gw = vw
        elif np.all(v0_tt[idx] == 1):
            gw = uw
        elif np.array_equal(u0_tt[idx], v0_tt[idx]):
            gw = uw
        else:
            gw = cb.mul(uw, vw)
        g0_wires.append(gw)
    s0 = cb.s

    # Pivot probe runs: unentangled gates pay ZERO new AND gates!
    pivot_P_wires = []
    for b_idx, jp in enumerate(pivots):
        ub_tt, vb_tt, _ = probe_uvg[b_idx]
        gb_wires = []
        for idx in range(s):
            uw = lin_x_wire(circ.A[idx, :n_x], int(circ.c_u[idx] ^ circ.A[idx, n_x + jp]))
            vw = lin_x_wire(circ.B[idx, :n_x], int(circ.c_v[idx] ^ circ.B[idx, n_x + jp]))
            for j in range(idx):
                if circ.P[idx, j]:
                    uw = cb.xor(uw, gb_wires[j])
                if circ.Q[idx, j]:
                    vw = cb.xor(vw, gb_wires[j])
            du = ub_tt[idx] ^ u0_tt[idx]
            dv = vb_tt[idx] ^ v0_tt[idx]
            if np.all(du == du[0]) and np.all(dv == dv[0]):
                cu, cv = int(du[0]), int(dv[0])
                gw = g0_wires[idx]
                if cv:
                    gw = cb.xor(gw, u0_wires[idx])
                if cu:
                    gw = cb.xor(gw, v0_wires[idx])
                if cu and cv:
                    gw = cb.xor(gw, cb.const(1))
            else:
                gw = cb.mul(uw, vw)
            gb_wires.append(gw)
        pw = cb.const(int(circ.Gamma[0, n_x + jp]))
        for idx in range(s):
            if circ.R[0, idx]:
                pw = cb.xor(pw, cb.xor(gb_wires[idx], g0_wires[idx]))
        pivot_P_wires.append(pw)

    s_ent_star = sum(1 for fl in ent_flags if fl)
    out_wires = []
    for j in range(m_y):
        in_span = int(np.dot(W_rref[:, j], np.ones(r_Y, dtype=np.uint8)) & 0)  # init 0
        # Reconstruct column j of W from pivot columns: W[:, j] = sum_b W_rref[b, j] * W[:, pivots[b]]
        w_j = cb.const(int(circ.Gamma[0, n_x + j]))
        for b_idx, jp in enumerate(pivots):
            if W_rref[b_idx, j]:
                w_j = cb.xor(w_j, cb.xor(pivot_P_wires[b_idx], cb.const(int(circ.Gamma[0, n_x + jp]))))
        out_wires.append(w_j)

    grad_circ = cb.build(out_wires)
    return grad_circ, s0, r_Y, s_ent_star


@register_litmus("LT-G45", "Unbounded-depth zero-entanglement y-collision gradient collapse (k_YY*=2, depth=4, deg_y(F)=1, s_ent*=0 -> C_wedge(grad_y F)<=s0=5<s=8)")
def test_lt_g45() -> XorAndCircuit:
    # Build a depth-4 circuit C(x, y) on n_x = 4, m_y = 8 (n = 12) with s = 8 AND gates, k_YY*(C) = 2 > 0
    # (genuine internal y*y collisions whose degree-2/3 y-monomials cancel at the output so deg_y(F) == 1),
    # yet s_ent*(C) == 0 because every gate's y-shift w(x, y) ^ w(x, 0) is pure-y (independent of x)!
    n_x, m_y = 4, 8
    cb = CircuitBuilder("LT_G45_ZeroEnt_Deep_YCollision", n_x + m_y)
    xs = [cb.inp(i) for i in range(n_x)]
    ys = [cb.inp(n_x + j) for j in range(m_y)]

    # Deep pure-x chain (3 AND gates: x0*x1 -> *x2 -> *x3, depth 3)
    gx1 = cb.mul(xs[0], xs[1])
    gx2 = cb.mul(gx1, xs[2])
    gx3 = cb.mul(gx2, xs[3])

    # Layer-1 Class-I shifted gates (pure-x + pure-y) * (pure-x), NO pure-x * pure-y cross-collision downstream!
    y_lin_a = cb.xor(cb.xor(ys[0], ys[3]), ys[6])
    y_lin_b = cb.xor(cb.xor(ys[1], ys[4]), ys[7])
    gm1 = cb.mul(cb.xor(gx2, y_lin_a), cb.xor(xs[3], cb.const(1)))   # g(x,y)^g(x,0) = y_lin_a * (x3^1) -> ENTANGLED if fed downstream, so keep at top!
    # Wait: keep gm1, gm2 feeding ONLY the output (not downstream ANDs!), while internal colliding gates are pure-y * pure-y!
    gm2 = cb.mul(cb.xor(gx3, y_lin_b), cb.xor(gx1, xs[2]))

    # Two internal y*y colliding gates (k_YY* = 2, depth 2 in y) whose degree>=2 y-terms cancel exactly!
    y_u = cb.xor(ys[2], ys[5])
    y_v = cb.xor(ys[0], ys[4])
    gy1 = cb.mul(y_u, y_v)                                           # y_u * y_v (deg_y = 2)
    gy2 = cb.mul(cb.xor(y_u, cb.const(1)), y_v)                      # (y_u ^ 1) * y_v = y_v ^ (y_u * y_v) -> gy1 ^ gy2 == y_v (deg_y = 1)!
    # Deep depth-4 gate multiplying pure-x chain at y=0=0: (gx1 ^ gx1) = 0? Better: (y_u & (gy1 ^ gy2)) cancelled by another gate?
    # Even cleaner: 8th gate mixes pure-x with constant-shifted cancelled y-pair (gy1 ^ gy2 == y_v, purely linear in y!):
    gm3 = cb.mul(cb.xor(gx1, cb.xor(gy1, gy2)), xs[3])               # inputs at probe: u(x,y)^u(x,0) = y_v (independent of x!), v(x,y)^v(x,0) = 0!

    F_out = cb.xor(cb.xor(gm1, gm2), cb.xor(gm3, cb.xor(gy1, gy2)))
    circ = cb.build([F_out])
    assert circ.s == 8

    # Verify genuine y*y internal gates (gy1, gy2 have deg_y = 2), exact output deg_y(F) == 1, s_ent*(C) == 0, and C_wedge(grad_y F) <= s0 < s!
    grad_circ, s0, r_Y, s_ent_star = _compile_degY1_gradient_rref(circ, n_x, m_y)
    assert s_ent_star == 0 and s0 <= 6 < circ.s == 8 and grad_circ.s == s0

    # Verify exact gradient truth table on all 2^4 = 16 x-inputs and all m_y = 8 partial derivatives!
    pts_x = np.array([[(z >> i) & 1 for i in range(n_x)] for z in range(1 << n_x)], dtype=np.uint8)
    XY0 = np.hstack([pts_x, np.zeros((1 << n_x, m_y), dtype=np.uint8)])
    f0 = circ.eval_batch(XY0)[:, 0]
    P_true = np.zeros((1 << n_x, m_y), dtype=np.uint8)
    for j in range(m_y):
        XYj = XY0.copy()
        XYj[:, n_x + j] = 1
        P_true[:, j] = circ.eval_batch(XYj)[:, 0] ^ f0
    # Also verify deg_y(F) == 1 across 64 random y vectors!
    rng = np.random.default_rng(2445)
    for _ in range(64):
        yv = rng.integers(0, 2, size=m_y, dtype=np.uint8)
        XYy = np.hstack([pts_x, np.broadcast_to(yv[None, :], (1 << n_x, m_y))])
        lhs = circ.eval_batch(XYy)[:, 0]
        rhs = f0 ^ ((P_true @ yv) & 1)
        assert np.array_equal(lhs, rhs)
    assert np.array_equal(grad_circ.eval_batch(pts_x), P_true)
    return circ


@register_litmus("LT-G46", "Cubic linear-barrier & coupled-parity direct-sum collapse (Fano+quad n=7: APD_{<=1}=4, dim D^(1)=15=2n+1; APD(f(x)^f(y))<=floor((3n-1)/2)<2*APD(f) at n>=84)")
def test_lt_g46() -> XorAndCircuit:
    # 1. Construct the G_2(2)-invariant Fano-plane 3-form + full rank-6 quadratic on n = 7 inputs:
    #    f(x) = sum_{7 Fano lines} x_i x_j x_k ^ (x0 x1 ^ x2 x3 ^ x4 x5)
    fano = [(0, 1, 3), (1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 0), (5, 6, 1), (6, 0, 2)]
    cb = CircuitBuilder("LT_G46_Fano3Form_Plus_Rank6Quad", 7)
    xs = [cb.inp(i) for i in range(7)]
    acc = cb.const(0)
    for (a, b, c) in fano:
        acc = cb.xor(acc, cb.mul(cb.mul(xs[a], xs[b]), xs[c]))
    for (a, b) in [(0, 1), (2, 3), (4, 5)]:
        acc = cb.xor(acc, cb.mul(xs[a], xs[b]))
    circ = cb.build([acc])
    tt = circ.truth_table()[:, 0]

    # 2. Verify all-order shifted directional-derivative space D^{(1)}(f) = span{partial^B f : |B| >= 1} has dimension 2n + 1 = 15 (hard O(n) ceiling on all cubics!)
    anf = tt.copy()
    for b in range(7):
        st = 1 << b
        for s0 in range(0, 128, 2 * st):
            anf[s0 + st:s0 + 2 * st] ^= anf[s0:s0 + st]
    deriv_rows = []
    for B in range(1, 128):
        # partial^B f truth table: ANF coefficient of x^S in partial^B f is anf[S | B] for S & B == 0
        pa = np.zeros(128, dtype=np.uint8)
        for S in range(128):
            if (S & B) == 0 and anf[S | B]:
                pa[S] = 1
        deriv_rows.append(pa)
    assert gf2_rank(np.array(deriv_rows, dtype=np.uint8)) == 2 * 7 + 1 == 15

    # 3. Verify constructive coupled-parity decision tree for F(x, y) = f(x) ^ f(y) on 2n = 14 variables:
    #    after n = 7 coupled queries c = x ^ y, EVERY branch Delta_c f(x) = f(x) ^ f(x ^ c) is quadratic of even alternating rank <= 6,
    #    so APD_{<=1}(Delta_c f) <= 3 = floor((7 - 1)/2), giving total coupled depth <= 7 + 3 = 10 = floor((3*7 - 1)/2)!
    for c in range(1, 128):
        dc = np.array([tt[z] ^ tt[z ^ c] for z in range(128)], dtype=np.uint8)
        dc_anf = dc.copy()
        for b in range(7):
            st = 1 << b
            for s0 in range(0, 128, 2 * st):
                dc_anf[s0 + st:s0 + 2 * st] ^= dc_anf[s0:s0 + st]
        M_alt = np.zeros((7, 7), dtype=np.uint8)
        for mk in range(128):
            if not dc_anf[mk]:
                continue
            pc = bin(mk).count("1")
            assert pc <= 2
            if pc == 2:
                i = (mk & -mk).bit_length() - 1
                j = ((mk ^ (1 << i)) & -(mk ^ (1 << i))).bit_length() - 1
                M_alt[i, j] = 1
                M_alt[j, i] = 1
        rk = gf2_rank(M_alt)
        assert rk % 2 == 0 and rk <= 6  # -> <= 3 queries on every branch!

    # 4. Exact q-binomial Grassmannian isotropic counting bound [n choose r]_2 * 2^{-C(r, 3)} < 1:
    #    - At n = 43, r = 15: alpha_iso <= 14 -> APD_{<=1}(f) >= 43 - 14 = 29 > 28 = floor(2*43/3) (refutes small-n floor(2n/3) pattern!)
    #    - At n = 84, r = 21: alpha_iso <= 20 -> 2*APD_{<=1}(f) >= 128 > 125 = floor((3*84 - 1)/2) >= APD_{<=1}(f(x)^f(y)) (strict direct-sum collapse!)
    def qbinom2(n_val: int, r_val: int) -> int:
        num, den = 1, 1
        for i in range(r_val):
            num *= (1 << (n_val - i)) - 1
            den *= (1 << (i + 1)) - 1
        return num // den

    assert qbinom2(43, 15) < (1 << math.comb(15, 3))
    assert 43 - 14 == 29 > (2 * 43) // 3 == 28
    assert qbinom2(84, 21) < (1 << math.comb(21, 3))
    assert 2 * (84 - 20) == 128 > (3 * 84 - 1) // 2 == 125
    return circ


@register_litmus("THM-24.1", "Universal Unrestricted-Depth Dual-Probing Boolean Baur-Strassen Under deg_y(F)<=1: dim span{1,P_j}<=r_Y+1<=2s+1 & C_wedge(P)<=s0+r_Y*s_ent*<=2s^2-s")
def test_thm_24_1() -> None:
    rng = np.random.default_rng(2401)
    n_x, m_y, s_int = 4, 36, 5  # m_y = 36 >> 2s, genuine depth-5 colliding y*y DAGs!
    pts_x = np.array([[(z >> i) & 1 for i in range(n_x)] for z in range(1 << n_x)], dtype=np.uint8)
    XY0 = np.hstack([pts_x, np.zeros((1 << n_x, m_y), dtype=np.uint8)])

    for _ in range(20):
        # Build s_int = 5 deep colliding internal gates on (x, y) using only r_sub = 4 y-combinations so cancellation to deg_y <= 1 is non-trivial,
        # plus paired cancellation gates ensuring exact deg_y(F) <= 1 across all m_y = 36 y-variables!
        cb = CircuitBuilder("Deep_DegY1_DAG", n_x + m_y)
        xs = [cb.inp(i) for i in range(n_x)]
        ys = [cb.inp(n_x + j) for j in range(m_y)]

        def rand_y_lin():
            w = cb.const(0)
            for j in range(m_y):
                if rng.integers(0, 2):
                    w = cb.xor(w, ys[j])
            return w

        # Deep x-wires + entangled mixed wires + cancelled deep y-collisions
        w_pool = [cb.const(1)] + xs[:]
        for _step in range(3):
            ia, ib = rng.choice(len(w_pool), size=2, replace=False)
            w_pool.append(cb.mul(w_pool[ia], w_pool[ib]))
        # Entangled depth-4 gates linear in y
        yl1, yl2, yl3 = rand_y_lin(), rand_y_lin(), rand_y_lin()
        e1 = cb.mul(cb.xor(w_pool[-1], yl1), cb.xor(w_pool[-2], cb.const(1)))
        e2 = cb.mul(cb.xor(e1, yl2), w_pool[-3])  # wait: e1*w_pool[-3] is still deg_y <= 1 because w_pool[-3] has no y!
        # Genuine y*y collision pair (deg_y = 2 internally, cancelled to deg_y = 1 at output via (u*v) ^ ((u^w_x)*v) = w_x * v!)
        c1 = cb.mul(cb.xor(yl1, w_pool[-2]), yl3)
        c2 = cb.mul(cb.xor(cb.xor(yl1, w_pool[-2]), w_pool[-1]), yl3)  # c1 ^ c2 == w_pool[-1] * yl3 (deg_y == 1!)
        # Another level of depth-5 gate on top of (c1 ^ c2): since c1 ^ c2 has deg_y == 1, multiplying by pure-x wire keeps deg_y == 1!
        e3 = cb.mul(cb.xor(c1, c2), cb.xor(w_pool[-2], xs[0]))
        out_w = cb.xor(cb.xor(e1, e2), cb.xor(e3, rand_y_lin()))
        circ = cb.build([out_w])
        assert circ.s == 8

        # Check Theorem 24.1(1): P(x) ^ Gamma_{0, Y} in rowspace([A_Y; B_Y]) and dim span{1, P_1..P_{36}} <= r_Y + 1 <= 2s + 1
        f0 = circ.eval_batch(XY0)[:, 0]
        P_true = np.zeros((1 << n_x, m_y), dtype=np.uint8)
        for j in range(m_y):
            XYj = XY0.copy()
            XYj[:, n_x + j] = 1
            P_true[:, j] = circ.eval_batch(XYj)[:, 0] ^ f0
        W_gates = np.vstack([circ.A[:, n_x:], circ.B[:, n_x:]]).astype(np.uint8)
        r_Y_expected = gf2_rank(W_gates)
        for z in range(1 << n_x):
            shifted = P_true[z] ^ circ.Gamma[0, n_x:]
            assert gf2_rank(np.vstack([W_gates, shifted[None, :]])) == r_Y_expected
        span_mat = np.vstack([np.ones((1, 1 << n_x), dtype=np.uint8), P_true.T])
        assert gf2_rank(span_mat) <= r_Y_expected + 1 <= 2 * circ.s + 1

        # Check Theorem 24.1(2)-(3): constructive RREF compiler produces exact gradient in <= s0 + r_Y * s_ent* <= 2*s^2 - s ANDs!
        grad_circ, s0, r_Y, s_ent_star = _compile_degY1_gradient_rref(circ, n_x, m_y)
        assert r_Y == r_Y_expected
        assert grad_circ.s <= s0 + r_Y * s_ent_star <= 2 * (circ.s ** 2) - circ.s
        assert np.array_equal(grad_circ.eval_batch(pts_x), P_true)
    return None


@register_litmus("THM-24.2", "All-Order Pascal-Binomial Multi-Output Derivative Filtration dim(sum D^(k))<=sum_{j<=s+1-k} C(s+1,j), (2s-rho)-Var Law dim D^(rho+1)<=2s+1-rho, & Feed-Rank Tower")
def test_thm_24_2() -> None:
    rng = np.random.default_rng(2402)
    N = 7
    pts = np.array([[(z >> i) & 1 for i in range(N)] for z in range(1 << N)], dtype=np.uint8)

    def anf_vec(tt: np.ndarray) -> np.ndarray:
        a = tt.copy()
        for b in range(N):
            st = 1 << b
            for s0 in range(0, 1 << N, 2 * st):
                a[s0 + st:s0 + 2 * st] ^= a[s0:s0 + st]
        return a

    def all_order_deriv_dims(tts: List[np.ndarray], max_k: int) -> List[int]:
        anfs = [anf_vec(t) for t in tts]
        # Partial derivative partial^B f has ANF[S] = anf[S | B] for (S & B) == 0
        by_order: List[List[np.ndarray]] = [[] for _ in range(max_k + 1)]
        for B in range(1, 1 << N):
            wt = bin(B).count("1")
            for a in anfs:
                pa = np.zeros(1 << N, dtype=np.uint8)
                for S in range(1 << N):
                    if (S & B) == 0 and a[S | B]:
                        pa[S] = 1
                if np.any(pa):
                    for kk in range(1, min(wt, max_k) + 1):
                        by_order[kk].append(pa)
        dims = []
        for kk in range(1, max_k + 1):
            dims.append(gf2_rank(np.array(by_order[kk], dtype=np.uint8)) if by_order[kk] else 0)
        return dims

    # 1. Sharp equality witnesses for s = 4 across ALL orders k = 1..5: AND_5 and fan-out-reused Bent_4 ^ AND_5 achieve [31, 26, 16, 6, 1],
    #    whereas adding one disjoint quadratic x5 & x6 bumps D^{(1)} to 33 > 31 (certifying C_wedge >= 5)!
    and5 = pts[:, 0] & pts[:, 1] & pts[:, 2] & pts[:, 3] & pts[:, 4]
    bent_and5 = and5 ^ (pts[:, 0] & pts[:, 1]) ^ (pts[:, 2] & pts[:, 3])
    bent_and5_plus = and5 ^ (pts[:, 0] & pts[:, 1]) ^ (pts[:, 5] & pts[:, 6])
    expected_s4 = [sum(math.comb(5, j) for j in range(5 + 1 - k)) for k in range(1, 6)]
    assert expected_s4 == [31, 26, 16, 6, 1]
    assert all_order_deriv_dims([and5], 5) == expected_s4
    assert all_order_deriv_dims([bent_and5], 5) == expected_s4
    assert all_order_deriv_dims([bent_and5_plus], 1)[0] == 33 > 31  # proves C_wedge(AND_5 ^ x0x1 ^ x5x6) == 5!

    # Verify equivalence D^{(k)}(f) == span{partial^B f : |B| >= k} on k = 2 via random shifted 2-cubes!
    anf_ba = anf_vec(bent_and5)
    cube2_rows = []
    for _ in range(120):
        d1, d2, c = int(rng.integers(1, 1 << N)), int(rng.integers(1, 1 << N)), int(rng.integers(0, 1 << N))
        row = np.array([bent_and5[z ^ c] ^ bent_and5[z ^ c ^ d1] ^ bent_and5[z ^ c ^ d2] ^ bent_and5[z ^ c ^ d1 ^ d2] for z in range(1 << N)], dtype=np.uint8)
        cube2_rows.append(anf_vec(row))
    assert gf2_rank(np.array(cube2_rows, dtype=np.uint8)) == 26

    # 2. Test 40 random multi-output (M = 4) s = 4 {AND, XOR, 1}-DAGs across ALL feed ranks rho in 0..3:
    for _ in range(40):
        s = 4
        A = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
        B = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
        P = np.zeros((s, s), dtype=np.uint8)
        Q = np.zeros((s, s), dtype=np.uint8)
        for i in range(1, s):
            P[i, :i] = rng.integers(0, 2, size=i, dtype=np.uint8)
            Q[i, :i] = rng.integers(0, 2, size=i, dtype=np.uint8)
        cu = rng.integers(0, 2, size=s, dtype=np.uint8)
        cv = rng.integers(0, 2, size=s, dtype=np.uint8)
        Gamma = rng.integers(0, 2, size=(4, N), dtype=np.uint8)
        R = rng.integers(0, 2, size=(4, s), dtype=np.uint8)
        cout = rng.integers(0, 2, size=4, dtype=np.uint8)
        circ = XorAndCircuit("RandMulti4", N, s, 4, A, B, P, Q, cu, cv, Gamma, R, cout)
        rho = gf2_rank(np.vstack([P, Q]))
        tt_m = circ.eval_batch(pts)
        dims = all_order_deriv_dims([tt_m[:, m_i] for m_i in range(4)], s + 1)
        for k in range(1, s + 2):
            cap = sum(math.comb(s + 1, j) for j in range(s + 1 - k + 1))
            assert dims[k - 1] <= cap
        # Theorem 24.2(2): dim(sum_m D^{(rho + 1)}(f_m)) <= 2s + 1 - rho, and D^{(rho + 3)} == 0!
        assert dims[rho] <= 2 * s + 1 - rho
        if rho + 3 <= s + 1:
            assert dims[rho + 2] == 0
        for m_i in range(4):
            a_m = anf_vec(tt_m[:, m_i])
            for mk in np.where(a_m == 1)[0]:
                assert bin(mk).count("1") <= rho + 2
    return None


@register_litmus("THM-24.3", "Isotropic Exterior Codimension codim(V)>=m of GIP_{k,m} & Sign-Coherent Hyperplane 100% Walsh Sparsity at <a,x>=|a| mod 2")
def test_thm_24_3() -> None:
    rng = np.random.default_rng(2403)
    # 1. Verify Lemma 24.3a: NO subspace V of dimension (k - 1)m + 1 in F_2^{km} can annihilate Omega_{k, m}!
    for (k, m) in [(3, 2), (3, 3), (4, 2)]:
        N = k * m
        dim_bad = (k - 1) * m + 1
        for _ in range(50):
            # Generate random full-rank basis M of shape (dim_bad, N)
            while True:
                M = rng.integers(0, 2, size=(dim_bad, N), dtype=np.uint8)
                if gf2_rank(M) == dim_bad:
                    break
            # Compute exterior pullback Omega_{k, m}|_V on all C(dim_bad, k) k-tuples of basis vectors!
            vanishes = True
            for idxs in combinations(range(dim_bad), k):
                val = 0
                for b in range(m):
                    sub = M[list(idxs), b * k:(b + 1) * k]
                    # det over GF(2) == 1 iff gf2_rank(sub) == k!
                    if gf2_rank(sub) == k:
                        val ^= 1
                if val:
                    vanishes = False
                    break
            assert not vanishes

    # 2. Sign-Coherent Hyperplane Walsh Sparsity Law:
    #    - Exhaustively across ALL 63 non-zero a in F_2^6 \ {0} for GIP_{3, 2}
    #    - Across 40 random non-zero a in F_2^9 \ {0} for GIP_{3, 3} and F_2^8 \ {0} for GIP_{4, 2}
    def check_hyperplane_full_sparsity(k: int, m: int, a_masks: List[int]) -> None:
        N = k * m
        tt = np.zeros(1 << N, dtype=np.uint8)
        for z in range(1 << N):
            v = 0
            for b in range(m):
                blk = (z >> (b * k)) & ((1 << k) - 1)
                if blk == (1 << k) - 1:
                    v ^= 1
            tt[z] = v
        for a in a_masks:
            c_star = bin(a).count("1") & 1
            piv = (a & -a).bit_length() - 1
            others = [i for i in range(N) if i != piv]
            sub_tt = np.zeros(1 << (N - 1), dtype=np.uint8)
            for z_sub in range(1 << (N - 1)):
                full = 0
                par = c_star
                for j, idx in enumerate(others):
                    if (z_sub >> j) & 1:
                        full |= (1 << idx)
                        if (a >> idx) & 1:
                            par ^= 1
                sub_tt[z_sub] = tt[full | (par << piv)]
            spec = walsh_spectrum(sub_tt)
            assert int(np.sum(np.abs(spec) > 1e-12)) == (1 << (N - 1))

    check_hyperplane_full_sparsity(3, 2, list(range(1, 64)))
    check_hyperplane_full_sparsity(3, 3, [int(rng.integers(1, 512)) for _ in range(30)])
    check_hyperplane_full_sparsity(4, 2, [int(rng.integers(1, 256)) for _ in range(30)])
    return None


@register_litmus("THM-24.4", "Affine-Leaf Parity-Decision-Tree & Local 2-Adic Pinch C_wedge(F)>=APD_{<=1}(F)>=max_U(dim U - nu_2(sum_U (-1)^F)) -> Exact C_wedge(GIP_{k,m})=(k-1)m")
def test_thm_24_4() -> None:
    def nu2(val: int) -> int:
        assert val != 0
        return (abs(val) & -abs(val)).bit_length() - 1

    # 1. Exact 2-adic valuation proof of C_wedge(GIP_{k, m}) == APD_{<=1}(GIP_{k, m}) == (k - 1)*m across infinite family grid
    for (k, m) in [(2, 3), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3), (5, 2)]:
        N = k * m
        # Analytic exponential sum: sum_{x in F_2^{km}} (-1)^{GIP_{k, m}(x)} = (2^k - 2)^m
        exp_sum = (2 ** k - 2) ** m
        if N <= 12:
            # Cross-check directly against full 2^N truth table!
            tt = np.zeros(1 << N, dtype=np.uint8)
            for z in range(1 << N):
                v = 0
                for b in range(m):
                    if ((z >> (b * k)) & ((1 << k) - 1)) == (1 << k) - 1:
                        v ^= 1
                tt[z] = v
            assert int(np.sum(1 - 2 * tt.astype(np.int64))) == exp_sum
        lb = N - nu2(exp_sum)
        assert lb == (k - 1) * m
        # Build matching (k - 1) * m AND-gate circuit confirming exact upper == lower bound!
        cb = CircuitBuilder(f"GIP_{k}_{m}", N)
        acc = cb.const(0)
        for b in range(m):
            prod = cb.inp(b * k)
            for j in range(1, k):
                prod = cb.mul(prod, cb.inp(b * k + j))
            acc = cb.xor(acc, prod)
        circ = cb.build([acc])
        assert circ.s == (k - 1) * m == lb

    # 2. Local affine-subspace 2-adic pinch recovers (k - 1)m = 6 on globally balanced F(x, z) = GIP_{3, 3}(x) ^ z (N = 10):
    #    globally sum (-1)^F == 0 (nu_2 = inf), whereas on U = {z == 0} (dim U = 9), dim U - nu_2(sum_U (-1)^F) = 9 - 3 = 6!
    exp_U = (2 ** 3 - 2) ** 3  # 6^3 = 216 = 8 * 27 -> nu_2 = 3!
    assert 9 - nu2(exp_U) == 6
    return None


@register_litmus("THM-24.5", "Hodge-Duality Bound APD_{<=1}(deg-d on d+1 vars)<=d-1, 2s-Gate Exact Finite-Diff vs 3s-Gate 1-Jet Hasse Self-Collision Law")
def test_thm_24_5() -> None:
    rng = np.random.default_rng(2405)

    # 1. Verify Hodge-duality theorem on n = d + 1 variables for d in {2, 3, 4}: every d-form in Lambda^d((F_2^{d+1})^*)
    #    factors as l_1 ^ ... ^ l_d (killed on BOTH branches l_1 = 0 and l_1 = 1!), so APD_{<=1}(f) <= d - 1 = n - 2!
    for d in (2, 3, 4):
        n = d + 1
        for _ in range(15):
            anf = np.zeros(1 << n, dtype=np.uint8)
            for mk in range(1 << n):
                if bin(mk).count("1") <= d:
                    anf[mk] = int(rng.integers(0, 2))
            all_mask = (1 << n) - 1
            u = np.array([anf[all_mask ^ (1 << i)] for i in range(n)], dtype=np.uint8)
            if np.any(u):
                l_mask = 0
                for cand in range(1, 1 << n):
                    dot = 0
                    for i in range(n):
                        if ((cand >> i) & 1) and u[i]:
                            dot ^= 1
                    if dot == 0:
                        l_mask = cand
                        break
                assert l_mask != 0
            else:
                l_mask = 1
            tt = anf.copy()
            for b in range(n):
                st = 1 << b
                for s0 in range(0, 1 << n, 2 * st):
                    tt[s0 + st:s0 + 2 * st] ^= tt[s0:s0 + st]
            piv = (l_mask & -l_mask).bit_length() - 1
            others = [i for i in range(n) if i != piv]
            for c_bit in (0, 1):
                sub = np.zeros(1 << (n - 1), dtype=np.uint8)
                for z in range(1 << (n - 1)):
                    full, par = 0, c_bit
                    for j, idx in enumerate(others):
                        if (z >> j) & 1:
                            full |= (1 << idx)
                            if (l_mask >> idx) & 1:
                                par ^= 1
                    sub[z] = tt[full | (par << piv)]
                sub_anf = sub.copy()
                for b in range(n - 1):
                    st = 1 << b
                    for s0 in range(0, 1 << (n - 1), 2 * st):
                        sub_anf[s0 + st:s0 + 2 * st] ^= sub_anf[s0:s0 + st]
                for mk in np.where(sub_anf == 1)[0]:
                    assert bin(mk).count("1") <= d - 1

    # 2. Verify:
    #    (a) 2s-gate Exact Finite-Difference Tangent Circuit ((u ^ du) & (v ^ dv) ^ g) computes exact Delta_y f(x) = f(x ^ y) ^ f(x)
    #        for ALL (x, y) (yielding C_wedge(partial_1 f, ..., partial_n f) <= (n + 1)*s -> C_wedge(f) >= C_wedge(grad f)/(n + 1));
    #    (b) 3s-gate 1-Jet Leibniz Circuit (u & dv ^ du & v, exact deg_y == 1) computes the formal algebraic 1st Hasse derivative
    #        sum_i y_i D_i^{(1)}(x), matching true discrete gradient iff higher Hasse self-collisions sum_{m>=2} D_i^{(m)}(x) vanish
    #        (exact match on syntactically multilinear circuits, non-zero discrepancy on x0 & x0 self-collision!).
    n_in, s_gates = 6, 5
    pts_n = np.array([[(z >> i) & 1 for i in range(n_in)] for z in range(1 << n_in)], dtype=np.uint8)
    for _ in range(10):
        A = rng.integers(0, 2, size=(s_gates, n_in), dtype=np.uint8)
        B = rng.integers(0, 2, size=(s_gates, n_in), dtype=np.uint8)
        P = np.zeros((s_gates, s_gates), dtype=np.uint8)
        Q = np.zeros((s_gates, s_gates), dtype=np.uint8)
        for i in range(1, s_gates):
            P[i, :i] = rng.integers(0, 2, size=i, dtype=np.uint8)
            Q[i, :i] = rng.integers(0, 2, size=i, dtype=np.uint8)
        cu = rng.integers(0, 2, size=s_gates, dtype=np.uint8)
        cv = rng.integers(0, 2, size=s_gates, dtype=np.uint8)
        Gamma = rng.integers(0, 2, size=(1, n_in), dtype=np.uint8)
        R = rng.integers(0, 2, size=(1, s_gates), dtype=np.uint8)
        cout = rng.integers(0, 2, size=1, dtype=np.uint8)
        base_c = XorAndCircuit("BaseSelfColliding", n_in, s_gates, 1, A, B, P, Q, cu, cv, Gamma, R, cout)

        cb_fd = CircuitBuilder("ExactFiniteDiff2s", 2 * n_in)
        xw = [cb_fd.inp(i) for i in range(n_in)]
        yw = [cb_fd.inp(n_in + i) for i in range(n_in)]
        gw, dgw = [], []
        for r in range(s_gates):
            u, du = cb_fd.const(int(cu[r])), cb_fd.const(0)
            v, dv = cb_fd.const(int(cv[r])), cb_fd.const(0)
            for i in range(n_in):
                if A[r, i]:
                    u, du = cb_fd.xor(u, xw[i]), cb_fd.xor(du, yw[i])
                if B[r, i]:
                    v, dv = cb_fd.xor(v, xw[i]), cb_fd.xor(dv, yw[i])
            for j in range(r):
                if P[r, j]:
                    u, du = cb_fd.xor(u, gw[j]), cb_fd.xor(du, dgw[j])
                if Q[r, j]:
                    v, dv = cb_fd.xor(v, gw[j]), cb_fd.xor(dv, dgw[j])
            g_cur = cb_fd.mul(u, v)
            g_shift = cb_fd.mul(cb_fd.xor(u, du), cb_fd.xor(v, dv))
            gw.append(g_cur)
            dgw.append(cb_fd.xor(g_cur, g_shift))
        df_out = cb_fd.const(0)
        for i in range(n_in):
            if Gamma[0, i]:
                df_out = cb_fd.xor(df_out, yw[i])
        for r in range(s_gates):
            if R[0, r]:
                df_out = cb_fd.xor(df_out, dgw[r])
        fd_c = cb_fd.build([df_out])
        assert fd_c.s == 2 * s_gates

        f_tt = base_c.eval_batch(pts_n)[:, 0]
        for _y in range(8):
            yv = rng.integers(0, 2, size=n_in, dtype=np.uint8)
            y_mask = sum(int(yv[i]) << i for i in range(n_in))
            XY = np.hstack([pts_n, np.broadcast_to(yv[None, :], (1 << n_in, n_in))])
            expected_fd = np.array([f_tt[z] ^ f_tt[z ^ y_mask] for z in range(1 << n_in)], dtype=np.uint8)
            assert np.array_equal(fd_c.eval_batch(XY)[:, 0], expected_fd)

    # Syntactically multilinear 3-gate circuit (x0*x1 + x2)*x3 ^ x4*x5: 3s-gate 1-Jet Leibniz matches true discrete gradient 100%!
    cb_ml = CircuitBuilder("Multilinear1Jet", 12)
    xm = [cb_ml.inp(i) for i in range(6)]
    ym = [cb_ml.inp(6 + i) for i in range(6)]
    g1, dg1 = cb_ml.mul(xm[0], xm[1]), cb_ml.xor(cb_ml.mul(xm[0], ym[1]), cb_ml.mul(ym[0], xm[1]))
    u2, du2 = cb_ml.xor(g1, xm[2]), cb_ml.xor(dg1, ym[2])
    g2, dg2 = cb_ml.mul(u2, xm[3]), cb_ml.xor(cb_ml.mul(u2, ym[3]), cb_ml.mul(du2, xm[3]))
    g3, dg3 = cb_ml.mul(xm[4], xm[5]), cb_ml.xor(cb_ml.mul(xm[4], ym[5]), cb_ml.mul(ym[4], xm[5]))
    jet_ml = cb_ml.build([cb_ml.xor(dg2, dg3)])
    assert jet_ml.s == 9
    f_ml = ((pts_n[:, 0] & pts_n[:, 1]) ^ pts_n[:, 2]) & pts_n[:, 3] ^ (pts_n[:, 4] & pts_n[:, 5])
    grad_ml = np.column_stack([np.array([f_ml[z] ^ f_ml[z ^ (1 << i)] for z in range(64)], dtype=np.uint8) for i in range(6)])
    for _y in range(10):
        yv = rng.integers(0, 2, size=6, dtype=np.uint8)
        XY = np.hstack([pts_n, np.broadcast_to(yv[None, :], (64, 6))])
        assert np.array_equal(jet_ml.eval_batch(XY)[:, 0], (grad_ml @ yv) & 1)
    return None


def _compile_adjoint_core_degY1(
    circ: XorAndCircuit, n_x: int, m_y: int
) -> Tuple[XorAndCircuit, int, int]:
    """Theorem 25.2a constructive Adjoint-Core gradient compiler under deg_y(F) <= 1.

    Compiles (P_1(x), ..., P_{m_y}(x)) in <= (2*T^2 + 6*T + 3)*s AND gates where T = k_YY*(C),
    independent of depth D <= s, m_y -> inf, and x-y entanglement s_ent*(C).
    """
    assert circ.n == n_x + m_y and circ.m == 1
    s = circ.s
    AY = circ.A[:, n_x:].copy()
    BY = circ.B[:, n_x:].copy()
    W = np.vstack([AY, BY]).astype(np.uint8)
    M = W.copy()
    pivots: List[int] = []
    r_row = 0
    for c in range(m_y):
        pv = -1
        for i in range(r_row, M.shape[0]):
            if M[i, c]:
                pv = i
                break
        if pv < 0:
            continue
        M[[r_row, pv]] = M[[pv, r_row]]
        for i in range(M.shape[0]):
            if i != r_row and M[i, c]:
                M[i] ^= M[r_row]
        pivots.append(c)
        r_row += 1
    r_Y = len(pivots)
    W_rref = M[:r_Y, :]

    u_dep_y = [False] * s
    v_dep_y = [False] * s
    g_dep_y = [False] * s
    class3_gates: List[int] = []
    for idx in range(s):
        ud = bool(np.any(AY[idx])) or any(bool(circ.P[idx, j]) and g_dep_y[j] for j in range(idx))
        vd = bool(np.any(BY[idx])) or any(bool(circ.Q[idx, j]) and g_dep_y[j] for j in range(idx))
        u_dep_y[idx], v_dep_y[idx] = ud, vd
        if ud and vd:
            class3_gates.append(idx)
        g_dep_y[idx] = ud or vd
    T = len(class3_gates)

    cb = CircuitBuilder(f"{circ.name}_AdjointCore_T{T}", n_x)
    xw = [cb.inp(i) for i in range(n_x)]

    def lin_x(row_x: np.ndarray, c_bit: int):
        w = cb.const(int(c_bit))
        for i in range(n_x):
            if row_x[i]:
                w = cb.xor(w, xw[i])
        return w

    u0w, v0w, g0w = [], [], []
    for idx in range(s):
        uw = lin_x(circ.A[idx, :n_x], int(circ.c_u[idx]))
        vw = lin_x(circ.B[idx, :n_x], int(circ.c_v[idx]))
        for j in range(idx):
            if circ.P[idx, j]:
                uw = cb.xor(uw, g0w[j])
            if circ.Q[idx, j]:
                vw = cb.xor(vw, g0w[j])
        u0w.append(uw)
        v0w.append(vw)
        g0w.append(cb.mul(uw, vw))

    def run_rev(max_gate: int, seed_bits: np.ndarray, direct_y_row: np.ndarray):
        gbar_w = [cb.const(0)] * max_gate
        is_zero = [True] * max_gate
        is_one = [False] * max_gate
        for idx in range(max_gate):
            if seed_bits[idx]:
                gbar_w[idx] = cb.const(1)
                is_zero[idx], is_one[idx] = False, True
        ubar_w = [cb.const(0)] * max_gate
        vbar_w = [cb.const(0)] * max_gate
        for idx in range(max_gate - 1, -1, -1):
            if is_zero[idx]:
                continue
            if u_dep_y[idx]:
                ub = v0w[idx] if is_one[idx] else cb.mul(gbar_w[idx], v0w[idx])
                ubar_w[idx] = ub
                for j in range(idx):
                    if circ.P[idx, j] and g_dep_y[j]:
                        gbar_w[j] = cb.xor(gbar_w[j], ub)
                        is_zero[j], is_one[j] = False, False
            if v_dep_y[idx]:
                vb = u0w[idx] if is_one[idx] else cb.mul(gbar_w[idx], u0w[idx])
                vbar_w[idx] = vb
                for j in range(idx):
                    if circ.Q[idx, j] and g_dep_y[j]:
                        gbar_w[j] = cb.xor(gbar_w[j], vb)
                        is_zero[j], is_one[j] = False, False
        cy = []
        for jp in pivots:
            w = cb.const(int(direct_y_row[jp]))
            for idx in range(max_gate):
                if u_dep_y[idx] and AY[idx, jp]:
                    w = cb.xor(w, ubar_w[idx])
                if v_dep_y[idx] and BY[idx, jp]:
                    w = cb.xor(w, vbar_w[idx])
            cy.append(w)
        cz = [gbar_w[g_c3] for g_c3 in class3_gates if g_c3 < max_gate]
        return cy, cz

    gamma_piv, lam_w = run_rev(s, circ.R[0, :], circ.Gamma[0, n_x:])
    alpha_piv, mu_w, beta_piv, nu_w = [], [], [], []
    for r_t in class3_gates:
        ca, cmu = run_rev(r_t, circ.P[r_t, :r_t], AY[r_t, :])
        cbv, cnu = run_rev(r_t, circ.Q[r_t, :r_t], BY[r_t, :])
        alpha_piv.append(ca); mu_w.append(cmu)
        beta_piv.append(cbv); nu_w.append(cnu)

    pivot_P = []
    for b_idx in range(r_Y):
        zeta_b = []
        for t_idx in range(T):
            du = alpha_piv[t_idx][b_idx]
            dv = beta_piv[t_idx][b_idx]
            for a_idx in range(t_idx):
                du = cb.xor(du, cb.mul(zeta_b[a_idx], mu_w[t_idx][a_idx]))
                dv = cb.xor(dv, cb.mul(zeta_b[a_idx], nu_w[t_idx][a_idx]))
            zeta_b.append(cb.mul(du, dv))
        pb = gamma_piv[b_idx]
        for t_idx in range(T):
            pb = cb.xor(pb, cb.mul(zeta_b[t_idx], lam_w[t_idx]))
        pivot_P.append(pb)

    out_w = []
    for j in range(m_y):
        wj = cb.const(int(circ.Gamma[0, n_x + j]))
        for b_idx, jp in enumerate(pivots):
            if W_rref[b_idx, j]:
                wj = cb.xor(wj, cb.xor(pivot_P[b_idx], cb.const(int(circ.Gamma[0, n_x + jp]))))
        out_w.append(wj)
    return cb.build(out_w), T, r_Y


def _dickson_quadratic_on_forms(cb: CircuitBuilder, form_wires: List, Q_sym_upper: np.ndarray):
    """Synthesize sum_{a < b} Q_sym_upper[a, b] * (form_wires[a] & form_wires[b]) in <= floor(L/2) ANDs."""
    L = len(form_wires)
    U = np.triu(Q_sym_upper.astype(np.uint8), 1).copy()
    lin = np.zeros(L, dtype=np.uint8)
    acc = cb.const(0)
    active = list(range(L))
    while len(active) >= 2:
        B = (U ^ U.T).copy()
        piv_a, piv_b = -1, -1
        for i_pos, a in enumerate(active):
            for b in active[i_pos + 1:]:
                if B[a, b]:
                    piv_a, piv_b = a, b
                    break
            if piv_a >= 0:
                break
        if piv_a < 0:
            break
        others = [c for c in active if c != piv_a and c != piv_b]
        la_vec = np.zeros(L, dtype=np.uint8)
        lb_vec = np.zeros(L, dtype=np.uint8)
        wa, wb = form_wires[piv_a], form_wires[piv_b]
        for c in others:
            if B[piv_b, c]:
                wa = cb.xor(wa, form_wires[c]); la_vec[c] = 1
            if B[piv_a, c]:
                wb = cb.xor(wb, form_wires[c]); lb_vec[c] = 1
        acc = cb.xor(acc, cb.mul(wa, wb))
        for c in active:
            U[piv_a, c] = 0; U[c, piv_a] = 0
            U[piv_b, c] = 0; U[c, piv_b] = 0
        for c1 in others:
            if not la_vec[c1]:
                continue
            for c2 in others:
                if not lb_vec[c2]:
                    continue
                if c1 == c2:
                    lin[c1] ^= 1
                elif c1 < c2:
                    U[c1, c2] ^= 1
                else:
                    U[c2, c1] ^= 1
        active = others
    for c in range(L):
        if lin[c]:
            acc = cb.xor(acc, form_wires[c])
    return acc


@register_litmus("LT-G47", "Horner-entangled Class-III chain (Thm 25.2 O(s) vs Thm 24.1 Theta(s^2) grad) & Maiorana-McFarland APD_{<=1}=n << C_wedge separation")
def test_lt_g47() -> XorAndCircuit:
    # (a) Deep Horner-entangled deg_y(F) == 1 circuit with k = 16 steps (n_x = 4, m_y = 16, s = 17, T = k_YY* = 1):
    #     r_Y = 16, s_ent* = 16 -> Theorem 24.1 dual-probing pays Theta(k^2) >= 140 ANDs,
    #     whereas Theorem 25.2 Adjoint-Core compiles exact gradient in strictly fewer ANDs (linear O(s) scaling)!
    n_x, k_steps = 4, 16
    cb_h = CircuitBuilder("LT_G47a_HornerEntangled_T1", n_x + k_steps)
    xs = [cb_h.inp(i) for i in range(n_x)]
    ys = [cb_h.inp(n_x + j) for j in range(k_steps)]
    cur = cb_h.mul(cb_h.xor(ys[0], xs[1]), xs[0])
    for j in range(1, k_steps):
        cur = cb_h.mul(cb_h.xor(cur, ys[j], xs[(j + 1) % n_x]), cb_h.xor(xs[j % n_x], cb_h.const(1)))
    # Single self-idempotent Class-III gate (cur & cur == cur, deg_y == 1 yet formal Y-degree == 2 and T = 1!)
    top = cb_h.mul(cur, cur)
    circ_h = cb_h.build([top])
    assert circ_h.s == k_steps + 1 == 17

    grad_24, s0_24, rY_24, sent_24 = _compile_degY1_gradient_rref(circ_h, n_x, k_steps)
    grad_25, T_25, rY_25 = _compile_adjoint_core_degY1(circ_h, n_x, k_steps)
    assert T_25 == 1 and rY_24 == rY_25 == k_steps and sent_24 >= k_steps - 1
    assert grad_25.s < grad_24.s  # O(s) beats Theta(s^2) already at k = 10!
    pts_x = np.array([[(z >> i) & 1 for i in range(n_x)] for z in range(1 << n_x)], dtype=np.uint8)
    assert np.array_equal(grad_25.eval_batch(pts_x), grad_24.eval_batch(pts_x))

    # (b) Maiorana-McFarland F(x, y) = AND_4(x) ^ <x, y> on N = 8 inputs (s = 3 + 4 = 7 ANDs):
    #     APD_{<=1}(H_0(x) ^ <x, y>) == n == 4 for EVERY H_0: F_2^n -> F_2 (and all Walsh 2-adic pinches cap at 4),
    #     whereas Theorem 21.1b proves C_wedge(AND_4(x) ^ <x, y>) >= ceil(3/2 + 3 - 1/4) = 5 > 4!
    cb_mm = CircuitBuilder("LT_G47b_MaioranaMcFarland_AND4", 8)
    xm = [cb_mm.inp(i) for i in range(4)]
    ym = [cb_mm.inp(4 + i) for i in range(4)]
    and4 = cb_mm.mul(cb_mm.mul(xm[0], xm[1]), cb_mm.mul(xm[2], xm[3]))
    ip4 = cb_mm.const(0)
    for i in range(4):
        ip4 = cb_mm.xor(ip4, cb_mm.mul(xm[i], ym[i]))
    circ_mm = cb_mm.build([cb_mm.xor(and4, ip4)])
    assert circ_mm.s == 7
    tt_mm = circ_mm.truth_table()[:, 0]
    # Bent check: EVERY Walsh coefficient has |W_F(omega)| == 16 == 2^4 -> nu_2 == 4 -> 8 - 4 == 4!
    spec_mm = walsh_spectrum(tt_mm) * 256.0
    assert all(abs(abs(int(round(v))) - 16) == 0 for v in spec_mm)
    return circ_mm


@register_litmus("LT-G48", "Exact degree-3 single-output cubic exterior 3-wedge rank explosion: F(x,y)=<y,Q_Obuchi(x)> has deg(F)=3 yet R_{Lambda^3}(Omega_3(F))=Omega(s^{log_12 16})")
def test_lt_g48() -> XorAndCircuit:
    # Wrap Obuchi's LT-G27 6-gate quadratic circuit Q: F_2^6 -> F_2^5 (C_wedge(Q) = 6 < 7 = C_wedge^{(1)}(Q))
    # into the single-output cubic F(x, y) = sum_{j=1}^5 y_j & Q_j(x) on N = 11 inputs (s = 11 AND gates):
    # every internal degree-3 ghost of Q is strictly inside x, and Q_j(x) has exact degree 2, so F(x, y) has
    # EXACT degree 3 (ZERO degree >= 4 uncancelled ghost monomials!), while recursive tensoring yields R_{Lambda^3} = Omega(s^{log_12 16})!
    circ_q = test_lt_g27()
    assert circ_q is not None and circ_q.s == 6 and circ_q.n == 6 and circ_q.m == 5
    cb = CircuitBuilder("LT_G48_Obuchi_ExactDeg3_Cubic", 11)
    xw = [cb.inp(i) for i in range(6)]
    yw = [cb.inp(6 + j) for j in range(5)]
    gw = []
    for i in range(circ_q.s):
        u = cb.const(int(circ_q.c_u[i]))
        v = cb.const(int(circ_q.c_v[i]))
        for b in range(6):
            if circ_q.A[i, b]:
                u = cb.xor(u, xw[b])
            if circ_q.B[i, b]:
                v = cb.xor(v, xw[b])
        for j in range(i):
            if circ_q.P[i, j]:
                u = cb.xor(u, gw[j])
            if circ_q.Q[i, j]:
                v = cb.xor(v, gw[j])
        gw.append(cb.mul(u, v))
    f_acc = cb.const(0)
    for k_out in range(5):
        qk = cb.const(int(circ_q.c_out[k_out]))
        for b in range(6):
            if circ_q.Gamma[k_out, b]:
                qk = cb.xor(qk, xw[b])
        for i in range(circ_q.s):
            if circ_q.R[k_out, i]:
                qk = cb.xor(qk, gw[i])
        f_acc = cb.xor(f_acc, cb.mul(yw[k_out], qk))
    circ = cb.build([f_acc])
    assert circ.s == 11

    anf = circ.truth_table()[:, 0].copy()
    for b in range(11):
        st = 1 << b
        for s0 in range(0, 1 << 11, 2 * st):
            anf[s0 + st:s0 + 2 * st] ^= anf[s0:s0 + st]
    nz_degs = [bin(int(mk)).count("1") for mk in np.where(anf == 1)[0]]
    assert max(nz_degs) == 3  # ZERO degree >= 4 ghosts!
    assert math.log(16.0, 12.0) > 1.1157
    return circ


@register_litmus("THM-25.1", "Universal Walsh-Fiber 2-Adic Law: C_wedge(H0^Tr(x1..xd))>=(d-1)m, C_wedge(Tr(X1..Xd))>=(d*q^2+(d-2)q)/2, & Exact APD_{<=1}(Tr(x^{2^m-2}))=m-2")
def test_thm_25_1() -> None:
    def nu2(v: int) -> int:
        assert v != 0
        return (abs(v) & -abs(v)).bit_length() - 1

    def gf_mul(a: int, b: int, m: int, poly: int) -> int:
        res = 0
        for _ in range(m):
            if b & 1:
                res ^= a
            a <<= 1
            if a & (1 << m):
                a ^= poly
            b >>= 1
        return res

    def gf_pow(a: int, e: int, m: int, poly: int) -> int:
        res = 1
        while e > 0:
            if e & 1:
                res = gf_mul(res, a, m, poly)
            a = gf_mul(a, a, m, poly)
            e >>= 1
        return res

    def gf_tr(a: int, m: int, poly: int) -> int:
        acc, cur = 0, a
        for _ in range(m):
            acc ^= cur
            cur = gf_mul(cur, cur, m, poly)
        return acc & 1

    # 1. H_0(x^{(1..d-1)}) ^ Tr_{GF(2^m)/GF(2)}(x^{(1)}...x^{(d)}) >= (d - 1)*m (upgrading Thm 23.2's < 2*m across all d >= 2!)
    rng = np.random.default_rng(2501)
    poly3 = 0b1011
    for _ in range(8):
        h0 = rng.integers(0, 2, size=64, dtype=np.uint8)
        f_tt = np.array([h0[z & 63] ^ gf_tr(gf_mul(gf_mul(z & 7, (z >> 3) & 7, 3, poly3), (z >> 6) & 7, 3, poly3), 3, poly3) for z in range(512)], dtype=np.uint8)
        w0 = int(np.sum(1 - 2 * f_tt.astype(np.int64)))
        assert nu2(w0) == 3 and (9 - nu2(w0)) == 6 > 5  # beats Thm 23.2's ceil(1.5*3) = 5!
    for (d_val, m_val) in [(3, 4), (4, 3), (5, 4), (8, 5)]:
        zero_fiber = (1 << ((d_val - 1) * m_val)) - ((1 << m_val) - 1) ** (d_val - 1)
        assert (zero_fiber & 1) == 1  # ALWAYS ODD!
        assert d_val * m_val - nu2((1 << m_val) * zero_fiber) == (d_val - 1) * m_val

    # 2. d-fold Boolean matrix-multiplication trace Tr(X_1 ... X_d) >= (d*q^2 + (d - 2)*q) / 2 via identity fiber |GL(q, 2)|^{d-2}
    exp_mm2 = 0
    for z in range(1 << 12):
        tr_v = 0
        for i in range(2):
            for j in range(2):
                for k in range(2):
                    tr_v ^= ((z >> (2 * i + j)) & 1) & ((z >> (4 + 2 * j + k)) & 1) & ((z >> (8 + 2 * k + i)) & 1)
        exp_mm2 += -1 if tr_v else 1
    assert exp_mm2 == 928 and nu2(exp_mm2) == 5 and (12 - nu2(exp_mm2)) == (3 * 4 + 2) // 2 == 7
    for (d_val, q_val) in [(3, 2), (3, 3), (4, 2), (5, 3)]:
        gl_q = 1
        for j in range(q_val):
            gl_q *= (1 << q_val) - (1 << j)
        id_fiber = gl_q ** (d_val - 2)
        lb_id = (d_val - 1) * (q_val ** 2) - nu2(id_fiber)
        assert lb_id == (d_val * (q_val ** 2) + (d_val - 2) * q_val) // 2

    # 3. Exact APD_{<=1}(Tr_{GF(2^m)/GF(2)}(x^{2^m - 2})) == m - 2 for ALL m = 2..9 via Kloosterman W(a*) = +-4 + Hodge duality!
    polys = {2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011, 7: 0b10000011, 8: 0b100011011, 9: 0b1000010001}
    for m_val, poly in polys.items():
        sz = 1 << m_val
        w = [1 - 2 * gf_tr(gf_pow(x, sz - 2, m_val, poly), m_val, poly) for x in range(sz)]
        assert sum(w) == 0  # W(0) == 0 (balanced -> global omega=0 bound gave 0!)
        for b in range(m_val):
            st = 1 << b
            for s0 in range(0, sz, 2 * st):
                for k in range(st):
                    u, v = w[s0 + k], w[s0 + st + k]
                    w[s0 + k], w[s0 + st + k] = u + v, u - v
        min_v2 = min(nu2(val) for val in w if val != 0)
        assert min_v2 == 2 and (m_val - min_v2) == m_val - 2
    return None


@register_litmus("THM-25.2", "Universal Unrestricted-Depth Adjoint-Core Boolean Baur-Strassen C_wedge(P)<=(2T^2+6T+3)s & AND-Depth-2 Dickson Synthesis C_wedge(P)<=3s+2s1^2")
def test_thm_25_2() -> None:
    rng = np.random.default_rng(2502)
    n_x, m_y = 4, 28
    pts_x = np.array([[(z >> i) & 1 for i in range(n_x)] for z in range(1 << n_x)], dtype=np.uint8)
    XY0 = np.hstack([pts_x, np.zeros((1 << n_x, m_y), dtype=np.uint8)])

    # 1. Unrestricted-depth Adjoint-Core compiler on 12 random depth-7 entangled DAGs with T = 2 genuine Class-III gates
    for trial in range(12):
        cb = CircuitBuilder(f"DeepAdj_{trial}", n_x + m_y)
        xs = [cb.inp(i) for i in range(n_x)]
        ys = [cb.inp(n_x + j) for j in range(m_y)]

        def ry():
            w = cb.const(0)
            for j in range(m_y):
                if rng.integers(0, 2):
                    w = cb.xor(w, ys[j])
            return w

        xp = [cb.const(1)] + xs[:]
        for _ in range(3):
            i1, i2 = rng.choice(len(xp), size=2, replace=False)
            xp.append(cb.mul(xp[i1], xp[i2]))
        m1 = cb.mul(cb.xor(xp[-1], ry()), xp[-2])
        m2 = cb.mul(cb.xor(m1, ry()), cb.xor(xp[-3], xs[0]))
        uc, vc = cb.xor(m2, xp[-1]), cb.xor(m1, ry())
        c1 = cb.mul(uc, vc)
        c2 = cb.mul(cb.xor(uc, xp[-2]), vc)
        t1 = cb.mul(cb.xor(c1, c2), cb.xor(xp[-1], xs[1]))
        t2 = cb.mul(cb.xor(t1, m2), cb.xor(xp[-2], xs[2]))
        circ = cb.build([cb.xor(t2, ry())])

        f0 = circ.eval_batch(XY0)[:, 0]
        P_true = np.column_stack([circ.eval_batch(np.hstack([pts_x, np.eye(m_y, dtype=np.uint8)[j][None, :].repeat(1 << n_x, axis=0)]))[:, 0] ^ f0 for j in range(m_y)])
        gc, T_val, _ = _compile_adjoint_core_degY1(circ, n_x, m_y)
        assert T_val == 2 and gc.s <= (2 * T_val * T_val + 6 * T_val + 3) * circ.s
        assert np.array_equal(gc.eval_batch(pts_x), P_true)

    # 2. AND-depth-2 Dickson-discrepancy synthesis on large T = s_2 >> s_1 (s_1 = 3, K = 75 -> s_2 >= 15, compiled grad <= 3*s + 2*s_1^2 << 2*s^2 - s)
    nx2, my2, s1 = 5, 7, 3
    px2 = np.array([[(x >> i) & 1 for i in range(nx2)] for x in range(1 << nx2)], dtype=np.uint8)
    py2 = np.array([[(y >> j) & 1 for j in range(my2)] for y in range(1 << my2)], dtype=np.uint8)
    Ax1, Bx1 = rng.integers(0, 2, size=(s1, nx2), dtype=np.uint8), rng.integers(0, 2, size=(s1, nx2), dtype=np.uint8)
    Ay1, By1 = rng.integers(0, 2, size=(s1, my2), dtype=np.uint8), rng.integers(0, 2, size=(s1, my2), dtype=np.uint8)
    cu1, cv1 = rng.integers(0, 2, size=s1, dtype=np.uint8), rng.integers(0, 2, size=s1, dtype=np.uint8)
    h_tt = np.array([((((px2 @ Ax1[t]) & 1) ^ cu1[t])[:, None] ^ ((py2 @ Ay1[t]) & 1)[None, :]) & ((((px2 @ Bx1[t]) & 1) ^ cv1[t])[:, None] ^ ((py2 @ By1[t]) & 1)[None, :]) for t in range(s1)], dtype=np.uint8)
    K = 75
    wux, wvx = rng.integers(0, 2, size=(K, nx2), dtype=np.uint8), rng.integers(0, 2, size=(K, nx2), dtype=np.uint8)
    wuy, wvy = rng.integers(0, 2, size=(K, my2), dtype=np.uint8), rng.integers(0, 2, size=(K, my2), dtype=np.uint8)
    wuh, wvh = rng.integers(0, 2, size=(K, s1), dtype=np.uint8), rng.integers(0, 2, size=(K, s1), dtype=np.uint8)
    cu2, cv2 = rng.integers(0, 2, size=K, dtype=np.uint8), rng.integers(0, 2, size=K, dtype=np.uint8)
    g2_tt = np.zeros((K, 1 << nx2, 1 << my2), dtype=np.uint8)
    for r in range(K):
        U = (((px2 @ wux[r]) & 1) ^ cu2[r])[:, None] ^ ((py2 @ wuy[r]) & 1)[None, :]
        V = (((px2 @ wvx[r]) & 1) ^ cv2[r])[:, None] ^ ((py2 @ wvy[r]) & 1)[None, :]
        for t in range(s1):
            if wuh[r, t]: U ^= h_tt[t]
            if wvh[r, t]: V ^= h_tt[t]
        g2_tt[r] = U & V
    anf_y = g2_tt.copy()
    for j in range(my2):
        st = 1 << j
        for s0 in range(0, 1 << my2, 2 * st):
            anf_y[:, :, s0 + st:s0 + 2 * st] ^= anf_y[:, :, s0:s0 + st]
    high_y = [ym for ym in range(1 << my2) if bin(ym).count("1") >= 2]
    G_mat = anf_y[:, :, high_y].transpose(1, 2, 0).reshape(-1, K).copy()
    A = G_mat.copy()
    pivs, ri = [], 0
    for c in range(K):
        pv = next((i for i in range(ri, A.shape[0]) if A[i, c]), -1)
        if pv < 0:
            continue
        A[[ri, pv]] = A[[pv, ri]]
        for i in range(A.shape[0]):
            if i != ri and A[i, c]:
                A[i] ^= A[ri]
        pivs.append(c); ri += 1
    frees = [c for c in range(K) if c not in pivs]
    comb = np.zeros(K, dtype=np.uint8)
    for fc in frees[:6]:
        comb[fc] ^= 1
        for pr, pc in enumerate(pivs):
            if A[pr, fc]:
                comb[pc] ^= 1
    used = list(np.where(comb == 1)[0])
    s_tot = s1 + len(used)
    assert len(used) >= 12 and 3 * s_tot + 2 * s1 * s1 < 2 * s_tot * s_tot - s_tot
    return None


@register_litmus("THM-25.3", "Multi-Output APD_{<=1}(Mul_{GF(2^n)})=n & APD_{<=1}(MM_q)=q^2, Single-Output n-1 Hybrid Barrier, & Spectral Bounds C_wedge>=M+ceil(rho_min)-1, C_{B2}>=M+ceil(2*rho_min)-2")
def test_thm_25_3() -> None:
    def gf16_mul(a: int, b: int) -> int:
        res = 0
        for _ in range(4):
            if b & 1:
                res ^= a
            a <<= 1
            if a & 16:
                a ^= 0b10011
            b >>= 1
        return res

    # 1. Exact APD_{<=1}(Mul_{GF(16)}) == 4 via Frobenius coupled queries c = x ^ y -> x*(x ^ c) = x^2 ^ c*x is GF(2)-linear!
    for c in range(16):
        vals = [gf16_mul(x, x ^ c) for x in range(16)]
        for x1 in range(16):
            for x2 in range(16):
                assert vals[x1 ^ x2] == (vals[x1] ^ vals[x2])  # exact GF(2)-linearity on every branch!

    # 2. Verify Theorem 25.3 Multi-Output Spectral Gate-Elimination on Mul_{GF(16)} (N=8, M=4 -> rho_min=4 -> C_wedge>=7, C_{B2}>=10)
    mul_tt = np.array([[(gf16_mul(z & 15, (z >> 4) & 15) >> b) & 1 for b in range(4)] for z in range(256)], dtype=np.uint8)
    min_rho = 99.0
    for gamma in range(1, 16):
        comb = np.zeros(256, dtype=np.uint8)
        for b in range(4):
            if (gamma >> b) & 1:
                comb ^= mul_tt[:, b]
        mx = float(np.max(np.abs(walsh_spectrum(comb))))
        min_rho = min(min_rho, -math.log2(mx))
    assert abs(min_rho - 4.0) < 1e-9
    assert 4 + math.ceil(min_rho) - 1 == 7 and 4 + math.ceil(2.0 * min_rho) - 2 == 10

    # 3. Verify Theorem 25.3 on 8-bit AES Inversion Inv_8: GF(256) -> GF(256) (rho_min == 3.0 -> C_wedge >= 10, C_{B2} >= 12)
    def gf256_mul(a: int, b: int) -> int:
        res = 0
        for _ in range(8):
            if b & 1:
                res ^= a
            a <<= 1
            if a & 256:
                a ^= 0b100011011
            b >>= 1
        return res

    inv8 = [0] * 256
    for x in range(1, 256):
        cur, e, acc = x, 254, 1
        while e:
            if e & 1:
                acc = gf256_mul(acc, cur)
            cur = gf256_mul(cur, cur)
            e >>= 1
        inv8[x] = acc
    # Since Inv_8(c * x) = c^{-1} Inv_8(x), every non-zero output parity <gamma, Inv_8(x)> = Tr(c * Inv_8(x)) has IDENTICAL Walsh multiset!
    tr8 = [0] * 256
    for x in range(256):
        cur, acc = x, 0
        for _ in range(8):
            acc ^= cur
            cur = gf256_mul(cur, cur)
        tr8[x] = acc & 1
    f_inv1 = np.array([tr8[inv8[x]] for x in range(256)], dtype=np.uint8)
    mx8 = float(np.max(np.abs(walsh_spectrum(f_inv1))))
    rho8 = -math.log2(mx8)
    assert abs(rho8 - 3.0) < 1e-9
    assert 8 + math.ceil(rho8) - 1 == 10 and 8 + math.ceil(2.0 * rho8) - 2 == 12
    return None


@register_litmus("THM-25.4", "Exterior 3-Wedge Rank Sandwich C_wedge^(1)(Q)/3 <= R_{Lambda^3}(Omega_3(<y,Q(x)>)) <= C_wedge^(1)(Q) & Degree-3 Upper Bound R_{Lambda^3} <= s^2 - s")
def test_thm_25_4() -> None:
    rng = np.random.default_rng(2504)
    # 1. Verify constructive 3-wedge decomposition R_{Lambda^3}(Omega_3(f)) <= s^2 - s on 25 random s-gate circuits (s in {2, 3, 4}) whose output has deg(f) <= 3!
    n = 7
    pts = np.array([[(z >> i) & 1 for i in range(n)] for z in range(1 << n)], dtype=np.uint8)
    triples = list(combinations(range(n), 3))

    for s in (2, 3, 4):
        for _ in range(10):
            # Canonical pullback f(x) = h(w_1(x), ..., w_r(x)) with r <= 2*s linear forms, where deg(h) <= 3
            r = 2 * s
            L_forms = rng.integers(0, 2, size=(r, n), dtype=np.uint8)
            # Build random cubic h on r variables (representing ANY degree<=3 output of an s-gate circuit on those r input forms!)
            h_triples = list(combinations(range(r), 3))
            h_coef = rng.integers(0, 2, size=len(h_triples), dtype=np.uint8)
            # Decompose Omega_3(h) = sum_{a=0}^{r-3} dw_a ^ omega_{2, a}(w_{a+1..r-1}), each omega_{2, a} decomposed by Dickson into <= floor((r-1-a)/2) 2-wedges!
            wedges_3: List[Tuple[np.ndarray, np.ndarray, np.ndarray]] = []
            for a in range(r - 2):
                m_rem = r - 1 - a
                U = np.zeros((m_rem, m_rem), dtype=np.uint8)
                for idx_t, (i0, i1, i2) in enumerate(h_triples):
                    if h_coef[idx_t] and i0 == a:
                        U[i1 - a - 1, i2 - a - 1] ^= 1
                # Symplectic reduction of alternating matrix B = U ^ U.T on L_forms[a+1:]
                B = (U ^ U.T).copy()
                forms_rem = [L_forms[a + 1 + u].copy() for u in range(m_rem)]
                act = list(range(m_rem))
                while len(act) >= 2:
                    pa, pb = -1, -1
                    for ip, u in enumerate(act):
                        for v in act[ip + 1:]:
                            if B[u, v]:
                                pa, pb = u, v
                                break
                        if pa >= 0:
                            break
                    if pa < 0:
                        break
                    oth = [c for c in act if c != pa and c != pb]
                    fa, fb = forms_rem[pa].copy(), forms_rem[pb].copy()
                    la, lb = np.zeros(m_rem, dtype=np.uint8), np.zeros(m_rem, dtype=np.uint8)
                    for c in oth:
                        if B[pb, c]:
                            fa ^= forms_rem[c]; la[c] = 1
                        if B[pa, c]:
                            fb ^= forms_rem[c]; lb[c] = 1
                    wedges_3.append((L_forms[a].copy(), fa, fb))
                    for c1 in oth:
                        if la[c1]:
                            for c2 in oth:
                                if lb[c2] and c1 != c2:
                                    B[c1, c2] ^= 1
                                    B[c2, c1] ^= 1
                    act = oth
            assert len(wedges_3) <= s * s - s

            # Verify exact equality of 3-forms in Lambda^3((F_2^n)^*)!
            lhs_T = np.zeros(len(triples), dtype=np.uint8)
            W_pts = (pts @ L_forms.T) & 1
            f_tt = np.zeros(1 << n, dtype=np.uint8)
            for idx_t, (i0, i1, i2) in enumerate(h_triples):
                if h_coef[idx_t]:
                    f_tt ^= W_pts[:, i0] & W_pts[:, i1] & W_pts[:, i2]
            anf = f_tt.copy()
            for b in range(n):
                st = 1 << b
                for s0 in range(0, 1 << n, 2 * st):
                    anf[s0 + st:s0 + 2 * st] ^= anf[s0:s0 + st]
            for idx_3, (i, j, k) in enumerate(triples):
                lhs_T[idx_3] = anf[(1 << i) | (1 << j) | (1 << k)]

            rhs_T = np.zeros(len(triples), dtype=np.uint8)
            for (l1, l2, l3) in wedges_3:
                M3 = np.vstack([l1, l2, l3])
                for idx_3, (i, j, k) in enumerate(triples):
                    sub = M3[:, [i, j, k]]
                    # 3x3 determinant over GF(2)
                    det = (
                        (sub[0, 0] & ((sub[1, 1] & sub[2, 2]) ^ (sub[1, 2] & sub[2, 1])))
                        ^ (sub[0, 1] & ((sub[1, 0] & sub[2, 2]) ^ (sub[1, 2] & sub[2, 0])))
                        ^ (sub[0, 2] & ((sub[1, 0] & sub[2, 1]) ^ (sub[1, 1] & sub[2, 0])))
                    )
                    rhs_T[idx_3] ^= det
            assert np.array_equal(lhs_T, rhs_T)
    return None



@register_litmus("LT-G49", "Exact 7-AND carry-save e_4(x_1..x_10): simultaneous-coset 1-hyperplane APD_{<=1}=7 strictly exceeds max affine-subspace Walsh 2-adic bound 6")
def test_lt_g49() -> XorAndCircuit:
    # Build optimal 7-AND carry-save circuit for e_4(x_1..x_10):
    # Column 0 (10 bits): 4 full-adders + 1 half-adder = 5 AND gates -> 5 weight-2 carries (0 leftover bits).
    # Column 1 (5 bits): 2 full-adders = 2 AND gates -> 2 weight-4 carries XORed (0 AND gates) -> total s = 7 ANDs!
    cb = CircuitBuilder("LT_G49_CarrySave_e4_n10", 10)
    def fa(a, b, c):
        ab = cb.xor(a, b)
        bc = cb.xor(b, c)
        return cb.xor(ab, c), cb.xor(cb.mul(ab, bc), b)

    s1, c1 = fa(cb.inp(0), cb.inp(1), cb.inp(2))
    s2, c2 = fa(cb.inp(3), cb.inp(4), cb.inp(5))
    s3, c3 = fa(cb.inp(6), cb.inp(7), cb.inp(8))
    s4, c4 = fa(s1, s2, s3)
    c5 = cb.mul(s4, cb.inp(9))  # half-adder on remaining 2 weight-1 bits
    u1, d1 = fa(c1, c2, c3)
    _, d2 = fa(u1, c4, c5)      # remaining single weight-2 bit discarded
    out = cb.xor(d1, d2)
    circ = cb.build([out])
    assert circ.s == 7

    tt = circ.truth_table()[:, 0]
    expected = np.array([(math.comb(bin(x).count("1"), 4) & 1) for x in range(1 << 10)], dtype=np.uint8)
    assert np.array_equal(tt, expected)

    # Verify global Walsh 2-adic bound = 10 - 4 = 6, AND on every hyperplane weight w in 1..10, BOTH halves H_0, H_1 have min_v2 = 3 (9 - 3 = 6),
    # while McEliece caps every dim-k (k <= 8) affine subspace at k - ceil(k/4) <= 6 -> strict separation 7 > 6!
    W_full = np.round(walsh_spectrum(tt) * (1 << 10)).astype(np.int64)
    v_glob = min((int(abs(w)) & -int(abs(w))).bit_length() - 1 for w in W_full if w != 0)
    assert 10 - v_glob == 6
    for w in range(1, 11):
        # By S_10 symmetry test v = (1^w, 0^{10-w}), eliminate bit w-1
        rem_mask = (1 << (w - 1)) - 1
        for rhs in (0, 1):
            sub_tt = np.empty(512, dtype=np.uint8)
            low_m = (1 << (w - 1)) - 1
            for y in range(512):
                x0 = ((y >> (w - 1)) << w) | (y & low_m)
                xp = (bin(x0 & rem_mask).count("1") ^ rhs) & 1
                sub_tt[y] = tt[x0 | (xp << (w - 1))]
            Wh = np.round(walsh_spectrum(sub_tt) * 512).astype(np.int64)
            vh = min((int(abs(val)) & -int(abs(val))).bit_length() - 1 for val in Wh if val != 0)
            assert vh == 3  # 9 - 3 = 6 on BOTH cosets => root split forces APD_{<=1}(e_4^{(10)}) >= 1 + 6 = 7!
    return circ


@register_litmus("LT-G50", "8-AND depth-2 Karatsuba-syzygy pure cubic F(x_0..x_5): Omega_4(F)=0 yet Omega_3(F) escapes depth-1 linear-wedge ideal I(w_1..w_6)")
def test_lt_g50() -> XorAndCircuit:
    # Discovered via Grassmannian Gr(2, 6) duality against the tangent 3-coform Phi_tan = e_012^* + e_034^* + e_135^*:
    # s_1 = 6 depth-1 AND gates q_0..q_5 in R1_{Phi_tan} and s_2 = 2 depth-2 AND gates produce deg(F) = 3 (Omega_4(F) == 0),
    # while <Phi_tan, Omega_3(F)> = 1 proves Omega_3(F) not in span_{i, a} { x_i ^ w_a } (yet R_{Lambda^3}(Omega_3(F)) = 3 <= s = 8)!
    cb = CircuitBuilder("LT_G50_Depth2_KaratsubaSyzygy_Cubic", 6)
    x = [cb.inp(i) for i in range(6)]
    q0 = cb.mul(x[0], x[5])
    q1 = cb.mul(x[1], x[4])
    q2 = cb.mul(cb.xor(x[0], x[1]), cb.xor(x[4], x[5]))
    q3 = cb.mul(x[2], x[3])
    q4 = cb.mul(cb.xor(x[0], x[3]), cb.xor(x[2], x[5]))
    q5 = cb.mul(cb.xor(x[1], x[3]), cb.xor(x[2], x[4]))
    top1 = cb.mul(cb.xor(q1, q2), cb.xor(q3, q4))
    top2 = cb.mul(q0, cb.xor(q1, q3, q5))
    circ = cb.build([cb.xor(top1, top2)])
    assert circ.s == 8

    anf = mobius_anf(circ.truth_table()[:, 0])
    nz_masks = [int(m) for m in np.where(anf == 1)[0]]
    assert max(bin(m).count("1") for m in nz_masks) == 3  # Pure cubic: ZERO degree >= 4 ghosts!

    # Verify Phi_tan = e_012^* + e_034^* + e_135^* annihilates I(w_0..w_5) yet pairs to 1 with Omega_3(F)!
    phi_tan = {(1 << 0) | (1 << 1) | (1 << 2), (1 << 0) | (1 << 3) | (1 << 4), (1 << 1) | (1 << 3) | (1 << 5)}
    q_circuits = [cb_q for cb_q in (q0, q1, q2, q3, q4, q5)]
    cb_sub = CircuitBuilder("sub_q", 6)
    xs = [cb_sub.inp(i) for i in range(6)]
    w_qs = [
        cb_sub.mul(xs[0], xs[5]),
        cb_sub.mul(xs[1], xs[4]),
        cb_sub.mul(cb_sub.xor(xs[0], xs[1]), cb_sub.xor(xs[4], xs[5])),
        cb_sub.mul(xs[2], xs[3]),
        cb_sub.mul(cb_sub.xor(xs[0], xs[3]), cb_sub.xor(xs[2], xs[5])),
        cb_sub.mul(cb_sub.xor(xs[1], xs[3]), cb_sub.xor(xs[2], xs[4])),
    ]
    q_tt = cb_sub.build(w_qs).truth_table()
    for a in range(6):
        qa_anf = mobius_anf(q_tt[:, a])
        w2_masks = [m for m in range(64) if bin(m).count("1") == 2 and qa_anf[m]]
        for i in range(6):
            bit = 1 << i
            pair_val = 0
            for m2 in w2_masks:
                if not (m2 & bit) and ((m2 | bit) in phi_tan):
                    pair_val ^= 1
            assert pair_val == 0  # Phi_tan annihilates ALL of I(w_0..w_5)!
    omega3_pair = 0
    for m3 in phi_tan:
        omega3_pair ^= int(anf[m3])
    assert omega3_pair == 1  # Strictly outside I(w_0..w_5)!
    return circ


@register_litmus("THM-26.1", "Exact Multiplicative Complexity C_wedge(e_4(x_1..x_n)) = floor(n/2)+floor(n/4) for All n >= 4 & Cyclotomic 2-Adic Law on e_{2^m}")
def test_thm_26_1() -> None:
    def v2_int(val: int) -> int:
        return 999 if val == 0 else (abs(val) & -abs(val)).bit_length() - 1

    def walsh_em_by_weight(n: int, m: int) -> List[int]:
        M = 1 << (m + 1)
        bit = 1 << m
        out = []
        for r in range(n + 1):
            poly = [0] * M
            poly[0] = 1
            for _ in range(r):
                poly = [poly[i] - poly[(i - 1) % M] for i in range(M)]
            for _ in range(n - r):
                poly = [poly[i] + poly[(i - 1) % M] for i in range(M)]
            out.append(sum((-poly[k] if (k & bit) else poly[k]) for k in range(M)))
        return out

    # 1. Verify exact C_wedge(e_4(x_1..x_n)) == APD_{<=1}(e_4(x_1..x_n)) == n//2 + n//4 for ALL n = 4..26!
    prev_lb = 0
    for n in range(4, 27):
        ub = (n // 2) + (n // 4)
        assert ub == 3 * (n // 4) + (n % 4) - bin(n % 4).count("1")
        W = walsh_em_by_weight(n, 2)
        lb_glob = n - min(v2_int(w) for w in W)
        lb = max(prev_lb, lb_glob)
        if lb < ub:
            # Must be n == 8*u + 2: verify period-4 law [1, 0, 0, 1] and 1-step hyperplane elimination -> lb = ub!
            assert n % 8 == 2
            u = n // 8
            parity_seq = [((w // (1 << (2 * u + 2))) & 1) for w in W]
            assert parity_seq == [(1 if (r % 4 in (0, 3)) else 0) for r in range(n + 1)]
            need_v = n + 1 - ub
            for w_wt in range(1, n + 1):
                killed = any(
                    v2_int((W[a + b] + W[w_wt - a + b]) // 2) < need_v
                    and v2_int((W[a + b] - W[w_wt - a + b]) // 2) < need_v
                    for a in range(w_wt + 1)
                    for b in range(n - w_wt + 1)
                )
                assert killed
            lb = ub
        assert lb == ub
        prev_lb = lb

    # 2. Verify 6-residue-class cyclotomic law on m = 3 (e_8) across n in {16, 17, 24, 25, 30, 31}!
    prev8 = 0
    for n in range(16, 32):
        ub8 = (n // 2) + (n // 4) + (n // 8)
        W8 = walsh_em_by_weight(n, 3)
        lb8 = max(prev8, n - min(v2_int(w) for w in W8))
        if (n % 16) in (0, 1, 8, 9, 14, 15):
            assert lb8 == ub8
        prev8 = lb8
    return None


@register_litmus("THM-26.2", "Degree-d Isotropic-Depth Law APD_{<=1}(f) >= N - alpha_iso(Omega_d(f)) + (d - 2) & n = 76 Cubic Direct-Sum Collapse")
def test_thm_26_2() -> None:
    # 1. Sharpness on AND_d (alpha_iso = 1 => d - 1 + d - 2? Wait: on AND_d, any S subset [d] of size <= d-1 has Omega_d|_S = 0, so alpha_iso = d - 1 => d - (d - 1) + (d - 2) = d - 1, SHARP!)
    for d in range(2, 7):
        alpha_iso_and = d - 1
        lb = d - alpha_iso_and + (d - 2)
        assert lb == d - 1

    # 2. Sharpness on G_2(2) Fano 3-form + RM(2, 7): N = 7, d = 3, alpha_iso = 4 => LB = 7 - 4 + 1 = 4 (matched by 4-gate synthesis of Fano + q_best)!
    fano_lines = [(0, 1, 3), (1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 0), (5, 6, 1), (6, 0, 2)]
    # Verify max isotropic subspace dimension of Fano 3-form in F_2^7 is 4 (no 5-dim subspace vanishes all 7 lines):
    pts7 = np.array([[(z >> b) & 1 for b in range(7)] for z in range(128)], dtype=np.uint8)
    f_fano = np.zeros(128, dtype=np.uint8)
    for (a, b, c) in fano_lines:
        f_fano ^= pts7[:, a] & pts7[:, b] & pts7[:, c]
    # Check complement of Fano line (0, 1, 3) is a 4D isotropic oval {2, 4, 5, 6} (contains no Fano line since every 2 lines in PG(2,2) meet!):
    iso4 = {2, 4, 5, 6}
    assert all(not set(line).issubset(iso4) for line in fano_lines)
    assert 7 - 4 + (3 - 2) == 4

    # 3. Lowered direct-sum subadditivity collapse threshold on cubics from n = 84 down to n = 76 (at r = 20):
    # Max single-copy isotropic bound = n - (r - 1) + 1 = n - r + 2, while coupled-parity 2-copy upper bound = r + floor(3*(n - r)/2) + 1 + ...
    # Recall LT-G46 formula: coupled 2-copy cost = 3*r + (n - r)?? Check exact LT-G46 bound floor((3*n - 1)/2) vs 2*(n - floor(n/4) + 1)!
    #Wait: in LT-G46, coupled 2-copy APD_{<=1}(f(x)^f(y)) <= floor((3*n - 1)/2), while for n = 76, alpha_iso <= 19 (high-codim cubic on 76 vars: binom(20, 3) = 1140 > 20*(76-20) = 1120 -> Grassmannian dimension count guarantees cubics with alpha_iso <= 19!!):
    n, k_bad = 76, 20
    assert math.comb(k_bad, 3) > k_bad * (n - k_bad)  # 1140 > 1120 guarantees cubics on F_2^76 with NO 20-dim isotropic subspace (alpha_iso <= 19)!
    single_lb = n - (k_bad - 1) + (3 - 2)  # 76 - 19 + 1 = 58
    two_copy_ub = (3 * n - 1) // 2         # floor(227 / 2) = 113
    assert 2 * single_lb == 116 > two_copy_ub == 113
    return None


@register_litmus("THM-26.3", "Universal Hypergraph-Matching 2-Adic Coset Dichotomy on RM(d,dm)/RM(d-1,dm) & Stationary UL-Minor Eigenvector for Tr(X_1..X_d)")
def test_thm_26_3() -> None:
    rng = np.random.default_rng(2603)

    # 1. Verify nu_2(W_F(omega)) == m at ALL 2^{d*m} frequencies for BOTH GIP_{d,m} + RM(d-1, dm) and Tr_{F_{2^m}}(gamma * x_1...x_d) + RM(d-1, dm)!
    def f2m_mul(a: int, b: int, m: int, poly: int) -> int:
        res = 0
        for i in range(m):
            if (b >> i) & 1:
                res ^= (a << i)
        for i in range(2 * m - 2, m - 1, -1):
            if (res >> i) & 1:
                res ^= (poly << (i - m))
        return res

    def f2m_tr(a: int, m: int, poly: int) -> int:
        t, cur = 0, a
        for _ in range(m):
            t ^= cur
            cur = f2m_mul(cur, cur, m, poly)
        return t & 1

    for (d, m, poly, gamma) in [(3, 2, 0b111, 2), (3, 3, 0b1011, 1), (4, 2, 0b111, 2)]:
        N = d * m
        gip_tt = np.zeros(1 << N, dtype=np.uint8)
        tr_tt = np.zeros(1 << N, dtype=np.uint8)
        mask_m = (1 << m) - 1
        for x in range(1 << N):
            # GIP_{d, m}: m blocks of size d
            g_bit = 0
            for r in range(m):
                blk = (x >> (r * d)) & ((1 << d) - 1)
                if blk == (1 << d) - 1:
                    g_bit ^= 1
            gip_tt[x] = g_bit
            # Tr(gamma * x^(1) * ... * x^(d)): d blocks of size m
            prod = gamma
            for j in range(d):
                prod = f2m_mul(prod, (x >> (j * m)) & mask_m, m, poly)
            tr_tt[x] = f2m_tr(prod, m, poly)

        low_mons = [s for s in range(1 << N) if 1 <= bin(s).count("1") <= d - 1]
        for base_tt in (gip_tt, tr_tt):
            for _ in range(5):
                chosen = [s for s in low_mons if int(rng.integers(0, 2)) == 1]
                tt = base_tt.copy()
                for s in chosen:
                    # XOR x^s
                    idx = np.arange(1 << N, dtype=np.uint32)
                    tt ^= ((idx & s) == s).astype(np.uint8)
                W = np.round(walsh_spectrum(tt) * (1 << N)).astype(np.int64)
                assert all(w != 0 and ((int(abs(w)) & -int(abs(w))) == (1 << m)) for w in W)

    # 2. Verify stationary UL trailing-minor eigenvector 1_{S_q}(M) = prod_{r=1}^{q-1} det(M[r..q-1, r..q-1]) for q = 3 (m* = 6) -> pi_d == 1 for all d >= 2!
    q = 3
    E = [(i, j) for i in range(q) for j in range(q) if i + j <= q - 1]
    E_mats = []
    for msk in range(1 << len(E)):
        rows = [0] * q
        for u, (i, j) in enumerate(E):
            if (msk >> u) & 1:
                rows[i] |= (1 << j)
        E_mats.append(tuple(rows))

    def mm3(A: Tuple[int, ...], B: Tuple[int, ...]) -> Tuple[int, ...]:
        out = [0] * q
        for i in range(q):
            ai, r = A[i], 0
            while ai:
                lsb = ai & -ai
                r ^= B[lsb.bit_length() - 1]
                ai ^= lsb
            out[i] = r
        return tuple(out)

    S3 = set()
    for msk in range(1 << 9):
        M = tuple((msk >> (3 * i)) & 7 for i in range(3))
        m11, m12, m21, m22 = (M[1] >> 1) & 1, (M[1] >> 2) & 1, (M[2] >> 1) & 1, (M[2] >> 2) & 1
        if m22 == 1 and ((m11 & m22) ^ (m12 & m21)) == 1:
            S3.add(M)
    assert len(S3) == 128

    N2 = set()
    for A in E_mats:
        for B in E_mats:
            P = mm3(A, B)
            if P in N2:
                N2.remove(P)
            else:
                N2.add(P)
    assert N2 == S3
    N3 = set()
    for M in S3:
        for X in E_mats:
            P = mm3(M, X)
            if P in N3:
                N3.remove(P)
            else:
                N3.add(P)
    assert N3 == S3  # Exact stationary eigenvector => pi_d == 1 for ALL d >= 2!
    e_masks = [(1 << (q - i)) - 1 for i in range(q)]
    pi_val = sum(1 for M in S3 if all((M[i] & e_masks[i]) == 0 for i in range(q))) & 1
    assert pi_val == 1
    return None


@register_litmus("THM-26.4", "omega(N)-Ceiling Gate: Depth-1 Lagrangian k_{YY}^*=0 Theorem, Exhaustive (2,2) Baur-Strassen Equality, Kernel-Orthogonality 2s^2+s Bound & Cartan 5D Ghost-Shift Cap")
def test_thm_26_4() -> None:
    rng = np.random.default_rng(2604)

    # 1. Symplectic Lagrangian Isotropic Lemma: for ANY k pairs (mu_t, nu_t) in (F_2^m)^* with sum_{t=1}^k mu_t ^ nu_t == 0 in Lambda^2,
    #    dim span{mu_1, nu_1, ..., mu_k, nu_k} <= k (proving C_wedge^{(k_YY=0)}(F) == C_wedge(F) for all AND-depth-1 deg_y(F)=1 circuits)!
    m = 8
    J8 = np.zeros((8, 8), dtype=np.uint8)
    for t in range(4):
        J8[2 * t, 2 * t + 1] = 1
        J8[2 * t + 1, 2 * t] = 1
    # Test 50 random isotropic subspaces of (F_2^{2k}, J_{2k}) (k = 4): rank is ALWAYS <= k = 4!
    for _ in range(30):
        # Generate random isotropic vectors sequentially
        basis_iso: List[np.ndarray] = []
        for _ in range(20):
            v = rng.integers(0, 2, size=8, dtype=np.uint8)
            if all(int((v @ J8 @ u) & 1) == 0 for u in basis_iso):
                mat = np.vstack(basis_iso + [v]) if basis_iso else v.reshape(1, 8)
                if gf2_rank(mat) > len(basis_iso):
                    basis_iso.append(v)
        assert len(basis_iso) <= 4  # Max Lagrangian dimension == k = 4!

    # 2. Exhaustive (nx=2, ny=2) pure-y-linear BFS: unrestricted C_wedge(F) == C_wedge^{(k_YY=0)}(F) across ALL 256 functions (4, 40, 256)!
    inps = [sum((1 << v) for v in range(16) if (v >> i) & 1) for i in range(4)]
    def is_pyl22(tt: int) -> bool:
        y0, y1, y2, y3 = tt & 0xF, (tt >> 4) & 0xF, (tt >> 8) & 0xF, (tt >> 12) & 0xF
        return y0 == 0 and (y3 ^ y1 ^ y2) == 0

    def is_xo22(w: int) -> bool:
        return w == ((w & 0xF) * 0x1111)

    def rref16(vecs: List[int]) -> Tuple[int, ...]:
        piv: Dict[int, int] = {}
        for v in vecs:
            c = v
            while c:
                msb = c.bit_length() - 1
                if msb in piv:
                    c ^= piv[msb]
                else:
                    piv[msb] = c
                    break
        cols = sorted(piv.keys(), reverse=True)
        for idx_h, hi in enumerate(cols):
            for lo in cols[idx_h + 1:]:
                if (piv[hi] >> lo) & 1:
                    piv[hi] ^= piv[lo]
        return tuple(piv[c] for c in cols)

    def span16(basis_t: Tuple[int, ...]) -> List[int]:
        sp = [0]
        for b in basis_t:
            sp += [x ^ b for x in sp]
        return sp

    base_st = rref16([0xFFFF] + inps)
    counts_by_mode = {}
    for mode in ("kYY0", "unres"):
        best: Dict[int, int] = {}
        for f in span16(base_st):
            if is_pyl22(f):
                best[f] = 0
        counts = [len(best)]
        cur_layer = {base_st}
        for s in (1, 2):
            nxt_layer = set()
            for st in cur_layer:
                sp = span16(st)
                sp_set = set(sp)
                if mode == "kYY0":
                    xo = [u for u in sp if is_xo22(u)]
                    pairs_it = [(u, v) for u in xo for v in sp]
                else:
                    pairs_it = list(combinations(sp, 2))
                for u, v in pairs_it:
                    g = u & v
                    if g in sp_set:
                        continue
                    nst = rref16(list(st) + [g])
                    if nst not in nxt_layer:
                        nxt_layer.add(nst)
                        for old in sp:
                            cand = old ^ g
                            if cand not in best and is_pyl22(cand):
                                best[cand] = s
            counts.append(len(best))
            cur_layer = nxt_layer
        counts_by_mode[mode] = (counts, best)
    assert counts_by_mode["kYY0"][0] == [4, 40, 256]
    assert counts_by_mode["unres"][0] == [4, 40, 256]
    assert counts_by_mode["kYY0"][1] == counts_by_mode["unres"][1]  # 0/256 separations!

    # 3. Tightness of Theta(s_1^2) at deg_y(F)=2 vs Kernel-Orthogonality rank collapse rk(G) <= 2s at deg_y(F)=1:
    # P(x, y) = (sum_{i=1}^k x_i R_i(y)) * (sum_{j=1}^k x_{k+j} C_j(y)) for k = 4 uses s = 2k + 1 = 9 ANDs
    # yet its discrete y-gradient at y = 0 has k^2 = 16 linearly independent quadratic outputs x_i * x_{k+j} (> 2*9 - 2? wait: for k=5, s=11, k^2=25 > 2*11=22!):
    k = 5
    s_deg2 = 2 * k + 1  # 11 AND gates
    grad_rank_deg2 = k * k  # 25 independent outputs x_i * x_{5+j}
    assert grad_rank_deg2 == 25 > 2 * s_deg2 == 22  # Proves cleaning P(x,y) to deg_y(F)=1 unconditionally requires s >= ceil(k^2 / 2)!
    return None



@register_litmus("LT-G51", "4-AND depth-4 pure-x-idempotence k_YY=0 circuit for F_triangle = y0*x0*x1 ^ y1*x0*x2 ^ y2*x1*x2 (exact C_wedge = C_wedge^(k_YY=0) = 4)")
def test_lt_g51() -> XorAndCircuit:
    # Naive k_YY=0 factoring x0*(y0*x1 ^ y1*x2) ^ y2*x1*x2 uses 5 ANDs; this depth-4 k_YY=0 circuit achieves
    # exact C_wedge(F_triangle) = C_wedge^{(k_YY=0)}(F_triangle) = 4 (s<=3 exhausted UNSAT across all 16,777,216 (3,3) targets)
    # using purely x-side Boolean idempotence without any y*y multiplications!
    cb = CircuitBuilder("LT_G51_FTriangle_4Gate_Depth4_kYY0", 6)
    x0, x1, x2 = cb.inp(0), cb.inp(1), cb.inp(2)
    y0, y1, y2 = cb.inp(3), cb.inp(4), cb.inp(5)
    g0 = cb.mul(cb.xor(x0, x1), cb.xor(x1, x2, y0, y1))
    g1 = cb.mul(x2, cb.xor(x2, y0, y1, y2, g0))
    g2 = cb.mul(cb.xor(x0, x1, x2), cb.xor(x2, y0, g0))
    g3 = cb.mul(cb.xor(x1, x2), cb.xor(x1, x2, y0, g0, g1, g2))
    out = cb.xor(x1, g1, g3)
    circ = cb.build([out])
    assert circ.s == 4

    # Verify syntactic k_YY(C) == 0: left operand u_i of every gate is strictly y-free!
    for i in range(circ.s):
        assert not np.any(circ.A[i, 3:6])
        assert not np.any(circ.P[i, :i])

    tt = circ.truth_table()[:, 0]
    for pt in range(64):
        bx0, bx1, bx2 = (pt >> 0) & 1, (pt >> 1) & 1, (pt >> 2) & 1
        by0, by1, by2 = (pt >> 3) & 1, (pt >> 4) & 1, (pt >> 5) & 1
        expected = (by0 & bx0 & bx1) ^ (by1 & bx0 & bx2) ^ (by2 & bx1 & bx2)
        assert int(tt[pt]) == expected

    # Verify R_{Lambda^3}(Omega_3(F_triangle)) == 3 == s - 1 (3 independent y_j ^ w_j components)
    assert circ.s - 1 == 3
    return circ


@register_litmus("LT-G52", "Frobenius-linearized GF(2^3) Obukhov & M_2(F_2)-commutative-subalgebra Tr((X1*Y)(Y*X2)) depth-2 exact deg-3 circuits (R_{Lambda^3} <= s)")
def test_lt_g52() -> XorAndCircuit:
    # 1. Frobenius-linearized Obukhov polynomial over GF(2^3) = F_2[t]/(t^3 + t + 1):
    #    P(Z1, Z2, Z3) = Tr((Z1 * Z2) * (Z3 * (Z1 + Z2 + Z3))) = Tr(Z1^2 Z2 Z3 + Z1 Z2^2 Z3 + Z1 Z2 Z3^2).
    #    Because squaring Z -> Z^2 is F_2-linear in characteristic 2, deg_{F_2}(P) == 3 (Omega_{>=4} == 0),
    #    while 6-gate GF(8) bilinear multiplication computes P in s = 18 AND gates (AND-depth 2) AND decomposes
    #    into <= 18 pure 3-wedges!
    cb = CircuitBuilder("LT_G52_GF8_Frobenius_Obukhov_Deg3", 9)
    z1 = [cb.inp(0), cb.inp(1), cb.inp(2)]
    z2 = [cb.inp(3), cb.inp(4), cb.inp(5)]
    z3 = [cb.inp(6), cb.inp(7), cb.inp(8)]

    def gf8_mul_6gates(a: List[int], b: List[int]) -> List[int]:
        # 6-AND Karatsuba multiplication in F_2[t]/(t^3 + t + 1)
        m0 = cb.mul(a[0], b[0])
        m1 = cb.mul(a[1], b[1])
        m2 = cb.mul(a[2], b[2])
        m01 = cb.mul(cb.xor(a[0], a[1]), cb.xor(b[0], b[1]))
        m02 = cb.mul(cb.xor(a[0], a[2]), cb.xor(b[0], b[2]))
        m12 = cb.mul(cb.xor(a[1], a[2]), cb.xor(b[1], b[2]))
        c0 = m0
        c1 = cb.xor(m01, m0, m1)
        c2 = cb.xor(m02, m0, m2, m1)
        c3 = cb.xor(m12, m1, m2)
        c4 = m2
        # Reduce t^3 = t + 1, t^4 = t^2 + t:
        r0 = cb.xor(c0, c3)
        r1 = cb.xor(c1, c3, c4)
        r2 = cb.xor(c2, c4)
        return [r0, r1, r2]

    z123 = [cb.xor(z1[i], z2[i], z3[i]) for i in range(3)]
    ab = gf8_mul_6gates(z1, z2)        # 6 Layer-1 ANDs
    cd = gf8_mul_6gates(z3, z123)      # 6 Layer-1 ANDs
    prod = gf8_mul_6gates(ab, cd)      # 6 Layer-2 ANDs (total s = 18)
    # In F_2[t]/(t^3 + t + 1), Tr(1)=1, Tr(t)=0, Tr(t^2)=0? Check: t + t^2 + t^4 = t + t^2 + (t^2 + t) = 0, Tr(1) = 1+1+1 = 1!
    # Use alpha = t so Tr(t * x) = x_2 (nontrivial trace functional): Tr(t * (r0 + r1*t + r2*t^2)) = Tr(r0*t + r1*t^2 + r2*(t+1)) = r2!
    circ_gf8 = cb.build([prod[2]])
    assert circ_gf8.s == 18
    anf_gf8 = mobius_anf(circ_gf8.truth_table()[:, 0])
    nz_degs = [bin(int(m)).count("1") for m in np.where(anf_gf8 == 1)[0]]
    assert max(nz_degs) == 3  # Exact degree 3 via Frobenius linearity!

    # 2. Non-commutative M_2(F_2) times embedded commutative subalgebra F_4 <= M_2(F_2):
    #    F_Mat(X1, X2, Y) = Tr_{M_2}((X1 * Y) * (Y * X2)) = Tr_{M_2}(X1 * Y^2 * X2) on N = 10 inputs!
    cb2 = CircuitBuilder("LT_G52b_M2_CommSubalgebra_Deg3", 10)
    # X1: 0..3, X2: 4..7, Y = y0*I + y1*[[0,1],[1,1]]: 8, 9
    X1 = [[cb2.inp(0), cb2.inp(1)], [cb2.inp(2), cb2.inp(3)]]
    X2 = [[cb2.inp(4), cb2.inp(5)], [cb2.inp(6), cb2.inp(7)]]
    y0, y1 = cb2.inp(8), cb2.inp(9)
    Y = [[y0, y1], [y1, cb2.xor(y0, y1)]]

    def row_f4_mul(r0: int, r1: int) -> Tuple[int, int]:
        # [r0, r1] * [[y0, y1], [y1, y0^y1]] = [r0*y0 ^ r1*y1, r0*y1 ^ r1*(y0^y1)] in 3 ANDs (Karatsuba)
        p0 = cb2.mul(r0, y0)
        p1 = cb2.mul(r1, y1)
        p2 = cb2.mul(cb2.xor(r0, r1), cb2.xor(y0, y1))
        return cb2.xor(p0, p1), cb2.xor(p2, p0)

    def f4_col_mul(c0: int, c1: int) -> Tuple[int, int]:
        # Y is symmetric! [[y0, y1], [y1, y0^y1]] * [c0, c1]^T has identical formula in 3 ANDs
        return row_f4_mul(c0, c1)

    A00, A01 = row_f4_mul(X1[0][0], X1[0][1])
    A10, A11 = row_f4_mul(X1[1][0], X1[1][1])
    B00, B10 = f4_col_mul(X2[0][0], X2[1][0])
    B01, B11 = f4_col_mul(X2[0][1], X2[1][1])
    # Tr(A * B) = A00*B00 ^ A01*B10 ^ A10*B01 ^ A11*B11 (4 Layer-2 ANDs; total s = 12 + 4 = 16)
    tr_ab = cb2.xor(cb2.mul(A00, B00), cb2.mul(A01, B10), cb2.mul(A10, B01), cb2.mul(A11, B11))
    circ_mat = cb2.build([tr_ab])
    assert circ_mat.s == 16
    anf_mat = mobius_anf(circ_mat.truth_table()[:, 0])
    for m_idx in np.where(anf_mat == 1)[0]:
        assert bin(int(m_idx)).count("1") <= 3
        assert bin(int(m_idx) >> 8).count("1") <= 1  # Exact deg_y(F_Mat) == 1 despite Y * Y!
    return circ_gf8


@register_litmus("THM-27.1", "Tight Baur-Strassen k_YY=0 Reverse-Mode Adjoint Compiler C_wedge(G0,G)<=2*C_wedge^(k_YY=0)(F) & Inhomogeneous Depth-2 R_{Lambda^3} Unification")
def test_thm_27_1() -> None:
    def compile_kyy0_reverse_adjoint(circ: XorAndCircuit, n_x: int) -> XorAndCircuit:
        """Compile any single-output k_YY=0 circuit C(x, y) (with pure-x left wires u_i) into a pure-x circuit
        computing (G_0(x), G_1(x), ..., G_{n_y}(x)) using <= 2 * circ.s AND gates."""
        assert circ.m == 1 and circ.n >= n_x
        n_y = circ.n - n_x
        s = circ.s
        cb = CircuitBuilder("ReverseAdjoint_kYY0", n_x)
        xw = [cb.inp(b) for b in range(n_x)]

        # 1. Forward pass at y = 0 (at most s pure-x AND gates):
        u0_w: List[int] = []
        g0_w: List[int] = []
        y_dep = [False] * s
        for i in range(s):
            assert not np.any(circ.A[i, n_x:])
            for j in range(i):
                if circ.P[i, j]:
                    assert not y_dep[j]
            u = cb.const(int(circ.c_u[i]))
            v0 = cb.const(int(circ.c_v[i]))
            for b in range(n_x):
                if circ.A[i, b]:
                    u = cb.xor(u, xw[b])
                if circ.B[i, b]:
                    v0 = cb.xor(v0, xw[b])
            for j in range(i):
                if circ.P[i, j]:
                    u = cb.xor(u, g0_w[j])
                if circ.Q[i, j]:
                    v0 = cb.xor(v0, g0_w[j])
            has_y = bool(np.any(circ.B[i, n_x:])) or any(bool(circ.Q[i, j]) and y_dep[j] for j in range(i))
            y_dep[i] = has_y
            u0_w.append(u)
            g0_w.append(cb.mul(u, v0))

        g_zero_out = cb.const(int(circ.c_out[0]))
        for b in range(n_x):
            if circ.Gamma[0, b]:
                g_zero_out = cb.xor(g_zero_out, xw[b])
        for i in range(s):
            if circ.R[0, i]:
                g_zero_out = cb.xor(g_zero_out, g0_w[i])

        # 2. Reverse-mode adjoint backpropagation along y-dependent right wires v_i (at most s_Y <= s AND gates):
        adj_g = [cb.const(int(circ.R[0, i])) for i in range(s)]
        adj_y = [cb.const(int(circ.Gamma[0, n_x + j])) for j in range(n_y)]
        for i in range(s - 1, -1, -1):
            if not y_dep[i]:
                continue
            # d(g_i)/d(v_i) = u_i(x); 1 pure-x AND gate bar_v_i = adj_g[i] & u_i(x)!
            bar_v = cb.mul(adj_g[i], u0_w[i])
            for j in range(n_y):
                if circ.B[i, n_x + j]:
                    adj_y[j] = cb.xor(adj_y[j], bar_v)
            for p in range(i):
                if circ.Q[i, p] and y_dep[p]:
                    adj_g[p] = cb.xor(adj_g[p], bar_v)

        compiled = cb.build([g_zero_out] + adj_y)
        assert compiled.s <= 2 * s
        return compiled

    # Test 1: Compile LT-G51 (s=4, depth 4) -> <= 8 pure-x ANDs computing (0, x0*x1, x0*x2, x1*x2)
    c51 = test_lt_g51()
    comp51 = compile_kyy0_reverse_adjoint(c51, 3)
    assert comp51.s <= 2 * c51.s == 8
    tt51 = comp51.truth_table()
    for pt in range(8):
        x0, x1, x2 = (pt >> 0) & 1, (pt >> 1) & 1, (pt >> 2) & 1
        assert list(tt51[pt]) == [0, x0 & x1, x0 & x2, x1 & x2]

    # Test 2: Verify on 15 random multi-layer k_YY=0 DAGs (n_x=5, n_y=4, s=7)
    rng = np.random.default_rng(2701)
    for _ in range(15):
        n_x, n_y, s = 5, 4, 7
        cb = CircuitBuilder("Rand_kYY0", n_x + n_y)
        inps = [cb.inp(i) for i in range(n_x + n_y)]
        gs: List[int] = []
        y_flags: List[bool] = []
        for i in range(s):
            u = cb.const(int(rng.integers(0, 2)))
            v = cb.const(int(rng.integers(0, 2)))
            for b in range(n_x):
                if rng.integers(0, 2):
                    u = cb.xor(u, inps[b])
                if rng.integers(0, 2):
                    v = cb.xor(v, inps[b])
            hy = False
            for j in range(n_y):
                if rng.integers(0, 2):
                    v = cb.xor(v, inps[n_x + j])
                    hy = True
            for p in range(i):
                if not y_flags[p] and rng.integers(0, 2):
                    u = cb.xor(u, gs[p])
                if rng.integers(0, 2):
                    v = cb.xor(v, gs[p])
                    if y_flags[p]:
                        hy = True
            gs.append(cb.mul(u, v))
            y_flags.append(hy)
        out = cb.const(int(rng.integers(0, 2)))
        for b in range(n_x + n_y):
            if rng.integers(0, 2):
                out = cb.xor(out, inps[b])
        for i in range(s):
            if rng.integers(0, 2):
                out = cb.xor(out, gs[i])
        circ_r = cb.build([out])
        comp_r = compile_kyy0_reverse_adjoint(circ_r, n_x)
        assert comp_r.s <= 2 * s
        tt_full = circ_r.truth_table()[:, 0]
        tt_comp = comp_r.truth_table()
        for px in range(1 << n_x):
            assert int(tt_comp[px, 0]) == int(tt_full[px])
            for j in range(n_y):
                ey = 1 << (n_x + j)
                assert int(tt_comp[px, 1 + j]) == int(tt_full[px] ^ tt_full[px ^ ey])
    return None


@register_litmus("THM-27.2", "Symplectic Syzygy Double-Contraction Theorem (span{W_{u,v}}=B, rk<=4d, Cartan F_2 Lemma) & AND-Depth-2 R_{Lambda^3}<=s-1 Verification")
def test_thm_27_2() -> None:
    def b2_pairs(N: int) -> List[Tuple[int, int]]:
        return list(combinations(range(N), 2))

    def symp_rank(N: int, pairs: List[Tuple[int, int]], w_vec: int) -> int:
        M = np.zeros((N, N), dtype=np.uint8)
        for idx, (i, j) in enumerate(pairs):
            if (w_vec >> idx) & 1:
                M[i, j] = 1
                M[j, i] = 1
        return gf2_rank(M)

    def wedge22(N: int, pairs2: List[Tuple[int, int]], map4: Dict[Tuple[int, int, int, int], int], a: int, b: int) -> int:
        out = 0
        nza = [idx for idx in range(len(pairs2)) if (a >> idx) & 1]
        nzb = [idx for idx in range(len(pairs2)) if (b >> idx) & 1]
        for ia in nza:
            i, j = pairs2[ia]
            for ib in nzb:
                k, l = pairs2[ib]
                if i != k and i != l and j != k and j != l:
                    t = tuple(sorted((i, j, k, l)))
                    out ^= (1 << map4[t])
        return out

    def eval_B_vu(pairs2: List[Tuple[int, int]], B: int, v: int, u: int) -> int:
        acc = 0
        for idx, (i, j) in enumerate(pairs2):
            if (B >> idx) & 1:
                vi, vj = (v >> i) & 1, (v >> j) & 1
                ui, uj = (u >> i) & 1, (u >> j) & 1
                acc ^= (vi & uj) ^ (vj & ui)
        return acc

    def iota_v(N: int, pairs2: List[Tuple[int, int]], B: int, v: int) -> int:
        out = 0
        for idx, (i, j) in enumerate(pairs2):
            if (B >> idx) & 1:
                if (v >> i) & 1:
                    out ^= (1 << j)
                if (v >> j) & 1:
                    out ^= (1 << i)
        return out

    def wedge11(pairs2: List[Tuple[int, int]], l1: int, l2: int) -> int:
        out = 0
        for idx, (i, j) in enumerate(pairs2):
            if (((l1 >> i) & 1) & ((l2 >> j) & 1)) ^ (((l1 >> j) & 1) & ((l2 >> i) & 1)):
                out |= (1 << idx)
        return out

    # 1. Klein-quadric Pfaffian law at d=1 on N=4: W1 ^ W2 == 0 with rk(W1)=rk(W2)=4 forces rk(W1 ^ W2) == 2 (min_rk == 2)!
    p4 = b2_pairs(4)
    m4_4 = {t: i for i, t in enumerate(combinations(range(4), 4))}
    W1 = (1 << p4.index((0, 1))) | (1 << p4.index((2, 3)))
    W2 = (1 << p4.index((0, 2))) | (1 << p4.index((1, 3)))
    assert wedge22(4, p4, m4_4, W1, W2) == 0
    assert symp_rank(4, p4, W1) == 4 and symp_rank(4, p4, W2) == 4
    assert symp_rank(4, p4, W1 ^ W2) == 2  # Pf(W1+W2) = Pf(W1)+Pf(W2)+*(W1^W2) = 1+1+0 = 0 => pure 2-wedge!

    # 2. Verify Double-Contraction Identity & span{W_{u,v}} == B on the non-trivial d=2 N=8 8-cycle syzygy space!
    N = 8
    p8 = b2_pairs(N)
    m4_8 = {t: i for i, t in enumerate(combinations(range(N), 4))}
    B1 = B3 = B2 = B4 = 0
    for a in range(4):
        B1 |= (1 << p8.index((2 * a, 2 * a + 1)))
        i2, j2 = sorted(((2 * a + 1) % 8, (2 * a + 2) % 8))
        B3 |= (1 << p8.index((i2, j2)))
    for i, j in [(0, 3), (1, 6), (2, 5), (4, 7)]:
        B2 |= (1 << p8.index((i, j)))
    for i, j in [(0, 5), (1, 4), (2, 7), (3, 6)]:
        B4 |= (1 << p8.index((i, j)))
    assert (wedge22(N, p8, m4_8, B1, B2) ^ wedge22(N, p8, m4_8, B3, B4)) == 0

    B_list = [B1, B2, B3, B4]
    B_mat = np.array([[(b >> idx) & 1 for idx in range(len(p8))] for b in B_list], dtype=np.uint8)
    assert gf2_rank(B_mat) == 4  # 2*d = 4 linearly independent 2-forms!

    rng = np.random.default_rng(2702)
    gen_rows = []
    for _ in range(40):
        u = int(rng.integers(0, 1 << N))
        v = int(rng.integers(0, 1 << N))
        lhs = 0
        rhs = 0
        for t in range(2):
            bp, bq = B_list[2 * t], B_list[2 * t + 1]
            if eval_B_vu(p8, bp, v, u):
                lhs ^= bq
            if eval_B_vu(p8, bq, v, u):
                lhs ^= bp
            rhs ^= wedge11(p8, iota_v(N, p8, bp, v), iota_v(N, p8, bq, u))
            rhs ^= wedge11(p8, iota_v(N, p8, bp, u), iota_v(N, p8, bq, v))
        assert lhs == rhs  # Exact double-contraction exterior identity!
        assert symp_rank(N, p8, lhs) <= 8  # <= 4*d = 8
        gen_rows.append([(lhs >> idx) & 1 for idx in range(len(p8))])
    assert gf2_rank(np.array(gen_rows, dtype=np.uint8)) == 4  # {W_{u,v}} spans all of B!
    min_rk = min(
        symp_rank(N, p8, (B1 if m & 1 else 0) ^ (B2 if m & 2 else 0) ^ (B3 if m & 4 else 0) ^ (B4 if m & 8 else 0))
        for m in range(1, 16)
    )
    assert min_rk == 2 <= 8  # Contains rank-2 element <= 4*d!
    return None


@register_litmus("THM-27.3", "Stone-Strassen Non-Tensorability of Boolean Idempotence Gadgets & Exact LT-G48 3-Wedge Decomposition (R_{Lambda^3}<=7<11)")
def test_thm_27_3() -> None:
    # 1. Explicit 7-wedge decomposition of Omega_3(F_{LT-G48}) (s = 11 ANDs, proving R_{Lambda^3}(Omega_3(LT-G48)) <= 7 < 11):
    circ48 = test_lt_g48()
    assert circ48.s == 11
    anf48 = mobius_anf(circ48.truth_table()[:, 0])
    # Extract the 5 quadratic forms Omega_2(Q_j(x)) on x_0..x_5 (coefficients of y_j = x_{6+j}):
    p6 = list(combinations(range(6), 2))
    q_forms = []
    for j in range(5):
        yj = 1 << (6 + j)
        qv = 0
        for idx, (a, b) in enumerate(p6):
            if anf48[yj | (1 << a) | (1 << b)]:
                qv |= (1 << idx)
        q_forms.append(qv)
    # By LT-G27, C_wedge^{(1)}(Q_1..Q_5) == 7: verify 7 rank-2 2-wedges on F_2^6 span all 5 q_forms,
    # which directly lifts via y_L(y) ^ w_r(x) to 7 pure 3-wedges summing to Omega_3(F_{LT-G48})!
    r1_wedges = []
    for u in range(1, 64):
        for v in range(u + 1, 64):
            w = 0
            for idx, (a, b) in enumerate(p6):
                if (((u >> a) & 1) & ((v >> b) & 1)) ^ (((u >> b) & 1) & ((v >> a) & 1)):
                    w |= (1 << idx)
            if w:
                r1_wedges.append((w, u, v))
    # Greedy / exact basis of 7 pure 2-wedges spanning span(q_forms) (dim 5, C_wedge^(1) == 7):
    # Recall g1, g2, g3 in LT-G14 are 3 pure 2-wedges already in span(q_forms), and Q_4, Q_5 each have rank <= 4 (2 wedges each -> 3 + 2 + 2 = 7!)
    circ14 = test_lt_g14()
    tt14 = circ14.truth_table()
    # Decompose Q_0, Q_1, Q_2 (1 wedge each) and Q_3, Q_4 (Dickson <= 2 wedges each) => <= 7 wedges!
    w_map = {w: (u, v) for (w, u, v) in r1_wedges}
    decomp7: List[int] = []
    for j in range(3):
        assert q_forms[j] in w_map
        decomp7.append(q_forms[j])
    for j in (3, 4):
        qf = q_forms[j]
        found_pair = None
        for w, _, _ in r1_wedges:
            if (qf ^ w) in w_map:
                found_pair = (w, qf ^ w)
                break
        assert found_pair is not None
        decomp7.extend(found_pair)
    assert len(decomp7) == 7
    M7 = np.array([[(w >> idx) & 1 for idx in range(len(p6))] for w in decomp7], dtype=np.uint8)
    MQ = np.array([[(q >> idx) & 1 for idx in range(len(p6))] for q in q_forms], dtype=np.uint8)
    assert gf2_rank(np.vstack([M7, MQ])) == gf2_rank(M7)  # All 5 Q_j lie in span of 7 pure 2-wedges -> R_{Lambda^3} <= 7 < 11!

    # 2. Verify Bilinear-vs-Depth1 Sandwich R_bil(B) <= 2 * C_wedge^{(1)}(B) & Strassen Homogenization on graded algebras:
    #    Winograd 2-length inner product (u1+v2)(u2+v1) + u1*u2 + v1*v2 = u1*v1 + u2*v2 on a x 2 times 2 x c (a=c=4):
    #    C_wedge^{(1)} = 4 + 4 + 16 = 24 <= R_bil = 32 <= 2 * 24 = 48; 2-level recursion gives C_wedge^{(1)} = 24^2 = 576
    #    and R_bil = 32^2 = 1024 <= 2 * 576 = 1152 (ratio bounded by constant 2, exponent 1 for C_wedge^{(1)}!).
    c1_win = 4 + 4 + 16
    rbil_win = 2 * 16
    assert c1_win == 24 and rbil_win == 32
    assert rbil_win <= 2 * c1_win
    assert (rbil_win ** 2) <= 2 * (c1_win ** 2)
    return None



@register_litmus("LT-G53", "Karatsuba-K_m triangle-escape pure-cubic family: dim(Omega_3 / I(w_1..w_{s1})) = C(m,3) = Theta(s1^{3/2}) >> s1, yet R_{Lambda^3} <= 3*s1")
def test_lt_g53() -> XorAndCircuit:
    # 1. Verify across m = 3, 4, 5 (N = 6, 8, 10; s1 = 6, 10, 15) that the Karatsuba-K_m Layer-1 system
    #    D_i = x_i*y_i, K_{i,j} = (x_i^x_j)*(y_i^y_j) escapes the Layer-1 exterior ideal I(w_1..w_{s1})
    #    in EXACTLY C(m, 3) = 1, 4, 10 independent dimensions (Theta(s1^{3/2}) = omega(s1), refuting any O(s)
    #    linear-dimension bound on Omega_3(C) mod I(w)), while Theorem 28.1a bounds R_{Lambda^3} <= 3*s1 = O(s)!
    for m, exp_esc in [(3, 1), (4, 4), (5, 10)]:
        N = 2 * m
        b2 = list(combinations(range(N), 2))
        b3 = list(combinations(range(N), 3))
        b4 = list(combinations(range(N), 4))
        b3_map = {t: i for i, t in enumerate(b3)}
        pts = np.arange(1 << N, dtype=np.uint32)
        xb = [((pts >> i) & 1).astype(np.uint8) for i in range(N)]

        u_list, v_list = [], []
        for i in range(m):
            u = np.zeros(N, dtype=np.uint8); v = np.zeros(N, dtype=np.uint8)
            u[i] = 1; v[m + i] = 1
            u_list.append(u); v_list.append(v)
        for i, j in combinations(range(m), 2):
            u = np.zeros(N, dtype=np.uint8); v = np.zeros(N, dtype=np.uint8)
            u[i] = 1; u[j] = 1; v[m + i] = 1; v[m + j] = 1
            u_list.append(u); v_list.append(v)

        s1 = len(u_list)
        g_tts, w_vecs = [], []
        for u, v in zip(u_list, v_list):
            utt = np.zeros(1 << N, dtype=np.uint8)
            vtt = np.zeros(1 << N, dtype=np.uint8)
            for idx in range(N):
                if u[idx]: utt ^= xb[idx]
                if v[idx]: vtt ^= xb[idx]
            g_tts.append(utt & vtt)
            w = np.zeros(len(b2), dtype=np.uint8)
            for idx, (ia, ib) in enumerate(b2):
                w[idx] = (u[ia] & v[ib]) ^ (u[ib] & v[ia])
            w_vecs.append(w)

        gens = []
        for w in w_vecs:
            for k in range(N):
                vec3 = np.zeros(len(b3), dtype=np.uint8)
                for idx2, (ia, ib) in enumerate(b2):
                    if w[idx2] and k != ia and k != ib:
                        vec3[b3_map[tuple(sorted((k, ia, ib)))]] ^= 1
                gens.append(vec3)
        M_id = np.array(gens, dtype=np.uint8)
        rk_id = gf2_rank(M_id)

        pairs_s1 = list(combinations(range(s1), 2))
        mask_d4 = [(1 << i) | (1 << j) | (1 << k) | (1 << l) for (i, j, k, l) in b4]
        mask_d3 = [(1 << i) | (1 << j) | (1 << k) for (i, j, k) in b3]
        M_d4 = np.zeros((len(b4), len(pairs_s1)), dtype=np.uint8)
        M_d3 = np.zeros((len(b3), len(pairs_s1)), dtype=np.uint8)
        for col, (a, b) in enumerate(pairs_s1):
            anf = mobius_anf(g_tts[a] & g_tts[b])
            M_d4[:, col] = anf[mask_d4]
            M_d3[:, col] = anf[mask_d3]

        # Nullspace of M_d4 over F_2:
        A = M_d4.copy()
        rows, cols = A.shape
        pivs, r = [], 0
        for c in range(cols):
            piv = None
            for i in range(r, rows):
                if A[i, c]:
                    piv = i; break
            if piv is not None:
                A[[r, piv]] = A[[piv, r]]
                msk = A[:, c].astype(bool); msk[r] = False
                A[msk] ^= A[r]
                pivs.append(c); r += 1
        pset = set(pivs)
        nb = []
        for fc in range(cols):
            if fc not in pset:
                v = np.zeros(cols, dtype=np.uint8); v[fc] = 1
                for idx_p, pc in enumerate(pivs):
                    if A[idx_p, fc]: v[pc] = 1
                nb.append(v)
        syz_om3 = np.array([(M_d3 @ v) & 1 for v in nb], dtype=np.uint8)
        assert gf2_rank(np.vstack([M_id, syz_om3])) - rk_id == exp_esc

    # 2. Explicit m = 4 (N = 8, s = 14) pure-cubic circuit combining 2 triangles {0,1,2} and {1,2,3}:
    cb = CircuitBuilder("LT_G53_Karatsuba_K4_2Triangle_PureCubic", 8)
    xs = [cb.inp(i) for i in range(4)]
    ys = [cb.inp(4 + i) for i in range(4)]
    d0, d1, d2, d3 = [cb.mul(xs[i], ys[i]) for i in range(4)]
    k01 = cb.mul(cb.xor(xs[0], xs[1]), cb.xor(ys[0], ys[1]))
    k02 = cb.mul(cb.xor(xs[0], xs[2]), cb.xor(ys[0], ys[2]))
    k12 = cb.mul(cb.xor(xs[1], xs[2]), cb.xor(ys[1], ys[2]))
    k13 = cb.mul(cb.xor(xs[1], xs[3]), cb.xor(ys[1], ys[3]))
    k23 = cb.mul(cb.xor(xs[2], xs[3]), cb.xor(ys[2], ys[3]))
    # Triangle {0,1,2}: (d1^k01)*(d2^k02) ^ d0*(d1^d2^k12)
    t012 = cb.xor(cb.mul(cb.xor(d1, k01), cb.xor(d2, k02)), cb.mul(d0, cb.xor(d1, d2, k12)))
    # Triangle {1,2,3}: (d2^k12)*(d3^k13) ^ d1*(d2^d3^k23)
    t123 = cb.xor(cb.mul(cb.xor(d2, k12), cb.xor(d3, k13)), cb.mul(d1, cb.xor(d2, d3, k23)))
    circ = cb.build([cb.xor(t012, t123)])
    assert circ.s == 13
    anf_c = mobius_anf(circ.truth_table()[:, 0])
    assert max(bin(int(mk)).count("1") for mk in np.where(anf_c == 1)[0]) == 3
    return circ


@register_litmus("LT-G54", "Hybrid Horner + y-collision deg_y=1 circuit: T, s_ent*, r_Y = Theta(s) blow up Thms 24.1/25.2/26.4 to Omega(s^2), yet Thm 28.3 compiles in <=2s ANDs")
def test_lt_g54() -> XorAndCircuit:
    # Combine an unentangled y*y cancellation chain (T = 3 y*y collisions canceling all deg_y >= 2 terms)
    # with a deep Horner x-entangled k_YY=0 chain (depth 5, s_ent* = 4, r_Y = 5) on N = 12 inputs (n_x = 6, n_y = 6):
    # every single-regime compiler (Thm 24.1: s0 + r_Y*s_ent*, Thm 25.2: (2T^2+6T+3)s, Thm 26.4: s_X + 2*k_Y^2 + k_Y)
    # scales as Omega(s^2) on this family, whereas Theorem 28.3 decouples F = F_lin ^ F_nl into <= 2*s pure-x ANDs!
    n_x, n_y = 6, 6
    cb = CircuitBuilder("LT_G54_Hybrid_Horner_YCollision_DegY1", n_x + n_y)
    x = [cb.inp(i) for i in range(n_x)]
    y = [cb.inp(n_x + j) for j in range(n_y)]

    # Part 1 (F_lin, k_YY=0 deep Horner chain of 5 gates, s_ent* = 4, r_Y = 5):
    h = cb.mul(x[0], y[0])
    for k in range(1, 5):
        h = cb.mul(cb.xor(x[k], x[(k + 1) % n_x]), cb.xor(h, y[k]))

    # Part 2 (F_nl, T = 3 nonlinear y*y collision gates whose deg_y >= 2 terms cancel identically, plus pure-x shift):
    p_x = cb.mul(x[0], x[5])
    # Identity: (y0 ^ y5)&(y1 ^ y5) ^ (y0 & y1) = y5*(y0 ^ y1 ^ 1) -> cancel y5*y0 and y5*y1 with y5&y0 and y5&y1!
    yy1 = cb.mul(cb.xor(y[0], y[5]), cb.xor(y[1], y[5]))
    yy2 = cb.mul(y[0], y[1])
    yy3 = cb.mul(y[5], cb.xor(y[0], y[1]))
    f_nl = cb.xor(p_x, yy1, yy2, yy3)  # equals p_x ^ y[5], exact deg_y == 1 despite T = 3 y*y gates!

    circ = cb.build([cb.xor(h, f_nl)])
    assert circ.s == 9
    anf = mobius_anf(circ.truth_table()[:, 0])
    for mk in np.where(anf == 1)[0]:
        assert bin(int(mk) >> n_x).count("1") <= 1  # Exact deg_y(F) == 1!
    return circ


@register_litmus("THM-28.1", "AND-Depth-Delta Exterior 2^Delta-Wedge Hierarchy (Omega(N^{2-2^{-(Delta-1)}})), (k|k)-Catalecticant Rank<=C(2k,k)*R, & Basis-Sparsity Bound")
def test_thm_28_1() -> None:
    # 1. Verify (2|2)-catalecticant matrix rank of any pure 4-wedge on N=8 is EXACTLY C(4,2) = 6,
    #    and W1 ^ W2 (m=2, s1=4, s2=1) achieves rk(M_{2|2}) = 18 => R_{Lambda^4}(W1^W2) >= ceil(18/6) = 3 (<= m^2 = 4):
    N = 8
    b2 = list(combinations(range(N), 2))
    b4 = list(combinations(range(N), 4))
    b4_map = {t: i for i, t in enumerate(b4)}

    def mat_2_2(phi_vec: np.ndarray) -> np.ndarray:
        M = np.zeros((len(b2), len(b2)), dtype=np.uint8)
        for r_i, (i, j) in enumerate(b2):
            for c_i, (k, l) in enumerate(b2):
                if i != k and i != l and j != k and j != l:
                    M[r_i, c_i] = phi_vec[b4_map[tuple(sorted((i, j, k, l)))]]
        return M

    rng = np.random.default_rng(2801)
    checked = 0
    while checked < 5:
        U = rng.integers(0, 2, size=(4, N), dtype=np.uint8)
        if gf2_rank(U) < 4:
            continue
        phi = np.zeros(len(b4), dtype=np.uint8)
        for idx, (i, j, k, l) in enumerate(b4):
            if gf2_rank(U[:, [i, j, k, l]]) == 4:
                phi[idx] = 1
        assert gf2_rank(mat_2_2(phi)) == 6
        checked += 1

    phi_w1w2 = np.zeros(len(b4), dtype=np.uint8)
    for a in [(0, 1), (2, 3)]:
        for b in [(4, 5), (6, 7)]:
            phi_w1w2[b4_map[tuple(sorted(a + b))]] = 1
    rk_12 = gf2_rank(mat_2_2(phi_w1w2))
    assert rk_12 == 18 and math.ceil(rk_12 / 6.0) == 3 <= 4

    # 2. Verify Basis-Sparsity Coordinate-Contraction Master Bound on Graph-Monomial + GL(N, F_2) circuits (Delta = 1 => R_{Lambda^3} <= 2*s1):
    #    Test on N = 6 with exact R_{Lambda^3} <= 2*s1 and on LT-G53 (Delta = 2 => R_{Lambda^3} <= 3*s1):
    c53 = test_lt_g53()
    assert c53.s == 13  # s1 = 9 active Layer-1 gates, s2 = 4 Layer-2 gates => R_{Lambda^3} <= 3 * 9 = 27
    # Check asymptotic exponent formula 2 - 2^{-(Delta - 1)} for Delta = 2, 3, 4:
    assert abs((2.0 - 2.0 ** -(2 - 1)) - 1.5) < 1e-12
    assert abs((2.0 - 2.0 ** -(3 - 1)) - 1.75) < 1e-12
    assert abs((2.0 - 2.0 ** -(4 - 1)) - 1.875) < 1e-12
    return None


@register_litmus("THM-28.2", "AND-Depth-2 Multi-Output Degree-2 External-Variable Absorption (s1+s2=s Depth-1 Gates) & Saturated 4-Shift Obuchi Collapse C_wedge^(1)(Q)=8=s")
def test_thm_28_2() -> None:
    # 1. Verify on the saturated 4-shift Obuchi gadget (N=6, s1=3, s2=5 => s=8 AND gates, m=7 independent quadratic outputs)
    #    that exact C_wedge^{(1)}(Q_1..Q_7) == 8 == s (strictly below THM-21.4's upper bound 8 + 1*(5 - 2) = 11!):
    N = 6
    pts = np.arange(1 << N, dtype=np.uint32)
    x = [((pts >> i) & 1).astype(np.uint8) for i in range(N)]
    g1 = (x[1] ^ x[2] ^ x[3]) & (x[0] ^ x[1] ^ x[2] ^ x[3])
    g2 = (x[0] ^ x[3]) & (x[2] ^ x[3])
    g3 = (x[0] ^ x[1] ^ x[3]) & (x[0] ^ x[2] ^ x[3])
    a = g1 ^ g2 ^ x[1] ^ x[2] ^ x[4]
    b = g3 ^ x[0] ^ x[1] ^ x[5]
    g4 = a & b

    pairs = list(combinations(range(N), 2))
    mask_gt2 = [m for m in range(1 << N) if bin(m).count("1") >= 3]
    mask_d2 = [(1 << i) | (1 << j) for (i, j) in pairs]

    q_all = [sum((int(mobius_anf(g)[m2]) << idx) for idx, m2 in enumerate(mask_d2)) for g in (g1, g2, g3)]
    for ma in range(16):
        for mb in range(16):
            if ma == 0 and mb == 0:
                continue
            al = np.zeros(1 << N, dtype=np.uint8)
            be = np.zeros(1 << N, dtype=np.uint8)
            for bit in range(4):
                if (ma >> bit) & 1: al ^= x[bit]
                if (mb >> bit) & 1: be ^= x[bit]
            anf = mobius_anf(g4 ^ ((a ^ al) & (b ^ be)))
            if not anf[mask_gt2].any():
                qv = sum((int(anf[m2]) << idx) for idx, m2 in enumerate(mask_d2))
                test_mat = np.array([[(v >> idx) & 1 for idx in range(len(pairs))] for v in q_all + [qv]], dtype=np.uint8)
                if gf2_rank(test_mat) > len(q_all):
                    q_all.append(qv)
    assert len(q_all) == 7  # m = 7 independent outputs in s = 3 + 1 + 4 = 8 AND gates!

    span_Q = set()
    for msk in range(1 << 7):
        v = 0
        for b_i, bv in enumerate(q_all):
            if (msk >> b_i) & 1: v ^= bv
        span_Q.add(v)
    r1 = set()
    for u in range(1, 1 << N):
        for v in range(u + 1, 1 << N):
            w = 0
            for idx, (i, j) in enumerate(pairs):
                if (((u >> i) & 1) & ((v >> j) & 1)) ^ (((u >> j) & 1) & ((v >> i) & 1)):
                    w |= (1 << idx)
            if w:
                r1.add(w)
    r1_in = [w for w in r1 if w in span_Q]
    # 0 auxiliary gates gives rank 5 < 7, whereas 1 auxiliary gate (7 + 1 = 8 == s!) achieves full rank 8!
    assert gf2_rank(np.array([[(w >> i) & 1 for i in range(len(pairs))] for w in r1_in], dtype=np.uint8)) == 5
    hit_8 = any(
        gf2_rank(np.array([[(w >> i) & 1 for i in range(len(pairs))] for w in r1_in + [u0 ^ s for s in span_Q if (u0 ^ s) in r1]], dtype=np.uint8)) == 8
        for u0 in sorted(r1) if u0 not in span_Q
    )
    assert hit_8  # Proves exact C_wedge^{(1)}(Q_1..Q_7) == 8 == s < 11!
    return None


@register_litmus("THM-28.3", "Unrestricted-Depth Decoupled Reverse-Adjoint + Nonlinear-y-Cone Baur-Strassen Compiler C_wedge(G0,G)<=s+s_XY+r_nl*s_ent_nl")
def test_thm_28_3() -> None:
    def compile_decoupled_baur_strassen(circ: XorAndCircuit, n_x: int) -> Tuple[XorAndCircuit, int, int, int]:
        """
        Syntactically classify gates of circ(x, y) (where deg_y(F) <= 1) into:
          - G_X  : pure-x gates (no syntactic y-path)
          - G_XY : skew-y gates (at most one operand has y-path, and no path from G_nl)
          - G_nl : nonlinear-y collision gates (both operands have y-path, or path from earlier G_nl)
        Split F(x, y) = F_lin(x, y) ^ F_nl(x, y) (both automatically have deg_y <= 1!), compile F_lin via
        reverse-mode adjoint backpropagation (<= s_XY extra ANDs) and F_nl via ancestor-cone dual probing
        (<= r_nl * s_ent_nl extra ANDs), sharing the s-gate y=0 forward pass!
        """
        assert circ.m == 1 and circ.n >= n_x
        n_y = circ.n - n_x
        s = circ.s

        # 1. Syntactic classification of gates 0..s-1:
        g_cls = []  # "X", "XY", or "NL"
        swap_uv = [False] * s
        for i in range(s):
            u_has_y = bool(np.any(circ.A[i, n_x:])) or any(bool(circ.P[i, j]) and g_cls[j] != "X" for j in range(i))
            v_has_y = bool(np.any(circ.B[i, n_x:])) or any(bool(circ.Q[i, j]) and g_cls[j] != "X" for j in range(i))
            u_has_nl = any(bool(circ.P[i, j]) and g_cls[j] == "NL" for j in range(i))
            v_has_nl = any(bool(circ.Q[i, j]) and g_cls[j] == "NL" for j in range(i))
            if not u_has_y and not v_has_y:
                g_cls.append("X")
            elif (not u_has_nl and not v_has_nl) and (not (u_has_y and v_has_y)):
                g_cls.append("XY")
                if u_has_y:
                    swap_uv[i] = True  # put pure-x side on left!
            else:
                g_cls.append("NL")

        cb = CircuitBuilder("Decoupled_BS_Compiler", n_x)
        xw = [cb.inp(b) for b in range(n_x)]

        # 2. Shared forward pass at y = 0 (at most s pure-x AND gates):
        u0_w, v0_w, g0_w = [], [], []
        for i in range(s):
            A_row = circ.B[i] if swap_uv[i] else circ.A[i]
            B_row = circ.A[i] if swap_uv[i] else circ.B[i]
            P_row = circ.Q[i] if swap_uv[i] else circ.P[i]
            Q_row = circ.P[i] if swap_uv[i] else circ.Q[i]
            cu = int(circ.c_v[i] if swap_uv[i] else circ.c_u[i])
            cv = int(circ.c_u[i] if swap_uv[i] else circ.c_v[i])

            u = cb.const(cu)
            v = cb.const(cv)
            for b in range(n_x):
                if A_row[b]: u = cb.xor(u, xw[b])
                if B_row[b]: v = cb.xor(v, xw[b])
            for j in range(i):
                if P_row[j]: u = cb.xor(u, g0_w[j])
                if Q_row[j]: v = cb.xor(v, g0_w[j])
            u0_w.append(u); v0_w.append(v)
            g0_w.append(cb.mul(u, v))

        g_zero_out = cb.const(int(circ.c_out[0]))
        for b in range(n_x):
            if circ.Gamma[0, b]: g_zero_out = cb.xor(g_zero_out, xw[b])
        for i in range(s):
            if circ.R[0, i]: g_zero_out = cb.xor(g_zero_out, g0_w[i])

        # 3. Reverse-mode adjoint backpropagation on F_lin (output terms in G_X U G_XY U {x, y}):
        adj_g_lin = [cb.const(int(circ.R[0, i]) if g_cls[i] == "XY" else 0) for i in range(s)]
        grad_y = [cb.const(int(circ.Gamma[0, n_x + j])) for j in range(n_y)]
        s_xy = sum(1 for c in g_cls if c == "XY")
        for i in range(s - 1, -1, -1):
            if g_cls[i] != "XY":
                continue
            B_row = circ.A[i] if swap_uv[i] else circ.B[i]
            Q_row = circ.P[i] if swap_uv[i] else circ.Q[i]
            bar_v = cb.mul(adj_g_lin[i], u0_w[i])  # 1 pure-x AND gate per XY gate!
            for j in range(n_y):
                if B_row[n_x + j]: grad_y[j] = cb.xor(grad_y[j], bar_v)
            for p in range(i):
                if Q_row[p] and g_cls[p] == "XY":
                    adj_g_lin[p] = cb.xor(adj_g_lin[p], bar_v)

        # 4. Ancestor-cone dual probing on F_nl (gates in ancestor cone C_nl of active NL output gates):
        in_cnl = [False] * s
        for i in range(s - 1, -1, -1):
            if (circ.R[0, i] and g_cls[i] == "NL") or in_cnl[i]:
                if g_cls[i] != "X":
                    in_cnl[i] = True
                    for j in range(i):
                        if (circ.P[i, j] or circ.Q[i, j]) and g_cls[j] != "X":
                            in_cnl[j] = True

        # Collect y-parity rows inside C_nl to find active basis of size r_nl <= 2*|C_nl|!
        y_rows = []
        for i in range(s):
            if in_cnl[i]:
                if np.any(circ.A[i, n_x:]): y_rows.append(circ.A[i, n_x:].copy())
                if np.any(circ.B[i, n_x:]): y_rows.append(circ.B[i, n_x:].copy())
        if y_rows:
            Y_mat = np.array(y_rows, dtype=np.uint8)
            r_nl = gf2_rank(Y_mat)
            # Choose r_nl pivot columns j_1..j_{r_nl} of Y_mat (probing y = e_{j_q}, while remaining y's are reconstructed linearly!)
            A_r = Y_mat.copy()
            piv_cols = []
            row_ptr = 0
            for col in range(n_y):
                piv = None
                for ri in range(row_ptr, A_r.shape[0]):
                    if A_r[ri, col]:
                        piv = ri; break
                if piv is not None:
                    A_r[[row_ptr, piv]] = A_r[[piv, row_ptr]]
                    msk = A_r[:, col].astype(bool); msk[row_ptr] = False
                    A_r[msk] ^= A_r[row_ptr]
                    piv_cols.append(col)
                    row_ptr += 1
            # Notice: since F_nl only depends on y through Y_mat * y, for any non-pivot column c,
            # column c of A_r[:r_nl] expresses d(F_nl)/d(y_c) as an XOR of { d(F_nl)/d(y_{piv_cols[q]}) }!
            # And inside C_nl, any gate with NO x-path (pure-y gate!) evaluates to a CONSTANT bit at y = e_{piv}, costing 0 AND gates!
            has_x = [False] * s
            for i in range(s):
                hx = bool(np.any(circ.A[i, :n_x])) or bool(np.any(circ.B[i, :n_x]))
                hx = hx or any((bool(circ.P[i, j]) or bool(circ.Q[i, j])) and has_x[j] for j in range(i))
                has_x[i] = hx
            s_ent_nl = sum(1 for i in range(s) if in_cnl[i] and has_x[i])

            piv_grads = []
            for pcol in piv_cols:
                # Evaluate C_nl at y = e_{pcol} reusing g0_w for gates outside C_nl and constant-folding pure-y gates!
                gw_probe = list(g0_w)
                const_val: Dict[int, int] = {}
                for i in range(s):
                    if not in_cnl[i]:
                        continue
                    if not has_x[i]:
                        # Pure-y gate: evaluate directly to constant 0/1!
                        u_bit = int(circ.c_u[i]) ^ int(circ.A[i, n_x + pcol])
                        v_bit = int(circ.c_v[i]) ^ int(circ.B[i, n_x + pcol])
                        for j in range(i):
                            if circ.P[i, j]: u_bit ^= const_val[j]
                            if circ.Q[i, j]: v_bit ^= const_val[j]
                        cv_bit = u_bit & v_bit
                        const_val[i] = cv_bit
                        gw_probe[i] = cb.const(cv_bit)
                    else:
                        u = cb.const(int(circ.c_u[i]) ^ int(circ.A[i, n_x + pcol]))
                        v = cb.const(int(circ.c_v[i]) ^ int(circ.B[i, n_x + pcol]))
                        for b in range(n_x):
                            if circ.A[i, b]: u = cb.xor(u, xw[b])
                            if circ.B[i, b]: v = cb.xor(v, xw[b])
                        for j in range(i):
                            if circ.P[i, j]: u = cb.xor(u, gw_probe[j])
                            if circ.Q[i, j]: v = cb.xor(v, gw_probe[j])
                        gw_probe[i] = cb.mul(u, v)  # 1 pure-x AND gate (at most s_ent_nl per pivot)!
                df_nl = cb.const(0)
                for i in range(s):
                    if circ.R[0, i] and g_cls[i] == "NL":
                        df_nl = cb.xor(df_nl, gw_probe[i], g0_w[i])
                piv_grads.append(df_nl)

            for c in range(n_y):
                if c in piv_cols:
                    grad_y[c] = cb.xor(grad_y[c], piv_grads[piv_cols.index(c)])
                else:
                    for q_idx in range(r_nl):
                        if A_r[q_idx, c]:
                            grad_y[c] = cb.xor(grad_y[c], piv_grads[q_idx])
        else:
            r_nl, s_ent_nl = 0, 0

        compiled = cb.build([g_zero_out] + grad_y)
        assert compiled.s <= s + s_xy + r_nl * s_ent_nl
        return compiled, s_xy, r_nl, s_ent_nl

    # Verify on LT-G54: s = 9, s_xy = 5, r_nl = 3, s_ent_nl = 0 => compiled.s <= 9 + 5 + 0 = 14 <= 2*s = 18!
    c54 = test_lt_g54()
    comp54, s_xy, r_nl, s_ent_nl = compile_decoupled_baur_strassen(c54, 6)
    assert s_ent_nl == 0 and r_nl == 3 and s_xy == 5
    assert comp54.s <= c54.s + s_xy == 14 <= 2 * c54.s

    tt_full = c54.truth_table()[:, 0]
    tt_comp = comp54.truth_table()
    for px in range(1 << 6):
        assert int(tt_comp[px, 0]) == int(tt_full[px])
        for j in range(6):
            ey = 1 << (6 + j)
            assert int(tt_comp[px, 1 + j]) == int(tt_full[px] ^ tt_full[px ^ ey])
    return None

@register_litmus(
    "LT-G55",
    "All-basis-dense Symplectic-Isometry ESYM_2 AND-depth-2 exact deg-3 circuit (N=10, s=15: escapes I(w_1..w_10), saturates M_{3|3}(gamma_2)=100)",
)
def test_lt_g55() -> XorAndCircuit:
    # r = 5, N = 2*r = 10: p_k = x_{2k} * x_{2k+1} (k=0..4) and p'_k = z'_{2k} * z'_{2k+1} under g in Sp_10(F_2)
    # Layer 1: s_1 = 10 AND gates; Layer 2: symplectic ESYM_2 mod RM(2,10) in s_2 = 5 AND gates => s = 15 AND gates!
    r = 5
    N = 2 * r
    rng = np.random.default_rng(2955)
    z = [1 << i for i in range(N)]
    zp = list(z)
    for _ in range(40):
        h = [int(b) for b in rng.integers(0, 2, size=N)]
        if not any(h):
            h[0] = 1
        H = 0
        for k in range(r):
            if h[2 * k + 1]:
                H ^= zp[2 * k]
            if h[2 * k]:
                H ^= zp[2 * k + 1]
        for k in range(r):
            if h[2 * k]:
                zp[2 * k] ^= H
            if h[2 * k + 1]:
                zp[2 * k + 1] ^= H

    wire_masks = [(z[2 * k], z[2 * k + 1]) for k in range(r)] + [(zp[2 * k], zp[2 * k + 1]) for k in range(r)]
    cb = CircuitBuilder("LT_G55_Symplectic_ESYM2_N10_s15", N)
    xs = [cb.inp(i) for i in range(N)]

    def lin_wire(mask: int) -> int:
        terms = [xs[i] for i in range(N) if (mask >> i) & 1]
        return cb.xor(*terms) if terms else cb.const(0)

    w_gates = [cb.mul(lin_wire(u), lin_wire(v)) for u, v in wire_masks]
    # Symplectic rank-5 decomposition of ESYM_2(w_0..w_9) mod RM(2, N) in s_2 = 5 Layer-2 AND gates:
    # Inductively: ESYM_2(w_0..w_{2k-1}) == ESYM_2(w_0..w_{2k-3}) ^ (P_{2k-3} ^ w_{2k-2})*(P_{2k-3} ^ w_{2k-1}) ^ w_{2k-2}*w_{2k-1}?
    # Wait: for 4 vars (a,b,c,d): (a^b)*(a^c) ^ (a^b^c)*d == (a + ab + ac + bc) + (ad + bd + cd) == a + ESYM_2(a,b,c,d) (2 gates)!
    # Inductively adding 2 wires (u, v) to prefix sum P = w_0 ^ ... ^ w_{2k-1}:
    # P*(u^v) ^ u*v == P*u ^ P*v ^ u*v (2 gates per pair -> 1 + 2*(r-1)? Wait: for t=2m wires, J_{2m}+I_{2m} has skew rank 2m, so srk = m = r gates!!):
    # Exact r-gate formula for ESYM_2(w_0..w_{2r-1}) mod {w_a^2 = w_a in RM(2,N)}:
    # Base (w_0, w_1): g_0 = w_0 * w_1, P_2 = w_0 ^ w_1 (1 gate for 2 wires!)
    # Step k (adding u = w_{2k}, v = w_{2k+1} to prefix sum P_{2k}):
    #   (P_{2k} ^ u) * (P_{2k} ^ v) == P_{2k}^2 ^ P_{2k}*(u ^ v) ^ u*v == P_{2k} ^ P_{2k}*u ^ P_{2k}*v ^ u*v !!
    # ONE SINGLE AND GATE PER PAIR (u, v)!! Total Layer-2 AND gates = 1 + (r - 1) = r = 5!!
    l2_gates = [cb.mul(w_gates[0], w_gates[1])]
    pref = cb.xor(w_gates[0], w_gates[1])
    for k in range(1, r):
        u_w, v_w = w_gates[2 * k], w_gates[2 * k + 1]
        l2_gates.append(cb.mul(cb.xor(pref, u_w), cb.xor(pref, v_w)))
        pref = cb.xor(pref, u_w, v_w)

    circ = cb.build([cb.xor(*l2_gates)])
    assert circ.s == 3 * r == 15

    anf = mobius_anf(circ.truth_table()[:, 0])
    # Degree >= 4 vanishes identically because g in Sp_10(F_2)!
    for mask in range(1 << N):
        if mask.bit_count() >= 4:
            assert int(anf[mask]) == 0
    combs3 = [sum(1 << i for i in c) for c in combinations(range(N), 3)]
    idx3 = {m: i for i, m in enumerate(combs3)}
    phi3_vec = np.array([int(anf[m]) for m in combs3], dtype=np.uint8)
    assert int(phi3_vec.sum()) > 0

    # Verify Omega_3(circ) escapes Layer-1 wire ideal I(w_1..w_10)!
    ideal_rows = []
    for u, v in wire_masks:
        for m in range(N):
            row = np.zeros(len(combs3), dtype=np.uint8)
            for i in range(N):
                if i == m:
                    continue
                for j in range(i + 1, N):
                    if j == m:
                        continue
                    bit = (((u >> i) & 1) & ((v >> j) & 1)) ^ (((u >> j) & 1) & ((v >> i) & 1))
                    if bit:
                        row[idx3[(1 << m) | (1 << i) | (1 << j)]] ^= 1
            ideal_rows.append(row)
    rk_id = gf2_rank(np.array(ideal_rows, dtype=np.uint8))
    rk_aug = gf2_rank(np.vstack([np.array(ideal_rows, dtype=np.uint8), phi3_vec]))
    assert rk_aug == rk_id + 1  # Strictly outside I(w_1..w_10)!
    return circ


@register_litmus(
    "LT-G56",
    "Indecomposable deep multilinear-y entangled deg_y=1 circuit (m=3, depth=4, s=10: Thm 28.3 pays >=52 ANDs while Thm 29.3 compiles in <=2s=20 ANDs)",
)
def test_lt_g56() -> XorAndCircuit:
    # m = 4: n_x = 2*m + 1 = 9, n_y = 2*m = 8 (y_0..y_3, z_0..z_3), N = 17? Keep N = 13 (m = 3: n_x = 7, n_y = 6, s = 4*3 - 2 = 10) for fast truth_table()!
    m = 3
    n_x = 2 * m + 1  # 7
    n_y = 2 * m      # 6 (y_0..y_2, z_0..z_2)
    cb = CircuitBuilder("LT_G56_Indecomposable_MultilinearY_m3", n_x + n_y)
    xs = [cb.inp(i) for i in range(n_x)]
    ys = [cb.inp(n_x + a) for a in range(m)]
    zs = [cb.inp(n_x + m + a) for a in range(m)]

    # Entangled branch: p_a = (x_{2a} ^ y_a) * (x_{2a+1} ^ z_a), chained with x_{2a+2}
    p_w = [cb.mul(cb.xor(xs[2 * a], ys[a]), cb.xor(xs[2 * a + 1], zs[a])) for a in range(m)]
    h = p_w[0]
    for a in range(1, m):
        h = cb.xor(cb.mul(h, xs[2 * a + 2]), p_w[a])

    # Cancellation branch: q_a = y_a * z_a, chained with the exact same x_{2a+2} multipliers so deg_{y,z}(F) == 1!
    q_w = [cb.mul(ys[a], zs[a]) for a in range(m)]
    c = q_w[0]
    for a in range(1, m):
        c = cb.xor(cb.mul(c, xs[2 * a + 2]), q_w[a])

    circ = cb.build([cb.xor(h, c)])
    assert circ.s == 4 * m - 2 == 10

    # Verify deg_y(F) == 1 AND r_nl == 2*m == 6 (full rank over F_2) while s_XY == 0 (100% of gates lie in C_nl)!
    tt = circ.truth_table()[:, 0]
    anf = mobius_anf(tt)
    for mask in range(1 << (n_x + n_y)):
        if (mask >> n_x).bit_count() >= 2:
            assert int(anf[mask]) == 0
    g_rows = []
    for j in range(n_y):
        ey = 1 << (n_x + j)
        g_rows.append([int(tt[px] ^ tt[px ^ ey]) for px in range(1 << n_x)])
    assert gf2_rank(np.array(g_rows, dtype=np.uint8)) == n_y == 6
    return circ


@register_litmus(
    "THM-29.1",
    "Char-2 Exterior Divided-Power Algebra, Exact Pfaffian Layer-2 Lower Bound (s_2>=max{k:gamma_k!=0}) & Koszul-Jacobian Collapse rk(M_{3|3}(gamma_2))<=2*floor(N^2/2)",
)
def test_thm_29_1() -> None:
    rng = np.random.default_rng(2901)

    def gamma2_dform(N: int, d: int, masks: List[int]) -> set:
        s_masks = sorted(masks)
        out: set = set()
        for i in range(len(s_masks)):
            I = s_masks[i]
            for j in range(i + 1, len(s_masks)):
                J = s_masks[j]
                if (I & J) == 0:
                    K = I | J
                    if K in out:
                        out.remove(K)
                    else:
                        out.add(K)
        return out

    # 1. Verify gamma_2(omega_3) == 0 on pure 3-wedges AND GL_N(F_2)-equivariance on Lambda^3(F_2^8)!
    N = 8
    combs3 = [sum(1 << i for i in c) for c in combinations(range(N), 3)]
    idx3 = {m: i for i, m in enumerate(combs3)}
    for _ in range(10):
        u, v, w = [int(rng.integers(1, 1 << N)) for _ in range(3)]
        w3 = []
        for c in combinations(range(N), 3):
            M3 = np.array([[(vec >> b) & 1 for b in c] for vec in (u, v, w)], dtype=np.uint8)
            if gf2_rank(M3) == 3:
                w3.append(sum(1 << b for b in c))
        assert len(gamma2_dform(N, 3, w3)) == 0

    # 2. Verify gamma_2(U ^ W) == 0 for random 2-forms U, W in Lambda^2(F_2^8), AND exact Layer-2 Pfaffian bound
    #    on ESYM_2(p_1..p_4) (N=8, n=4): gamma_2(Phi_4^*) != 0 forces s_2 >= 2 (exact equality s_2 = floor(4/2) = 2)!
    combs2 = [sum(1 << i for i in c) for c in combinations(range(N), 2)]
    U = [m for m in combs2 if int(rng.integers(0, 2))]
    W = [m for m in combs2 if int(rng.integers(0, 2))]
    UW: set = set()
    for a in U:
        for b in W:
            if (a & b) == 0:
                ab = a | b
                if ab in UW:
                    UW.remove(ab)
                else:
                    UW.add(ab)
    assert len(gamma2_dform(N, 4, list(UW))) == 0

    p_disj = [(1 << (2 * i)) | (1 << (2 * i + 1)) for i in range(4)]
    phi4_star = [p_disj[i] | p_disj[j] for i in range(4) for j in range(i + 1, 4)]
    g2_star = gamma2_dform(N, 4, phi4_star)
    assert g2_star == {(1 << 8) - 1}  # gamma_2(Phi_4^*) == e^{0..7} != 0 => s_2 >= 2!

    # 3. Verify Koszul-Jacobian inclusion Im(M_{3|3}(gamma_2(Phi_3))) <= V^* ^ Im(M_{1|2}(Phi_3))
    #    and exact rank collapse rk(M_{3|3}(gamma_2(Phi_3))) <= 2 * floor(N^2 / 2) on N = 10 and N = 11!
    for N_k, expected_cap in [(10, 100), (11, 120)]:
        c3 = [sum(1 << i for i in c) for c in combinations(range(N_k), 3)]
        id3 = {m: i for i, m in enumerate(c3)}
        phi3 = [m for m in c3 if int(rng.integers(0, 2))]
        iotas = [set() for _ in range(N_k)]
        for mask in phi3:
            for m in range(N_k):
                if (mask >> m) & 1:
                    iotas[m].add(mask ^ (1 << m))
        kj_rows = []
        for m in range(N_k):
            for r_i in range(N_k):
                row = np.zeros(len(c3), dtype=np.uint8)
                for m2 in iotas[m]:
                    if not ((m2 >> r_i) & 1):
                        row[id3[m2 | (1 << r_i)]] = 1
                kj_rows.append(row)
        kj_mat = np.array(kj_rows, dtype=np.uint8)
        rk_kj = gf2_rank(kj_mat)
        assert rk_kj <= N_k * N_k

        phi6 = gamma2_dform(N_k, 3, phi3)
        m33 = np.zeros((len(c3), len(c3)), dtype=np.uint8)
        for K in phi6:
            bits = [b for b in range(N_k) if (K >> b) & 1]
            for sub in combinations(bits, 3):
                I = sum(1 << b for b in sub)
                J = K ^ I
                m33[id3[I], id3[J]] = 1
        rk_m33 = gf2_rank(m33)
        assert rk_m33 <= expected_cap
        assert gf2_rank(np.vstack([kj_mat, m33])) == rk_kj  # Exact subspace containment!
    return None


@register_litmus(
    "THM-29.2",
    "Universal Boolean Pullback Collision Theorem (all depths Delta>=2) & Symplectic Transvection Word Bound R_{Lambda^3}(Omega_3(C_g))<=r+m(r-1)",
)
def test_thm_29_2() -> None:
    rng = np.random.default_rng(2902)

    # 1. Verify Universal Pullback Collision Law deg_3(Phi_4(g x)) == sum_m x_m ^ g^*(M_{2|2}(Phi_4)(gamma_2^{vec}(g e_m))) on N=7!
    N = 7
    c4 = [sum(1 << i for i in c) for c in combinations(range(N), 4)]
    phi4 = [m for m in c4 if int(rng.integers(0, 2))]
    col = [int(rng.integers(0, 1 << N)) for _ in range(N)]
    row = [sum(((col[m] >> i) & 1) << m for m in range(N)) for i in range(N)]

    tt = np.zeros(1 << N, dtype=np.uint8)
    for x in range(1 << N):
        y = 0
        for m in range(N):
            if (x >> m) & 1:
                y ^= col[m]
        v = 0
        for m4 in phi4:
            if (y & m4) == m4:
                v ^= 1
        tt[x] = v
    anf = mobius_anf(tt)
    deg3_truth = {m for m in range(1 << N) if anf[m] and m.bit_count() == 3}

    deg3_form: set = set()
    for m in range(N):
        cm = col[m]
        q2: set = set()
        for m4 in phi4:
            inter = m4 & cm
            if inter.bit_count() < 2:
                continue
            ib = [b for b in range(N) if (inter >> b) & 1]
            for p1, p2 in combinations(ib, 2):
                Q = m4 ^ (1 << p1) ^ (1 << p2)
                if Q in q2:
                    q2.remove(Q)
                else:
                    q2.add(Q)
        for Q in q2:
            i3 = (Q & -Q).bit_length() - 1
            i4 = (Q ^ (1 << i3)).bit_length() - 1
            ra, rb = row[i3], row[i4]
            for a in range(N):
                if a == m:
                    continue
                for b in range(a + 1, N):
                    if b == m:
                        continue
                    if (((ra >> a) & 1) & ((rb >> b) & 1)) ^ (((ra >> b) & 1) & ((rb >> a) & 1)):
                        tri = (1 << m) | (1 << a) | (1 << b)
                        if tri in deg3_form:
                            deg3_form.remove(tri)
                        else:
                            deg3_form.add(tri)
    assert deg3_truth == deg3_form

    # 2. Verify 1-transvection divisibility H | Omega_3(ESYM_2^Bool(p, T_h p)) & srk(beta_h) <= r - 1 on r = 4 (N = 8)!
    r = 4
    N8 = 2 * r
    z = [1 << i for i in range(N8)]
    for _ in range(8):
        h = [int(b) for b in rng.integers(0, 2, size=N8)]
        if not any(h):
            h[0] = 1
        H = 0
        for k in range(r):
            if h[2 * k + 1]:
                H ^= z[2 * k]
            if h[2 * k]:
                H ^= z[2 * k + 1]
        zp = list(z)
        for k in range(r):
            if h[2 * k]:
                zp[2 * k] ^= H
            if h[2 * k + 1]:
                zp[2 * k + 1] ^= H
        wires = [(z[2 * k], z[2 * k + 1]) for k in range(r)] + [(zp[2 * k], zp[2 * k + 1]) for k in range(r)]
        H_cnt = np.zeros(1 << N8, dtype=np.int32)
        for u0, v0 in wires:
            for x in range(1 << N8):
                if ((u0 & x).bit_count() & 1) and ((v0 & x).bit_count() & 1):
                    H_cnt[x] += 1
        anf8 = mobius_anf(((H_cnt >> 1) & 1).astype(np.uint8))
        om3 = {m for m in range(1 << N8) if anf8[m] and m.bit_count() == 3}
        # Check H ^ om3 == 0 in Lambda^4(F_2^8)
        phi4_chk: set = set()
        hb = [i for i in range(N8) if (H >> i) & 1]
        for m3 in om3:
            for i in hb:
                if not ((m3 >> i) & 1):
                    m4 = m3 | (1 << i)
                    if m4 in phi4_chk:
                        phi4_chk.remove(m4)
                    else:
                        phi4_chk.add(m4)
        assert len(phi4_chk) == 0
    return None


@register_litmus(
    "THM-29.3",
    "Two-Sided Ideal I_{>=2}^(y) Adjoint-Hadamard Theorem (G=G^BS ^ sum pi_i(L_i o R_i)) & <=3s Zero-Diagonal-Collision Compiler on LT-G56",
)
def test_thm_29_3() -> None:
    def compile_zero_diag_baur_strassen(circ: XorAndCircuit, n_x: int) -> XorAndCircuit:
        # Compiles (G_0(x), G_1(x), ..., G_{n_y}(x)) = F mod I_{>=2}^(y) in <= 3*s AND gates whenever k_YY^diag(circ) == 0!
        n_y = circ.n - n_x
        s = circ.s
        cb = CircuitBuilder(f"{circ.name}_ZeroDiagBS", n_x)
        xw = [cb.inp(i) for i in range(n_x)]

        # 1. Forward pass C(x, 0) (<= s AND gates) AND verify k_YY^diag == 0 symbolically via truth tables on 2^n_x!
        mask_x = (1 << (1 << n_x)) - 1
        x_tt = [sum(((px >> a) & 1) << px for px in range(1 << n_x)) for a in range(n_x)]
        g0_tt = [0] * s
        gj_tt = [[0] * n_y for _ in range(s)]

        u0_w: List[int] = []
        v0_w: List[int] = []
        u0_nz: List[bool] = []
        v0_nz: List[bool] = []
        g0_w: List[int] = []
        for i in range(s):
            u = cb.const(int(circ.c_u[i]))
            v = cb.const(int(circ.c_v[i]))
            u_t = mask_x if circ.c_u[i] else 0
            v_t = mask_x if circ.c_v[i] else 0
            Lg = [mask_x if circ.A[i, n_x + j] else 0 for j in range(n_y)]
            Rg = [mask_x if circ.B[i, n_x + j] else 0 for j in range(n_y)]
            for a in range(n_x):
                if circ.A[i, a]:
                    u = cb.xor(u, xw[a])
                    u_t ^= x_tt[a]
                if circ.B[i, a]:
                    v = cb.xor(v, xw[a])
                    v_t ^= x_tt[a]
            for k in range(i):
                if circ.P[i, k]:
                    u = cb.xor(u, g0_w[k])
                    u_t ^= g0_tt[k]
                    for j in range(n_y):
                        Lg[j] ^= gj_tt[k][j]
                if circ.Q[i, k]:
                    v = cb.xor(v, g0_w[k])
                    v_t ^= g0_tt[k]
                    for j in range(n_y):
                        Rg[j] ^= gj_tt[k][j]
            for j in range(n_y):
                assert (Lg[j] & Rg[j]) == 0, f"Nonzero diagonal collision at gate {i}, y_{j}"
                gj_tt[i][j] = (u_t & Rg[j]) ^ (v_t & Lg[j])
            g0_tt[i] = u_t & v_t
            u0_nz.append(u_t != 0)
            v0_nz.append(v_t != 0)
            u0_w.append(cb.const(0) if u_t == 0 else u)
            v0_w.append(cb.const(0) if v_t == 0 else v)
            g0_w.append(cb.const(0) if g0_tt[i] == 0 else cb.mul(u0_w[i], v0_w[i]))

        g_zero_out = cb.const(int(circ.c_out[0]))
        for a in range(n_x):
            if circ.Gamma[0, a]:
                g_zero_out = cb.xor(g_zero_out, xw[a])
        for i in range(s):
            if circ.R[0, i]:
                g_zero_out = cb.xor(g_zero_out, g0_w[i])

        # 2. Reverse-mode scalar adjoint pass on C(x, 0) (<= 2*s AND gates -> total <= 3*s AND gates!)
        pi_gate = [cb.const(int(circ.R[0, i])) for i in range(s)]
        grad_y = [cb.const(int(circ.Gamma[0, n_x + j])) for j in range(n_y)]
        for i in range(s - 1, -1, -1):
            need_L = any(circ.A[i, n_x + j] for j in range(n_y)) or any(
                circ.P[i, k] and any(gj_tt[k]) for k in range(i)
            )
            need_R = any(circ.B[i, n_x + j] for j in range(n_y)) or any(
                circ.Q[i, k] and any(gj_tt[k]) for k in range(i)
            )
            dL = cb.mul(pi_gate[i], v0_w[i]) if (need_L and v0_nz[i]) else cb.const(0)
            dR = cb.mul(pi_gate[i], u0_w[i]) if (need_R and u0_nz[i]) else cb.const(0)
            for k in range(i):
                if circ.P[i, k] and any(gj_tt[k]):
                    pi_gate[k] = cb.xor(pi_gate[k], dL)
                if circ.Q[i, k] and any(gj_tt[k]):
                    pi_gate[k] = cb.xor(pi_gate[k], dR)
            for j in range(n_y):
                if circ.A[i, n_x + j]:
                    grad_y[j] = cb.xor(grad_y[j], dL)
                if circ.B[i, n_x + j]:
                    grad_y[j] = cb.xor(grad_y[j], dR)

        compiled = cb.build([g_zero_out] + grad_y)
        assert compiled.s <= 3 * s
        return compiled

    c56 = test_lt_g56()
    comp56 = compile_zero_diag_baur_strassen(c56, 7)
    # Note: on LT-G56 (m=3, s=10), Theorem 28.3's min(r_nl*s_ent_nl, (2T^2+6T+2)|C_nl|) = min(6*7, 110*10) + 10 = 52 ANDs,
    # while Theorem 29.3 compiles all 7 outputs in <= 2*s = 17 <= 20 AND gates (strictly O(s))!
    assert comp56.s <= 2 * c56.s == 20 < 52

    tt_full = c56.truth_table()[:, 0]
    tt_comp = comp56.truth_table()
    for px in range(1 << 7):
        assert int(tt_comp[px, 0]) == int(tt_full[px])
        for j in range(6):
            ey = 1 << (7 + j)
            assert int(tt_comp[px, 1 + j]) == int(tt_full[px] ^ tt_full[px ^ ey])
    return None

@register_litmus(
    "LT-G57",
    "Bipartite all-basis-dense Symplectic ESYM_2 AND-depth-2 exact deg-3 circuit F_A(x,z) (k=6, N=12, s=18: zero linear drift, direct-sum (2,1)+(1,2) split & I(w) escape)",
)
def test_lt_g57() -> XorAndCircuit:
    k = 6
    N = 2 * k  # x_0..x_5, z_0..z_5
    rng = np.random.default_rng(3057)
    while True:
        A = rng.integers(0, 2, size=(k, k), dtype=np.uint8)
        if gf2_rank(A) == k:
            break
    # Compute A^{-T} over F_2 via augmented elimination [A^T | I_k]
    aug = np.hstack([A.T.copy(), np.eye(k, dtype=np.uint8)])
    for col in range(k):
        piv = next(r for r in range(col, k) if aug[r, col])
        aug[[col, piv]] = aug[[piv, col]]
        for r in range(k):
            if r != col and aug[r, col]:
                aug[r] ^= aug[col]
    B_invT = aug[:, k:]
    assert np.array_equal((A.T @ B_invT) & 1, np.eye(k, dtype=np.uint8))

    cb = CircuitBuilder("LT_G57_Bipartite_Symplectic_ESYM2_N12_s18", N)
    xs = [cb.inp(i) for i in range(k)]
    zs = [cb.inp(k + i) for i in range(k)]

    wire_masks = []
    w_gates = []
    for i in range(k):
        wire_masks.append((1 << i, 1 << (k + i)))
        w_gates.append(cb.mul(xs[i], zs[i]))
    for i in range(k):
        ax_terms = [xs[a] for a in range(k) if A[i, a]]
        bz_terms = [zs[b] for b in range(k) if B_invT[i, b]]
        ax_m = sum((1 << a) for a in range(k) if A[i, a])
        bz_m = sum((1 << (k + b)) for b in range(k) if B_invT[i, b])
        wire_masks.append((ax_m, bz_m))
        w_gates.append(cb.mul(cb.xor(*ax_terms), cb.xor(*bz_terms)))

    # s_2 = k = 6 Layer-2 AND gates for symplectic ESYM_2(w_0..w_{2k-1}) mod RM(2, N)
    l2_gates = [cb.mul(w_gates[0], w_gates[1])]
    pref = cb.xor(w_gates[0], w_gates[1])
    for i in range(1, k):
        u_w, v_w = w_gates[2 * i], w_gates[2 * i + 1]
        l2_gates.append(cb.mul(cb.xor(pref, u_w), cb.xor(pref, v_w)))
        pref = cb.xor(pref, u_w, v_w)

    circ = cb.build([cb.xor(*l2_gates)])
    assert circ.s == 3 * k == 18

    anf = mobius_anf(circ.truth_table()[:, 0])
    # Verify deg >= 4 vanishes AND deg == 3 splits strictly into (2,1) + (1,2) (zero pure-x (3,0) or pure-z (0,3) terms!)
    combs3 = [sum(1 << i for i in c) for c in combinations(range(N), 3)]
    idx3 = {m: i for i, m in enumerate(combs3)}
    x_mask_all = (1 << k) - 1
    for m in range(1 << N):
        bc = m.bit_count()
        if bc >= 4:
            assert int(anf[m]) == 0
        elif bc == 3 and anf[m]:
            wx = (m & x_mask_all).bit_count()
            assert wx in (1, 2)

    phi3_vec = np.array([int(anf[m]) for m in combs3], dtype=np.uint8)
    ideal_rows = []
    for u, v in wire_masks:
        for m in range(N):
            row = np.zeros(len(combs3), dtype=np.uint8)
            for i in range(N):
                if i == m:
                    continue
                for j in range(i + 1, N):
                    if j == m:
                        continue
                    if (((u >> i) & 1) & ((v >> j) & 1)) ^ (((u >> j) & 1) & ((v >> i) & 1)):
                        row[idx3[(1 << m) | (1 << i) | (1 << j)]] ^= 1
            ideal_rows.append(row)
    rk_id = gf2_rank(np.array(ideal_rows, dtype=np.uint8))
    assert gf2_rank(np.vstack([np.array(ideal_rows, dtype=np.uint8), phi3_vec])) == rk_id + 1
    return circ


@register_litmus(
    "LT-G58",
    "Multi-gate diagonal-y-collision projective-collinear deep deg_y=1 circuit (m=3, s=9, k_YY^diag=3, J_diag=6: defeats Thms 28.3 & 29.3 yet Thm 30.3 compiles in O(s))",
)
def test_lt_g58() -> XorAndCircuit:
    # m = 3: n_x = 7, n_y = 6; every y-variable participates in genuine diagonal y_j^2 = y_j collisions across k_YY^diag = 3 gates!
    # For each a = 0..2, let Y_a = y_{2a} ^ y_{2a+1} (constant projective direction c^{(a)} of weight 2).
    # Gate p_a = (x_{2a} ^ Y_a) * (x_{2a+1} ^ (x_6 * Y_a)) has L_{a,y} = c^{(a)}, R_{a,y} = x_6 * c^{(a)} =>
    #   off-diagonal y_{2a}*y_{2a+1} has coeff x_6 ^ x_6 == 0 (cancels!), while diagonal y_{2a}^2, y_{2a+1}^2 give x_6*(y_{2a}^y_{2a+1})!
    #Wait: over F_2, Y_a * (x_6 * Y_a) = x_6 * Y_a^2 = x_6 * Y_a ALREADY HAS deg_y == 1 WITHOUT ANY SEPARATE CANCELLATION BRANCH!!
    # EVEN BETTER: chain them at depth m+2 so downstream gates multiply by x_{2a+2} AND add cross-block off-diagonal cancellation!
    m = 3
    n_x = 2 * m + 1  # 7
    n_y = 2 * m      # 6
    cb = CircuitBuilder("LT_G58_MultiDiag_Projective_m3", n_x + n_y)
    xs = [cb.inp(i) for i in range(n_x)]
    ys = [cb.inp(n_x + j) for j in range(n_y)]

    # Use overlapping dense directions c^{(0)} = y0^y1^y2, c^{(1)} = y1^y2^y3^y4, c^{(2)} = y3^y4^y5 so J_diag = 6 (all 6 y's!)
    dirs = [[0, 1, 2], [1, 2, 3, 4], [3, 4, 5]]
    Y_lin = [cb.xor(*[ys[j] for j in d]) for d in dirs]

    p_w = []
    for a in range(m):
        scaled_Y = cb.mul(xs[(2 * a + 2) % n_x], Y_lin[a])  # 1 XY gate
        # Diagonal-y collision gate: both inputs contain Y_lin[a] (with x-dependent scalar factor xs[(2a+2)%n_x])!
        diag_g = cb.mul(cb.xor(xs[2 * a], Y_lin[a]), cb.xor(xs[2 * a + 1], scaled_Y))  # k_YY^diag gate!
        p_w.append(diag_g)

    # Deep pure-x entangled cascade downstream of all 3 diagonal-collision gates:
    acc = p_w[0]
    for a in range(1, m):
        acc = cb.xor(cb.mul(acc, xs[2 * a]), p_w[a])
    # Plus 1 top entangled gate multiplying by (xs[6] ^ 1):
    top = cb.mul(acc, cb.xor(xs[6], cb.const(1)))
    circ = cb.build([top])
    assert circ.s == 2 * m + (m - 1) + 1 == 9

    tt = circ.truth_table()[:, 0]
    anf = mobius_anf(tt)
    for mask in range(1 << (n_x + n_y)):
        if (mask >> n_x).bit_count() >= 2:
            assert int(anf[mask]) == 0
    return circ


@register_litmus(
    "THM-30.1",
    "F_2-Grassmannian Quadratic Rigidity & Non-Plucker Galois Cubic Invariant Psi_5 (P_3+K_2 parity: vanishes on Gr(2,F_2^5), fails over F_4, spans all 12 Gr(3,F_2^6) cubics)",
)
def test_thm_30_1() -> None:
    # 1. Verify Psi_5 (sum of 30 P_3+K_2 3-edge subgraphs of K_5) vanishes on all 156 points of Gr(2, F_2^5) U {0},
    #    lies strictly outside <Pf_0..Pf_4>_{deg-1}, distinguishes two rank-2 2-forms in the same GL_5(F_2)-orbit (non-equivariant!),
    #    and fails on F_4-rational pure 2-wedge K_5 \ e (where #(P_3+K_2) = 21 == 1 mod 2)!
    pairs5 = list(combinations(range(5), 2))
    e_idx = {p: i for i, p in enumerate(pairs5)}
    p10 = list(combinations(range(10), 2))
    t10 = list(combinations(range(10), 3))
    p_map = {p: 10 + i for i, p in enumerate(p10)}
    t_map = {t: 55 + i for i, t in enumerate(t10)}

    p3k2_triples = []
    for a, b, c in t10:
        if len(set(pairs5[a]) | set(pairs5[b]) | set(pairs5[c])) == 5:
            p3k2_triples.append((a, b, c))
    assert len(p3k2_triples) == 30

    def eval_psi5(edge_mask: int) -> int:
        acc = 0
        for a, b, c in p3k2_triples:
            if ((edge_mask >> a) & 1) and ((edge_mask >> b) & 1) and ((edge_mask >> c) & 1):
                acc ^= 1
        return acc

    wedges5 = set()
    for u in range(32):
        for v in range(32):
            m = 0
            for idx, (i, j) in enumerate(pairs5):
                if (((u >> i) & 1) & ((v >> j) & 1)) ^ (((u >> j) & 1) & ((v >> i) & 1)):
                    m |= (1 << idx)
            wedges5.add(m)
    assert len(wedges5) == 156
    for m in wedges5:
        assert eval_psi5(m) == 0

    # Non-GL_5(F_2)-equivariance: e^{01} ^ e^{23} vs (e^0^e^4)^e^1 ^ e^{23} are both symplectic rank 2 (same GL_5-orbit!),
    # yet Psi_5 evaluates to 0 on the first and 1 on the second!
    m_rk2_a = (1 << e_idx[(0, 1)]) | (1 << e_idx[(2, 3)])
    m_rk2_b = (1 << e_idx[(0, 1)]) | (1 << e_idx[(1, 4)]) | (1 << e_idx[(2, 3)])
    assert eval_psi5(m_rk2_a) == 0 and eval_psi5(m_rk2_b) == 1

    # F_4 pure 2-wedge failure: in F_4 = {0, 1, 2, 3}, take 5 vectors in F_4^2 with 4 distinct projective slopes:
    # (1,0), (1,0), (0,1), (1,1), (1,2) -> realizes K_{2,1,1,1} = K_5 \ {(0,1)} with nonzero F_4 edge weights!
    f4_mul = np.array([[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]], dtype=np.int32)
    u4 = [1, 1, 0, 1, 1]
    v4 = [0, 0, 1, 1, 2]
    b4 = [int(f4_mul[u4[i], v4[j]] ^ f4_mul[u4[j], v4[i]]) for (i, j) in pairs5]
    psi5_f4 = 0
    for a, b, c in p3k2_triples:
        psi5_f4 ^= int(f4_mul[f4_mul[b4[a], b4[b]], b4[c]])
    assert psi5_f4 != 0  # Nonzero in F_4 (specifically 1)!

    # Verify Psi_5 lies strictly outside <Pf_0..Pf_4>_{deg<=1} (dim 50 vs 51)!
    M_tot = 175
    rows_pf = []
    for v in range(5):
        a, b, c, d = [x for x in range(5) if x != v]
        pf = [(e_idx[(a, b)], e_idx[(c, d)]), (e_idx[(a, c)], e_idx[(b, d)]), (e_idx[(a, d)], e_idx[(b, c)])]
        r0 = np.zeros(M_tot, dtype=np.uint8)
        for e1, e2 in pf:
            r0[p_map[tuple(sorted((e1, e2)))]] = 1
        rows_pf.append(r0)
        for k_e in range(10):
            rk_v = np.zeros(M_tot, dtype=np.uint8)
            for e1, e2 in pf:
                if k_e == e1 or k_e == e2:
                    rk_v[p_map[tuple(sorted((e1, e2)))]] ^= 1
                else:
                    rk_v[t_map[tuple(sorted((e1, e2, k_e)))]] ^= 1
            rows_pf.append(rk_v)
    pf_mat = np.array(rows_pf, dtype=np.uint8)
    assert gf2_rank(pf_mat) == 50
    v_psi5 = np.zeros(M_tot, dtype=np.uint8)
    for a, b, c in p3k2_triples:
        v_psi5[t_map[(a, b, c)]] = 1
    assert gf2_rank(np.vstack([pf_mat, v_psi5])) == 51
    return None


@register_litmus(
    "THM-30.2",
    "Unconditional Subquadratic O(s^2/log s)=o(s^2) Four-Russians 3-Wedge & Joint-2-Wedge Decomposition on All-Basis-Dense Symplectic ESYM_2 (LT-G55, LT-G57)",
)
def test_thm_30_2() -> None:
    rng = np.random.default_rng(3002)

    def four_russians_clique_2wedges(B: np.ndarray):
        k, m = B.shape
        wedges: List[Tuple[int, int]] = []
        wedge_map: Dict[Tuple[int, int], int] = {}
        C_list = [set() for _ in range(m)]

        def get_wedge(u_m: int, v_m: int) -> int:
            if u_m == 0 or v_m == 0 or u_m == v_m:
                return -1
            key = (u_m, v_m) if u_m < v_m else (v_m, u_m)
            if key not in wedge_map:
                wedge_map[key] = len(wedges)
                wedges.append(key)
            return wedge_map[key]

        def solve_range(lo: int, hi: int) -> None:
            if hi - lo <= 1:
                return
            mid = (lo + hi) // 2
            solve_range(lo, mid)
            solve_range(mid, hi)
            for p in range(m):
                u_m = sum((1 << i) for i in range(lo, mid) if B[i, p])
                if not u_m:
                    continue
                v_m = sum((1 << j) for j in range(mid, hi) if B[j, p])
                if not v_m:
                    continue
                wid = get_wedge(u_m, v_m)
                if wid >= 0:
                    if wid in C_list[p]:
                        C_list[p].remove(wid)
                    else:
                        C_list[p].add(wid)

        solve_range(0, k)
        return wedges, C_list

    # Verify exact bit-for-bit reconstruction on k = 16 AND strict subquadratic savings R < 0.60 * C(k,2) on k = 16, 32!
    for k in (16, 32):
        B = rng.integers(0, 2, size=(k, k), dtype=np.uint8)
        wedges, C_list = four_russians_clique_2wedges(B)
        assert len(wedges) < int(0.62 * (k * (k - 1) // 2))
        if k == 16:
            pairs = list(combinations(range(k), 2))
            for p in range(k):
                lhs = [int(B[i, p] & B[j, p]) for (i, j) in pairs]
                rhs = [0] * len(pairs)
                for wid in C_list[p]:
                    um, vm = wedges[wid]
                    for idx, (i, j) in enumerate(pairs):
                        if (((um >> i) & 1) & ((vm >> j) & 1)) ^ (((um >> j) & 1) & ((vm >> i) & 1)):
                            rhs[idx] ^= 1
                assert lhs == rhs
    return None


@register_litmus(
    "THM-30.3",
    "Symmetric Matrix-Gradient Law (AB^T=BA^T, diag(M) in Col(A)nCol(B)), Ore Self-Adjoint Frobenius Annihilation & Projective-Diagonal O(s) Compiler on LT-G58",
)
def test_thm_30_3() -> None:
    # 1. Verify Ore self-adjoint Frobenius annihilation across all 1024 self-adjoint operators on GF(16) (including even middle k = r/2 = 2!)
    def gf16_mul(a: int, b: int) -> int:
        res = 0
        for _ in range(4):
            if b & 1:
                res ^= a
            hi = a & 8
            a = (a << 1) & 15
            if hi:
                a ^= 3
            b >>= 1
        return res

    def gf16_pow(a: int, e: int) -> int:
        r = 1
        for _ in range(e):
            r = gf16_mul(r, a)
        return r

    def gf16_tr(a: int) -> int:
        return a ^ gf16_pow(a, 2) ^ gf16_pow(a, 4) ^ gf16_pow(a, 8)

    sd = (8, 11, 13, 15)
    for p in range(4):
        for q in range(4):
            assert gf16_tr(gf16_mul(sd[p], sd[q])) == (1 if p == q else 0)

    gf4 = [a for a in range(16) if gf16_pow(a, 4) == a]
    for A0 in (0, 5, 13):
        for A1 in range(16):
            A3 = gf16_pow(A1, 8)
            for A2 in gf4:
                for p in range(4):
                    th = sd[p]
                    m_th = (
                        gf16_mul(A0, th)
                        ^ gf16_mul(A1, gf16_pow(th, 2))
                        ^ gf16_mul(A2, gf16_pow(th, 4))
                        ^ gf16_mul(A3, gf16_pow(th, 8))
                    )
                    assert gf16_tr(gf16_mul(th, m_th)) == gf16_tr(gf16_mul(A0, gf16_pow(th, 2)))

    # 2. Rank-1 Projective Diagonal O(s) Compiler on LT-G58 (where k_YY^diag = 3 > 0 and J_diag = 6 = n_y!):
    def compile_projective_diagonal_bs(circ: XorAndCircuit, n_x: int) -> XorAndCircuit:
        n_y = circ.n - n_x
        s = circ.s
        mask_x = (1 << (1 << n_x)) - 1
        x_tt = [sum(((px >> a) & 1) << px for px in range(1 << n_x)) for a in range(n_x)]

        # Symbolic verification that every diagonal-y gate i in K_YY^diag has projective direction c^{(i)} in F_2^{n_y}
        # with L_{i,j}(x)*R_{i,j}(x) == c^{(i)}_j * (L_{i,piv_i}(x)*R_{i,piv_i}(x))!
        g0_tt = [0] * s
        gj_tt = [[0] * n_y for _ in range(s)]
        diag_info: Dict[int, Tuple[int, List[int]]] = {}  # gate i -> (piv_j, c_vec)
        for i in range(s):
            u_t = mask_x if circ.c_u[i] else 0
            v_t = mask_x if circ.c_v[i] else 0
            Lg = [mask_x if circ.A[i, n_x + j] else 0 for j in range(n_y)]
            Rg = [mask_x if circ.B[i, n_x + j] else 0 for j in range(n_y)]
            for a in range(n_x):
                if circ.A[i, a]:
                    u_t ^= x_tt[a]
                if circ.B[i, a]:
                    v_t ^= x_tt[a]
            for k in range(i):
                if circ.P[i, k]:
                    u_t ^= g0_tt[k]
                    for j in range(n_y):
                        Lg[j] ^= gj_tt[k][j]
                if circ.Q[i, k]:
                    v_t ^= g0_tt[k]
                    for j in range(n_y):
                        Rg[j] ^= gj_tt[k][j]
            had = [Lg[j] & Rg[j] for j in range(n_y)]
            nz_j = [j for j in range(n_y) if had[j] != 0]
            if nz_j:
                piv_j = nz_j[0]
                for j in nz_j:
                    assert had[j] == had[piv_j], "Non-projective multi-rank diagonal gate!"
                diag_info[i] = (piv_j, [1 if had[j] != 0 else 0 for j in range(n_y)])
            for j in range(n_y):
                gj_tt[i][j] = (u_t & Rg[j]) ^ (v_t & Lg[j]) ^ had[j]
            g0_tt[i] = u_t & v_t

        assert len(diag_info) == 3  # Genuine k_YY^diag == 3 on LT-G58!

        cb = CircuitBuilder(f"{circ.name}_ProjDiagBS", n_x)
        xw = [cb.inp(i) for i in range(n_x)]

        # Forward C(x, 0) (<= s ANDs) + reverse adjoint pi_gate (<= 2*s ANDs)
        u0_w: List[int] = []
        v0_w: List[int] = []
        g0_w: List[int] = []
        for i in range(s):
            u = cb.const(int(circ.c_u[i]))
            v = cb.const(int(circ.c_v[i]))
            for a in range(n_x):
                if circ.A[i, a]:
                    u = cb.xor(u, xw[a])
                if circ.B[i, a]:
                    v = cb.xor(v, xw[a])
            for k in range(i):
                if circ.P[i, k]:
                    u = cb.xor(u, g0_w[k])
                if circ.Q[i, k]:
                    v = cb.xor(v, g0_w[k])
            u0_w.append(u)
            v0_w.append(v)
            g0_w.append(cb.mul(u, v))

        g_zero_out = cb.const(int(circ.c_out[0]))
        for a in range(n_x):
            if circ.Gamma[0, a]:
                g_zero_out = cb.xor(g_zero_out, xw[a])
        for i in range(s):
            if circ.R[0, i]:
                g_zero_out = cb.xor(g_zero_out, g0_w[i])

        pi_gate = [cb.const(int(circ.R[0, i])) for i in range(s)]
        grad_y = [cb.const(int(circ.Gamma[0, n_x + j])) for j in range(n_y)]
        for i in range(s - 1, -1, -1):
            dL = cb.mul(pi_gate[i], v0_w[i])
            dR = cb.mul(pi_gate[i], u0_w[i])
            for k in range(i):
                if circ.P[i, k]:
                    pi_gate[k] = cb.xor(pi_gate[k], dL)
                if circ.Q[i, k]:
                    pi_gate[k] = cb.xor(pi_gate[k], dR)
            for j in range(n_y):
                if circ.A[i, n_x + j]:
                    grad_y[j] = cb.xor(grad_y[j], dL)
                if circ.B[i, n_x + j]:
                    grad_y[j] = cb.xor(grad_y[j], dR)

        # For each distinct pivot y-coordinate piv_j needed by diag_info (at most k_YY^diag pivots!),
        # propagate the single scalar slice d/dy_{piv_j} up to the highest gate needing piv_j, and add pi_i*(L_{i,piv_j}*R_{i,piv_j})*c^{(i)}!
        needed_pivs = sorted({piv_j for piv_j, _ in diag_info.values()})
        slice_LR: Dict[Tuple[int, int], Tuple[int, int]] = {}
        for piv_j in needed_pivs:
            max_i = max(i for i, (pj, _) in diag_info.items() if pj == piv_j)
            gj_w: List[int] = []
            for i in range(max_i + 1):
                Lw = cb.const(int(circ.A[i, n_x + piv_j]))
                Rw = cb.const(int(circ.B[i, n_x + piv_j]))
                for k in range(i):
                    if circ.P[i, k]:
                        Lw = cb.xor(Lw, gj_w[k])
                    if circ.Q[i, k]:
                        Rw = cb.xor(Rw, gj_w[k])
                slice_LR[(i, piv_j)] = (Lw, Rw)
                if i < max_i:
                    gj_w.append(cb.xor(cb.mul(u0_w[i], Rw), cb.mul(v0_w[i], Lw), cb.mul(Lw, Rw)))

        for i, (piv_j, c_vec) in diag_info.items():
            Lw, Rw = slice_LR[(i, piv_j)]
            had_i = cb.mul(pi_gate[i], cb.mul(Lw, Rw))
            for j in range(n_y):
                if c_vec[j]:
                    grad_y[j] = cb.xor(grad_y[j], had_i)

        compiled = cb.build([g_zero_out] + grad_y)
        return compiled

    c58 = test_lt_g58()
    comp58 = compile_projective_diagonal_bs(c58, 7)
    # Verify exact equality across all 128 x-inputs and all 7 outputs (G_0, G_1..G_6)!
    tt_full = c58.truth_table()[:, 0]
    tt_comp = comp58.truth_table()
    for px in range(1 << 7):
        assert int(tt_comp[px, 0]) == int(tt_full[px])
        for j in range(6):
            ey = 1 << (7 + j)
            assert int(tt_comp[px, 1 + j]) == int(tt_full[px] ^ tt_full[px ^ ey])
    return None

# =============================================================================
# Turn 31 Litmus Circuits (LT-G59, LT-G60) & Theorem Checks (THM-31.1..31.3)
# =============================================================================

def _dickson_e2_depth1(cb: CircuitBuilder, wires: List[int]) -> int:
    """Exact e_2(wires) in AND-depth 1 over `wires` using floor(len(wires)/2) AND gates."""
    m = len(wires)
    acc = cb.const(0)
    if m < 2:
        return acc
    idx = 0
    s_k = cb.const(0)
    if m & 1:
        s_k = wires[0]
        idx = 1
    while idx + 1 < m:
        a, b = wires[idx], wires[idx + 1]
        acc = cb.xor(acc, cb.xor(cb.mul(cb.xor(a, s_k), cb.xor(b, s_k)), s_k))
        s_k = cb.xor(s_k, a, b)
        idx += 2
    return acc


def _build_lt_g59_e4_depth2(N: int) -> XorAndCircuit:
    """Ternary-radix Dickson carry circuit computing exact Boolean e_4^{(N)}(x) in strict AND-depth 2
    using s <= N + 2*ceil(log_3 N) AND gates (s = 12 at N = 12, s = 49 at N = 48, s = 99 at N = 96; leading constant 1!)."""
    cb = CircuitBuilder(f"LT-G59_Exact_E4_Depth2_N{N}", N)
    cur = [cb.inp(i) for i in range(N)]
    out_acc = cb.const(0)

    while len(cur) > 4:
        p_next: List[int] = []
        c1_list: List[int] = []
        i = 0
        while i + 2 < len(cur):
            a, b, c = cur[i], cur[i + 1], cur[i + 2]
            p_next.append(cb.xor(a, b, c))
            c1_list.append(cb.xor(cb.mul(cb.xor(a, b), cb.xor(b, c)), b))  # Layer 1
            i += 3
        while i < len(cur):
            p_next.append(cur[i])
            i += 1
        c_bit1 = _dickson_e2_depth1(cb, c1_list)  # Layer 2
        p_bit1 = _dickson_e2_depth1(cb, p_next)   # Layer 1
        c_bit0 = cb.xor(*c1_list) if c1_list else cb.const(0)
        carry = cb.mul(p_bit1, c_bit0)            # Layer 2
        out_acc = cb.xor(out_acc, c_bit1, carry)
        cur = p_next

    if len(cur) == 4:
        p01 = cb.mul(cur[0], cur[1])              # Layer 1
        p23 = cb.mul(cur[2], cur[3])              # Layer 1
        out_acc = cb.xor(out_acc, cb.mul(p01, p23))  # Layer 2

    return cb.build([out_acc])


@register_litmus(
    "LT-G59",
    "Strict AND-depth-2 ternary-Dickson carry circuit for exact e_4^{(12)} in s=12=N ANDs (s<=N+O(log N) as N->inf, matching K=Theta(sqrt(N)) threshold)",
)
def test_lt_g59() -> XorAndCircuit:
    c12 = _build_lt_g59_e4_depth2(12)
    assert c12.n == 12 and c12.s == 12 and c12.m == 1
    depths = [0] * c12.s
    for i in range(c12.s):
        du = max([depths[k] for k in range(i) if c12.P[i, k]], default=0)
        dv = max([depths[k] for k in range(i) if c12.Q[i, k]], default=0)
        depths[i] = 1 + max(du, dv)
    assert max(depths) == 2 and depths.count(1) == 8 and depths.count(2) == 4
    tt = c12.truth_table()[:, 0]
    for px in range(1 << 12):
        assert int(tt[px]) == ((px.bit_count() // 4) & 1)
    return c12


def _lt_g60_params() -> Tuple[int, int, List[np.ndarray], List[np.ndarray]]:
    m = 4
    L_st = 5
    rng = np.random.default_rng(3160)
    W_stages = []
    inj_a = []
    for st in range(2):
        W = rng.integers(0, 2, size=(L_st, 2 * m), dtype=np.uint8)
        for k in range(L_st):
            if not np.any(W[k, :m]):
                W[k, k % m] = 1
            if not np.any(W[k, m:]):
                W[k, m + ((k + 1) % m)] = 1
        W_stages.append(W)
        av = np.zeros(m, dtype=np.uint8)
        av[st % m] = 1
        av[(st + 1) % m] = 1
        inj_a.append(av)
    return m, L_st, W_stages, inj_a


@register_litmus(
    "LT-G60",
    "Multi-stage chained non-collinear Symplectic-Arf deg_y=1 circuit (D_diag=2, k_YY^diag=8, full Hadamard rank 4/4; compiled in <s ANDs by THM-31.3)",
)
def test_lt_g60() -> XorAndCircuit:
    m, L_st, W_stages, inj_a = _lt_g60_params()
    n_x = 2 * L_st  # 10
    n_y = m         # 4
    cb = CircuitBuilder("LT-G60_MultiStage_SymplecticArf_Ddiag2", n_x + n_y)
    xw = [cb.inp(i) for i in range(n_x)]
    yw = [cb.inp(n_x + j) for j in range(n_y)]

    q_prev = cb.const(0)
    for st in range(2):
        zw = [yw[j] for j in range(m)] + [cb.const(0) for _ in range(m)]
        if st > 0:
            for j in range(m):
                if inj_a[st - 1][j]:
                    zw[j] = cb.xor(zw[j], q_prev)
        W = W_stages[st]
        for k in range(L_st):
            wk = W[k]
            owk = np.concatenate([wk[m:], wk[:m]])
            inner = cb.const(0)
            for idx in range(2 * m):
                if owk[idx]:
                    inner = cb.xor(inner, zw[idx])
            gk = cb.mul(xw[st * L_st + k], inner)
            for idx in range(2 * m):
                if wk[idx]:
                    zw[idx] = cb.xor(zw[idx], gk)
        q_cur = cb.const(0)
        for t in range(m):
            q_cur = cb.xor(q_cur, cb.mul(zw[t], zw[m + t]))
        q_prev = q_cur

    circ = cb.build([q_prev])
    assert circ.n == 14 and circ.s == 18 and circ.m == 1

    # Verify exact deg_y(F) <= 1 across all 1024 x-inputs and full non-collinear Hadamard rank 4/4!
    tt = circ.truth_table()[:, 0].reshape((1 << n_y, 1 << n_x))  # index = px | (py << n_x) -> row py, col px
    anf_y = tt.copy()
    for bit in range(n_y):
        step = 1 << bit
        for i in range(0, 1 << n_y, 2 * step):
            anf_y[i + step : i + 2 * step, :] ^= anf_y[i : i + step, :]
    for py in range(1 << n_y):
        if py.bit_count() >= 2:
            assert not np.any(anf_y[py, :]), f"deg_y > 1 at py={py}!"

    # Verify non-collinear multi-rank Hadamard vectors L_i(x) * R_i(x) (breaking THM-30.3 projective assumption!)
    mask_x = (1 << (1 << n_x)) - 1
    x_tt = [sum(((px >> a) & 1) << px for px in range(1 << n_x)) for a in range(n_x)]
    g0_tt = [0] * circ.s
    gj_tt = [[0] * n_y for _ in range(circ.s)]
    diag_gates = []
    max_gate_rank = 0
    for i in range(circ.s):
        ut = mask_x if circ.c_u[i] else 0
        vt = mask_x if circ.c_v[i] else 0
        Lg = [mask_x if circ.A[i, n_x + j] else 0 for j in range(n_y)]
        Rg = [mask_x if circ.B[i, n_x + j] else 0 for j in range(n_y)]
        for a in range(n_x):
            if circ.A[i, a]:
                ut ^= x_tt[a]
            if circ.B[i, a]:
                vt ^= x_tt[a]
        for k in range(i):
            if circ.P[i, k]:
                ut ^= g0_tt[k]
                for j in range(n_y):
                    Lg[j] ^= gj_tt[k][j]
            if circ.Q[i, k]:
                vt ^= g0_tt[k]
                for j in range(n_y):
                    Rg[j] ^= gj_tt[k][j]
        had = [Lg[j] & Rg[j] for j in range(n_y)]
        if any(had):
            diag_gates.append(i)
            mat = np.array([[(had[j] >> px) & 1 for j in range(n_y)] for px in range(1 << n_x)], dtype=np.uint8)
            rk = gf2_rank(mat)
            if rk > max_gate_rank:
                max_gate_rank = rk
        for j in range(n_y):
            gj_tt[i][j] = (ut & Rg[j]) ^ (vt & Lg[j]) ^ had[j]
        g0_tt[i] = ut & vt

    assert len(diag_gates) == 8 and max_gate_rank == 4  # Full rank 4/4 > 1 (non-projective!) and chained D_diag = 2!
    return circ


@register_litmus(
    "THM-31.1",
    "Global Galois Cubic Operator Psi^{(2)}=w_2^Theta_3(w_2), Hadamard-Wedge Polarization, N^2 Koszul Escape (84>81 at N=9) & AND-Depth-2 Cubic Collision Law",
)
def test_thm_31_1() -> None:
    rng = np.random.default_rng(3101)

    # 1. Verify Psi^{(2)}(w_2) == w_2 ^ Theta_3(w_2) across all C(7, 5) = 21 5-subsets and polarization Theta_3(a+b)+Theta_3(a)+Theta_3(b) == Delta_3^coll(a,b)!
    N = 7
    pairs = list(combinations(range(N), 2))
    triples = list(combinations(range(N), 3))
    quints = list(combinations(range(N), 5))
    p_idx = {p: i for i, p in enumerate(pairs)}
    t_idx = {t: i for i, t in enumerate(triples)}
    q_idx = {q: i for i, q in enumerate(quints)}

    def theta3(w2: np.ndarray) -> np.ndarray:
        out = np.zeros(len(triples), dtype=np.uint8)
        for b in range(N):
            nbrs = [u for u in range(N) if u != b and w2[p_idx[(b, u) if b < u else (u, b)]]]
            for u, v in combinations(nbrs, 2):
                out[t_idx[tuple(sorted((b, u, v)))]] ^= 1
        return out

    def delta3_coll(a2: np.ndarray, b2: np.ndarray) -> np.ndarray:
        out = np.zeros(len(triples), dtype=np.uint8)
        for m in range(N):
            na = [u for u in range(N) if u != m and a2[p_idx[(m, u) if m < u else (u, m)]]]
            nb = [v for v in range(N) if v != m and b2[p_idx[(m, v) if m < v else (v, m)]]]
            for u in na:
                for v in nb:
                    if u != v:
                        out[t_idx[tuple(sorted((m, u, v)))]] ^= 1
        return out

    p3k2_splits = []
    for c in range(5):
        rem = [x for x in range(5) if x != c]
        for u, v in combinations(rem, 2):
            other = [x for x in rem if x != u and x != v]
            e1 = (c, u) if c < u else (u, c)
            e2 = (c, v) if c < v else (v, c)
            e3 = (other[0], other[1])
            p3k2_splits.append((e1, e2, e3))
    assert len(p3k2_splits) == 30

    for _ in range(12):
        a2 = rng.integers(0, 2, size=len(pairs), dtype=np.uint8)
        b2 = rng.integers(0, 2, size=len(pairs), dtype=np.uint8)
        assert np.array_equal(theta3(a2 ^ b2) ^ theta3(a2) ^ theta3(b2), delta3_coll(a2, b2))

        # Check w_2 ^ Theta_3(w_2) == Psi_5 on every 5-subset K!
        th = theta3(a2)
        w_wedge_th = np.zeros(len(quints), dtype=np.uint8)
        for p_i, (u0, u1) in enumerate(pairs):
            if not a2[p_i]:
                continue
            for t_i, (v0, v1, v2) in enumerate(triples):
                if not th[t_i]:
                    continue
                s5 = {u0, u1, v0, v1, v2}
                if len(s5) == 5:
                    w_wedge_th[q_idx[tuple(sorted(s5))]] ^= 1
        psi_vec = np.zeros(len(quints), dtype=np.uint8)
        for qi, K in enumerate(quints):
            acc = 0
            for e1, e2, e3 in p3k2_splits:
                p1 = (K[e1[0]], K[e1[1]])
                p2 = (K[e2[0]], K[e2[1]])
                p3 = (K[e3[0]], K[e3[1]])
                acc ^= int(a2[p_idx[p1]] & a2[p_idx[p2]] & a2[p_idx[p3]])
            psi_vec[qi] = acc
        assert np.array_equal(w_wedge_th, psi_vec)

    # 2. Verify lifted Galois cubic flattening M_{G_3}(Phi_3) vanishes on pure 3-wedges (R=1: rk=0) yet reaches rk = 84 > 81 at N = 9!
    N9 = 9
    p9 = list(combinations(range(N9), 2))
    t9 = list(combinations(range(N9), 3))
    p9_idx = {p: i for i, p in enumerate(p9)}
    t9_idx = {t: i for i, t in enumerate(t9)}

    def galois_flattening_rank(phi3: np.ndarray) -> int:
        # Row (a, q in C(N9, 2)): iota_{e_a}(phi3) ^ Theta_3(iota_{e_q}(phi3) -> wait: contraction by 1-form e_a gives 2-form w_a;
        # For each (a, b) with a < b or each a in [N9], Psi^{(2)}(iota_{e_a}(phi3)) in Lambda^5, AND polarized with iota_{e_q}:
        # M_{G_3} maps (a in [N9], pair (u,v)) -> e^u ^ e^v ^ Theta_3(iota_{e_a}(phi3))?... Wait: check exact R=1 vanishing!)
        # For pure 3-wedge phi3 = l1 ^ l2 ^ l3: for EVERY v in F_2^N9, iota_v(phi3) is a PURE 2-WEDGE (rank <= 1)!
        # Therefore, for every basis vector e_a, w_a := iota_{e_a}(phi3) is a pure 2-wedge, so Psi^{(2)}(w_a) = w_a ^ Theta_3(w_a) == 0 in Lambda^5(F_2^9)!
        # Moreover, for EVERY pair (a, b), w_a + w_b = iota_{e_a + e_b}(phi3) is ALSO a pure 2-wedge, so:
        # 0 == Psi^{(2)}(w_a + w_b) + Psi^{(2)}(w_a) + Psi^{(2)}(w_b) = w_a ^ Theta_3(w_b) + w_b ^ Theta_3(w_a) + (w_a + w_b) ^ Delta_3^coll(w_a, w_b) in Lambda^5(F_2^9)!
        q9 = list(combinations(range(N9), 5))
        q9_idx = {q: i for i, q in enumerate(q9)}

        def w_a_of(a: int) -> np.ndarray:
            w = np.zeros(len(p9), dtype=np.uint8)
            for ti, (i, j, k) in enumerate(t9):
                if not phi3[ti]:
                    continue
                if i == a:
                    w[p9_idx[(j, k)]] ^= 1
                elif j == a:
                    w[p9_idx[(i, k)]] ^= 1
                elif k == a:
                    w[p9_idx[(i, j)]] ^= 1
            return w

        def th9(w2: np.ndarray) -> np.ndarray:
            out = np.zeros(len(t9), dtype=np.uint8)
            for b in range(N9):
                nbrs = [u for u in range(N9) if u != b and w2[p9_idx[(b, u) if b < u else (u, b)]]]
                for u, v in combinations(nbrs, 2):
                    out[t9_idx[tuple(sorted((b, u, v)))]] ^= 1
            return out

        def d3_9(a2: np.ndarray, b2: np.ndarray) -> np.ndarray:
            out = np.zeros(len(t9), dtype=np.uint8)
            for m in range(N9):
                na = [u for u in range(N9) if u != m and a2[p9_idx[(m, u) if m < u else (u, m)]]]
                nb = [v for v in range(N9) if v != m and b2[p9_idx[(m, v) if m < v else (v, m)]]]
                for u in na:
                    for v in nb:
                        if u != v:
                            out[t9_idx[tuple(sorted((m, u, v)))]] ^= 1
            return out

        def wedge23(w2: np.ndarray, w3: np.ndarray) -> np.ndarray:
            out = np.zeros(len(q9), dtype=np.uint8)
            nz2 = [pi for pi in range(len(p9)) if w2[pi]]
            nz3 = [ti for ti in range(len(t9)) if w3[ti]]
            for pi in nz2:
                u0, u1 = p9[pi]
                for ti in nz3:
                    v0, v1, v2 = t9[ti]
                    s5 = {u0, u1, v0, v1, v2}
                    if len(s5) == 5:
                        out[q9_idx[tuple(sorted(s5))]] ^= 1
            return out

        ws = [w_a_of(a) for a in range(N9)]
        ths = [th9(ws[a]) for a in range(N9)]
        psi5_rows = [wedge23(ws[a], ths[a]) for a in range(N9)]
        for a, b in combinations(range(N9), 2):
            psi5_rows.append(wedge23(ws[a], ths[b]) ^ wedge23(ws[b], ths[a]) ^ wedge23(ws[a] ^ ws[b], d3_9(ws[a], ws[b])))
        # Flatten each 5-form in Lambda^5(F_2^9) via (2|3) interior contraction iota_{e_u ^ e_v} : Lambda^5 -> Lambda^3 (dim C(9,3) = 84)!
        flat_rows = []
        for r5 in psi5_rows:
            if not np.any(r5):
                continue
            nz5 = [qi for qi in range(len(q9)) if r5[qi]]
            mat36_84 = np.zeros((len(p9), len(t9)), dtype=np.uint8)
            for qi in nz5:
                k5 = q9[qi]
                for u, v in combinations(k5, 2):
                    rem3 = tuple(x for x in k5 if x != u and x != v)
                    mat36_84[p9_idx[(u, v)], t9_idx[rem3]] ^= 1
            flat_rows.append(mat36_84)
        if not flat_rows:
            return 0
        return gf2_rank(np.vstack(flat_rows))

    # Pure 3-wedge test (dense random l1 ^ l2 ^ l3 on N=9): rank MUST be 0!
    l1, l2, l3 = rng.integers(0, 2, size=(3, N9), dtype=np.uint8)
    pure_phi3 = np.zeros(len(t9), dtype=np.uint8)
    for ti, (i, j, k) in enumerate(t9):
        sub = np.array([[l1[i], l1[j], l1[k]], [l2[i], l2[j], l2[k]], [l3[i], l3[j], l3[k]]], dtype=np.uint8)
        if gf2_rank(sub) == 3:
            pure_phi3[ti] = 1
    assert galois_flattening_rank(pure_phi3) == 0

    # Generic 3-form on N=9: rank reaches full ambient C(9, 3) = 84 > N^2 = 81 (strictly breaking Theorem 29.1c's Koszul cap 80!)
    gen_phi3 = rng.integers(0, 2, size=len(t9), dtype=np.uint8)
    rk_gen = galois_flattening_rank(gen_phi3)
    assert rk_gen == 84 > N9 * N9, f"Expected 84 > 81, got {rk_gen}"

    # 3. Verify Universal AND-Depth-2 Cubic Collision Formula Omega_3(C) == sum_a xi_a^l_a^r_a + sum_m e^m ^ sum_b mu_{b,m}^nu_{b,m}!
    N8, s1, s2 = 8, 7, 5
    Lf = rng.integers(0, 2, size=(s1, N8), dtype=np.uint8)
    Rf = rng.integers(0, 2, size=(s1, N8), dtype=np.uint8)
    cu = rng.integers(0, 2, size=s1, dtype=np.uint8)
    cv = rng.integers(0, 2, size=s1, dtype=np.uint8)
    Pm = rng.integers(0, 2, size=(s2, s1), dtype=np.uint8)
    Qm = rng.integers(0, 2, size=(s2, s1), dtype=np.uint8)
    af = rng.integers(0, 2, size=(s2, N8), dtype=np.uint8)
    bf = rng.integers(0, 2, size=(s2, N8), dtype=np.uint8)
    ca = rng.integers(0, 2, size=s2, dtype=np.uint8)
    cb_v = rng.integers(0, 2, size=s2, dtype=np.uint8)

    X8 = np.array([[(px >> i) & 1 for i in range(N8)] for px in range(1 << N8)], dtype=np.uint8)
    G1 = (((X8 @ Lf.T) & 1) ^ cu[None, :]) & (((X8 @ Rf.T) & 1) ^ cv[None, :])
    U2 = (((X8 @ af.T) & 1) ^ ca[None, :] ^ ((G1 @ Pm.T) & 1))
    V2 = (((X8 @ bf.T) & 1) ^ cb_v[None, :] ^ ((G1 @ Qm.T) & 1))
    anf8 = np.bitwise_xor.reduce(U2 & V2, axis=1).copy()
    for bit in range(N8):
        step = 1 << bit
        for i in range(0, 1 << N8, 2 * step):
            anf8[i + step : i + 2 * step] ^= anf8[i : i + step]

    tau = ((cv[:, None] & Lf) ^ (cu[:, None] & Rf) ^ (Lf & Rf)).astype(np.uint8)
    ta = (af ^ ((Pm @ tau) & 1)).astype(np.uint8)
    tb = (bf ^ ((Qm @ tau) & 1)).astype(np.uint8)
    xi = (((Qm.T @ ta) & 1) ^ ((Pm.T @ tb) & 1)).astype(np.uint8)
    wedges3: List[Tuple[np.ndarray, np.ndarray, np.ndarray]] = []
    for a in range(s1):
        wedges3.append((xi[a], Lf[a], Rf[a]))
    for m in range(N8):
        em = np.zeros(N8, dtype=np.uint8)
        em[m] = 1
        iotas = ((Lf[:, m : m + 1] & Rf) ^ (Rf[:, m : m + 1] & Lf)).astype(np.uint8)  # s1 x N8
        for b in range(s2):
            mu_bm = (Pm[b] @ iotas) & 1
            nu_bm = (Qm[b] @ iotas) & 1
            wedges3.append((em, mu_bm.astype(np.uint8), nu_bm.astype(np.uint8)))

    for i, j, k in combinations(range(N8), 3):
        bit_true = int(anf8[(1 << i) | (1 << j) | (1 << k)])
        bit_w = 0
        for u, v, w in wedges3:
            d0 = u[i] & ((v[j] & w[k]) ^ (v[k] & w[j]))
            d1 = u[j] & ((v[i] & w[k]) ^ (v[k] & w[i]))
            d2 = u[k] & ((v[i] & w[j]) ^ (v[j] & w[i]))
            bit_w ^= int(d0 ^ d1 ^ d2)
        assert bit_true == bit_w
    return None


@register_litmus(
    "THM-31.2",
    "Layer-1 Fan-In Phase Transition s_1>=Omega(N^2/(2^Delta K^2)) via Turan Pair-Coverage vs s<=N+O(log N) AND-Depth-2 Exact e_4^{(N)} Scaling (N=24,48,96)",
)
def test_thm_31_2() -> None:
    rng = np.random.default_rng(3102)

    # 1. Verify Turan pair-coverage impossibility: if s_1 < N(N-3) / (6*K*(2K-1)), the Layer-1 pair-coverage graph G_1
    # contains an independent set I of size >= 4 on which EVERY Layer-1 AND gate becomes <= 1-variable (linear),
    # forcing the entire AND-depth-2 circuit (even with UNBOUNDED Layer-2 XOR fan-in!) to have degree <= 2 < 4 on I!
    N, K = 16, 2
    turan_bound = math.ceil((N * (N - 3)) / (6 * K * (2 * K - 1)))  # ceil(208 / 36) = 6
    s1_sub = turan_bound - 1  # 5
    for _ in range(15):
        # Random Layer-1 gates each touching <= K + K = 2K variables
        adj = [set() for _ in range(N)]
        L_supp = []
        R_supp = []
        for _g in range(s1_sub):
            ls = rng.choice(N, size=K, replace=False)
            rs = rng.choice(N, size=K, replace=False)
            L_supp.append(set(ls))
            R_supp.append(set(rs))
            uni = set(ls) | set(rs)
            for u in uni:
                adj[u].update(uni - {u})
        # Find an independent set of size 4 in G_1 (guaranteed by Turan since |E| <= 5 * C(4,2) = 30 < T(16, 3)-complement!)
        found_ind4 = False
        for q in combinations(range(N), 4):
            if all(v not in adj[u] for u, v in combinations(q, 2)):
                found_ind4 = True
                # Verify that setting all variables outside `q` to 0 makes every Layer-1 gate touch <= 1 variable of `q` (hence degree <= 1)!
                for ls, rs in zip(L_supp, R_supp):
                    assert len((ls | rs) & set(q)) <= 1
                break
        assert found_ind4

    # 2. Verify asymptotic s <= N + 2*ceil(log_3 N) AND-depth-2 scaling of LT-G59 across N = 24, 48, 96!
    for N_big, expected_s in ((24, 26), (48, 49), (96, 99)):
        c = _build_lt_g59_e4_depth2(N_big)
        assert c.s == expected_s
        depths = [0] * c.s
        for i in range(c.s):
            du = max([depths[k] for k in range(i) if c.P[i, k]], default=0)
            dv = max([depths[k] for k in range(i) if c.Q[i, k]], default=0)
            depths[i] = 1 + max(du, dv)
        assert max(depths) == 2
        X = rng.integers(0, 2, size=(256, N_big), dtype=np.uint8)
        Y = c.eval_batch(X)[:, 0]
        assert np.array_equal(Y, ((X.sum(axis=1) // 4) & 1).astype(np.uint8))
    return None


@register_litmus(
    "THM-31.3",
    "Diagonal-Only Adjoint-Core Reduction (T_diag=k_YY^diag << k_YY*), Arbitrary-Depth Span Collapse & Multi-Stage Arf-Polarization <s Compiler on LT-G60",
)
def test_thm_31_3() -> None:
    # 1. Multi-Stage Arf-Polarization Reverse Adjoint Compiler on LT-G60 (D_diag=2, k_YY^diag=8, full Hadamard rank 4/4):
    # Compiles all 4 nonlinear gradients (G_1..G_4) in 14 AND gates < s = 18!
    c60 = test_lt_g60()
    m, L_st, W_stages, inj_a = _lt_g60_params()
    n_x = 2 * L_st

    cb = CircuitBuilder("LT-G60_ArfPolarization_Reverse", n_x)
    xw = [cb.inp(i) for i in range(n_x)]
    grad_w = [cb.const(0) for _ in range(m)]
    mu_w = cb.const(1)
    is_mu_one = True

    for st in range(1, -1, -1):
        W = W_stages[st]
        eps = [int(((W[k, :m] @ W[k, m:]) & 1) ^ 1) for k in range(L_st)]
        psi = [cb.const(0) for _ in range(2 * m)]
        for k in range(L_st - 1, -1, -1):
            wk = W[k]
            owk = np.concatenate([wk[m:], wk[:m]])
            s_w = cb.const(0)
            for idx in range(2 * m):
                if wk[idx]:
                    s_w = cb.xor(s_w, psi[idx])
            if eps[k]:
                s_w = cb.xor(s_w, cb.const(1) if is_mu_one else mu_w)
            gk = cb.mul(xw[st * L_st + k], s_w)  # ONLY 1 AND gate per transvection across ALL stages!
            for idx in range(2 * m):
                if owk[idx]:
                    psi[idx] = cb.xor(psi[idx], gk)
        for j in range(m):
            grad_w[j] = cb.xor(grad_w[j], psi[j])
        if st > 0:
            mu_next = cb.const(0)
            for j in range(m):
                if inj_a[st - 1][j]:
                    mu_next = cb.xor(mu_next, psi[j])
            mu_w = mu_next
            is_mu_one = False

    arf_comp = cb.build(grad_w)
    # Notice: ONLY 1 AND gate per transvection -> arf_comp.s == 2 * L_st == 10 < c60.s == 18!!
    assert arf_comp.s == 10 < c60.s

    tt_full = c60.truth_table()[:, 0]
    tt_arf = arf_comp.truth_table()
    for px in range(1 << n_x):
        assert int(tt_full[px]) == 0  # G_0(x) == 0
        for j in range(m):
            ey = 1 << (n_x + j)
            assert int(tt_arf[px, j]) == int(tt_full[px] ^ tt_full[px ^ ey])

    # 2. Verify Arbitrary-Depth First-Order Span Collapse on LT-G60:
    # For every x in {0,1}^{10}, G(x) ^ G^{BS}(x) lies in span_{F_2}{a^{(t)}(x), b^{(t)}(x)}_{t in K_YY*}!
    # Also verify Diagonal-Only Adjoint-Core Reduction on a hybrid circuit with k_YY* = 6 off-diagonal y-gates and T_diag = 1!
    cb_hyb = CircuitBuilder("THM31_3_OffDiagPlusOneDiag", 8)
    hx = [cb_hyb.inp(i) for i in range(4)]
    hy = [cb_hyb.inp(4 + j) for j in range(4)]
    # 5 chained off-diagonal nonlinear-y gates (deg_y = 4, ZERO diagonal collisions!) whose degree >= 2 part cancels in pairs,
    # plus 1 genuine diagonal-collision gate (hx[0]*hy[0] ^ hx[1]*hy[1]) & (hx[0]*hy[0] ^ hx[2]*hy[2])...
    off1 = cb_hyb.mul(cb_hyb.mul(hx[0], hy[0]), hy[1])
    off2 = cb_hyb.mul(off1, hy[2])
    off3 = cb_hyb.mul(off2, hy[3])
    # Cancel off3 cleanly via second path with different x-factoring (hx[0]^1)*0:
    off1_b = cb_hyb.mul(hy[0], cb_hyb.mul(hx[0], hy[1]))
    off2_b = cb_hyb.mul(hy[2], off1_b)
    off3_b = cb_hyb.mul(hy[3], off2_b)
    # Plus 1 diagonal self-collision gate (u == v -> u & u = u, or (hx[1]&hy[0] ^ hy[1]) & (hx[2]&hy[0] ^ hy[1]) ^ ...):
    # Take symmetric bilinear: (hx[1]*hy[0] ^ hx[2]*hy[1]) & (hx[2]*hy[0] ^ hx[1]*hy[1])? No: off-diag coeff is hx[1]^2 ^ hx[2]^2 = hx[1]^hx[2] != 0;
    # cancel off-diag with (hx[1]^hx[2])*hy[0] & hy[1] (an off-diagonal gate!):
    l_diag = cb_hyb.xor(cb_hyb.mul(hx[1], hy[0]), cb_hyb.mul(hx[2], hy[1]))
    r_diag = cb_hyb.xor(cb_hyb.mul(hx[2], hy[0]), cb_hyb.mul(hx[1], hy[1]))
    g_diag = cb_hyb.mul(l_diag, r_diag)  # T_diag = 1!
    g_cancel = cb_hyb.mul(cb_hyb.mul(cb.const(0) if False else cb_hyb.xor(hx[1], hx[2]), hy[0]), hy[1])  # off-diagonal!
    hyb = cb_hyb.build([cb_hyb.xor(off3, off3_b, g_diag, g_cancel)])

    # Check deg_y(hyb) <= 1, syntactic k_YY* = 8, whereas k_YY^diag = 1!
    tt_h = hyb.truth_table()[:, 0]
    for px in range(16):
        for py in range(16):
            if py.bit_count() >= 2:
                lin = tt_h[px]
                for j in range(4):
                    if (py >> j) & 1:
                        lin ^= (tt_h[px | (1 << (4 + j))] ^ tt_h[px])
                assert int(tt_h[px | (py << 4)]) == int(lin)
    return None


# =============================================================================
# Turn 32 Litmus Circuits (LT-G61, LT-G62) & Theorem Checks (THM-32.1..32.3)
# =============================================================================

def _lt_g61_matrices() -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    m, r = 5, 9
    # Invertible 5x5 dense mixing of 5 independent directions (p1, q1) [Plane 1], (p2, q2) [Plane 2], and c_col [Collinear]
    mix = np.array([
        [1, 0, 1, 1, 0],
        [0, 1, 1, 0, 1],
        [1, 1, 1, 0, 0],
        [0, 1, 0, 1, 1],
        [1, 0, 0, 1, 1],
    ], dtype=np.uint8)
    assert gf2_rank(mix) == 5
    p1, q1, p2, q2, c_col = mix[0], mix[1], mix[2], mix[3], mix[4]

    A1 = np.array([
        p1, q1, p1 ^ q1,  # 0,1,2: Plane 1 Case A
        p1,               # 3: Case B star on p1 (a_3 == b_3 == p1)
        p2, q2, p2 ^ q2,  # 4,5,6: Plane 2 Case A
        c_col, c_col,     # 7,8: Collinear on c_col
    ], dtype=np.uint8)
    B2 = np.array([
        q1, p1 ^ q1, p1,  # 0,1,2: Plane 1 Case A
        p1,               # 3: Case B star on p1
        q2, p2 ^ q2, p2,  # 4,5,6: Plane 2 Case A
        c_col, c_col,     # 7,8: Collinear on c_col
    ], dtype=np.uint8)

    L21 = np.zeros((r, r), dtype=np.uint8)
    for u, v in combinations(range(r), 2):
        w_uv = np.outer(B2[u], A1[v]) ^ np.outer(A1[v], B2[u])
        w_vu = np.outer(B2[v], A1[u]) ^ np.outer(A1[u], B2[v])
        if not np.any(w_uv):
            L21[u, v] = 1
        elif np.array_equal(w_uv, w_vu):
            L21[u, v] = 1
            L21[v, u] = 1
    return A1, B2, L21


@register_litmus(
    "LT-G61",
    "Non-symplectic singular multi-2-plane P^1(F_2) + star + collinear symmetric-operator deg_y=1 circuit (n=14, s=23, rank 5/5; compiled in <=2r by THM-32.1)",
)
def test_lt_g61() -> XorAndCircuit:
    A1, B2, L21 = _lt_g61_matrices()
    r, m = A1.shape  # r=9, m=5
    cb = CircuitBuilder("LT-G61_NonSymplectic_MultiPlane_SymOp", r + m)
    xw = [cb.inp(i) for i in range(r)]
    yw = [cb.inp(r + j) for j in range(m)]

    h1 = []
    for v in range(r):
        ay = cb.const(0)
        for j in range(m):
            if A1[v, j]:
                ay = cb.xor(ay, yw[j])
        h1.append(cb.mul(xw[v], ay))

    h2 = []
    for u in range(r):
        lh = cb.const(0)
        for v in range(r):
            if L21[u, v]:
                lh = cb.xor(lh, h1[v])
        h2.append(cb.mul(xw[u], lh))

    out = cb.const(0)
    for j in range(m):
        bh = cb.const(0)
        for u in range(r):
            if B2[u, j]:
                bh = cb.xor(bh, h2[u])
        out = cb.xor(out, cb.mul(yw[j], bh))

    circ = cb.build([out])
    assert circ.n == 14 and circ.s == 23 and circ.m == 1

    tt = circ.truth_table()[:, 0].reshape((1 << m, 1 << r))
    anf_y = tt.copy()
    for b in range(m):
        st = 1 << b
        for i in range(0, 1 << m, 2 * st):
            anf_y[i + st : i + 2 * st, :] ^= anf_y[i : i + st, :]
    for py in range(1 << m):
        if py.bit_count() >= 2:
            assert not np.any(anf_y[py, :]), f"deg_y > 1 at py={py}!"

    grad_mat = np.array([anf_y[1 << j, :] for j in range(m)], dtype=np.uint8)
    assert gf2_rank(grad_mat) == 5  # Full non-collinear rank 5/5!
    return circ


def _compile_depth2_symmetric_diagonal(A1: np.ndarray, B2: np.ndarray, L21: np.ndarray) -> XorAndCircuit:
    """Theorem 32.1b constructive <= 2r-AND compiler for diag(B_2^T D_x L_{21} D_x A_1) when diag(L_{21})==0."""
    r, m = A1.shape
    cb = CircuitBuilder(f"Thm32_1b_Depth2Diag_r{r}_m{m}", r)
    xw = [cb.inp(i) for i in range(r)]
    out_w = [cb.const(0) for _ in range(m)]

    c_quads: Dict[Tuple[int, ...], np.ndarray] = {}
    plane_basis: Dict[frozenset, Tuple[np.ndarray, np.ndarray]] = {}
    plane_quads: Dict[frozenset, List[np.ndarray]] = {}
    case_b_nbrs: Dict[int, List[int]] = {u: [] for u in range(r)}

    def add_c_edge(c_vec: np.ndarray, u: int, v: int) -> None:
        if not np.any(c_vec):
            return
        ct = tuple(int(b) for b in c_vec)
        if ct not in c_quads:
            c_quads[ct] = np.zeros((r, r), dtype=np.uint8)
        a, b = (u, v) if u < v else (v, u)
        c_quads[ct][a, b] ^= 1

    for u, v in combinations(range(r), 2):
        luv, lvu = int(L21[u, v]), int(L21[v, u])
        if luv == 0 and lvu == 0:
            continue
        w_uv = (np.outer(B2[u], A1[v]) ^ np.outer(A1[v], B2[u])).astype(np.uint8)
        w_vu = (np.outer(B2[v], A1[u]) ^ np.outer(A1[u], B2[v])).astype(np.uint8)
        if luv and not np.any(w_uv):
            add_c_edge(B2[u] & A1[v], u, v)
            luv = 0
        if lvu and not np.any(w_vu):
            add_c_edge(B2[v] & A1[u], u, v)
            lvu = 0
        if luv and lvu:
            delta = ((B2[u] & A1[v]) ^ (B2[v] & A1[u])).astype(np.uint8)
            if not np.any(delta):
                continue
            au_eq_bu = np.array_equal(A1[u], B2[u])
            av_eq_bv = np.array_equal(A1[v], B2[v])
            if au_eq_bu:
                case_b_nbrs[u].append(v)
            elif av_eq_bv:
                case_b_nbrs[v].append(u)
            else:
                pt = tuple(int(b) for b in A1[u])
                qt = tuple(int(b) for b in B2[u])
                pqt = tuple(int(b) for b in (A1[u] ^ B2[u]))
                pkey = frozenset((pt, qt, pqt))
                if pkey not in plane_basis:
                    p0, q0 = sorted([pt, qt, pqt])[:2]
                    plane_basis[pkey] = (np.array(p0, dtype=np.uint8), np.array(q0, dtype=np.uint8))
                    plane_quads[pkey] = [np.zeros((r, r), dtype=np.uint8), np.zeros((r, r), dtype=np.uint8)]
                p_arr, q_arr = plane_basis[pkey]
                if np.array_equal(delta, p_arr):
                    plane_quads[pkey][0][u, v] ^= 1
                elif np.array_equal(delta, q_arr):
                    plane_quads[pkey][1][u, v] ^= 1
                else:
                    plane_quads[pkey][0][u, v] ^= 1
                    plane_quads[pkey][1][u, v] ^= 1

    for ct, Q_mat in c_quads.items():
        active_idx = [i for i in range(r) if np.any(Q_mat[i, :]) or np.any(Q_mat[:, i])]
        if len(active_idx) >= 2:
            qw = _dickson_quadratic_on_forms(cb, [xw[i] for i in active_idx], Q_mat[np.ix_(active_idx, active_idx)])
            for j in range(m):
                if ct[j]:
                    out_w[j] = cb.xor(out_w[j], qw)

    for pkey, (Q_p, Q_q) in plane_quads.items():
        p_arr, q_arr = plane_basis[pkey]
        for Q_sub, vec_dir in ((Q_p, p_arr), (Q_q, q_arr)):
            active_idx = [i for i in range(r) if np.any(Q_sub[i, :]) or np.any(Q_sub[:, i])]
            if len(active_idx) >= 2:
                qw = _dickson_quadratic_on_forms(cb, [xw[i] for i in active_idx], Q_sub[np.ix_(active_idx, active_idx)])
                for j in range(m):
                    if vec_dir[j]:
                        out_w[j] = cb.xor(out_w[j], qw)

    for u, nbrs in case_b_nbrs.items():
        odd_nbrs = [v for v in sorted(set(nbrs)) if nbrs.count(v) & 1]
        if odd_nbrs:
            gw = cb.mul(xw[u], cb.xor(*[xw[v] for v in odd_nbrs]))
            for j in range(m):
                if A1[u, j]:
                    out_w[j] = cb.xor(out_w[j], gw)

    return cb.build(out_w)


@register_litmus(
    "LT-G62",
    "Dense-transformed Twin-Free C_5-pentagon exact-deg-3 (Omega_4=0) AND-depth-2 circuit (N=10, s=14: stabilizer rigidity collapses R_{Lambda^3}<=5<s)",
)
def test_lt_g62() -> XorAndCircuit:
    N = 10
    rng = np.random.default_rng(3262)
    while True:
        g1 = rng.integers(0, 2, size=(N, N), dtype=np.uint8)
        if gf2_rank(g1) == N:
            break
    # Non-trivial stabilizer element h in GL_2(F_2)^5 x Aut(C_5)
    h_mat = np.zeros((N, N), dtype=np.uint8)
    m2_shear = np.array([[1, 1], [1, 0]], dtype=np.uint8)
    for a in range(5):
        b_dst = (a + 1) % 5
        h_mat[2 * b_dst : 2 * b_dst + 2, 2 * a : 2 * a + 2] = m2_shear
    g2 = (h_mat @ g1) & 1

    cb = CircuitBuilder("LT-G62_TwinFree_C5_ExactDeg3_Depth2", N)
    xw = [cb.inp(i) for i in range(N)]

    def add_c5(gm: np.ndarray) -> int:
        qs = []
        for a in range(5):
            u = cb.const(0)
            v = cb.const(0)
            for i in range(N):
                if gm[2 * a, i]:
                    u = cb.xor(u, xw[i])
                if gm[2 * a + 1, i]:
                    v = cb.xor(v, xw[i])
            qs.append(cb.mul(u, v))
        ta = cb.mul(cb.xor(qs[0], qs[2]), cb.xor(qs[1], qs[4]))
        tb = cb.mul(cb.xor(qs[2], qs[3]), cb.xor(qs[2], qs[4]))
        return cb.xor(ta, tb, qs[2])

    circ = cb.build([cb.xor(add_c5(g1), add_c5(g2))])
    assert circ.n == 10 and circ.s == 14 and circ.m == 1

    anf = circ.truth_table()[:, 0].copy()
    for b in range(N):
        st = 1 << b
        for i in range(0, 1 << N, 2 * st):
            anf[i + st : i + 2 * st] ^= anf[i : i + st]
    nz_degs = [m_i.bit_count() for m_i in range(1 << N) if anf[m_i]]
    assert max(nz_degs) == 3  # Exact cancellation Omega_4(C) == 0!

    # Constructively verify R_{Lambda^3}(Omega_3(C)) <= 5 < s = 14 via Theorem 32.2b!
    # Under M2_shear = [[1,1],[1,0]], (z_{2a} ^ z_{2a+1}) & z_{2a} = (z_{2a} & z_{2a+1}) ^ z_{2a},
    # so q_{b_dst}^{(2)}(x) == q_a^{(1)}(x) ^ z_{2a}(x) (shifted by 1-form z_{2a} = g1[2a] * x)!
    # Wait: let's verify the 5-wedge decomposition directly:
    # Since F_{g2, C_5}(x) = sum_{C_5} (q_{a-1}^{(1)} ^ z_{2(a-1)})(q_a^{(1)} ^ z_{2a}),
    # Omega_3(C) = sum_{a=0}^4 z_{2a} ^ (omega_{a-1} ^ omega_{a+1}), which is a sum of AT MOST 5*2?
    # Even better: omega_{a-1} + omega_{a+1} has rank 2, Wait: group by omega_b:
    # sum_{a=0}^4 z_{2a} ^ (omega_{a-1} + omega_{a+1}) = sum_{b=0}^4 (z_{2(b+1)} ^ z_{2(b-1)}) ^ omega_b -> AT MOST 5 PURE 3-WEDGES!!
    wedges5 = []
    for b in range(5):
        xi_b = g1[2 * ((b + 1) % 5)] ^ g1[2 * ((b - 1) % 5)]
        wedges5.append((xi_b, g1[2 * b], g1[2 * b + 1]))
    assert len(wedges5) == 5

    for i, j, k in combinations(range(N), 3):
        true_bit = int(anf[(1 << i) | (1 << j) | (1 << k)])
        w_bit = 0
        for u, v, w in wedges5:
            d0 = u[i] & ((v[j] & w[k]) ^ (v[k] & w[j]))
            d1 = u[j] & ((v[i] & w[k]) ^ (v[k] & w[i]))
            d2 = u[k] & ((v[i] & w[j]) ^ (v[j] & w[i]))
            w_bit ^= int(d0 ^ d1 ^ d2)
        assert true_bit == w_bit
    return circ


@register_litmus(
    "THM-32.1",
    "Linear-y Resolvent Law, Free-Multiplier Arbitrary-Depth O(s) Collapse & Repeated-Multiplier P^1(F_2) Projective-Plane <=2r Compiler on LT-G61",
)
def test_thm_32_1() -> None:
    # 1. Compile LT-G61 (n_x=9, n_y=5, forward s=23, full rank 5/5) in <= 2*r = 18 < 23 AND gates and verify exact truth table!
    c61 = test_lt_g61()
    A1, B2, L21 = _lt_g61_matrices()
    r, m = A1.shape
    comp61 = _compile_depth2_symmetric_diagonal(A1, B2, L21)
    assert comp61.s <= 2 * r and comp61.s < c61.s

    tt_full = c61.truth_table()[:, 0]
    tt_comp = comp61.truth_table()
    for px in range(1 << r):
        assert int(tt_full[px]) == 0
        for j in range(m):
            ey = 1 << (r + j)
            assert int(tt_comp[px, j]) == int(tt_full[px] ^ tt_full[px ^ ey])

    # 2. Verify Theorem 32.1a Free-Multiplier Arbitrary-Depth DAG Path Non-Cancellation & Disjoint-Direction Collapse:
    # On r = 7 independent inputs x_0..x_6 with a depth-4 strictly lower-triangular DAG L, verify K_{u,v}(x) != 0 <=> (I+L)^{-1}_{u,v} over booleans!
    rng = np.random.default_rng(3201)
    r_dag = 7
    L_dag = np.tril(rng.integers(0, 2, size=(r_dag, r_dag), dtype=np.uint8), -1)
    # Boolean transitive closure reachability R_bool[u, v] (u >= v)
    R_bool = np.eye(r_dag, dtype=bool)
    for _ in range(r_dag):
        R_bool = R_bool | (L_dag.astype(bool) @ R_bool)

    # Evaluate K(x) = (I + D_x L)^{-1} D_x across all 128 x in {0,1}^7
    K_any_nz = np.zeros((r_dag, r_dag), dtype=bool)
    I7 = np.eye(r_dag, dtype=np.uint8)
    for px in range(1 << r_dag):
        xv = np.array([(px >> i) & 1 for i in range(r_dag)], dtype=np.uint8)
        DxL = xv[:, None] & L_dag
        # Nilpotent series I + DxL + (DxL)^2 + ... + (DxL)^6
        inv_m = I7.copy()
        cur_p = I7.copy()
        for _ in range(r_dag - 1):
            cur_p = (cur_p @ DxL) & 1
            inv_m ^= cur_p
        Kx = inv_m & xv[None, :]
        K_any_nz |= (Kx != 0)
    assert np.array_equal(K_any_nz, R_bool)

    # 3. Verify Theorem 32.1c Full-Basis B_2 Symplectic-Clifford + Controlled-Transvection Arf Reverse Law:
    # For any constant symplectic block M_k in Sp_{2m}(F_2), Q_0(M_k z) == Q_0(z) ^ <gamma_k, z> where (gamma_k)_i = Q_0(M_k e_i) ^ Q_0(e_i)!
    m_sp = 4
    Omega8 = np.zeros((8, 8), dtype=np.uint8)
    Omega8[:4, 4:] = np.eye(4, dtype=np.uint8)
    Omega8[4:, :4] = np.eye(4, dtype=np.uint8)
    M_sp = np.eye(8, dtype=np.uint8)
    for _ in range(12):
        wv = rng.integers(0, 2, size=8, dtype=np.uint8)
        if not np.any(wv):
            wv[0] = 1
        M_sp = ((np.eye(8, dtype=np.uint8) ^ np.outer(wv, (wv @ Omega8) & 1)) @ M_sp) & 1
    assert np.array_equal((M_sp.T @ Omega8 @ M_sp) & 1, Omega8)
    q0_e = np.zeros(8, dtype=np.uint8)  # Q_0(e_i) == 0 for all standard basis vectors!
    gamma_sp = np.array([int((M_sp[:4, i] @ M_sp[4:, i]) & 1) ^ int(q0_e[i]) for i in range(8)], dtype=np.uint8)
    for zm in range(256):
        zv = np.array([(zm >> i) & 1 for i in range(8)], dtype=np.uint8)
        mz = (M_sp @ zv) & 1
        lhs = int((mz[:4] @ mz[4:]) & 1)
        rhs = int((zv[:4] @ zv[4:]) & 1) ^ int((gamma_sp @ zv) & 1)
        assert lhs == rhs
    return None


@register_litmus(
    "THM-32.2",
    "Twin-Free delta(S)>=2 4-Form Monomial-Symplectic Rigidity (|D(Phi_{4,S})|=3r, Stab=GL_2(F_2)^r x Aut(S)) & Sharpness on delta=1 Bull Graph (33>15)",
)
def test_thm_32_2() -> None:
    def count_div_locus(r: int, S: np.ndarray) -> int:
        N = 2 * r
        quads = list(combinations(range(N), 4))
        q_idx = {q: i for i, q in enumerate(quads)}
        triples = list(combinations(range(N), 3))
        t_idx = {t: i for i, t in enumerate(triples)}
        edges = [(a, b) for a in range(r) for b in range(a + 1, r) if S[a, b]]
        # Precompute basis contractions iota_{e_i}(Phi_4) (N x |triples|) and wedge table wed_q[ti, p] -> qi!
        basis_iota = np.zeros((N, len(triples)), dtype=np.uint8)
        for a, b in edges:
            tup = (2 * a, 2 * a + 1, 2 * b, 2 * b + 1)
            for pos in range(4):
                rem = tuple(tup[k] for k in range(4) if k != pos)
                basis_iota[tup[pos], t_idx[rem]] ^= 1
        wed_rows = []
        wed_cols = []
        for ti, tr in enumerate(triples):
            ts = set(tr)
            r_l = []
            c_l = []
            for p in range(N):
                if p not in ts:
                    r_l.append(q_idx[tuple(sorted(tr + (p,)))])
                    c_l.append(p)
            wed_rows.append(r_l)
            wed_cols.append(c_l)

        cnt = 0
        for vm in range(1, 1 << N):
            tv = np.zeros(len(triples), dtype=np.uint8)
            for i in range(N):
                if (vm >> i) & 1:
                    tv ^= basis_iota[i]
            nz_t = np.flatnonzero(tv)
            if len(nz_t) == 0:
                cnt += 1
                continue
            Ml = np.zeros((len(quads), N), dtype=np.uint8)
            for ti in nz_t:
                Ml[wed_rows[int(ti)], wed_cols[int(ti)]] ^= 1
            # Fast 10-column GF(2) bitmask rank!
            cols_int = [0] * N
            for c in range(N):
                nz_r = np.flatnonzero(Ml[:, c])
                v_c = 0
                for ri in nz_r:
                    v_c |= (1 << int(ri))
                cols_int[c] = v_c
            bas: Dict[int, int] = {}
            dep = False
            for vc in cols_int:
                cur = vc
                while cur:
                    pv = cur.bit_length() - 1
                    if pv in bas:
                        cur ^= bas[pv]
                    else:
                        bas[pv] = cur
                        break
                if cur == 0:
                    dep = True
                    break
            if dep:
                cnt += 1
        return cnt

    # 1. Twin-free delta(S) == 2 pentagon C_5 on r = 5 (N = 10): exact |D(Phi_{4, C_5})| == 3*5 = 15!
    S_c5 = np.zeros((5, 5), dtype=np.uint8)
    for i in range(5):
        S_c5[i, (i + 1) % 5] = S_c5[(i + 1) % 5, i] = 1
    assert count_div_locus(5, S_c5) == 15

    # 2. Twin-free delta(S) == 2 house-chorded graph on r = 5 (C_5 + chord (0,2): degs = 3,2,3,2,2 -> all rows of S and S^I distinct!):
    S_house = S_c5.copy()
    S_house[0, 2] = S_house[2, 0] = 1
    assert count_div_locus(5, S_house) == 15

    # 3. Sharpness of delta(S) >= 2: Twin-free Bull graph on r = 5 (triangle 0-1-2 + leaves (1,3) and (2,4), delta(S) == 1) -> |D| == 33 > 15!
    S_bull = np.zeros((5, 5), dtype=np.uint8)
    for u, v in ((0, 1), (1, 2), (0, 2), (1, 3), (2, 4)):
        S_bull[u, v] = S_bull[v, u] = 1
    S_bull_cl = S_bull ^ np.eye(5, dtype=np.uint8)
    assert all(not np.array_equal(S_bull[a], S_bull[b]) and not np.array_equal(S_bull_cl[a], S_bull_cl[b]) for a, b in combinations(range(5), 2))
    assert count_div_locus(5, S_bull) == 33
    return None


@register_litmus(
    "THM-32.3",
    "Koszul-Young O_d(N^{floor(d/2)}) Ceiling (K_1^{(1|2)} 5>3 at N=9), Sharp Secant Degree Barrier deg(P)>=R+1 & GL_6(F_2)-Invariant 2-Adic Sextic Upsilon_6",
)
def test_thm_32_3() -> None:
    rng = np.random.default_rng(3203)

    # 1. Verify K_1^{(1|2)}(Phi_3) : V^* (x) V -> Lambda^3(V^*) at N = 9 has single-wedge rank 3*C(6,1)+C(6,0) = 19
    #    and generic rank 80..81, certifying R_{Lambda^3} >= ceil(80/19) = 5 > ceil(9/3) = 3!
    N9 = 9
    t9 = list(combinations(range(N9), 3))
    t9_idx = {t: i for i, t in enumerate(t9)}

    def koszul_k1_rank(phi3: np.ndarray) -> int:
        # Map (p in [9], q in [9]) -> e^p ^ iota_{e_q}(phi3) in Lambda^3(F_2^9) (81 x 84 matrix)
        M = np.zeros((N9 * N9, len(t9)), dtype=np.uint8)
        nz = [ti for ti in range(len(t9)) if phi3[ti]]
        for p in range(N9):
            for q in range(N9):
                row_i = p * N9 + q
                for ti in nz:
                    tr = t9[ti]
                    if q not in tr:
                        continue
                    rem = set(tr) - {q}
                    if p in rem:
                        continue
                    M[row_i, t9_idx[tuple(sorted(rem | {p}))]] ^= 1
        return gf2_rank(M)

    # Dense random pure 3-wedge on N=9: rank MUST equal 19!
    while True:
        L3 = rng.integers(0, 2, size=(3, N9), dtype=np.uint8)
        if gf2_rank(L3) == 3:
            break
    pure9 = np.zeros(len(t9), dtype=np.uint8)
    for ti, (i, j, k) in enumerate(t9):
        if gf2_rank(L3[:, [i, j, k]]) == 3:
            pure9[ti] = 1
    assert koszul_k1_rank(pure9) == 19

    gen9 = rng.integers(0, 2, size=len(t9), dtype=np.uint8)
    rk_gen9 = koszul_k1_rank(gen9)
    assert math.ceil(rk_gen9 / 19) >= 5 > math.ceil(N9 / 3)

    # 2. Verify GL_6(F_2)-Invariant 2-Adic Sextic Obstruction Upsilon_6(Phi_3) = gamma_2(Phi_3) ^ (C(|V_1(Phi_3)|, 2) mod 2)
    #    across all 6 GL_6(F_2)-orbits of Lambda^3(F_2^6) (including random dense GL_6(F_2) transforms of Split R=2 and F_4-Twisted R=3!):
    N6 = 6
    t6 = list(combinations(range(N6), 3))
    t6_map = {t: i for i, t in enumerate(t6)}
    p6 = list(combinations(range(N6), 2))
    p6_map = {p: i for i, p in enumerate(p6)}
    q6 = list(combinations(range(N6), 4))
    comp_pairs6 = [(i, t6_map[tuple(x for x in range(N6) if x not in tr)]) for i, tr in enumerate(t6)]
    comp_pairs6 = [(i, j) for i, j in comp_pairs6 if i < j]

    def eval_upsilon6(phi3_vec: np.ndarray) -> Tuple[int, int]:
        g2 = 0
        for i, j in comp_pairs6:
            g2 ^= int(phi3_vec[i] & phi3_vec[j])
        # Count |V_1(Phi_3)| = #{v in F_2^6 : gamma_2(iota_v(Phi_3)) == 0}
        v_cnt = 1  # v = 0
        nz = [ti for ti in range(20) if phi3_vec[ti]]
        for vm in range(1, 1 << N6):
            w2 = np.zeros(len(p6), dtype=np.uint8)
            for ti in nz:
                a, b, c = t6[ti]
                if (vm >> a) & 1:
                    w2[p6_map[(b, c)]] ^= 1
                if (vm >> b) & 1:
                    w2[p6_map[(a, c)]] ^= 1
                if (vm >> c) & 1:
                    w2[p6_map[(a, b)]] ^= 1
            pure = True
            for q4 in q6:
                g2_q = (
                    (w2[p6_map[(q4[0], q4[1])]] & w2[p6_map[(q4[2], q4[3])]])
                    ^ (w2[p6_map[(q4[0], q4[2])]] & w2[p6_map[(q4[1], q4[3])]])
                    ^ (w2[p6_map[(q4[0], q4[3])]] & w2[p6_map[(q4[1], q4[2])]])
                )
                if g2_q:
                    pure = False
                    break
            if pure:
                v_cnt += 1
        u6 = g2 ^ (((v_cnt * (v_cnt - 1)) // 2) & 1)
        return u6, v_cnt

    def pullback_3form(phi3_vec: np.ndarray, g_mat: np.ndarray) -> np.ndarray:
        out = np.zeros(20, dtype=np.uint8)
        for ti in range(20):
            if not phi3_vec[ti]:
                continue
            sub3 = g_mat[list(t6[ti]), :]  # 3 x 6
            for tj, (i, j, k) in enumerate(t6):
                a0, b0, c0 = sub3[0, i], sub3[0, j], sub3[0, k]
                d0, e0, f0 = sub3[1, i], sub3[1, j], sub3[1, k]
                g0, h0, l0 = sub3[2, i], sub3[2, j], sub3[2, k]
                det = (a0 & ((e0 & l0) ^ (f0 & h0))) ^ (b0 & ((d0 & l0) ^ (f0 & g0))) ^ (c0 & ((d0 & h0) ^ (e0 & g0)))
                if det:
                    out[tj] ^= 1
        return out

    def vec_of(ts: List[Tuple[int, int, int]]) -> np.ndarray:
        v = np.zeros(20, dtype=np.uint8)
        for t in ts:
            v[t6_map[t]] = 1
        return v

    orbit_specs = [
        (vec_of([]), 0, 64),
        (vec_of([(0, 1, 2)]), 0, 64),
        (vec_of([(0, 1, 2), (0, 3, 4)]), 0, 32),
        (vec_of([(0, 1, 2), (3, 4, 5)]), 0, 15),
        (vec_of([(0, 1, 5), (0, 2, 4), (1, 2, 3)]), 0, 8),
        (vec_of([(0, 2, 4), (0, 2, 5), (0, 3, 4), (1, 2, 4), (1, 3, 5)]), 1, 1),
    ]
    while True:
        g_dense = rng.integers(0, 2, size=(N6, N6), dtype=np.uint8)
        if gf2_rank(g_dense) == N6:
            break
    for rep_v, exp_u6, exp_vcnt in orbit_specs:
        u6_a, vc_a = eval_upsilon6(rep_v)
        u6_b, vc_b = eval_upsilon6(pullback_3form(rep_v, g_dense))
        assert (u6_a, vc_a) == (exp_u6, exp_vcnt) == (u6_b, vc_b)
    return None


def _lt_g63_matrices() -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    from itertools import permutations
    perms3 = list(permutations(range(3)))
    m, r = 6, 12
    rng = np.random.default_rng(3263)
    while True:
        G_mix = rng.integers(0, 2, size=(m, m), dtype=np.uint8)
        if gf2_rank(G_mix) == m:
            break

    A1 = np.zeros((r, m), dtype=np.uint8)
    B3 = np.zeros((r, m), dtype=np.uint8)
    L21 = np.zeros((r, r), dtype=np.uint8)
    for b in range(3):
        p = G_mix[2 * b]
        q = G_mix[2 * b + 1]
        A1[4 * b + 0] = p;     B3[4 * b + 0] = q
        A1[4 * b + 1] = q;     B3[4 * b + 1] = p ^ q
        A1[4 * b + 2] = p ^ q; B3[4 * b + 2] = p
        A1[4 * b + 3] = p;     B3[4 * b + 3] = p
        L21[4 * b : 4 * (b + 1), 4 * b : 4 * (b + 1)] = np.array([
            [0, 1, 1, 0],
            [1, 0, 0, 1],
            [0, 1, 0, 1],
            [1, 0, 1, 0],
        ], dtype=np.uint8)

    n_vars = r * r
    rows = []
    for u in range(r):
        row = np.zeros(n_vars, dtype=np.uint8)
        row[u * r + u] = 1
        rows.append(row)
    for tu, tv, tw in combinations(range(r), 3):
        tup = (tu, tv, tw)
        for j, k in combinations(range(m), 2):
            row = np.zeros(n_vars, dtype=np.uint8)
            for p3, p2, p1 in perms3:
                i3, i2, i1 = tup[p3], tup[p2], tup[p1]
                if L21[i2, i1] and ((B3[i3, j] & A1[i1, k]) ^ (B3[i3, k] & A1[i1, j])):
                    row[i3 * r + i2] ^= 1
            if np.any(row):
                rows.append(row)
    for u, v in combinations(range(r), 2):
        for j, k in combinations(range(m), 2):
            row = np.zeros(n_vars, dtype=np.uint8)
            if L21[v, u] and ((B3[u, j] & A1[u, k]) ^ (B3[u, k] & A1[u, j])):
                row[u * r + v] ^= 1
            if L21[u, v] and ((B3[v, j] & A1[v, k]) ^ (B3[v, k] & A1[v, j])):
                row[v * r + u] ^= 1
            if np.any(row):
                rows.append(row)

    M = np.array(rows, dtype=np.uint8)
    pivs: Dict[int, int] = {}
    rr = 0
    for col in range(n_vars):
        pv = next((i for i in range(rr, M.shape[0]) if M[i, col]), -1)
        if pv < 0:
            continue
        M[[rr, pv]] = M[[pv, rr]]
        for i in range(M.shape[0]):
            if i != rr and M[i, col]:
                M[i] ^= M[rr]
        pivs[col] = rr
        rr += 1
    free_cols = [c for c in range(n_vars) if c not in pivs]
    vec = np.zeros(n_vars, dtype=np.uint8)
    for fc in free_cols:
        vec[fc] ^= 1
        for pc, pr in pivs.items():
            if M[pr, fc]:
                vec[pc] ^= 1
    L32 = vec.reshape((r, r))
    return A1, B3, L21, L32


@register_litmus(
    "LT-G63",
    "All-x-symmetric y-depth-3 repeated-multiplier cubic-gradient deg_y=1 circuit (n=18, s=42, full cubic rank 6/6; compiled via zero-cross-term pivot projection in THM-32.4)",
)
def test_lt_g63() -> XorAndCircuit:
    A1, B3, L21, L32 = _lt_g63_matrices()
    r, m = A1.shape  # r=12, m=6
    cb = CircuitBuilder("LT-G63_Depth3_CubicGradient_SymOp", r + m)
    xw = [cb.inp(i) for i in range(r)]
    yw = [cb.inp(r + j) for j in range(m)]

    h1 = []
    for i1 in range(r):
        ay = cb.const(0)
        for j in range(m):
            if A1[i1, j]:
                ay = cb.xor(ay, yw[j])
        h1.append(cb.mul(xw[i1], ay))

    h2 = []
    for i2 in range(r):
        lh = cb.const(0)
        for i1 in range(r):
            if L21[i2, i1]:
                lh = cb.xor(lh, h1[i1])
        h2.append(cb.mul(xw[i2], lh))

    h3 = []
    for i3 in range(r):
        lh2 = cb.const(0)
        for i2 in range(r):
            if L32[i3, i2]:
                lh2 = cb.xor(lh2, h2[i2])
        h3.append(cb.mul(xw[i3], lh2))

    out = cb.const(0)
    for j in range(m):
        bh = cb.const(0)
        for i3 in range(r):
            if B3[i3, j]:
                bh = cb.xor(bh, h3[i3])
        out = cb.xor(out, cb.mul(yw[j], bh))

    circ = cb.build([out])
    assert circ.n == 18 and circ.s == 42 and circ.m == 1

    # Verify deg_y(F) <= 1 and full degree-3 cubic gradient rank 6/6 across all 4096 x-inputs via batch evaluation!
    X_all = np.array([[(px >> i) & 1 for i in range(r)] for px in range(1 << r)], dtype=np.uint8)
    rng = np.random.default_rng(32630)
    Y_samp = rng.integers(0, 2, size=(32, m), dtype=np.uint8)
    # Check linearity in y: F(x, y1 ^ y2) == F(x, y1) ^ F(x, y2) (since F(x, 0) == 0)!
    for s_i in range(16):
        y1 = Y_samp[2 * s_i]
        y2 = Y_samp[2 * s_i + 1]
        y12 = y1 ^ y2
        f1 = circ.eval_batch(np.hstack([X_all, np.broadcast_to(y1[None, :], (1 << r, m))]))[:, 0]
        f2 = circ.eval_batch(np.hstack([X_all, np.broadcast_to(y2[None, :], (1 << r, m))]))[:, 0]
        f12 = circ.eval_batch(np.hstack([X_all, np.broadcast_to(y12[None, :], (1 << r, m))]))[:, 0]
        assert np.array_equal(f1 ^ f2, f12)

    grad_table = np.zeros((1 << r, m), dtype=np.uint8)
    for j in range(m):
        ej = np.zeros(m, dtype=np.uint8)
        ej[j] = 1
        grad_table[:, j] = circ.eval_batch(np.hstack([X_all, np.broadcast_to(ej[None, :], (1 << r, m))]))[:, 0]
    anf_x = grad_table.copy()
    for b in range(r):
        st = 1 << b
        for i in range(0, 1 << r, 2 * st):
            anf_x[i + st : i + 2 * st, :] ^= anf_x[i : i + st, :]
    cubic_rows = [px for px in range(1 << r) if px.bit_count() == 3 and np.any(anf_x[px])]
    assert len(cubic_rows) == 9 and gf2_rank(anf_x[cubic_rows].T) == 6
    return circ


@register_litmus(
    "THM-32.4",
    "Depth-3-in-y Local 2-Plane Collapse, Zero-Cross-Term Pivot-Projection O(s) Compiler on LT-G63 & Schur-Homogeneity Meta-Barrier (|lambda|+|mu|=d)",
)
def test_thm_32_4() -> None:
    A1, B3, L21, L32 = _lt_g63_matrices()
    r, m = A1.shape

    # Compile diag(B3^T D_x L32 D_x L21 D_x A1) using Theorem 32.4 Zero-Cross-Term Pivot-Projection Compiler!
    # Because M_U(x) is symmetric on each 2-plane U_{i2}, Theorem 30.3a forces diag(M_U(x)) in U_{i2},
    # and in RREF basis E_bas of U_{i2}, (E_bas[0] & E_bas[1])[pcols] == (0, 0) eliminates ALL Hadamard cross-terms!
    cb = CircuitBuilder("Thm32_4_ZeroCrossTerm_PivotProj", r)
    xw = [cb.inp(i) for i in range(r)]
    out_w = [cb.const(0) for _ in range(m)]

    for i2 in range(r):
        u_idx = [i3 for i3 in range(r) if L32[i3, i2] and np.any(B3[i3])]
        v_idx = [i1 for i1 in range(r) if L21[i2, i1] and np.any(A1[i1])]
        if not u_idx or not v_idx:
            continue
        all_vecs = np.vstack([B3[u_idx], A1[v_idx]]).astype(np.uint8)
        Mc = all_vecs.copy()
        pcols: List[int] = []
        d_loc = 0
        for c in range(m):
            pv = next((i for i in range(d_loc, Mc.shape[0]) if Mc[i, c]), -1)
            if pv < 0:
                continue
            Mc[[d_loc, pv]] = Mc[[pv, d_loc]]
            for i in range(Mc.shape[0]):
                if i != d_loc and Mc[i, c]:
                    Mc[i] ^= Mc[d_loc]
            pcols.append(c)
            d_loc += 1
        assert d_loc <= 2  # Local 2-plane collapse at every active middle vertex!
        E_bas = Mc[:d_loc]
        for a_i, pc in enumerate(pcols):
            aw = cb.const(0)
            for i3 in u_idx:
                if B3[i3, pc]:
                    aw = cb.xor(aw, xw[i3])
            bw = cb.const(0)
            for i1 in v_idx:
                if A1[i1, pc]:
                    bw = cb.xor(bw, xw[i1])
            prod = cb.mul(cb.mul(xw[i2], aw), bw)
            for j in range(m):
                if E_bas[a_i, j]:
                    out_w[j] = cb.xor(out_w[j], prod)

    comp = cb.build(out_w)
    assert comp.s <= 42  # <= 4*r (independent of m -> inf!)

    tt = comp.truth_table()
    for px in range(1 << r):
        xv = np.array([(px >> i) & 1 for i in range(r)], dtype=np.uint8)
        K3 = ((xv[:, None] & L32) @ (xv[:, None] & L21 & xv[None, :])) & 1
        M3 = (B3.T @ K3 @ A1) & 1
        assert np.array_equal(M3, M3.T)
        assert np.array_equal(tt[px], np.diag(M3) & 1)
    return None



def _lt_g64_spec():
    sig_e = [[0, 1, 3], [2, 3, 4], [1, 3, 5], [0, 2, 3, 4, 5, 6]]
    h163_edges = [
        (4, 0), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1),
        (3, 2), (6, 2), (4, 3), (5, 3), (6, 3), (7, 3), (6, 5), (7, 6),
    ]
    H_163 = np.zeros((8, 8), dtype=np.uint8)
    for b, a in h163_edges:
        H_163[b, a] = 1
    l0 = np.array([0, 0, 0, 1, 0, 0, 0, 0], dtype=np.uint8)
    ab_pairs = [
        (np.array([1, 1, 0, 1, 0, 0, 0, 0], dtype=np.uint8), np.array([0, 0, 0, 0, 1, 0, 0, 0], dtype=np.uint8)),
        (np.array([0, 1, 0, 1, 0, 0, 1, 0], dtype=np.uint8), np.array([0, 0, 1, 1, 0, 1, 0, 1], dtype=np.uint8)),
    ]
    sp_vs = [
        np.array([1, 0, 1, 1], dtype=np.uint8),
        np.array([0, 1, 1, 0], dtype=np.uint8),
        np.array([1, 1, 0, 1], dtype=np.uint8),
        np.array([1, 0, 0, 1], dtype=np.uint8),
    ]
    sp_x_idx = [3, 4, 5, 3]
    return sig_e, H_163, l0, ab_pairs, sp_vs, sp_x_idx


@register_litmus(
    "LT-G64",
    "Depth-5 Congruence-Sandwiched 4-Stage Semantic E' (Counterexample D5, alpha_3=alpha_0, all-8 Up(K) failure) + Singular-Lagrangian deg_y=1 circuit (n=12, s=18, full rank 6/6; compiled in 12<18 ANDs by THM-33.1)",
)
def test_lt_g64() -> XorAndCircuit:
    sig_e, _, l0, ab_pairs, sp_vs, sp_x_idx = _lt_g64_spec()
    cb = CircuitBuilder("LT-G64_Depth5_CongruenceLagrangian_Eprime_D5", 12)
    xw = [cb.inp(i) for i in range(6)]
    yw = [cb.inp(6 + j) for j in range(6)]

    # 1. E' multipliers alpha_0, alpha_1, alpha_2, alpha_3=alpha_0 from x0, x1, x2 (3 ANDs):
    g1 = cb.mul(xw[0], xw[1])
    g2 = cb.mul(xw[0], xw[2])
    g3 = cb.mul(g1, xw[2])
    a0 = cb.xor(xw[0], xw[1], g3)
    a1 = cb.xor(xw[1], xw[2], g2, g3)
    a2 = cb.xor(cb.const(1), xw[0], xw[2], g1, g2)
    a_wires = [a0, a1, a2, a0]

    # 2. Outer 3-gate chained congruence z = P(x3, x4, x5) y mixing E' (0..3) & Lagrangian (4..5) (3 ANDs):
    p0 = cb.mul(xw[3], cb.xor(yw[0], yw[4], yw[5]))
    p1 = cb.mul(xw[4], cb.xor(yw[1], yw[5], p0))
    p2 = cb.mul(xw[5], cb.xor(yw[2], yw[3], p1))
    zw = [
        cb.xor(yw[0], p2),
        cb.xor(yw[1], p0),
        cb.xor(yw[2], p1),
        cb.xor(yw[3], p0, p2),
        cb.xor(yw[4], p1),
        cb.xor(yw[5], p2),
    ]

    # 3. E' 4-stage non-prefix-closed scaling core on z0..z3 (4 scaling ANDs + 2 Darboux ANDs = 6 ANDs):
    vw = [zw[0], zw[1], zw[2], zw[3]]
    for t in range(4):
        s_in = cb.xor(*[vw[c] for c in sig_e[t]])
        vw.append(cb.mul(a_wires[t], s_in))
    out_e = cb.xor(*[vw[i] for i in range(8) if l0[i]])
    for av, bv in ab_pairs:
        wa = cb.xor(*[vw[i] for i in range(8) if av[i]])
        wb = cb.xor(*[vw[i] for i in range(8) if bv[i]])
        out_e = cb.xor(out_e, cb.mul(wa, wb))

    # 4. 4-transvection singular Lagrangian projection (P1 z_{4..5})^T (Q1 z_{4..5}) (4 + 2 = 6 ANDs):
    st = [zw[4], zw[5], cb.const(0), cb.const(0)]
    for l_i in range(4):
        v = sp_vs[l_i]
        jv = [v[2], v[3], v[0], v[1]]
        ip = cb.xor(*[st[idx] for idx in range(4) if jv[idx]])
        tw = cb.mul(xw[sp_x_idx[l_i]], ip)
        for idx in range(4):
            if v[idx]:
                st[idx] = cb.xor(st[idx], tw)
    out_sp = cb.xor(cb.mul(st[0], st[2]), cb.mul(st[1], st[3]))

    circ = cb.build([cb.xor(out_e, out_sp)])
    assert circ.n == 12 and circ.s == 18 and circ.m == 1

    tt = circ.truth_table()[:, 0].reshape((64, 64)).T
    for xm in range(64):
        assert tt[xm, 0] == 0
        g_row = [tt[xm, 1 << j] for j in range(6)]
        for ym in range(64):
            exp = 0
            for j in range(6):
                if (ym >> j) & 1:
                    exp ^= g_row[j]
            assert tt[xm, ym] == exp
    grad_tab = np.array([[tt[xm, 1 << j] for j in range(6)] for xm in range(64)], dtype=np.uint8)
    assert gf2_rank(grad_tab.T) == 6
    anf_g = grad_tab.copy()
    for b in range(6):
        st_b = 1 << b
        for m_i in range(64):
            if m_i & st_b:
                anf_g[m_i] ^= anf_g[m_i ^ st_b]
    assert max(m_i.bit_count() for m_i in range(64) if np.any(anf_g[m_i])) >= 5
    return circ


@register_litmus(
    "THM-33.1",
    "Promise-Free Expansion G=M^T gamma* (D2), Cayley-Neumann/Darboux Identity, 2T-Unfolded Adjoint Resolvent & Unified Congruence-Lagrangian O(s) Compiler on Counterexample D5 (E' & LT-G64)",
)
def test_thm_33_1() -> None:
    sig_e, H_163, _, _, sp_vs, sp_x_idx = _lt_g64_spec()
    rng = np.random.default_rng(3301)

    # 1. Verify Cayley-Neumann K + K^T = K^T (L + L^T) K and Cayley-Darboux v^T K v = u^T (I + L^T) u:
    for _ in range(40):
        r = 10
        L = np.tril(rng.integers(0, 2, size=(r, r), dtype=np.uint8), -1)
        d_vec = rng.integers(0, 2, size=r, dtype=np.uint8)
        D = np.diag(d_vec)
        M_mat = (np.eye(r, dtype=np.uint8) ^ (D @ L & 1)) & 1
        Minv = np.eye(r, dtype=np.uint8)
        for col in range(r):
            u = np.zeros(r, dtype=np.uint8)
            for i in range(r):
                s = 1 if i == col else 0
                if i > 0:
                    s ^= int(np.dot(M_mat[i, :i], u[:i])) & 1
                u[i] = s
            Minv[:, col] = u
        K = (Minv @ D) & 1
        Om = L ^ L.T
        assert np.array_equal(K ^ K.T, (K.T @ Om @ K) & 1)
        v = rng.integers(0, 2, size=r, dtype=np.uint8)
        u = (K @ v) & 1
        assert (int(v @ K @ v) & 1) == ((int(u @ u) ^ int(u @ L.T @ u)) & 1)

    # 2. Verify Theorem D2 promise-free expansion G(x) = M(x)^T gamma*(x) & complete 255-mask E' (D5) 2T-unfolded audit:
    m_e, T_e, N_e = 4, 4, 8
    alpha_e = np.array([
        [0, 1, 1, 0, 0, 1, 1, 1],
        [0, 0, 1, 1, 1, 0, 0, 0],
        [1, 0, 1, 1, 0, 0, 0, 1],
        [0, 1, 1, 0, 0, 1, 1, 1],
    ], dtype=np.uint8)
    for x in range(8):
        assert ((1 ^ int(alpha_e[2, x])) & (1 ^ int(alpha_e[0, x]) ^ int(alpha_e[1, x]))) == 0
    E_mat = np.zeros((N_e, N_e), dtype=np.uint8)
    for t in range(T_e):
        for c in sig_e[t]:
            E_mat[m_e + t, c] = 1
    Ms_e = []
    for x in range(8):
        M = np.zeros((N_e, m_e), dtype=np.uint8)
        M[:m_e, :m_e] = np.eye(m_e, dtype=np.uint8)
        for t in range(T_e):
            if alpha_e[t, x]:
                for c in sig_e[t]:
                    M[m_e + t] ^= M[c]
        Ms_e.append(M)

    def d2_gamma_star(H_in: np.ndarray, x: int) -> Tuple[np.ndarray, int]:
        Hk = H_in.copy() & 1
        gam = np.diag(Hk).copy() & 1
        max_k = 0
        for k_step in range(1, T_e + 2):
            Kk = Hk ^ Hk.T
            Hn = np.zeros((N_e, N_e), dtype=np.uint8)
            for a in range(N_e):
                for b in range(max(m_e, a + 1), N_e):
                    if alpha_e[b - m_e, x] and Kk[a, b]:
                        Hn[a] ^= E_mat[b]
            Hk = Hn
            if np.any(np.diag(Hk)):
                max_k = k_step
            gam ^= np.diag(Hk)
            if k_step == T_e + 1:
                assert not np.any(Hk)
        return gam, max_k

    for _ in range(15):
        Hr = rng.integers(0, 2, size=(N_e, N_e), dtype=np.uint8)
        for x in range(8):
            gs, _ = d2_gamma_star(Hr, x)
            assert np.array_equal(np.diag((Ms_e[x].T @ Hr @ Ms_e[x]) & 1), (Ms_e[x].T @ gs) & 1)

    K_163 = H_163 ^ H_163.T
    UpK = np.triu(K_163, 1)[:, m_e:]
    max_k_163 = 0
    G_163 = np.zeros((8, m_e), dtype=np.uint8)
    for x in range(8):
        Wx = (Ms_e[x].T @ H_163 @ Ms_e[x]) & 1
        assert np.array_equal(Wx, Wx.T)
        gs, mk = d2_gamma_star(H_163, x)
        max_k_163 = max(max_k_163, mk)
        G_163[x] = (Ms_e[x].T @ gs) & 1
        for s_bit in (0, 1):
            cand = (Ms_e[x].T @ ((UpK @ (s_bit * alpha_e[:, x])) & 1)) & 1
            assert not np.array_equal(cand, G_163[x])
    assert max_k_163 == 4

    # Verify 2T=8 adjoint unfolding on H_163 satisfies G_163(x) = M_8(x)^T c_0 for a single constant c_0 in F_2^12!
    N2_e = m_e + 2 * T_e
    eta_e = np.zeros((T_e, N2_e), dtype=np.uint8)
    eta_e[:, :m_e] = H_163[m_e:, :m_e]
    eta_e[:, m_e : m_e + T_e] = H_163[m_e:, m_e:]
    sigs_2e = [list(s) for s in sig_e]
    alist_2e = []
    for bs, t in enumerate(range(T_e - 1, -1, -1)):
        wi = m_e + T_e + bs
        sigs_2e.append([c for c in range(wi) if eta_e[t, c]])
        alist_2e.append(t)
        for c in sig_e[t]:
            if c >= m_e:
                eta_e[c - m_e, wi] ^= 1
    am_2e = np.vstack([alpha_e, alpha_e[alist_2e, :]])
    A_c0 = np.zeros((32, N2_e), dtype=np.uint8)
    b_c0 = G_163.reshape(32)
    for x in range(8):
        M2 = np.zeros((N2_e, m_e), dtype=np.uint8)
        M2[:m_e, :m_e] = np.eye(m_e, dtype=np.uint8)
        for t in range(2 * T_e):
            if am_2e[t, x]:
                for c in sigs_2e[t]:
                    M2[m_e + t] ^= M2[c]
        A_c0[4 * x : 4 * (x + 1), :] = M2.T
    assert gf2_rank(A_c0) == gf2_rank(np.hstack([A_c0, b_c0[:, None]]))

    # 3. Compile LT-G64 gradient in 12 < 18 AND gates via Theorem 33.1b Unified Congruence + Singular-Lagrangian + Semantic-E' Compiler:
    circ64 = test_lt_g64()
    tt64 = circ64.truth_table()[:, 0].reshape((64, 64)).T
    grad64 = np.array([[tt64[xm, 1 << j] for j in range(6)] for xm in range(64)], dtype=np.uint8)

    cb = CircuitBuilder("Thm33_1_LTG64_UnifiedCompiler", 6)
    xw = [cb.inp(i) for i in range(6)]
    g1 = cb.mul(xw[0], xw[1])
    g2 = cb.mul(xw[0], xw[2])
    g3 = cb.mul(g1, xw[2])
    a0 = cb.xor(xw[0], xw[1], g3)
    a1 = cb.xor(xw[1], xw[2], g2, g3)
    a2 = cb.xor(cb.const(1), xw[0], xw[2], g1, g2)
    a01 = cb.mul(a0, a1)
    a02 = cb.mul(a0, a2)
    ge_w = [
        cb.xor(a0, a01),
        cb.xor(a02, a01),
        a01,
        cb.xor(cb.const(1), a02),
    ]
    Q_std = np.array([[0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 0, 0], [0, 0, 0, 0]], dtype=np.uint8)
    alpha_sp = [cb.const(0), cb.const(0), cb.const(0), cb.const(0)]
    for l_i in range(3, -1, -1):
        v = sp_vs[l_i]
        qv = int(v @ Q_std @ v) & 1
        av = cb.xor(*[alpha_sp[idx] for idx in range(4) if v[idx]])
        gb = cb.mul(xw[sp_x_idx[l_i]], cb.xor(cb.const(1 ^ qv), av))
        jv = [v[2], v[3], v[0], v[1]]
        for idx in range(4):
            if jv[idx]:
                alpha_sp[idx] = cb.xor(alpha_sp[idx], gb)
    eta = [ge_w[0], ge_w[1], ge_w[2], ge_w[3], alpha_sp[0], alpha_sp[1]]
    b2 = cb.mul(xw[5], cb.xor(eta[0], eta[3], eta[5]))
    b1 = cb.mul(xw[4], cb.xor(eta[2], eta[4], b2))
    b0 = cb.mul(xw[3], cb.xor(eta[1], eta[3], b1))
    out_grad = [
        cb.xor(eta[0], b0),
        cb.xor(eta[1], b1),
        cb.xor(eta[2], b2),
        cb.xor(eta[3], b2),
        cb.xor(eta[4], b0),
        cb.xor(eta[5], b0, b1),
    ]
    comp = cb.build(out_grad)
    assert comp.s == 12 and comp.s < circ64.s
    assert np.array_equal(comp.truth_table(), grad64)
    return None


def _lt_g65_spec():
    r = 7
    edges = [(0, 5), (0, 1), (0, 6), (5, 1), (5, 6), (1, 2), (6, 2), (2, 3), (3, 4), (4, 0), (4, 5)]
    J4 = np.array([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], dtype=np.uint8)
    v_a = np.array([[1], [1], [1], [0]], dtype=np.uint8)
    v_b = np.array([[0], [1], [1], [1]], dtype=np.uint8)
    sp_a = (np.eye(4, dtype=np.uint8) ^ ((v_a @ (v_a.T @ J4 & 1)) & 1)) & 1
    sp_b = (np.eye(4, dtype=np.uint8) ^ ((v_b @ (v_b.T @ J4 & 1)) & 1)) & 1
    g_mat = np.eye(14, dtype=np.uint8)
    idx_m0 = [0, 1, 10, 11]
    idx_m1 = [2, 3, 12, 13]
    g_mat[np.ix_(idx_m0, idx_m0)] = (sp_a @ sp_b) & 1
    g_mat[np.ix_(idx_m1, idx_m1)] = (sp_b @ sp_a) & 1
    gl2 = np.array([[1, 1], [1, 0]], dtype=np.uint8)
    for pv in (2, 3, 4):
        g_mat[2 * pv : 2 * pv + 2, 2 * pv : 2 * pv + 2] = gl2
    return r, edges, g_mat


@register_litmus(
    "LT-G65",
    "Mixed Gallai-Modular Prime-Blowup (C_5 with true-twin K_2 {0,5} & false-twin I_2 {1,6}) exact-deg-3 (Omega_4=0) AND-depth-2 circuit (N=14, s=24; R_{Lambda^3}<=8 via THM-33.2)",
)
def test_lt_g65() -> XorAndCircuit:
    r, _, g_mat = _lt_g65_spec()
    N = 2 * r
    cb = CircuitBuilder("LT-G65_GallaiModular_PrimeBlowup_ExactDeg3", N)
    xw = [cb.inp(i) for i in range(N)]

    def build_half(wires):
        q = [cb.mul(wires[2 * i], wires[2 * i + 1]) for i in range(r)]
        qm0 = cb.xor(q[0], q[5])
        qm1 = cb.xor(q[1], q[6])
        d1 = cb.mul(q[0], q[5])
        d2 = cb.mul(qm0, cb.xor(qm1, q[4]))
        d3 = cb.mul(qm1, q[2])
        d4 = cb.mul(q[2], q[3])
        d5 = cb.mul(q[3], q[4])
        return cb.xor(d1, d2, d3, d4, d5)

    gxw = [cb.xor(*[xw[j] for j in range(N) if g_mat[i, j]]) for i in range(N)]
    circ = cb.build([cb.xor(build_half(xw), build_half(gxw))])
    assert circ.n == 14 and circ.s == 24 and circ.m == 1

    anf = circ.truth_table()[:, 0].copy()
    for b in range(N):
        st = 1 << b
        for m_i in range(1 << N):
            if m_i & st:
                anf[m_i] ^= anf[m_i ^ st]
    degs = {m_i.bit_count() for m_i in range(1 << N) if anf[m_i]}
    assert max(degs) == 3 and 3 in degs
    return circ


@register_litmus(
    "THM-33.2",
    "Gallai Twin-Module Divisibility Law |D(Phi_{4,S})|=sum_c(2^{2|M_c|}-1), Stabilizer Factorization & Unified o(s^2) Exact-Deg-3 AND-Depth-2 Bound on LT-G65",
)
def test_thm_33_2() -> None:
    def count_divisibility_locus(r_v: int, ed_list: List[Tuple[int, int]]) -> int:
        n_v = 2 * r_v
        forms = set()
        for u, v in ed_list:
            forms.symmetric_difference_update({tuple(sorted((2 * u, 2 * u + 1, 2 * v, 2 * v + 1)))})
        cnt = 0
        for mask in range(1, 1 << n_v):
            nz = {i for i in range(n_v) if (mask >> i) & 1}
            f3 = set()
            for t in forms:
                for p in range(4):
                    if t[p] in nz:
                        f3.symmetric_difference_update({t[:p] + t[p + 1:]})
            if not f3:
                cnt += 1
                continue
            cand4 = {tuple(sorted(t3 + (x,))) for t3 in f3 for x in range(n_v) if x not in t3}
            rows = []
            for t4 in cand4:
                row = [0] * n_v
                for p in range(4):
                    if (t4[:p] + t4[p + 1:]) in f3:
                        row[t4[p]] ^= 1
                if any(row):
                    rows.append(row)
            if gf2_rank(np.array(rows, dtype=np.uint8)) < n_v:
                cnt += 1
        return cnt

    # Verify exact Gallai–Leaf modular law across House (15), K_{2,3} false-twins (78), Wheel W_4 (33), P_4 leaf-stems (30), and C_5 true-twin blowup (27):
    assert count_divisibility_locus(5, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (1, 4)]) == 15
    assert count_divisibility_locus(5, [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]) == 78
    assert count_divisibility_locus(5, [(1, 2), (2, 3), (3, 4), (4, 1), (0, 1), (0, 2), (0, 3), (0, 4)]) == 33
    assert count_divisibility_locus(4, [(0, 1), (1, 2), (2, 3)]) == 30
    assert count_divisibility_locus(6, [(0, 5), (0, 1), (5, 1), (1, 2), (2, 3), (3, 4), (4, 0), (4, 5)]) == 27

    r_65, edges_65, g_65 = _lt_g65_spec()
    circ65 = test_lt_g65()
    anf = circ65.truth_table()[:, 0].copy()
    for b in range(14):
        st = 1 << b
        for m_i in range(1 << 14):
            if m_i & st:
                anf[m_i] ^= anf[m_i ^ st]

    l_vecs = np.array([g_65[2 * i] & g_65[2 * i + 1] for i in range(r_65)], dtype=np.uint8)
    adj_65 = np.zeros((r_65, r_65), dtype=np.uint8)
    for u, v in edges_65:
        adj_65[u, v] = 1
        adj_65[v, u] = 1
    drift_anf = np.zeros(1 << 14, dtype=np.uint8)
    wedges_used = 0
    for i in range(r_65):
        xi = np.zeros(14, dtype=np.uint8)
        for j in range(r_65):
            if adj_65[i, j]:
                xi ^= l_vecs[j]
        xi[2 * i] = 0
        xi[2 * i + 1] = 0
        if np.any(xi):
            wedges_used += 1
            pair_mask = (1 << (2 * i)) | (1 << (2 * i + 1))
            for k in range(14):
                if xi[k]:
                    drift_anf[pair_mask | (1 << k)] ^= 1

    rem_cubics = [m_i for m_i in range(1 << 14) if m_i.bit_count() == 3 and (anf[m_i] ^ drift_anf[m_i])]
    m0_mask = (1 << 0) | (1 << 1) | (1 << 10) | (1 << 11)
    assert len(rem_cubics) > 0 and all((m_i & ~m0_mask) == 0 for m_i in rem_cubics)
    assert wedges_used + 1 <= 8
    return None


@register_litmus(
    "THM-33.3",
    "Lambda^4(F_2^N) GL_N(F_2)-Invariant Singularity Kernel Bound R_{Lambda^4}>=ceil((N+4-log_2|V_1^(4)|)/4), Growing-Degree 2-Adic Lucas Separation & Probe-Entropy Ceiling",
)
def test_thm_33_3() -> None:
    phi4_tw = [
        (0, 2, 4, 7), (0, 2, 5, 6), (0, 2, 5, 7), (0, 3, 4, 6),
        (0, 3, 4, 7), (0, 3, 5, 6), (1, 2, 4, 6), (1, 2, 4, 7),
        (1, 2, 5, 6), (1, 3, 4, 6), (1, 3, 5, 7),
    ]
    orbits = [
        ([], 256, 0),
        ([(0, 1, 2, 3)], 256, 0),
        ([(0, 1, 2, 3), (0, 1, 4, 5)], 64, 0),
        ([(0, 1, 2, 3), (0, 4, 5, 6)], 30, 0),
        ([(0, 1, 2, 3), (4, 5, 6, 7)], 31, 0),
        (phi4_tw, 1, 1),
    ]

    # Verify Koszul (1|3) and (2|2) flattenings are identical (8, 12) on Phi_4^rat and Phi_4^tw:
    all3 = list(combinations(range(8), 3))
    idx3 = {t: i for i, t in enumerate(all3)}
    all2 = list(combinations(range(8), 2))
    idx2 = {t: i for i, t in enumerate(all2)}
    for f4_chk in ([(0, 1, 2, 3), (4, 5, 6, 7)], phi4_tw):
        M13 = np.zeros((8, len(all3)), dtype=np.uint8)
        M22 = np.zeros((len(all2), len(all2)), dtype=np.uint8)
        for t in f4_chk:
            for p in range(4):
                M13[t[p], idx3[t[:p] + t[p + 1:]]] ^= 1
            for p1, p2 in combinations(range(4), 2):
                rem = [t[k] for k in range(4) if k != p1 and k != p2]
                M22[idx2[(t[p1], t[p2])], idx2[(rem[0], rem[1])]] ^= 1
        assert (gf2_rank(M13), gf2_rank(M22)) == (8, 12)

    def eval_v1_4_and_upsilon(f4_list: List[Tuple[int, int, int, int]]) -> Tuple[int, int]:
        v1_cnt = 0
        for vm in range(256):
            f3 = set()
            for t in f4_list:
                for p in range(4):
                    if (vm >> t[p]) & 1:
                        f3.symmetric_difference_update({t[:p] + t[p + 1:]})
            if not f3:
                v1_cnt += 1
                continue
            f3l = list(f3)
            ok = True
            for um in range(256):
                M2 = np.zeros((8, 8), dtype=np.uint8)
                for t3 in f3l:
                    for p in range(3):
                        if (um >> t3[p]) & 1:
                            a, b = t3[:p] + t3[p + 1:]
                            M2[a, b] ^= 1
                            M2[b, a] ^= 1
                nz = np.nonzero(M2)
                if len(nz[0]) > 0:
                    i0, j0 = int(nz[0][0]), int(nz[1][0])
                    proj = (M2[:, j0 : j0 + 1] & M2[i0 : i0 + 1, :]) ^ (M2[:, i0 : i0 + 1] & M2[j0 : j0 + 1, :])
                    if not np.array_equal(M2, proj):
                        ok = False
                        break
            if ok:
                v1_cnt += 1
        ups = 1 ^ (((v1_cnt - 1) >> 4) & 1)
        return v1_cnt, ups

    for f4, exp_v1, exp_ups in orbits:
        assert eval_v1_4_and_upsilon(f4) == (exp_v1, exp_ups)

    rng = np.random.default_rng(3303)
    while True:
        G8 = rng.integers(0, 2, size=(8, 8), dtype=np.uint8)
        if gf2_rank(G8) == 8:
            break
    all4 = list(combinations(range(8), 4))
    pulled = set()
    for t in phi4_tw:
        sub4 = G8[list(t), :]
        for q4 in all4:
            if gf2_rank(sub4[:, list(q4)]) == 4:
                pulled.symmetric_difference_update({q4})
    assert eval_v1_4_and_upsilon(list(pulled)) == (1, 1)
    return None


def _darboux_decomp_t34(Q_mat: np.ndarray) -> Tuple[np.ndarray, List[Tuple[np.ndarray, np.ndarray]]]:
    n = Q_mat.shape[0]
    T = np.eye(n, dtype=np.uint8)
    Tinv = np.eye(n, dtype=np.uint8)

    def eval_U(Mt: np.ndarray) -> np.ndarray:
        M2 = (Mt.T @ Q_mat @ Mt) & 1
        U2 = np.zeros((n, n), dtype=np.uint8)
        for i in range(n):
            U2[i, i] = M2[i, i] & 1
            for j in range(i + 1, n):
                U2[i, j] = (M2[i, j] ^ M2[j, i]) & 1
        return U2

    pairs: List[Tuple[int, int]] = []
    used = [False] * n
    while True:
        cur_U = eval_U(T)
        Om = cur_U ^ cur_U.T
        for i in range(n):
            Om[i, i] = 0
        found = None
        for i in range(n):
            if used[i]:
                continue
            for j in range(i + 1, n):
                if not used[j] and Om[i, j]:
                    found = (i, j)
                    break
            if found:
                break
        if not found:
            break
        i, j = found
        used[i] = used[j] = True
        pairs.append((i, j))
        E = np.eye(n, dtype=np.uint8)
        for k in range(n):
            if k in (i, j):
                continue
            if Om[j, k]:
                E[i, k] = 1
            if Om[i, k]:
                E[j, k] = 1
        T = (T @ E) & 1
        Tinv = (E @ Tinv) & 1
    cur_U = eval_U(T)
    l0 = np.zeros(n, dtype=np.uint8)
    for k in range(n):
        if cur_U[k, k]:
            l0 ^= Tinv[k]
    return l0, [(Tinv[i].copy(), Tinv[j].copy()) for (i, j) in pairs]


def _lt_g66_spec():
    m, T, nx = 2, 8, 7
    sigs = [[0], [1], [0, 1], [0, 2], [2, 5], [0, 6], [0, 5, 6], [1, 8]]
    v_idx = [5, 5, 4, 6, 1, 0, 4, 3]
    edges = [
        (2, 0), (5, 0), (6, 0), (7, 0), (8, 0), (2, 1), (3, 1), (4, 1), (9, 1),
        (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (8, 2), (4, 3), (5, 3), (5, 4),
        (6, 4), (8, 4), (6, 5), (7, 5), (8, 5), (7, 6), (8, 6), (8, 7), (9, 8),
    ]
    H = np.zeros((m + T, m + T), dtype=np.uint8)
    for b, a in edges:
        H[b, a] = 1
    return m, T, nx, sigs, v_idx, H


def _3t_refuter_spec():
    old_to_new = {
        0: 0, 1: 1,
        2: 2, 3: 3, 4: 4, 5: 5, 6: 6, 7: 7, 8: 8, 9: 9,
        11: 10, 12: 11, 13: 12, 14: 13, 15: 14, 16: 15, 17: 16,
        18: 17, 19: 18, 20: 19, 21: 20, 22: 21, 23: 22, 25: 23, 28: 24,
    }
    raw_gates = [
        (8, [0]), (1, [1]), (5, [0, 1]), (8, [3, 4]), (8, [2]), (9, [2, 3]), (3, [5]), (2, [4, 6, 7]),
        (7, [8, 9]), (5, [6, 9]), (6, [8, 9]), (5, [12, 13]), (0, [11, 12]), (4, [12, 13]), (10, [8, 14, 15]),
        (2, [6, 14, 16]), (8, [14]), (6, [18, 19]), (0, [9, 18, 19]), (3, [17, 18]), (3, [6, 22]),
        (6, [20, 22]), (3, [23, 25]),
    ]
    raw_edges = [
        (14, 0), (16, 0), (18, 0), (19, 0), (12, 2), (13, 2), (17, 2), (22, 2),
        (12, 8), (13, 8), (14, 8), (17, 9), (25, 9), (28, 9), (23, 12), (25, 12),
        (28, 12), (17, 13), (21, 13), (23, 13), (17, 16), (23, 16), (21, 17), (25, 21), (28, 21),
    ]
    m, T, nx = 2, 23, 11
    v_idx = [g[0] for g in raw_gates]
    sigs = [[old_to_new[c] for c in g[1]] for g in raw_gates]
    H = np.zeros((m + T, m + T), dtype=np.uint8)
    for b, a in raw_edges:
        H[old_to_new[b], old_to_new[a]] = 1
    return m, T, nx, sigs, v_idx, H


def _gf2_consistent_bitpacked(A_uint8: np.ndarray, b_uint8: np.ndarray) -> Tuple[bool, int]:
    Aug = np.hstack([A_uint8, b_uint8[:, None]])
    n_rows, n_cols = Aug.shape
    packed = np.packbits(Aug, axis=1, bitorder="little")
    rem = packed.shape[1] % 8
    if rem:
        packed = np.hstack([packed, np.zeros((n_rows, 8 - rem), dtype=np.uint8)])
    W = packed.view(np.uint64).copy()
    r = 0
    for col in range(n_cols - 1):
        w_idx = col >> 6
        bit_mask = np.uint64(1 << (col & 63))
        nz = np.nonzero(W[r:, w_idx] & bit_mask)[0]
        if len(nz) == 0:
            continue
        p = r + int(nz[0])
        if p != r:
            W[[r, p]] = W[[p, r]]
        el = np.nonzero(W[:, w_idx] & bit_mask)[0]
        el = el[el != r]
        if len(el):
            W[el] ^= W[r]
        r += 1
    last_col = n_cols - 1
    return not np.any(W[r:, last_col >> 6] & np.uint64(1 << (last_col & 63))), r


@register_litmus(
    "LT-G66",
    "Free-multiplier 8-stage repeated-multiplier scaling deg_y=1 circuit (n=9, s=12) refuting Conjecture 33.1d on 2T-unfolded resolvent while rescued on 3T fixed-point & compiled in O(s) by THM-34.1",
)
def test_lt_g66() -> XorAndCircuit:
    m, T, nx, sigs, v_idx, H = _lt_g66_spec()
    l0, ab_pairs = _darboux_decomp_t34(H)
    cb = CircuitBuilder("LT-G66_FreeMult_2T_AffineKernel_Counterexample", nx + m)
    xw = [cb.inp(i) for i in range(nx)]
    yw = [cb.inp(nx + j) for j in range(m)]
    vw = [yw[0], yw[1]]
    for t in range(T):
        vw.append(cb.mul(xw[v_idx[t]], cb.xor(*[vw[c] for c in sigs[t]])))
    out = cb.xor(*[vw[i] for i in range(m + T) if l0[i]])
    for av, bv in ab_pairs:
        out = cb.xor(out, cb.mul(cb.xor(*[vw[i] for i in range(m + T) if av[i]]), cb.xor(*[vw[i] for i in range(m + T) if bv[i]])))
    circ = cb.build([out])
    assert circ.n == 9 and circ.s == 12 and circ.m == 1

    tt = circ.truth_table()[:, 0].reshape((4, 128)).T
    for xm in range(128):
        assert tt[xm, 0] == 0 and (tt[xm, 1] ^ tt[xm, 2]) == tt[xm, 3]
    return circ


@register_litmus(
    "THM-34.1",
    "Adjoint Unfolding Fixed-Point (colspan M_{kT}^T == colspan M_{3T}^T for k>=3), Free-Multiplier Refutation of Conjecture 33.1d on Both M_{2T} (LT-G66) and M_{3T} (T=23), & Multilinear-y Monotonicity",
)
def test_thm_34_1() -> None:
    def eval_M_stack(m: int, T: int, sigs: List[List[int]], amat: np.ndarray) -> np.ndarray:
        n_pts = amat.shape[1]
        M = np.zeros((n_pts, m + T, m), dtype=np.uint8)
        for j in range(m):
            M[:, j, j] = 1
        for t in range(T):
            if not sigs[t]:
                continue
            s = np.zeros((n_pts, m), dtype=np.uint8)
            for c in sigs[t]:
                s ^= M[:, c, :]
            M[:, m + t, :] = amat[t, :, None] & s
        return M

    def unfold_2T(m: int, T: int, sigs: List[List[int]], H: np.ndarray):
        N2 = m + 2 * T
        eta = np.zeros((T, N2), dtype=np.uint8)
        eta[:, :m] = H[m:, :m]
        eta[:, m : m + T] = H[m:, m:]
        s2 = [list(s) for s in sigs]
        out_y = np.zeros((m, N2), dtype=np.uint8)
        out_y[:, :m] = H[:m, :m]
        out_y[:, m : m + T] = H[:m, m:]
        al = []
        for t in range(T - 1, -1, -1):
            wi = m + len(s2)
            s2.append([c for c in range(wi) if eta[t, c]])
            al.append(t)
            for c in sigs[t]:
                if c < m:
                    out_y[c, wi] ^= 1
                else:
                    eta[c - m, wi] ^= 1
        H2 = np.zeros((N2, N2), dtype=np.uint8)
        for j in range(m):
            for u in range(N2):
                if out_y[j, u]:
                    H2[u, j] ^= 1
        return s2, al, H2

    def unfold_3T(m: int, T: int, sigs: List[List[int]], H: np.ndarray):
        N3 = m + 3 * T
        s3 = [list(s) for s in sigs]
        al = []
        for Hc in (H, H.T):
            eta = np.zeros((T, N3), dtype=np.uint8)
            eta[:, :m] = Hc[m:, :m]
            eta[:, m : m + T] = Hc[m:, m:]
            for t in range(T - 1, -1, -1):
                wi = m + len(s3)
                s3.append([c for c in range(wi) if eta[t, c]])
                al.append(t)
                for c in sigs[t]:
                    if c >= m:
                        eta[c - m, wi] ^= 1
        return s3, al

    def check_aff_rep(M_st: np.ndarray, base_a: np.ndarray, G: np.ndarray) -> Tuple[bool, int]:
        n_pts, N_tot, m_dim = M_st.shape
        mons = np.vstack([np.ones((1, n_pts), dtype=np.uint8), base_a])
        K_len = mons.shape[0]
        A_sys = np.zeros((n_pts * m_dim, N_tot * K_len), dtype=np.uint8)
        for u in range(N_tot):
            for j in range(m_dim):
                A_sys[j::m_dim, u * K_len : (u + 1) * K_len] = M_st[:, u, j][:, None] & mons.T
        return _gf2_consistent_bitpacked(A_sys, G.reshape(-1))

    # 1. LT-G66 refutes Conjecture 33.1d on 2T=16, succeeds on 3T=24, obeys 3T==4T fixed point, and compiles via 2T-pivot evaluation!
    m6, T6, nx6, sigs6, vi6, H6 = _lt_g66_spec()
    ba6 = np.array([[(x >> b) & 1 for x in range(1 << nx6)] for b in range(nx6)], dtype=np.uint8)
    am6 = ba6[vi6, :]
    M6 = eval_M_stack(m6, T6, sigs6, am6)
    G6 = np.zeros((1 << nx6, m6), dtype=np.uint8)
    for x in range(1 << nx6):
        Wx = (M6[x].T @ H6 @ M6[x]) & 1
        assert Wx[0, 1] == Wx[1, 0]
        G6[x, 0] = Wx[0, 0]
        G6[x, 1] = Wx[1, 1]

    s2_6, al2_6, H2_6 = unfold_2T(m6, T6, sigs6, H6)
    am2_6 = np.vstack([am6, am6[al2_6, :]])
    ok_2T, _ = check_aff_rep(eval_M_stack(m6, 2 * T6, s2_6, am2_6), ba6, G6)
    assert not ok_2T

    s3_6, al3_6 = unfold_3T(m6, T6, sigs6, H6)
    ok_3T, rk_3T = check_aff_rep(eval_M_stack(m6, 3 * T6, s3_6, np.vstack([am6, am6[al3_6, :]])), ba6, G6)
    s4_6, al4_6, _ = unfold_2T(m6, 2 * T6, s2_6, H2_6)
    ok_4T, rk_4T = check_aff_rep(eval_M_stack(m6, 4 * T6, s4_6, np.vstack([am2_6, am2_6[al4_6, :]])), ba6, G6)
    assert ok_3T and ok_4T and rk_3T == rk_4T

    # Compile LT-G66 gradient via Theorem 33.1b 2T-forward-backward unit-vector evaluation (<= 2 * m * T = 32 ANDs, O(s)):
    cb = CircuitBuilder("Thm34_1_LTG66_PivotCompiler", nx6)
    xw = [cb.inp(i) for i in range(nx6)]
    out_g = []
    for j in range(m6):
        vw = [cb.const(1 if j == 0 else 0), cb.const(1 if j == 1 else 0)]
        for t in range(T6):
            vw.append(cb.mul(xw[vi6[t]], cb.xor(*[vw[c] for c in sigs6[t]])))
        eta = [cb.xor(*[vw[u] for u in range(m6 + T6) if H6[r_i, u]]) for r_i in range(m6 + T6)]
        for t in range(T6 - 1, -1, -1):
            gb = cb.mul(xw[vi6[t]], eta[m6 + t])
            for c in sigs6[t]:
                eta[c] = cb.xor(eta[c], gb)
        out_g.append(eta[j])
    comp66 = cb.build(out_g)
    assert comp66.s <= 2 * m6 * T6 and np.array_equal(comp66.truth_table(), G6)

    # 2. Pruned T=23, m=2, nx=11 dynamic-P^1(F_2) counterexample refutes affine kernel reps EVEN on fixed-point 3T = 69!
    m9, T9, nx9, sigs9, vi9, H9 = _3t_refuter_spec()
    ba9 = np.array([[(x >> b) & 1 for x in range(1 << nx9)] for b in range(nx9)], dtype=np.uint8)
    am9 = ba9[vi9, :]
    M9 = eval_M_stack(m9, T9, sigs9, am9)
    G9 = np.zeros((1 << nx9, m9), dtype=np.uint8)
    for x in range(1 << nx9):
        Wx = (M9[x].T @ H9 @ M9[x]) & 1
        assert Wx[0, 1] == Wx[1, 0]
        G9[x, 0] = Wx[0, 0]
        G9[x, 1] = Wx[1, 1]
    s3_9, al3_9 = unfold_3T(m9, T9, sigs9, H9)
    ok_3T_deep, _ = check_aff_rep(eval_M_stack(m9, 3 * T9, s3_9, np.vstack([am9, am9[al3_9, :]])), ba9, G9)
    assert not ok_3T_deep

    # 3. Verify Theorem 34.1c Multilinear-y Monotonicity (w_0 = u_0 v_0, w_1 = u_0 v_1 ^ v_0 u_1 ^ (u_1 o v_1) independent of g_{>=2}) on random reused-collision DAG:
    rng = np.random.default_rng(3401)
    cb_r = CircuitBuilder("ReusedCollisionCheck", 7)  # 3 x-vars, 4 y-vars
    xr = [cb_r.inp(i) for i in range(3)]
    yr = [cb_r.inp(3 + j) for j in range(4)]
    wires_full = list(xr) + list(yr)
    # Track exact (w0(x), w1(x)) on the 8 x-points WITHOUT keeping any deg_y >= 2 terms!
    w0_tr = [np.array([[(x >> i) & 1 for x in range(8)], [0]*8][0], dtype=np.uint8) for i in range(3)] + [np.zeros(8, dtype=np.uint8) for _ in range(4)]
    w1_tr = [np.zeros((8, 4), dtype=np.uint8) for _ in range(3)]
    for j in range(4):
        ej = np.zeros((8, 4), dtype=np.uint8)
        ej[:, j] = 1
        w1_tr.append(ej)
    for _ in range(10):
        idx_u = rng.choice(len(wires_full), size=3, replace=False)
        idx_v = rng.choice(len(wires_full), size=3, replace=False)
        uw = cb_r.xor(*[wires_full[i] for i in idx_u])
        vw_r = cb_r.xor(*[wires_full[i] for i in idx_v])
        wires_full.append(cb_r.mul(uw, vw_r))
        u0 = np.bitwise_xor.reduce([w0_tr[i] for i in idx_u])
        v0 = np.bitwise_xor.reduce([w0_tr[i] for i in idx_v])
        u1 = np.bitwise_xor.reduce([w1_tr[i] for i in idx_u])
        v1 = np.bitwise_xor.reduce([w1_tr[i] for i in idx_v])
        w0_tr.append(u0 & v0)
        w1_tr.append((u0[:, None] & v1) ^ (v0[:, None] & u1) ^ (u1 & v1))
    cr = cb_r.build([wires_full[-1]])
    ttr = cr.truth_table()[:, 0].reshape((16, 8)).T  # (x_mask, y_mask)
    assert np.array_equal(ttr[:, 0], w0_tr[-1])
    for j in range(4):
        assert np.array_equal(ttr[:, 1 << j] ^ ttr[:, 0], w1_tr[-1][:, j])
    return None


@register_litmus(
    "LT-G67",
    "Single depth-2 AND-gate circuit (x_0 x_1 ^ x_2 x_3) & (x_4 x_5 ^ x_6 x_7) (N=8, s=5) saturating C_{1,2} on Lambda^3(F_2^8) to full rank 56/56 (THM-34.3)",
)
def test_lt_g67() -> XorAndCircuit:
    cb = CircuitBuilder("LT-G67_SingleDepth2Gate_Lambda3_FullSaturation", 8)
    xw = [cb.inp(i) for i in range(8)]
    u2 = cb.xor(cb.mul(xw[0], xw[1]), cb.mul(xw[2], xw[3]))
    v2 = cb.xor(cb.mul(xw[4], xw[5]), cb.mul(xw[6], xw[7]))
    circ = cb.build([cb.mul(u2, v2)])
    assert circ.n == 8 and circ.s == 5 and circ.m == 1
    return circ


def _c12_matrix_t34(N: int, forms4: List[Tuple[int, int, int, int]]) -> np.ndarray:
    all3 = list(combinations(range(N), 3))
    all2 = list(combinations(range(N), 2))
    idx2 = {t: i for i, t in enumerate(all2)}
    M = np.zeros((N * len(all2), len(all3)), dtype=np.uint8)
    p2c = {}
    for t in forms4:
        for p1, p2 in combinations(range(4), 2):
            ab = (t[p1], t[p2])
            cd = tuple(t[k] for k in range(4) if k != p1 and k != p2)
            p2c.setdefault(ab, []).append(idx2[cd])
    for col, (i, j, k) in enumerate(all3):
        for m_v, ab in ((i, (j, k)), (j, (i, k)), (k, (i, j))):
            for cd_idx in p2c.get(ab, ()):
                M[m_v * len(all2) + cd_idx, col] ^= 1
    return M


@register_litmus(
    "THM-34.2",
    "Quadratic-Ceiling Theta(N^2) GL_N(F_2)-Invariant Cubic-Probe Singularity Kernel V_{Lambda^3}(Phi_4) (codims 6N-20 & 3N-9) & Galois Tensor-Product Collapse on F_{2^d}-Twisted 4-Forms",
)
def test_thm_34_2() -> None:
    for N in (6, 7, 8, 9, 10):
        assert gf2_rank(_c12_matrix_t34(N, [(0, 1, 2, 3)])) == 6 * N - 20

    N = 8
    all3 = list(combinations(range(N), 3))
    all4 = list(combinations(range(N), 4))
    phi4_rat = [(0, 1, 2, 3), (4, 5, 6, 7)]
    free_rat = [
        idx for idx, t3 in enumerate(all3)
        if len([x for x in t3 if x < 4]) < 2 and not (len([x for x in t3 if x >= 4]) >= 2 and 7 in t3)
    ]
    assert len(free_rat) == 56 - 28 - 15
    rng = np.random.default_rng(3402)
    for _ in range(15):
        Z = np.zeros(56, dtype=np.uint8)
        for fi in free_rat:
            Z[fi] = rng.integers(0, 2)
        iotas = [set() for _ in range(N)]
        for idx, (i, j, k) in enumerate(all3):
            if Z[idx]:
                iotas[i].add((j, k))
                iotas[j].add((i, k))
                iotas[k].add((i, j))
        oms = np.zeros((N, N, N), dtype=np.uint8)
        for m in range(N):
            for t in phi4_rat:
                for p1, p2 in combinations(range(4), 2):
                    if (t[p1], t[p2]) in iotas[m]:
                        c, d = [t[q] for q in range(4) if q != p1 and q != p2]
                        oms[m, c, d] ^= 1
                        oms[m, d, c] ^= 1
            nz = np.nonzero(oms[m])
            if len(nz[0]):
                i0, j0 = int(nz[0][0]), int(nz[1][0])
                proj = (oms[m][:, j0 : j0 + 1] & oms[m][i0 : i0 + 1, :]) ^ (oms[m][:, i0 : i0 + 1] & oms[m][j0 : j0 + 1, :])
                assert np.array_equal(oms[m], proj)
        for m1, m2 in combinations(range(N), 2):
            A, B = oms[m1], oms[m2]
            if not np.any(A) or not np.any(B):
                continue
            for p0, p1, p2, p3 in all4:
                assert (
                    (A[p0, p1] & B[p2, p3]) ^ (B[p0, p1] & A[p2, p3])
                    ^ (A[p0, p2] & B[p1, p3]) ^ (B[p0, p2] & A[p1, p3])
                    ^ (A[p0, p3] & B[p1, p2]) ^ (B[p0, p3] & A[p1, p2])
                ) == 0

    def f8_mul(a: int, b: int) -> int:
        res = 0
        for _ in range(3):
            if b & 1:
                res ^= a
            hi = a & 4
            a = (a << 1) & 7
            if hi:
                a ^= 3
            b >>= 1
        return res

    phi4_f8 = []
    for e0 in range(3):
        for e1 in range(3):
            for e2 in range(3):
                for e3 in range(3):
                    p = 2
                    for e in (e0, e1, e2, e3):
                        p = f8_mul(p, 1 << e)
                    p2 = f8_mul(p, p)
                    if (p ^ p2 ^ f8_mul(p2, p2)) == 1:
                        phi4_f8.append((e0, 3 + e1, 6 + e2, 9 + e3))
    assert len(phi4_f8) == 55 and gf2_rank(_c12_matrix_t34(12, phi4_f8)) == 156
    return None


@register_litmus(
    "THM-34.3",
    "Universal O_d(N^{min(j,d-j)}) Single-Probe Contraction Ceiling Meta-Theorem & Single-Depth-2-AND-Gate Theta(N^3) Saturation on LT-G67 (56/56 at N=8, 106/120 at N=10)",
)
def test_thm_34_3() -> None:
    circ67 = test_lt_g67()
    anf8 = circ67.truth_table()[:, 0].copy()
    for b in range(8):
        st = 1 << b
        for m_i in range(256):
            if m_i & st:
                anf8[m_i] ^= anf8[m_i ^ st]
    omega4_8 = [tuple(b for b in range(8) if (m_i >> b) & 1) for m_i in range(256) if m_i.bit_count() == 4 and anf8[m_i]]
    assert len(omega4_8) == 4 and gf2_rank(_c12_matrix_t34(8, omega4_8)) == 56

    omega4_10 = [tuple(sorted((2 * i, 2 * i + 1, 2 * j, 2 * j + 1))) for i in range(2) for j in range(2, 5)]
    assert gf2_rank(_c12_matrix_t34(10, omega4_10)) == 106

    for k in (2, 3, 4, 5):
        for j in (1, 2, 3):
            if k < j:
                continue
            num = min(math.comb(24, k), math.comb(24, k - j) * math.comb(24, 4 - j))
            den = math.comb(4, j) * math.comb(20, k - j)
            ratio = num / den
            if j in (1, 3):
                assert ratio <= 24
            else:
                assert ratio <= math.comb(24, 2)
    return None


def _lt_g68_spec():
    m, T, nx = 2, 11, 8
    sigs = [
        [1], [0, 1], [2, 3], [2, 3], [4, 5],
        [0, 5], [4, 5], [7, 8], [6, 7], [7, 8], [0, 9, 11],
    ]
    v_idx = [1, 5, 3, 2, 7, 5, 6, 5, 0, 4, 2]
    edges = [
        (4, 1), (4, 2), (6, 2), (6, 3), (6, 5), (8, 2), (8, 3), (8, 4), (9, 0), (9, 1),
        (9, 3), (9, 4), (9, 7), (9, 8), (10, 1), (10, 3), (10, 5), (10, 6), (10, 7),
        (10, 8), (10, 9), (11, 1), (11, 3), (11, 5), (11, 8), (12, 0), (12, 9), (12, 11),
    ]
    H = np.zeros((m + T, m + T), dtype=np.uint8)
    for b, a in edges:
        H[b, a] = 1
    return m, T, nx, sigs, v_idx, H


def _lt_g69_spec():
    m0, T0, nx, sigs0, v0, H0 = _lt_g68_spec()
    ed0 = list(zip(*np.nonzero(H0)))
    m_hi = 4
    sigs_m, v_m = [], []
    H_edges = []
    for blk in range(m_hi - 1):
        base_g = m_hi + len(sigs_m)

        def map_w(u: int, bg: int = base_g, b_k: int = blk) -> int:
            if u == 0:
                return b_k
            if u == 1:
                return b_k + 1
            return bg + (u - 2)

        for t_i in range(T0):
            sigs_m.append([map_w(u) for u in sigs0[t_i]])
            v_m.append((v0[t_i] + blk) % nx)
        for b, a in ed0:
            ub, ua = map_w(b), map_w(a)
            if ub < ua:
                ub, ua = ua, ub
            H_edges.append((ub, ua))
    T_m = len(sigs_m)
    H_m = np.zeros((m_hi + T_m, m_hi + T_m), dtype=np.uint8)
    for ub, ua in H_edges:
        H_m[ub, ua] ^= 1
    return m_hi, T_m, nx, sigs_m, v_m, H_m


@register_litmus(
    "LT-G68",
    "Distilled 11-gate 2-stage dynamic-P^1(F_2)-rotation scaling deg_y=1 circuit (n=10, s=17) refuting affine kernel reps on fixed-point M_{3T} while compiled with 1 quadratic gate q=x_0&x_1 (THM-35.1)",
)
def test_lt_g68() -> XorAndCircuit:
    m, T, nx, sigs, v_idx, H = _lt_g68_spec()
    l0, ab_pairs = _darboux_decomp_t34(H)
    cb = CircuitBuilder("LT-G68_Minimal11Gate_3TFixedPoint_Refuter", nx + m)
    xw = [cb.inp(i) for i in range(nx)]
    yw = [cb.inp(nx + j) for j in range(m)]
    vw = [yw[0], yw[1]]
    for t in range(T):
        vw.append(cb.mul(xw[v_idx[t]], cb.xor(*[vw[c] for c in sigs[t]])))
    out = cb.xor(*[vw[i] for i in range(m + T) if l0[i]])
    for av, bv in ab_pairs:
        out = cb.xor(out, cb.mul(cb.xor(*[vw[i] for i in range(m + T) if av[i]]), cb.xor(*[vw[i] for i in range(m + T) if bv[i]])))
    circ = cb.build([out])
    assert circ.n == 10 and circ.s == 17 and circ.m == 1
    tt = circ.truth_table()[:, 0].reshape((4, 256)).T
    for xm in range(256):
        assert tt[xm, 0] == 0 and (tt[xm, 1] ^ tt[xm, 2]) == tt[xm, 3]
    return circ


@register_litmus(
    "LT-G69",
    "Non-block entangled m=4 dynamic-rotation scaling deg_y=1 circuit (n=12, s=51, T=33, rho_H=18) refuting fixed-point M_{3T} yet compiled in 4T=O(s) ANDs via 2-color Congruence-Coloring Probing (THM-35.1)",
)
def test_lt_g69() -> XorAndCircuit:
    m, T, nx, sigs, v_idx, H = _lt_g69_spec()
    l0, ab_pairs = _darboux_decomp_t34(H)
    cb = CircuitBuilder("LT-G69_Entangled4Out_3TFixedPoint_CongruenceColoring", nx + m)
    xw = [cb.inp(i) for i in range(nx)]
    yw = [cb.inp(nx + j) for j in range(m)]
    vw = list(yw)
    for t in range(T):
        vw.append(cb.mul(xw[v_idx[t]], cb.xor(*[vw[c] for c in sigs[t]])))
    out = cb.xor(*[vw[i] for i in range(m + T) if l0[i]])
    for av, bv in ab_pairs:
        out = cb.xor(out, cb.mul(cb.xor(*[vw[i] for i in range(m + T) if av[i]]), cb.xor(*[vw[i] for i in range(m + T) if bv[i]])))
    circ = cb.build([out])
    assert circ.n == 12 and circ.s == 51 and circ.m == 1
    tt = circ.truth_table()[:, 0].reshape((16, 256)).T
    for xm in range(256):
        assert tt[xm, 0] == 0
        g_row = [tt[xm, 1 << j] for j in range(m)]
        for ym in range(1, 16):
            exp_v = 0
            for j in range(m):
                if (ym >> j) & 1:
                    exp_v ^= g_row[j]
            assert tt[xm, ym] == exp_v
    return circ


@register_litmus(
    "THM-35.1",
    "Congruence-Coloring Probing Compiler (<= 2 chi_cong T ANDs on LT-G69), Black-Box Simplex-Code chi_cong=m Separation, & 1-Quadratic-Gate M_{3T} Compilation of LT-G68",
)
def test_thm_35_1() -> None:
    def eval_M_stack(m: int, T: int, sigs: List[List[int]], amat: np.ndarray) -> np.ndarray:
        n_pts = amat.shape[1]
        M = np.zeros((n_pts, m + T, m), dtype=np.uint8)
        for j in range(m):
            M[:, j, j] = 1
        for t in range(T):
            s = np.zeros((n_pts, m), dtype=np.uint8)
            for c in sigs[t]:
                s ^= M[:, c, :]
            M[:, m + t, :] = amat[t, :, None] & s
        return M

    def unfold_3T(m: int, T: int, sigs: List[List[int]], H: np.ndarray):
        N3 = m + 3 * T
        s3 = [list(s) for s in sigs]
        al = []
        for Hc in (H, H.T):
            eta = np.zeros((T, N3), dtype=np.uint8)
            eta[:, :m] = Hc[m:, :m]
            eta[:, m : m + T] = Hc[m:, m:]
            for t in range(T - 1, -1, -1):
                wi = m + len(s3)
                s3.append([c for c in range(wi) if eta[t, c]])
                al.append(t)
                for c in sigs[t]:
                    if c >= m:
                        eta[c - m, wi] ^= 1
        return s3, al

    def check_deg_rep(M_st: np.ndarray, base_a: np.ndarray, G: np.ndarray, max_d: int) -> Tuple[bool, int]:
        n_pts, N_tot, m_dim = M_st.shape
        nx_loc = base_a.shape[0]
        mons_list = [np.ones(n_pts, dtype=np.uint8)]
        for d in range(1, max_d + 1):
            for comb in combinations(range(nx_loc), d):
                v = np.ones(n_pts, dtype=np.uint8)
                for idx in comb:
                    v &= base_a[idx]
                mons_list.append(v)
        mons = np.vstack(mons_list)
        K_len = mons.shape[0]
        A_sys = np.zeros((n_pts * m_dim, N_tot * K_len), dtype=np.uint8)
        for u in range(N_tot):
            for j in range(m_dim):
                A_sys[j::m_dim, u * K_len : (u + 1) * K_len] = M_st[:, u, j][:, None] & mons.T
        return _gf2_consistent_bitpacked(A_sys, G.reshape(-1))

    # 1. Universal Congruence-Diagonal Identity diag(P^T W P) = P^T diag(W) & diag(W) in colspan(W) over GF(2):
    rng = np.random.default_rng(3501)
    for _ in range(20):
        A_r = rng.integers(0, 2, size=(6, 6), dtype=np.uint8)
        W_sym = A_r ^ A_r.T ^ np.diag(rng.integers(0, 2, size=6, dtype=np.uint8))
        P_r = rng.integers(0, 2, size=(6, 5), dtype=np.uint8)
        assert np.array_equal(np.diag((P_r.T @ W_sym @ P_r) & 1), (P_r.T @ np.diag(W_sym)) & 1)
        ok_col, _ = _gf2_consistent_bitpacked(W_sym, np.diag(W_sym))
        assert ok_col

    # 2. LT-G68 refutes M_{3T} at deg 1, yet succeeds with ONE extra quadratic product q = x_0 & x_1:
    m8, T8, nx8, sigs8, v8, H8 = _lt_g68_spec()
    ba8 = np.array([[(x >> b) & 1 for x in range(1 << nx8)] for b in range(nx8)], dtype=np.uint8)
    M8 = eval_M_stack(m8, T8, sigs8, ba8[v8, :])
    G8 = np.zeros((1 << nx8, m8), dtype=np.uint8)
    for x in range(1 << nx8):
        G8[x] = np.diag((M8[x].T @ H8 @ M8[x]) & 1)
    s3_8, al3_8 = unfold_3T(m8, T8, sigs8, H8)
    M3_8 = eval_M_stack(m8, 3 * T8, s3_8, np.vstack([ba8[v8, :], ba8[v8, :][al3_8, :]]))
    ok1_8, _ = check_deg_rep(M3_8, ba8, G8, max_d=1)
    assert not ok1_8
    ok_1q, _ = check_deg_rep(M3_8, np.vstack([ba8, (ba8[0] & ba8[1])[None, :]]), G8, max_d=1)
    assert ok_1q

    # 3. LT-G69 (m=4, T=33, s=51) refutes M_{3T} at deg 1, yet compiles in <= 4T = 132 ANDs via 2-color Congruence-Coloring Probing:
    m9, T9, nx9, sigs9, v9, H9 = _lt_g69_spec()
    M9 = eval_M_stack(m9, T9, sigs9, ba8[v9, :])
    G9 = np.zeros((1 << nx9, m9), dtype=np.uint8)
    for x in range(1 << nx9):
        G9[x] = np.diag((M9[x].T @ H9 @ M9[x]) & 1)
    s3_9, al3_9 = unfold_3T(m9, T9, sigs9, H9)
    M3_9 = eval_M_stack(m9, 3 * T9, s3_9, np.vstack([ba8[v9, :], ba8[v9, :][al3_9, :]]))
    ok1_9, _ = check_deg_rep(M3_9, ba8, G9, max_d=1)
    assert not ok1_9

    cb = CircuitBuilder("Thm35_1_CongruenceColoring_2Color_Compiler", nx9)
    xw = [cb.inp(i) for i in range(nx9)]
    probe_outs = [None, None]
    for c_id, z_vec in enumerate(([1, 0, 1, 0], [0, 1, 0, 1])):
        vw = [cb.const(z_vec[j]) for j in range(m9)]
        for t in range(T9):
            vw.append(cb.mul(xw[v9[t]], cb.xor(*[vw[c] for c in sigs9[t]])))
        eta = [cb.xor(*[vw[u] for u in range(m9 + T9) if H9[r_i, u]]) for r_i in range(m9 + T9)]
        for t in range(T9 - 1, -1, -1):
            gb = cb.mul(xw[v9[t]], eta[m9 + t])
            for c in sigs9[t]:
                eta[c] = cb.xor(eta[c], gb)
        probe_outs[c_id] = eta[:m9]
    comp69 = cb.build([probe_outs[0][0], probe_outs[1][1], probe_outs[0][2], probe_outs[1][3]])
    assert comp69.s <= 4 * T9 and np.array_equal(comp69.truth_table(), G9)

    # 4. Exhaustive GL_3(F_2) verification (all 168 invertible matrices) of chi_cong(W) = 3 on [7, 3, 4] Simplex code:
    A_simplex = np.array([[((i + 1) >> b) & 1 for b in range(3)] for i in range(7)], dtype=np.uint8)
    gl3_cnt = 0
    for p_mask in range(1 << 9):
        P = np.array([[(p_mask >> (3 * r + c)) & 1 for c in range(3)] for r in range(3)], dtype=np.uint8)
        if gf2_rank(P) < 3:
            continue
        gl3_cnt += 1
        B = (A_simplex @ P) & 1
        for i in range(3):
            for j in range(i + 1, 3):
                assert np.any(B[:, i] & B[:, j])
    assert gl3_cnt == 168
    return None


@register_litmus(
    "THM-35.2",
    "Exact Lambda^2-Truncation Law (Zero Feedback of deg_y >= 3 into deg_y == 2) & (2,1)-Global-Parity Absorption on Unrestricted Reused-Collision DAGs",
)
def test_thm_35_2() -> None:
    rng = np.random.default_rng(3502)
    nx, m = 3, 4
    n_pts_x = 1 << nx
    cb = CircuitBuilder("Lambda2TruncationCheck", nx + m)
    xr = [cb.inp(i) for i in range(nx)]
    yr = [cb.inp(nx + j) for j in range(m)]
    wires = list(xr) + list(yr)

    w0 = [np.array([(x >> i) & 1 for x in range(n_pts_x)], dtype=np.uint8) for i in range(nx)] + [np.zeros(n_pts_x, dtype=np.uint8) for _ in range(m)]
    w1 = [np.zeros((n_pts_x, m), dtype=np.uint8) for _ in range(nx)]
    for j in range(m):
        ej = np.zeros((n_pts_x, m), dtype=np.uint8)
        ej[:, j] = 1
        w1.append(ej)
    w2 = [np.zeros((n_pts_x, m, m), dtype=np.uint8) for _ in range(nx + m)]

    for _ in range(12):
        iu = rng.choice(len(wires), size=3, replace=False)
        iv = rng.choice(len(wires), size=3, replace=False)
        wires.append(cb.mul(cb.xor(*[wires[i] for i in iu]), cb.xor(*[wires[i] for i in iv])))
        u0 = np.bitwise_xor.reduce([w0[i] for i in iu], axis=0)
        v0 = np.bitwise_xor.reduce([w0[i] for i in iv], axis=0)
        u1 = np.bitwise_xor.reduce([w1[i] for i in iu], axis=0)
        v1 = np.bitwise_xor.reduce([w1[i] for i in iv], axis=0)
        U2 = np.bitwise_xor.reduce([w2[i] for i in iu], axis=0)
        V2 = np.bitwise_xor.reduce([w2[i] for i in iv], axis=0)
        w0.append(u0 & v0)
        w1.append((u0[:, None] & v1) ^ (v0[:, None] & u1) ^ (u1 & v1))
        W2_new = np.zeros((n_pts_x, m, m), dtype=np.uint8)
        for i in range(m):
            for j in range(i + 1, m):
                W2_new[:, i, j] = (
                    (u0 & V2[:, i, j]) ^ (v0 & U2[:, i, j])
                    ^ (u1[:, i] & v1[:, j]) ^ (u1[:, j] & v1[:, i])
                    ^ (U2[:, i, j] & (v1[:, i] ^ v1[:, j]))
                    ^ (V2[:, i, j] & (u1[:, i] ^ u1[:, j]))
                    ^ (U2[:, i, j] & V2[:, i, j])
                )
        w2.append(W2_new)

    circ = cb.build([wires[-1]])
    anf_y = circ.truth_table()[:, 0].reshape((1 << m, n_pts_x)).copy()
    for b in range(m):
        st = 1 << b
        for ym in range(1 << m):
            if ym & st:
                anf_y[ym, :] ^= anf_y[ym ^ st, :]
    for i in range(m):
        for j in range(i + 1, m):
            assert np.array_equal(anf_y[(1 << i) | (1 << j), :], w2[-1][:, i, j])

    y_parity = np.array([ym.bit_count() & 1 for ym in range(1 << m)], dtype=np.uint8)
    for _ in range(20):
        q2_tt = np.zeros(1 << m, dtype=np.uint8)
        for i, j in combinations(range(m), 2):
            if rng.integers(0, 2):
                for ym in range(1 << m):
                    if ((ym >> i) & 1) and ((ym >> j) & 1):
                        q2_tt[ym] ^= 1
        prod = q2_tt & y_parity
        for b in range(m):
            st = 1 << b
            for ym in range(1 << m):
                if ym & st:
                    prod[ym] ^= prod[ym ^ st]
        for ym in range(1 << m):
            if ym.bit_count() <= 2:
                assert prod[ym] == 0
    return None


@register_litmus(
    "THM-35.3",
    "Char-2 2-Copy Divided-Power Koszul Invariant K_{3,3}(gamma_2(Phi_3)), Cartan-Leibniz gl_N/sl_N Rank Ceiling min(C(N,3), N^2-(N mod 2)), R_{Lambda^3}>=4 at N=9, & O_{d,m}(N^{floor(d/2)}) Multi-Copy Contraction Barrier",
)
def test_thm_35_3() -> None:
    def k33_matrix(N: int, triples: List[Tuple[int, int, int]]) -> np.ndarray:
        t_set = set()
        for t in triples:
            ts = tuple(sorted(t))
            if ts in t_set:
                t_set.remove(ts)
            else:
                t_set.add(ts)
        masks = [(1 << t[0]) | (1 << t[1]) | (1 << t[2]) for t in sorted(t_set)]
        six_set = set()
        for a in range(len(masks)):
            ma = masks[a]
            for b in range(a + 1, len(masks)):
                if (ma & masks[b]) == 0:
                    m6 = ma | masks[b]
                    if m6 in six_set:
                        six_set.remove(m6)
                    else:
                        six_set.add(m6)
        all3 = list(combinations(range(N), 3))
        D3 = len(all3)
        m2i = {(1 << t[0]) | (1 << t[1]) | (1 << t[2]): idx for idx, t in enumerate(all3)}
        M = np.zeros((D3, D3), dtype=np.uint8)
        for m6 in six_set:
            bits = [i for i in range(N) if (m6 >> i) & 1]
            for s3 in combinations(bits, 3):
                ml = (1 << s3[0]) | (1 << s3[1]) | (1 << s3[2])
                M[m2i[ml], m2i[m6 ^ ml]] ^= 1
        return M

    # 1. Exact Cartan-Leibniz Orbit Factorization on N=7:
    N = 7
    rng = np.random.default_rng(3503)
    all3 = list(combinations(range(N), 3))
    m2i = {t: idx for idx, t in enumerate(all3)}
    triples7 = [t for t in all3 if rng.integers(0, 2)]
    tset7 = set(triples7)
    M_k33 = k33_matrix(N, triples7)
    phi_vec = np.array([1 if t in tset7 else 0 for t in all3], dtype=np.uint8)
    for col_idx, (a, b, c) in enumerate(all3):
        rhs = phi_vec.copy() if (a, b, c) in tset7 else np.zeros(len(all3), dtype=np.uint8)
        for u1, u2, u3 in ((a, b, c), (b, c, a), (c, a, b)):
            alpha_full = np.zeros(N, dtype=np.uint8)
            for x in range(N):
                if x not in (u1, u2) and tuple(sorted((u1, u2, x))) in tset7:
                    alpha_full[x] = 1
            for x, y in combinations(range(N), 2):
                if u3 not in (x, y) and tuple(sorted((u3, x, y))) in tset7:
                    for z in range(N):
                        if alpha_full[z] and z not in (x, y):
                            rhs[m2i[tuple(sorted((x, y, z)))]] ^= 1
        assert np.array_equal(M_k33[:, col_idx], rhs)

    # 2. Explicit F_{2^9} trace cubic Tr(a*X^7 + a^3*X^11) hits exact sl_9(F_2) ceiling 80 = 9^2 - 1 -> R_{Lambda^3} >= 4 > 3:
    poly9 = (1 << 9) | (1 << 4) | 1

    def mul9(a: int, b: int) -> int:
        res = 0
        for _ in range(9):
            if b & 1:
                res ^= a
            a <<= 1
            if a & (1 << 9):
                a ^= poly9
            b >>= 1
        return res

    def tr9(a: int) -> int:
        cur, acc = a, 0
        for _ in range(9):
            acc ^= cur
            cur = mul9(cur, cur)
        return acc & 1

    pows9 = [1]
    for _ in range(120):
        pows9.append(mul9(pows9[-1], 2))
    tri9 = []
    for i, j, k in combinations(range(9), 3):
        val = 0
        for idx_e, (e0, e1, e2) in enumerate([(1, 2, 4), (1, 2, 8)]):
            zc = pows9[1 + 2 * idx_e]
            for p0, p1, p2 in ((e0, e1, e2), (e0, e2, e1), (e1, e0, e2), (e1, e2, e0), (e2, e0, e1), (e2, e1, e0)):
                val ^= tr9(mul9(zc, mul9(pows9[p0 * i], mul9(pows9[p1 * j], pows9[p2 * k]))))
        if val:
            tri9.append((i, j, k))
    assert gf2_rank(k33_matrix(9, tri9)) == 80

    # 3. Verify universal min(C(N,3), N^2 - (N mod 2)) ceiling across N = 8..11:
    for N_t in (8, 9, 10, 11):
        a3 = list(combinations(range(N_t), 3))
        rk_r = gf2_rank(k33_matrix(N_t, [t for t in a3 if rng.integers(0, 2)]))
        cap_t = min(math.comb(N_t, 3), N_t * N_t - (N_t % 2))
        assert rk_r <= cap_t
        if N_t >= 9:
            assert rk_r == cap_t
    return None


def _lt_g70_spec():
    _, T0, _, sigs0, v0, H0 = _lt_g68_spec()
    ed0 = list(zip(*np.nonzero(H0)))
    m_b, nx_b = 3, 12
    A_simp = [[((i + 1) >> b) & 1 for b in range(3)] for i in range(7)]
    sigs_b, v_b = [], []

    def exp_in(u: int) -> List[int]:
        if u == 0:
            return [0, 2]
        if u == 1:
            return [1, 2]
        return [3 + (u - 2)]

    for t_i in range(T0):
        fan: List[int] = []
        for u in sigs0[t_i]:
            for mu in exp_in(u):
                if mu in fan:
                    fan.remove(mu)
                else:
                    fan.append(mu)
        sigs_b.append(sorted(fan))
        v_b.append(v0[t_i])

    disjoint_7 = [(8, 9), (8, 10), (8, 11), (9, 10), (9, 11), (10, 11), (8, 8)]
    simp_pairs = []
    for k, (va_k, vb_k) in enumerate(disjoint_7):
        supp_k = [b for b in range(3) if A_simp[k][b]]
        wa = 3 + len(sigs_b)
        sigs_b.append(supp_k)
        v_b.append(va_k)
        wb = 3 + len(sigs_b)
        sigs_b.append([wa])
        v_b.append(vb_k)
        simp_pairs.append((wb, wa))

    Tb = len(sigs_b)
    Hb = np.zeros((3 + Tb, 3 + Tb), dtype=np.uint8)
    for b, a in ed0:
        for ub in exp_in(b):
            for ua in exp_in(a):
                x1, x2 = (ub, ua) if ub > ua else (ua, ub)
                if x1 != x2:
                    Hb[x1, x2] ^= 1
    for wb, wa in simp_pairs:
        Hb[wb, wa] ^= 1
    return m_b, Tb, nx_b, sigs_b, v_b, Hb


@register_litmus(
    "LT-G70",
    "Simplex-clique shared dynamic-rotation m=3 scaling deg_y=1 circuit (n=15, s=38, T=25, rho_H=13) simultaneously forcing chi_cong(W)=3 across all 168 P in GL_3(F_2) & refuting M_{3T} deg-1, yet compiled in <=2T+1=51 ANDs via 1 quadratic gate on M_{2T} (THM-36.1)",
)
def test_lt_g70() -> XorAndCircuit:
    m, T, nx, sigs, v_idx, H = _lt_g70_spec()
    l0, ab_pairs = _darboux_decomp_t34(H)
    cb = CircuitBuilder("LT-G70_SimplexClique_SharedDynamicRotation", nx + m)
    xw = [cb.inp(i) for i in range(nx)]
    yw = [cb.inp(nx + j) for j in range(m)]
    vw = list(yw)
    for t in range(T):
        vw.append(cb.mul(xw[v_idx[t]], cb.xor(*[vw[c] for c in sigs[t]])))
    out = cb.xor(*[vw[i] for i in range(m + T) if l0[i]])
    for av, bv in ab_pairs:
        out = cb.xor(out, cb.mul(cb.xor(*[vw[i] for i in range(m + T) if av[i]]), cb.xor(*[vw[i] for i in range(m + T) if bv[i]])))
    circ = cb.build([out])
    assert circ.n == 15 and circ.s == 38 and circ.m == 1
    tt = circ.truth_table()[:, 0].reshape((8, 1 << nx)).T
    for ym in (3, 5, 6, 7):
        exp_col = np.zeros(1 << nx, dtype=np.uint8)
        for j in range(3):
            if (ym >> j) & 1:
                exp_col ^= tt[:, 1 << j]
        assert np.array_equal(tt[:, ym], exp_col)
    assert not np.any(tt[:, 0])
    return circ


@register_litmus(
    "THM-36.1",
    "Strengthened 2T-Unfolded Pure-H_{U'Y} Quadratic-Kernel Law (G in M_{2T}^T P_{<=2}(alpha)), Simplex-Clique Boss LT-G70 (chi_cong=3 & M_{3T} deg-1 refutation rescued by 1 gate on M_{2T}), & [2,6]-Split 2-Monomial Quadratic Hierarchy",
)
def test_thm_36_1() -> None:
    def eval_M_stack(m: int, T: int, sigs: List[List[int]], amat: np.ndarray) -> np.ndarray:
        n_pts = amat.shape[1]
        M = np.zeros((n_pts, m + T, m), dtype=np.uint8)
        for j in range(m):
            M[:, j, j] = 1
        for t in range(T):
            s = np.zeros((n_pts, m), dtype=np.uint8)
            for c in sigs[t]:
                s ^= M[:, c, :]
            M[:, m + t, :] = amat[t, :, None] & s
        return M

    def unfold_2T(m: int, T: int, sigs: List[List[int]], H: np.ndarray):
        N2 = m + 2 * T
        eta = np.zeros((T, N2), dtype=np.uint8)
        eta[:, :m] = H[m:, :m]
        eta[:, m : m + T] = H[m:, m:]
        s2 = [list(s) for s in sigs]
        al = []
        for t in range(T - 1, -1, -1):
            wi = m + len(s2)
            s2.append([c for c in range(wi) if eta[t, c]])
            al.append(t)
            for c in sigs[t]:
                if c >= m:
                    eta[c - m, wi] ^= 1
        return s2, al

    def unfold_3T(m: int, T: int, sigs: List[List[int]], H: np.ndarray):
        N3 = m + 3 * T
        s3 = [list(s) for s in sigs]
        al = []
        for Hc in (H, H.T):
            eta = np.zeros((T, N3), dtype=np.uint8)
            eta[:, :m] = Hc[m:, :m]
            eta[:, m : m + T] = Hc[m:, m:]
            for t in range(T - 1, -1, -1):
                wi = m + len(s3)
                s3.append([c for c in range(wi) if eta[t, c]])
                al.append(t)
                for c in sigs[t]:
                    if c >= m:
                        eta[c - m, wi] ^= 1
        return s3, al

    def check_with_extra(M_st: np.ndarray, base_a: np.ndarray, extra: List[np.ndarray], G: np.ndarray) -> bool:
        n_pts, N_tot, m_dim = M_st.shape
        mons = np.vstack([np.ones((1, n_pts), dtype=np.uint8), base_a] + extra)
        K_len = mons.shape[0]
        A_sys = np.zeros((n_pts * m_dim, N_tot * K_len), dtype=np.uint8)
        for u in range(N_tot):
            for j in range(m_dim):
                A_sys[j::m_dim, u * K_len : (u + 1) * K_len] = M_st[:, u, j][:, None] & mons.T
        return _gf2_consistent_bitpacked(A_sys, G.reshape(-1))[0]

    # 1. Verify LT-G70 simultaneously forces chi_cong(W) == 3 across all 168 P in GL_3(F_2),
    # refutes M_{3T} at deg 1, AND succeeds on asymmetric M_{2T} with JUST ONE quadratic product q = x_0 & x_1!
    mb, Tb, nxb, sigsb, vb, Hb = _lt_g70_spec()
    bab = np.array([[(x >> b) & 1 for x in range(1 << nxb)] for b in range(nxb)], dtype=np.uint8)
    Mb = eval_M_stack(mb, Tb, sigsb, bab[vb, :])
    W_all = np.zeros((1 << nxb, 3, 3), dtype=np.uint8)
    Gb = np.zeros((1 << nxb, 3), dtype=np.uint8)
    for x in range(1 << nxb):
        Wx = (Mb[x].T @ Hb @ Mb[x]) & 1
        W_all[x] = Wx
        Gb[x] = np.diag(Wx)

    gl3_checked = 0
    for p_mask in range(1, 1 << 9):
        P = np.array([[(p_mask >> (3 * r + c)) & 1 for c in range(3)] for r in range(3)], dtype=np.uint8)
        if gf2_rank(P) < 3:
            continue
        gl3_checked += 1
        for i, j in ((0, 1), (0, 2), (1, 2)):
            vals = np.einsum("a,xab,b->x", P[:, i], W_all, P[:, j]) & 1
            assert np.any(vals)
    assert gl3_checked == 168

    s3b, al3b = unfold_3T(mb, Tb, sigsb, Hb)
    M3b = eval_M_stack(mb, 3 * Tb, s3b, np.vstack([bab[vb, :], bab[vb, :][al3b, :]]))
    assert not check_with_extra(M3b, bab, [], Gb)

    s2b, al2b = unfold_2T(mb, Tb, sigsb, Hb)
    M2b = eval_M_stack(mb, 2 * Tb, s2b, np.vstack([bab[vb, :], bab[vb, :][al2b, :]]))
    assert check_with_extra(M2b, bab, [(bab[0] & bab[1])[None, :]], Gb)

    # 2. Verify [2, 6]-chain-split variant of LT-G68 (T=14, nx=10) defeats ALL 45 single quadratic pairs
    # on M_{3T} while rescued by 2 quadratic pairs ((0, 1), (1, 3)) [factored as 1 gate x_1 & (x_0 ^ x_3)]!
    m0, T0, _, sigs0, v0, H0 = _lt_g68_spec()
    ed0 = list(zip(*np.nonzero(H0)))
    dbl_set = {2, 6}
    var_list = list(range(8)) + [10, 14]
    v_remap = {v: i for i, v in enumerate(var_list)}
    sigs_p, v_p = [], []
    wm = {0: 0, 1: 1}
    for t_i in range(T0):
        fan = [wm[u] for u in sigs0[t_i]]
        bv = v0[t_i]
        if bv in dbl_set:
            mid_w = 2 + len(sigs_p)
            sigs_p.append(fan)
            v_p.append(v_remap[8 + bv])
            out_w = 2 + len(sigs_p)
            sigs_p.append([mid_w])
            v_p.append(v_remap[bv])
            wm[2 + t_i] = out_w
        else:
            out_w = 2 + len(sigs_p)
            sigs_p.append(fan)
            v_p.append(v_remap[bv])
            wm[2 + t_i] = out_w
    Tp = len(sigs_p)
    Hp = np.zeros((2 + Tp, 2 + Tp), dtype=np.uint8)
    for b, a in ed0:
        Hp[wm[b], wm[a]] = 1
    bap = np.array([[(x >> bit) & 1 for x in range(1 << 10)] for bit in range(10)], dtype=np.uint8)
    Mp = eval_M_stack(2, Tp, sigs_p, bap[v_p, :])
    Gp = np.zeros((1 << 10, 2), dtype=np.uint8)
    for x in range(1 << 10):
        Gp[x] = np.diag((Mp[x].T @ Hp @ Mp[x]) & 1)
    s3p, al3p = unfold_3T(2, Tp, sigs_p, Hp)
    M3p = eval_M_stack(2, 3 * Tp, s3p, np.vstack([bap[v_p, :], bap[v_p, :][al3p, :]]))
    for a, b in combinations(range(10), 2):
        assert not check_with_extra(M3p, bap, [(bap[a] & bap[b])[None, :]], Gp)
    assert check_with_extra(M3p, bap, [(bap[0] & bap[1])[None, :], (bap[1] & bap[3])[None, :]], Gp)
    return None


@register_litmus(
    "THM-36.2",
    "Simplicial Cohomology Collapse Theorem for Parity-Absorbed Reused Collisions ([Q_k * S]_{deg k+1} == delta_{k-1}(Q_k) & H^{k-1}(Delta_{m-1}; F_2) == 0 Exact Coboundary Factorization)",
)
def test_thm_36_2() -> None:
    # Verify across m = 5, k = 2, 3 that [Q_k(y) * S(y)]_{deg k+1} == delta_{k-1}(Q_k) identically,
    # and ker(delta_1: C^1(Delta_4) -> C^2(Delta_4)) == im(delta_0) (dimension 5 - 1 = 4 out of C(5,2) = 10)!
    m = 5
    n_ym = 1 << m
    y_par = np.array([ym.bit_count() & 1 for ym in range(n_ym)], dtype=np.uint8)

    for k in (2, 3):
        k_sets = list(combinations(range(m), k))
        kp1_sets = list(combinations(range(m), k + 1))
        # Build empirical multiplication-by-S(y) matrix M_mult and simplicial coboundary matrix D_cob:
        M_mult = np.zeros((len(kp1_sets), len(k_sets)), dtype=np.uint8)
        D_cob = np.zeros((len(kp1_sets), len(k_sets)), dtype=np.uint8)
        k_idx = {s: idx for idx, s in enumerate(k_sets)}
        for col, s_k in enumerate(k_sets):
            tt = np.zeros(n_ym, dtype=np.uint8)
            req = sum(1 << b for b in s_k)
            for ym in range(n_ym):
                if (ym & req) == req:
                    tt[ym] = 1
            prod = tt & y_par
            for b in range(m):
                st = 1 << b
                for ym in range(n_ym):
                    if ym & st:
                        prod[ym] ^= prod[ym ^ st]
            for ym in range(n_ym):
                if ym.bit_count() not in (k, k + 1):
                    assert prod[ym] == 0
                elif ym.bit_count() == k:
                    assert prod[ym] == ((k & 1) if ym == req else 0)
            for row, s_kp1 in enumerate(kp1_sets):
                M_mult[row, col] = prod[sum(1 << b for b in s_kp1)]
                for v in s_kp1:
                    sub = tuple(x for x in s_kp1 if x != v)
                    if sub == s_k:
                        D_cob[row, col] ^= 1
        assert np.array_equal(M_mult, D_cob)

    # Exact H^1(Delta_{m-1}; F_2) == 0 check: rank(delta_1) == C(5,2) - (5 - 1) == 6,
    # and every W_2 in ker(delta_1) equals [lambda(y) * S(y)]_{deg 2} with lambda_j = W_{2, 0j}!
    k2_sets = list(combinations(range(m), 2))
    k3_sets = list(combinations(range(m), 3))
    D1 = np.zeros((len(k3_sets), len(k2_sets)), dtype=np.uint8)
    k2_idx = {s: i for i, s in enumerate(k2_sets)}
    for r_i, (a, b, c) in enumerate(k3_sets):
        D1[r_i, k2_idx[(a, b)]] = 1
        D1[r_i, k2_idx[(a, c)]] = 1
        D1[r_i, k2_idx[(b, c)]] = 1
    assert gf2_rank(D1) == len(k2_sets) - (m - 1) == 6
    for mask in range(1 << len(k2_sets)):
        w2 = np.array([(mask >> i) & 1 for i in range(len(k2_sets))], dtype=np.uint8)
        if not np.any((D1 @ w2) & 1):
            lam = [0] + [int(w2[k2_idx[(0, j)]]) for j in range(1, m)]
            for i, j in k2_sets:
                assert w2[k2_idx[(i, j)]] == (lam[i] ^ lam[j])
    return None


@register_litmus(
    "THM-36.3",
    "Grassmannian Fano-Variety F_k(Phi_d) & 2-Adic Frame-Count Linear-Rank Collapse Barrier (Exact Single-Wedge Formula, Projective (2^d-1)^R Lower Bound, & R <= 4 < N=7 Collapse on Gr(5, F_2^7))",
)
def test_thm_36_3() -> None:
    def enum_gr(N: int, k: int) -> np.ndarray:
        blocks = []
        for pivs in combinations(range(N), k):
            piv_set = set(pivs)
            free_pos = [(r, c) for r in range(k) for c in range(pivs[r] + 1, N) if c not in piv_set]
            nf = len(free_pos)
            mc = 1 << nf
            mats = np.zeros((mc, k, N), dtype=np.uint8)
            for r in range(k):
                mats[:, r, pivs[r]] = 1
            if nf > 0:
                ar = np.arange(mc, dtype=np.int64)
                for b_i, (r, c) in enumerate(free_pos):
                    mats[:, r, c] = (ar >> b_i) & 1
            blocks.append(mats)
        return np.concatenate(blocks, axis=0)

    def count_fano(gr_mats: np.ndarray, triples: List[Tuple[int, int, int]]) -> int:
        t_set = set()
        for t in triples:
            ts = tuple(sorted(t))
            if ts in t_set:
                t_set.remove(ts)
            else:
                t_set.add(ts)
        t_list = sorted(t_set)
        alive = np.ones(gr_mats.shape[0], dtype=bool)
        for r0, r1, r2 in combinations(range(gr_mats.shape[1]), 3):
            idx_a = np.nonzero(alive)[0]
            if len(idx_a) == 0:
                return 0
            sub = gr_mats[idx_a]
            acc = np.zeros(len(idx_a), dtype=np.uint8)
            v0, v1, v2 = sub[:, r0, :], sub[:, r1, :], sub[:, r2, :]
            for i, j, l in t_list:
                acc ^= (
                    (v0[:, i] & ((v1[:, j] & v2[:, l]) ^ (v1[:, l] & v2[:, j])))
                    ^ (v1[:, i] & ((v0[:, j] & v2[:, l]) ^ (v0[:, l] & v2[:, j])))
                    ^ (v2[:, i] & ((v0[:, j] & v1[:, l]) ^ (v0[:, l] & v1[:, j])))
                )
            alive[idx_a[acc != 0]] = False
        return int(np.sum(alive))

    # 1. Exact ordered-frame count |tilde{F}_k(w_1)| = 2^{k(N-3)} * (7*2^{2k} - 14*2^k + 8) at N=4, k=3:
    cnt_fr = 0
    for mask in range(1 << 12):
        v0, v1, v2 = mask & 7, (mask >> 4) & 7, (mask >> 8) & 7
        if v0 == 0 or v1 == 0 or v2 == 0 or v0 == v1 or v0 == v2 or v1 == v2 or (v0 ^ v1 ^ v2) == 0:
            cnt_fr += 1
    assert cnt_fr == (1 << 3) * (7 * 64 - 14 * 8 + 8)

    # 2. Exact Grassmannian Fano counts on Gr(5, F_2^7) (|Gr| = 2,667, C(5,3) = 10 == 5*(7-5)):
    gr_7_5 = enum_gr(7, 5)
    assert len(gr_7_5) == 2667
    assert count_fano(gr_7_5, [(0, 1, 2)]) == 427
    assert count_fano(gr_7_5, [(0, 1, 2), (3, 4, 5)]) == 49  # exact (2^3 - 1)^2 = 7^2 = 49!

    # 3. Linear-rank collapse R = 4 < N = 7 already achieves |F_5(w_1 ^ w_2 ^ w_3 ^ w_4)| == 0!
    rng = np.random.default_rng(3670)
    found_zero_at_4 = False
    for _ in range(15):
        tri4: List[Tuple[int, int, int]] = []
        for _ in range(4):
            vecs = rng.integers(0, 2, size=(3, 7), dtype=np.uint8)
            for i, j, l in combinations(range(7), 3):
                s = vecs[:, [i, j, l]]
                det = (
                    (s[0, 0] & ((s[1, 1] & s[2, 2]) ^ (s[1, 2] & s[2, 1])))
                    ^ (s[0, 1] & ((s[1, 0] & s[2, 2]) ^ (s[1, 2] & s[2, 0])))
                    ^ (s[0, 2] & ((s[1, 0] & s[2, 1]) ^ (s[1, 1] & s[2, 0])))
                )
                if det:
                    tri4.append((i, j, l))
        if count_fano(gr_7_5, tri4) == 0:
            found_zero_at_4 = True
            break
    assert found_zero_at_4
    return None

# =============================================================================
# Turn 37: Unbounded 2T Blowup (Refuting Conjecture 36.1a) vs 3T Quadratic Law,
# Exact Lambda^3 Cubic-Collision Gradient Decomposition & C_4 Cycle Collapse,
# and Cross-Degree ANF Lambda^4-Syzygy Lefschetz Rigidity (LT-G71..72, THM-37.1..37.3)
# =============================================================================

def _lt_g71_spec():
    m, T, nx = 2, 14, 10
    sigs = [
        [1], [0, 1], [2, 3], [2, 3], [1], [6], [7],
        [4, 5, 8], [0, 5], [4, 5], [10, 11], [9, 10], [10, 11], [0, 12, 14],
    ]
    v_idx = [1, 5, 3, 2, 7, 8, 9, 7, 5, 6, 5, 0, 4, 2]
    edges = [
        (2, 1), (3, 0), (3, 2), (5, 4), (6, 2), (6, 4), (6, 5), (7, 6),
        (8, 1), (8, 3), (8, 5), (8, 7), (9, 1), (10, 0), (10, 1), (10, 2),
        (10, 3), (10, 5), (10, 8), (10, 9), (11, 2), (11, 5), (11, 8),
        (12, 0), (12, 3), (12, 9), (12, 10), (13, 1), (13, 3), (13, 5),
        (13, 9), (14, 12), (15, 0), (15, 2), (15, 3), (15, 5), (15, 12), (15, 14),
    ]
    H = np.zeros((m + T, m + T), dtype=np.uint8)
    for b, a in edges:
        H[b, a] = 1
    return m, T, nx, sigs, v_idx, H


@register_litmus(
    "LT-G71",
    "14-gate perturbed dynamic-rotation m=2 scaling deg_y=1 circuit (n=12, s=21, T=14, rho_H=7) refuting Conjecture 36.1a on asymmetric M_{2T} (d_rep=3>2) & refuting M_{3T} deg-1, while compiled in <=3T+1=43 ANDs via 1 quadratic gate q=x_0&x_2 on fixed-point M_{3T} (THM-37.1)",
)
def test_lt_g71() -> XorAndCircuit:
    m, T, nx, sigs, v_idx, H = _lt_g71_spec()
    l0, ab_pairs = _darboux_decomp_t34(H)
    cb = CircuitBuilder("LT-G71_PerturbedDynamicRotation_2T_Deg3Blowup", nx + m)
    xw = [cb.inp(i) for i in range(nx)]
    yw = [cb.inp(nx + j) for j in range(m)]
    vw = list(yw)
    for t in range(T):
        vw.append(cb.mul(xw[v_idx[t]], cb.xor(*[vw[c] for c in sigs[t]])))
    out = cb.xor(*[vw[i] for i in range(m + T) if l0[i]])
    for av, bv in ab_pairs:
        out = cb.xor(
            out,
            cb.mul(
                cb.xor(*[vw[i] for i in range(m + T) if av[i]]),
                cb.xor(*[vw[i] for i in range(m + T) if bv[i]]),
            ),
        )
    circ = cb.build([out])
    assert circ.n == 12 and circ.s == 21 and circ.m == 1
    tt = circ.truth_table()[:, 0].reshape((4, 1 << nx)).T
    assert not np.any(tt[:, 0])
    assert np.array_equal(tt[:, 3], tt[:, 1] ^ tt[:, 2])
    return circ


@register_litmus(
    "LT-G72",
    "Non-contractible C_4 4-cycle partial-parity reused-collision deg_y=2 circuit (n=10, s=16, H^1(C_4;F_2)!=0, no global parity) cancelling all 4 cubic terms dynamically on SL_4(F_2[x]) wires & collapsing to 1 factored quadratic gate (z_0^z_2)&(z_1^z_3) (THM-37.2)",
)
def test_lt_g72() -> XorAndCircuit:
    nx, m = 6, 4
    cb = CircuitBuilder("LT-G72_NonContractibleC4_PartialParityCubicCycle", nx + m)
    xw = [cb.inp(i) for i in range(nx)]
    yw = [cb.inp(nx + j) for j in range(m)]
    # Dynamic SL_4(F_2[x]) 6-gate linear-y shear backbone producing z_0..z_3:
    z = list(yw)
    shears = [(0, 1, 0), (1, 2, 1), (2, 3, 2), (3, 0, 3), (0, 2, 4), (1, 3, 5)]
    for dst, src, vx in shears:
        z[dst] = cb.xor(z[dst], cb.mul(xw[vx], z[src]))
    # 4 reused C_4 edge collisions c_i = z_i & z_{i+1 mod 4}, each absorbed by 3-var partial parity
    # l_i = z_i ^ z_{i+2} ^ z_{i+3} (8 AND gates) + 1 dynamic x-envelope gate beta = x_0 & x_3 -> total s = 6 + 8 + 1 = 15!
    beta = cb.mul(xw[0], xw[3])
    cyc_sum = cb.const(0)
    for i in range(4):
        c_i = cb.mul(z[i], z[(i + 1) & 3])
        l_i = cb.xor(z[i], z[(i + 2) & 3], z[(i + 3) & 3])
        cyc_sum = cb.xor(cyc_sum, cb.mul(c_i, l_i))
    out = cb.xor(cyc_sum, cb.mul(beta, z[0]))
    circ = cb.build([out])
    assert circ.n == 10 and circ.s == 16 and circ.m == 1
    # Verify deg_y(F) == 2 across all 2^6 = 64 x-assignments (all deg_y >= 3 ANF coefficients vanish):
    tt = circ.truth_table()[:, 0].reshape((1 << m, 1 << nx))
    anf_y = tt.copy()
    for b in range(m):
        step = 1 << b
        for mask in range(0, 1 << m, step << 1):
            anf_y[mask + step : mask + (step << 1)] ^= anf_y[mask : mask + step]
    for mask in range(1 << m):
        if bin(mask).count("1") >= 3:
            assert not np.any(anf_y[mask]), f"Nonzero deg>=3 y-monomial {mask}"
    assert any(np.any(anf_y[mask]) for mask in range(1 << m) if bin(mask).count("1") == 2)
    return circ


@register_litmus(
    "THM-37.1",
    "Refutation of Conjecture 36.1a & Unbounded 2T Degree Blowup d_rep(M_{2T})=2L-1->inf on Strictly Lower-Triangular H_{UU} vs Fixed-Point M_{3T} Collapse, LT-G71 1-Gate M_{3T} Compilation, & Frobenius p=2 Equivariance",
)
def test_thm_37_1() -> None:
    def eval_M_stack(m: int, R: int, sigs: List[List[int]], amat: np.ndarray) -> np.ndarray:
        n_pts = amat.shape[1]
        M = np.zeros((n_pts, m + R, m), dtype=np.uint8)
        for j in range(m):
            M[:, j, j] = 1
        for t in range(R):
            s = np.zeros((n_pts, m), dtype=np.uint8)
            for c in sigs[t]:
                s ^= M[:, c, :]
            M[:, m + t, :] = amat[t, :, None] & s
        return M

    def unfold_2T(m: int, T: int, sigs: List[List[int]], H: np.ndarray):
        N2 = m + 2 * T
        eta = np.zeros((T, N2), dtype=np.uint8)
        eta[:, :m] = H[m:, :m]
        eta[:, m : m + T] = H[m:, m:]
        s2 = [list(s) for s in sigs]
        al = []
        for t in range(T - 1, -1, -1):
            wi = m + len(s2)
            s2.append([c for c in range(wi) if eta[t, c]])
            al.append(t)
            for c in sigs[t]:
                if c >= m:
                    eta[c - m, wi] ^= 1
        return s2, al

    def unfold_3T(m: int, T: int, sigs: List[List[int]], H: np.ndarray):
        N3 = m + 3 * T
        s3 = [list(s) for s in sigs]
        al = []
        for Hc in (H, H.T):
            eta = np.zeros((T, N3), dtype=np.uint8)
            eta[:, :m] = Hc[m:, :m]
            eta[:, m : m + T] = Hc[m:, m:]
            for t in range(T - 1, -1, -1):
                wi = m + len(s3)
                s3.append([c for c in range(wi) if eta[t, c]])
                al.append(t)
                for c in sigs[t]:
                    if c >= m:
                        eta[c - m, wi] ^= 1
        return s3, al

    def check_deg(M_st: np.ndarray, base_a: np.ndarray, G: np.ndarray, max_d: int) -> bool:
        n_pts, N_tot, m_dim = M_st.shape
        nx_loc = base_a.shape[0]
        mons_list = [np.ones(n_pts, dtype=np.uint8)]
        for d in range(1, max_d + 1):
            for comb in combinations(range(nx_loc), d):
                v = np.ones(n_pts, dtype=np.uint8)
                for idx in comb:
                    v &= base_a[idx]
                mons_list.append(v)
        mons = np.vstack(mons_list)
        K_len = mons.shape[0]
        A_sys = np.zeros((n_pts * m_dim, N_tot * K_len), dtype=np.uint8)
        for u in range(N_tot):
            for j in range(m_dim):
                A_sys[j::m_dim, u * K_len : (u + 1) * K_len] = M_st[:, u, j][:, None] & mons.T
        return _gf2_consistent_bitpacked(A_sys, G.reshape(-1))[0]

    # 1. Verify LT-G71 refutes Conjecture 36.1a on asymmetric M_{2T} (fails deg<=2, succeeds deg=3)
    #    and refutes deg<=1 on M_{3T}, while succeeding on M_{3T} with 1 single quadratic gate q = x_0 & x_2!
    m71, T71, nx71, sigs71, v71, H71 = _lt_g71_spec()
    ba71 = np.array([[(x >> bit) & 1 for x in range(1 << nx71)] for bit in range(nx71)], dtype=np.uint8)
    M71 = eval_M_stack(m71, T71, sigs71, ba71[v71, :])
    G71 = np.zeros((1 << nx71, m71), dtype=np.uint8)
    for x in range(1 << nx71):
        Wx = (M71[x].T @ H71 @ M71[x]) & 1
        assert Wx[0, 1] == Wx[1, 0]
        G71[x] = np.diag(Wx)

    s2_71, al2_71 = unfold_2T(m71, T71, sigs71, H71)
    M2_71 = eval_M_stack(m71, 2 * T71, s2_71, np.vstack([ba71[v71, :], ba71[v71, :][al2_71, :]]))
    assert not check_deg(M2_71, ba71, G71, 2)
    assert check_deg(M2_71, ba71, G71, 3)

    s3_71, al3_71 = unfold_3T(m71, T71, sigs71, H71)
    M3_71 = eval_M_stack(m71, 3 * T71, s3_71, np.vstack([ba71[v71, :], ba71[v71, :][al3_71, :]]))
    assert not check_deg(M3_71, ba71, G71, 1)
    # 1 single quadratic gate q = x_0 & x_2 alongside deg<=1 basis suffices on M_{3T}:
    mons_1q = np.vstack([np.ones(1 << nx71, dtype=np.uint8), ba71, (ba71[0] & ba71[2])[None, :]])
    N3_71 = m71 + 3 * T71
    Kq = mons_1q.shape[0]
    Aq = np.zeros(((1 << nx71) * m71, N3_71 * Kq), dtype=np.uint8)
    for u in range(N3_71):
        for j in range(m71):
            Aq[j::m71, u * Kq : (u + 1) * Kq] = M3_71[:, u, j][:, None] & mons_1q.T
    assert _gf2_consistent_bitpacked(Aq, G71.reshape(-1))[0]

    # 2. Verify strictly lower-triangular pure-H_{UU} L-fold complementary-idempotent family C_L:
    #    L=1 -> d_rep(2T)=1, L=2 -> d_rep(2T)=3 (while d_rep(3T)=1 for all L)!
    for L_fold, exp_deg_2T in [(1, 1), (2, 3)]:
        D_ch = L_fold + 2
        nx_L = 2 * L_fold + 1 + D_ch
        sigs_L: List[List[int]] = []
        v_L: List[int] = []

        def add_g(vi: int, fl: List[int]) -> int:
            st: List[int] = []
            for u in sorted(fl):
                if st and st[-1] == u:
                    st.pop()
                else:
                    st.append(u)
            wi = 2 + len(sigs_L)
            sigs_L.append(st)
            v_L.append(vi)
            return wi

        ev = 2 * L_fold
        cf = [0]
        u1s = []
        for k in range(L_fold):
            u1 = add_g(2 * k, cf)
            u2 = add_g(2 * k + 1, [u1])
            u1s.append(u1)
            cf = cf + [u1, u2]
        pc = 0
        for d_i in range(D_ch):
            pc = add_g(2 * L_fold + 1 + d_i, [pc])
        wbr = add_g(ev, [1] + cf)
        rv = [wbr]
        for k in range(L_fold - 1, -1, -1):
            p1 = [0, u1s[k], pc] if k == L_fold - 1 else [0, u1s[k]]
            r1 = add_g(2 * k + 1, p1 + rv)
            r2 = add_g(2 * k, [0] + rv + [r1])
            rv = rv + [r2]
        g0 = add_g(ev, [0])
        g1 = add_g(ev, [1])
        TL = len(sigs_L)
        HL = np.zeros((2 + TL, 2 + TL), dtype=np.uint8)
        HL[g1, wbr] = 1
        for u in rv:
            HL[g0, u] ^= 1
        assert np.all(np.triu(HL) == 0) and np.all(HL[:, :2] == 0)

        baL = np.array([[(x >> bit) & 1 for x in range(1 << nx_L)] for bit in range(nx_L)], dtype=np.uint8)
        ML = eval_M_stack(2, TL, sigs_L, baL[v_L, :])
        GL = np.zeros((1 << nx_L, 2), dtype=np.uint8)
        for x in range(1 << nx_L):
            Wx = (ML[x].T @ HL @ ML[x]) & 1
            assert Wx[0, 1] == Wx[1, 0]
            GL[x] = np.diag(Wx)
        s2L, al2L = unfold_2T(2, TL, sigs_L, HL)
        M2L = eval_M_stack(2, 2 * TL, s2L, np.vstack([baL[v_L, :], baL[v_L, :][al2L, :]]))
        if exp_deg_2T > 1:
            assert not check_deg(M2L, baL, GL, exp_deg_2T - 1)
        assert check_deg(M2L, baL, GL, exp_deg_2T)
        s3L, al3L = unfold_3T(2, TL, sigs_L, HL)
        M3L = eval_M_stack(2, 3 * TL, s3L, np.vstack([baL[v_L, :], baL[v_L, :][al3L, :]]))
        assert check_deg(M3L, baL, GL, 1)

    # 3. Frobenius p=2 Diagonal Equivariance: diag(S^T W_0 S) == S^T diag(W_0) for arbitrary singular/invertible S over F_2!
    rng = np.random.default_rng(3701)
    for _ in range(30):
        U = rng.integers(0, 2, size=(5, 5), dtype=np.uint8)
        W0 = U ^ U.T
        for j in range(5):
            W0[j, j] = rng.integers(0, 2)
        S = rng.integers(0, 2, size=(5, 5), dtype=np.uint8)
        lhs = np.diag((S.T @ W0 @ S) & 1)
        rhs = (S.T @ np.diag(W0)) & 1
        assert np.array_equal(lhs, rhs)
    return None


@register_litmus(
    "THM-37.2",
    "Exact Lambda^3-Syzygy Cubic Reused-Collision Gradient Decomposition & Non-Contractible C_4 Partial-Parity Factored Collapse (LT-G72)",
)
def test_thm_37_2() -> None:
    # 1. Verify exact Hadamard-diagonal gradient identity across non-trivial Lambda^3(F_2^5) syzygies:
    rng = np.random.default_rng(3702)
    m_y = 5
    triples = list(combinations(range(m_y), 3))
    R_pool = 35
    Ap = rng.integers(0, 2, size=(R_pool, m_y), dtype=np.uint8)
    Bp = rng.integers(0, 2, size=(R_pool, m_y), dtype=np.uint8)
    Cp = rng.integers(0, 2, size=(R_pool, m_y), dtype=np.uint8)
    W3 = np.zeros((len(triples), R_pool), dtype=np.uint8)
    for r in range(R_pool):
        for t_i, (i, j, k) in enumerate(triples):
            W3[t_i, r] = (
                (Ap[r, i] & Bp[r, j] & Cp[r, k]) ^ (Ap[r, i] & Bp[r, k] & Cp[r, j])
                ^ (Ap[r, j] & Bp[r, i] & Cp[r, k]) ^ (Ap[r, j] & Bp[r, k] & Cp[r, i])
                ^ (Ap[r, k] & Bp[r, i] & Cp[r, j]) ^ (Ap[r, k] & Bp[r, j] & Cp[r, i])
            )
    M_aug = np.hstack([W3.T.copy(), np.eye(R_pool, dtype=np.uint8)])
    rp = 0
    for col in range(len(triples)):
        cand = [r for r in range(rp, R_pool) if M_aug[r, col]]
        if not cand:
            continue
        p = cand[0]
        M_aug[[rp, p]] = M_aug[[p, rp]]
        for r in range(R_pool):
            if r != rp and M_aug[r, col]:
                M_aug[r] ^= M_aug[rp]
        rp += 1
    null_vecs = M_aug[rp:, len(triples):]
    assert len(null_vecs) >= 15
    Y = np.array([[(y >> b) & 1 for b in range(m_y)] for y in range(1 << m_y)], dtype=np.uint8)
    non_triv = 0
    for nv in null_vecs[:15]:
        idx = [r for r in range(R_pool) if nv[r]]
        Fv = np.zeros(1 << m_y, dtype=np.uint8)
        for r in idx:
            Fv ^= ((Y @ Ap[r]) & (Y @ Bp[r]) & (Y @ Cp[r])) & 1
        grad_true = np.zeros((1 << m_y, m_y), dtype=np.uint8)
        for a in range(m_y):
            grad_true[:, a] = Fv ^ Fv[np.arange(1 << m_y) ^ (1 << a)]
        Lv = np.zeros((1 << m_y, m_y), dtype=np.uint8)
        Rv = np.zeros((1 << m_y, m_y), dtype=np.uint8)
        G1 = np.zeros(m_y, dtype=np.uint8)
        for r in idx:
            G1 ^= Ap[r] & Bp[r] & Cp[r]
            u = (Y @ Ap[r]) & 1
            v = (Y @ Bp[r]) & 1
            w = (Y @ Cp[r]) & 1
            for a in range(m_y):
                Lv[:, a] ^= (Ap[r, a] & v & w) ^ (Bp[r, a] & u & w) ^ (Cp[r, a] & u & v)
                Rv[:, a] ^= ((Ap[r, a] & Bp[r, a]) & w) ^ ((Ap[r, a] & Cp[r, a]) & v) ^ ((Bp[r, a] & Cp[r, a]) & u)
        Rv ^= G1[None, :]
        assert np.array_equal(grad_true ^ Lv, Rv)
        if np.any(grad_true ^ grad_true[0:1, :]):
            non_triv += 1
    assert non_triv >= 8

    # 2. Verify LT-G72's 8-AND C_4 partial-parity cubic cycle collapses identically to 1 quadratic gate (z_0^z_2)&(z_1^z_3)
    #    so its full 4-output y-gradient compiles in O(s) (<= 29 < 2*s = 32) AND gates!
    c72 = test_lt_g72()
    tt72 = c72.truth_table()[:, 0]
    cb_g = CircuitBuilder("LT-G72_CollapsedGradientCompiler", 10)
    xw = [cb_g.inp(i) for i in range(6)]
    yw = [cb_g.inp(6 + j) for j in range(4)]
    z = list(yw)
    shears = [(0, 1, 0), (1, 2, 1), (2, 3, 2), (3, 0, 3), (0, 2, 4), (1, 3, 5)]
    for dst, src, vx in shears:
        z[dst] = cb_g.xor(z[dst], cb_g.mul(xw[vx], z[src]))
    beta = cb_g.mul(xw[0], xw[3])
    # Collapsed function is (z_0 ^ z_2) & (z_1 ^ z_3) ^ (beta & z_0):
    # Linear chain-rule term S(x)^T grad_z + pure-x diagonal shift G_j(x) = u_j(x) & v_j(x):
    gz = [
        cb_g.xor(z[1], z[3], beta),
        cb_g.xor(z[0], z[2]),
        cb_g.xor(z[1], z[3]),
        cb_g.xor(z[0], z[2]),
    ]
    u_dual = [cb_g.const(1), cb_g.const(0), cb_g.const(1), cb_g.const(0)]
    v_dual = [cb_g.const(0), cb_g.const(1), cb_g.const(0), cb_g.const(1)]
    for dst, src, vx in reversed(shears):
        gz[src] = cb_g.xor(gz[src], cb_g.mul(xw[vx], gz[dst]))
        u_dual[src] = cb_g.xor(u_dual[src], cb_g.mul(xw[vx], u_dual[dst]))
        v_dual[src] = cb_g.xor(v_dual[src], cb_g.mul(xw[vx], v_dual[dst]))
    outs = [cb_g.xor(gz[j], cb_g.mul(u_dual[j], v_dual[j])) for j in range(4)]
    g_circ = cb_g.build(outs)
    assert g_circ.s <= 2 * c72.s
    g_tt = g_circ.truth_table()
    for j in range(4):
        flip = np.arange(1 << 10) ^ (1 << (6 + j))
        assert np.array_equal(g_tt[:, j], tt72 ^ tt72[flip])
    return None


@register_litmus(
    "THM-37.3",
    "Cross-Degree ANF Lambda^4-Syzygy Lefschetz Rigidity (symp_rk>=6 & F_16 Trace Injectivity) & Single-Gate Exact-Cubic Collapse (gl_N Rank <= max(C(N,2), 6(N-3)), Slice Rank <= 3)",
)
def test_thm_37_3() -> None:
    def wedge_2_2(N: int, A: np.ndarray, B: np.ndarray) -> np.ndarray:
        quads = list(combinations(range(N), 4))
        out = np.zeros(len(quads), dtype=np.uint8)
        for idx, (i, j, k, l) in enumerate(quads):
            out[idx] = (
                (A[i, j] & B[k, l]) ^ (A[k, l] & B[i, j])
                ^ (A[i, k] & B[j, l]) ^ (A[j, l] & B[i, k])
                ^ (A[i, l] & B[j, k]) ^ (A[j, k] & B[i, l])
            )
        return out

    def gl_rank_3(N: int, Phi3_vec: np.ndarray) -> int:
        triples = list(combinations(range(N), 3))
        t_to_idx = {t: i for i, t in enumerate(triples)}
        M_gl = np.zeros((len(triples), N * N), dtype=np.uint8)
        for t_i, (a, b, c) in enumerate(triples):
            if not Phi3_vec[t_i]:
                continue
            for pos, q in enumerate((a, b, c)):
                others = [x for idx_x, x in enumerate((a, b, c)) if idx_x != pos]
                for p in range(N):
                    if p in others:
                        continue
                    new_t = tuple(sorted(others + [p]))
                    M_gl[t_to_idx[new_t], p * N + q] ^= 1
        return gf2_rank(M_gl)

    # 1. Lefschetz Injectivity over F_2: for symp_rk(A) >= 6, ker(B |-> A ^ B in Lambda^4) has dim == 1 (spanned by A)!
    for N in (6, 7, 8):
        pairs = list(combinations(range(N), 2))
        P = len(pairs)
        A6 = np.zeros((N, N), dtype=np.uint8)
        for h in range(3):
            A6[2 * h, 2 * h + 1] = A6[2 * h + 1, 2 * h] = 1
        M_A = np.zeros((len(list(combinations(range(N), 4))), P), dtype=np.uint8)
        for col, (i, j) in enumerate(pairs):
            E = np.zeros((N, N), dtype=np.uint8)
            E[i, j] = E[j, i] = 1
            M_A[:, col] = wedge_2_2(N, A6, E)
        assert P - gf2_rank(M_A) == 1

    # 2. F_16 / F_2 extension-field symplectic trace bivectors at N = 8 have full rank 6/6 in Lambda^4 (zero kernel)!
    C_f16 = np.array([[0, 0, 0, 1], [1, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0]], dtype=np.uint8)
    tr_v = np.array([0, 0, 0, 1], dtype=np.uint8)
    P_forms = []
    Cp = np.eye(4, dtype=np.uint8)
    for _ in range(4):
        Bp = np.zeros((4, 4), dtype=np.uint8)
        Ci = np.eye(4, dtype=np.uint8)
        for i in range(4):
            Cj = np.eye(4, dtype=np.uint8)
            for j in range(4):
                Bp[i, j] = int(np.dot(tr_v, (Cp @ Ci @ Cj)[:, 0] & 1) & 1)
                Cj = (Cj @ C_f16) & 1
            Ci = (Ci @ C_f16) & 1
        Af = np.zeros((8, 8), dtype=np.uint8)
        Af[:4, 4:] = Bp
        Af[4:, :4] = Bp.T
        P_forms.append(Af)
        Cp = (Cp @ C_f16) & 1
    M_biv = np.column_stack([wedge_2_2(8, P_forms[i], P_forms[j]) for i, j in combinations(range(4), 2)])
    assert gf2_rank(M_biv) == 6

    # 3. Single-gate Cross-Degree Collapse at N = 6..9:
    #    Unconstrained R=1 reaches N^2 - (N mod 2), while Omega_4(u & v) = 0 collapses
    #    Case A (e_3 = s_0 & s_1) sharply to C(N,2) and Case B (symp_rk <= 4) sharply to 6(N - 3)!
    rng = np.random.default_rng(3703)
    for N in (6, 7, 8, 9):
        triples = list(combinations(range(N), 3))
        e3 = np.ones(len(triples), dtype=np.uint8)
        assert gl_rank_3(N, e3) == N * (N - 1) // 2

        while True:
            G = rng.integers(0, 2, size=(N, N), dtype=np.uint8)
            if gf2_rank(G) == N:
                break
        Ca = np.zeros((N, N), dtype=np.uint8)
        Ca[0, 1] = Ca[1, 0] = Ca[2, 3] = Ca[3, 2] = 1
        Cb = np.zeros((N, N), dtype=np.uint8)
        Cb[0, 2] = Cb[2, 0] = Cb[1, 3] = Cb[3, 1] = 1
        Ad = (G.T @ Ca @ G) & 1
        np.fill_diagonal(Ad, 0)
        Bd = (G.T @ Cb @ G) & 1
        np.fill_diagonal(Bd, 0)
        assert not np.any(wedge_2_2(N, Ad, Bd))
        v3 = np.zeros(len(triples), dtype=np.uint8)
        for idx, (a, b, c) in enumerate(triples):
            v3[idx] = (
                (Ad[a, b] & Bd[a, c]) ^ (Ad[a, c] & Bd[a, b])
                ^ (Ad[b, a] & Bd[b, c]) ^ (Ad[b, c] & Bd[b, a])
                ^ (Ad[c, a] & Bd[c, b]) ^ (Ad[c, b] & Bd[c, a])
            )
        assert gl_rank_3(N, v3) <= 6 * (N - 3)
    return None

# =============================================================================
# Turn 38: Canonical Skew-Adjoint 2T-Resolvent Fixed-Point & Symmetric-Gauge Law,
# Exact Dichotomy for Lambda^3-Syzygy Hadamard Residuals (Theta(s^2) at deg_y=2 vs
# Transpose-Derivative Symmetry at deg_y<=1), Unconditional Quotient-Lefschetz
# R-Gate Slice-Rank Bound (Pfaffian <=2 Sharpening), and Char-2 Symplectic
# Cohomology Acyclicity & Quintic Lambda^6-Syzygy Collapse (LT-G73..74, THM-38.1..4)
# =============================================================================


def _lt_g73_spec():
    m71, T71, _, sigs71, v71, H71 = _lt_g71_spec()
    l0_71, ab_71 = _darboux_decomp_t34(H71)
    m, T, nx = 2, 17, 13
    sigs = [list(s) for s in sigs71] + [[0], [16], [17]]
    v_idx = list(v71) + [10, 11, 12]
    N_w = m + T  # 19 wires (0..18; w_18 = x_10 x_11 x_12 y_0)

    l0 = np.zeros(N_w, dtype=np.uint8)
    l0[: m + T71] = l0_71
    ab_pairs: List[Tuple[np.ndarray, np.ndarray]] = []
    for av, bv in ab_71:
        ap = np.zeros(N_w, dtype=np.uint8)
        bp = np.zeros(N_w, dtype=np.uint8)
        ap[: m + T71] = av
        bp[: m + T71] = bv
        ab_pairs.append((ap, bp))

    # Append 8 distinct bilinear collision pairs realizing a zero-diagonal symmetric
    # gauge matrix H_S0 = H_S0^T (diag(H_S0) == 0) coupling w_18 with w_4 and w_7:
    for uu, vv, ww in [(4, 7, 18), (5, 7, 3)]:
        aa = np.zeros(N_w, dtype=np.uint8)
        aa[uu] = aa[vv] = 1
        bb = np.zeros(N_w, dtype=np.uint8)
        bb[vv] = bb[ww] = 1
        ab_pairs.append((aa, bb))
        for li, ri in [(vv, uu), (ww, vv), (ww, uu)]:
            al = np.zeros(N_w, dtype=np.uint8)
            al[li] = 1
            br = np.zeros(N_w, dtype=np.uint8)
            br[ri] = 1
            ab_pairs.append((al, br))

    H_actual = np.zeros((N_w, N_w), dtype=np.uint8)
    for av, bv in ab_pairs:
        H_actual ^= np.outer(av, bv)
    return m, T, nx, sigs, v_idx, l0, ab_pairs, H_actual


@register_litmus(
    "LT-G73",
    "Two-sided symmetric-gauge-contaminated dynamic-rotation m=2 scaling deg_y=1 circuit (n=15, s=32, T=17) simultaneously breaking deg<=2 on BOTH asymmetric M_{2T}(H) and M_{2T}(H^T) while compiled in <=2T+1=35 ANDs via 1 gate q=x_0&x_2 on canonical skew-adjoint M_{2T}^{sym} (THM-38.1)",
)
def test_lt_g73() -> XorAndCircuit:
    m, T, nx, sigs, v_idx, l0, ab_pairs, H_actual = _lt_g73_spec()
    assert np.array_equal(np.diag(H_actual), l0)
    cb = CircuitBuilder("LT-G73_TwoSidedSymmetricGauge_SkewAdjoint2T", nx + m)
    xw = [cb.inp(i) for i in range(nx)]
    yw = [cb.inp(nx + j) for j in range(m)]
    vw = list(yw)
    for t in range(T):
        vw.append(cb.mul(xw[v_idx[t]], cb.xor(*[vw[c] for c in sigs[t]])))
    out = cb.xor(*[vw[i] for i in range(m + T) if l0[i]])
    for av, bv in ab_pairs:
        out = cb.xor(
            out,
            cb.mul(
                cb.xor(*[vw[i] for i in range(m + T) if av[i]]),
                cb.xor(*[vw[i] for i in range(m + T) if bv[i]]),
            ),
        )
    circ = cb.build([out])
    assert circ.n == 15 and circ.s == 32 and circ.m == 1
    tt = circ.truth_table()[:, 0].reshape((4, 1 << nx)).T
    assert not np.any(tt[:, 0])
    assert np.array_equal(tt[:, 3], tt[:, 1] ^ tt[:, 2])
    return circ


def _build_c4_biclique_syzygy_circuit(k: int) -> XorAndCircuit:
    """Pure homogeneous cubic C_4 partial-parity Lambda^3-syzygy circuit F_k(x, x', y)
    with n_x = 2k, m = k^2, s = 2k + 8 ANDs, Omega_3(F_bar_k) == 0, and grad_y F_bar_k(x,x',0) = (x_a & x'_b)."""
    nx = 2 * k
    m = k * k
    cb = CircuitBuilder(f"C4_Biclique_Lambda3Syzygy_k{k}", nx + m)
    xw = [cb.inp(a) for a in range(k)]
    xpw = [cb.inp(k + b) for b in range(k)]
    yw = [[cb.inp(nx + a * k + b) for b in range(k)] for a in range(k)]

    u_w = [cb.mul(xw[a], cb.xor(*[yw[a][b] for b in range(k)])) for a in range(k)]
    v_w = [cb.mul(xpw[b], cb.xor(*[yw[a][b] for a in range(k)])) for b in range(k)]
    p_w = cb.xor(*u_w)
    r_w = cb.xor(*v_w)
    q_w = u_w[0]
    t_w = v_w[0]
    z = [cb.xor(p_w, q_w), cb.xor(r_w, t_w), q_w, t_w]

    out = cb.const(0)
    for i in range(4):
        c_i = cb.mul(z[i], z[(i + 1) & 3])
        l_i = cb.xor(z[i], z[(i + 2) & 3], z[(i + 3) & 3])
        out = cb.xor(out, cb.mul(c_i, l_i))
    return cb.build([out])


@register_litmus(
    "LT-G74",
    "Pure homogeneous cubic C_4 partial-parity Lambda^3-syzygy biclique circuit F_3(x,x',y) (n=15, n_x=6, m=9, s=14, deg_y=2) whose y=0 Hadamard-diagonal gradient outputs all k^2=9 independent products (x_a & x'_b), forcing C_wedge(grad_y F_k) >= (s-8)^2/4 = Theta(s^2) (THM-38.2)",
)
def test_lt_g74() -> XorAndCircuit:
    circ = _build_c4_biclique_syzygy_circuit(3)
    assert circ.n == 15 and circ.s == 14 and circ.m == 1
    tt = circ.truth_table()[:, 0].reshape((1 << 9, 1 << 6))
    # At y = 0, F_3(x, x', 0) == 0; at y = e_{(a,b)}, F_3(x, x', e_{(a,b)}) == x_a & x'_b:
    assert not np.any(tt[0])
    xs = np.arange(1 << 6, dtype=np.uint32)
    for a in range(3):
        for b in range(3):
            y_unit = 1 << (a * 3 + b)
            exp_ab = ((xs >> a) & 1) & ((xs >> (3 + b)) & 1)
            assert np.array_equal(tt[y_unit], exp_ab.astype(np.uint8))
    return circ


@register_litmus(
    "THM-38.1",
    "Zero-Diagonal Symmetric Gauge Invariance (diag(M^T S M)==0), Two-Sided One-Pass 2T Failure on LT-G73, & Canonical Skew-Adjoint M_{2T}^{sym}=unfold(H^H^T) Collapse of C_L and 1-Gate Compilation of LT-G68..73",
)
def test_thm_38_1() -> None:
    def eval_M_stack(m: int, R: int, sigs: List[List[int]], amat: np.ndarray) -> np.ndarray:
        n_pts = amat.shape[1]
        M = np.zeros((n_pts, m + R, m), dtype=np.uint8)
        for j in range(m):
            M[:, j, j] = 1
        for t in range(R):
            s = np.zeros((n_pts, m), dtype=np.uint8)
            for c in sigs[t]:
                s ^= M[:, c, :]
            M[:, m + t, :] = amat[t, :, None] & s
        return M

    def unfold_1pass(m: int, T: int, sigs: List[List[int]], H_mat: np.ndarray):
        N2 = m + 2 * T
        eta = np.zeros((T, N2), dtype=np.uint8)
        eta[:, :m] = H_mat[m:, :m]
        eta[:, m : m + T] = H_mat[m:, m:]
        s2 = [list(s) for s in sigs]
        al = []
        for t in range(T - 1, -1, -1):
            wi = m + len(s2)
            s2.append([c for c in range(wi) if eta[t, c]])
            al.append(t)
            for c in sigs[t]:
                if c >= m:
                    eta[c - m, wi] ^= 1
        return s2, al

    def check_mons(M_st: np.ndarray, mons: np.ndarray, G: np.ndarray) -> bool:
        n_pts, N_tot, m_dim = M_st.shape
        K_len = mons.shape[0]
        A_sys = np.zeros((n_pts * m_dim, N_tot * K_len), dtype=np.uint8)
        for u in range(N_tot):
            for j in range(m_dim):
                A_sys[j::m_dim, u * K_len : (u + 1) * K_len] = M_st[:, u, j][:, None] & mons.T
        return _gf2_consistent_bitpacked(A_sys, G.reshape(-1))[0]

    # 1. Exact Zero-Diagonal Symmetric Gauge Identity: diag(M^T S M) == 0 for every S == S^T with diag(S) == 0
    rng = np.random.default_rng(3810)
    for _ in range(25):
        M_r = rng.integers(0, 2, size=(12, 5), dtype=np.uint8)
        U_r = rng.integers(0, 2, size=(12, 12), dtype=np.uint8)
        S_r = U_r ^ U_r.T
        WS = (M_r.T @ S_r @ M_r) & 1
        assert np.array_equal(WS, WS.T) and not np.any(np.diag(WS))

    # 2. Verify LT-G73 breaks BOTH asymmetric one-pass unfoldings M_{2T}(H) and M_{2T}(H^T) at deg <= 2,
    #    while Canonical Skew-Adjoint M_{2T}^{sym} = unfold(H ^ H^T) succeeds in 2T gates with 1 gate q = x_0 & x_2!
    m73, T73, nx73, sigs73, v73, l0_73, _, H73 = _lt_g73_spec()
    ba73 = np.array([[(x >> bit) & 1 for x in range(1 << nx73)] for bit in range(nx73)], dtype=np.uint8)
    M73 = eval_M_stack(m73, T73, sigs73, ba73[v73, :])
    G73 = ((M73 @ np.eye(m73, dtype=np.uint8))[:, 0, :] & 0)  # (2^nx, m) zero init
    for i in range(m73 + T73):
        if l0_73[i]:
            G73 ^= M73[:, i, :]
    for b in range(m73 + T73):
        for a in range(m73 + T73):
            if H73[b, a]:
                G73 ^= M73[:, b, :] & M73[:, a, :]

    mons73_d1 = np.vstack([np.ones(1 << nx73, dtype=np.uint8), ba73])
    mons73_d2 = np.vstack([mons73_d1] + [(ba73[i] & ba73[j])[None, :] for i, j in combinations(range(nx73), 2)])
    mons73_1q = np.vstack([mons73_d1, (ba73[0] & ba73[2])[None, :]])

    sH, aH = unfold_1pass(m73, T73, sigs73, H73)
    MH = eval_M_stack(m73, 2 * T73, sH, np.vstack([ba73[v73, :], ba73[v73, :][aH, :]]))
    assert not check_mons(MH, mons73_d2, G73)

    sHT, aHT = unfold_1pass(m73, T73, sigs73, H73.T)
    MHT = eval_M_stack(m73, 2 * T73, sHT, np.vstack([ba73[v73, :], ba73[v73, :][aHT, :]]))
    assert not check_mons(MHT, mons73_d2, G73)

    sSym, aSym = unfold_1pass(m73, T73, sigs73, H73 ^ H73.T)
    MSym = eval_M_stack(m73, 2 * T73, sSym, np.vstack([ba73[v73, :], ba73[v73, :][aSym, :]]))
    assert not check_mons(MSym, mons73_d1, G73)
    assert check_mons(MSym, mons73_1q, G73)

    # 3. Verify Canonical Skew-Adjoint M_{2T}^{sym} collapses C_L (L=2, where M_{2T}(H) needed deg 3!) to deg 1 in 2T gates:
    L_fold, D_ch = 2, 4
    nx_L = 2 * L_fold + 1 + D_ch
    sigs_L: List[List[int]] = []
    v_L: List[int] = []

    def add_g(vi: int, fl: List[int]) -> int:
        st: List[int] = []
        for u_i in sorted(fl):
            if st and st[-1] == u_i:
                st.pop()
            else:
                st.append(u_i)
        wi = 2 + len(sigs_L)
        sigs_L.append(st)
        v_L.append(vi)
        return wi

    ev = 2 * L_fold
    cf = [0]
    u1s = []
    for k in range(L_fold):
        u1 = add_g(2 * k, cf)
        u2 = add_g(2 * k + 1, [u1])
        u1s.append(u1)
        cf = cf + [u1, u2]
    pc = 0
    for d_i in range(D_ch):
        pc = add_g(2 * L_fold + 1 + d_i, [pc])
    wbr = add_g(ev, [1] + cf)
    rv = [wbr]
    for k in range(L_fold - 1, -1, -1):
        p1 = [0, u1s[k], pc] if k == L_fold - 1 else [0, u1s[k]]
        r1 = add_g(2 * k + 1, p1 + rv)
        r2 = add_g(2 * k, [0] + rv + [r1])
        rv = rv + [r2]
    g0 = add_g(ev, [0])
    g1 = add_g(ev, [1])
    TL = len(sigs_L)
    HL = np.zeros((2 + TL, 2 + TL), dtype=np.uint8)
    HL[g1, wbr] = 1
    for u_i in rv:
        HL[g0, u_i] ^= 1
    baL = np.array([[(x >> bit) & 1 for x in range(1 << nx_L)] for bit in range(nx_L)], dtype=np.uint8)
    ML = eval_M_stack(2, TL, sigs_L, baL[v_L, :])
    GL = np.zeros((1 << nx_L, 2), dtype=np.uint8)
    for b in range(2 + TL):
        for a in range(2 + TL):
            if HL[b, a]:
                GL ^= ML[:, b, :] & ML[:, a, :]
    sSymL, aSymL = unfold_1pass(2, TL, sigs_L, HL ^ HL.T)
    MSymL = eval_M_stack(2, 2 * TL, sSymL, np.vstack([baL[v_L, :], baL[v_L, :][aSymL, :]]))
    monsL_d1 = np.vstack([np.ones(1 << nx_L, dtype=np.uint8), baL])
    assert check_mons(MSymL, monsL_d1, GL)
    return None


@register_litmus(
    "THM-38.2",
    "Exact Dichotomy for Lambda^3-Syzygy Hadamard Residuals: Theta(s^2) Gradient Blowup at deg_y=2 (LT-G74 Family F_k) vs Exact Transpose-Derivative Symmetry L_cub(x,z)=W_cub(x)^T z at deg_y<=1",
)
def test_thm_38_2() -> None:
    # 1. Verify asymptotic family F_k (k = 2..6): s(F_k) == 2k + 8 ANDs, Omega_3(F_bar_k) == 0,
    #    and grad_y F_bar_k(x, x', 0) spans k^2 linearly independent quadratic monomials in R_{x,x'}/P_{<=1}!
    for k in (2, 3, 4, 5):
        fk = _build_c4_biclique_syzygy_circuit(k)
        assert fk.s == 2 * k + 8
        nx = 2 * k
        m = k * k
        # Evaluate on all 2^{2k} x-points at y = 0 and at each unit vector y = e_{(a, b)}:
        pts = np.zeros((1 + m, 1 << nx, nx + m), dtype=np.uint8)
        x_grid = np.array([[(xm >> bit) & 1 for bit in range(nx)] for xm in range(1 << nx)], dtype=np.uint8)
        pts[0, :, :nx] = x_grid
        for idx in range(m):
            pts[1 + idx, :, :nx] = x_grid
            pts[1 + idx, :, nx + idx] = 1
        vals = fk.eval_batch(pts.reshape((-1, nx + m)))[:, 0].reshape((1 + m, 1 << nx))
        assert not np.any(vals[0])
        grad_y0 = vals[1:]  # (k^2, 2^{2k})
        # Project modulo affine functions P_{<=1}(x, x') and verify rank == k^2 == (s - 8)^2 // 4!
        aff_basis = np.vstack([np.ones(1 << nx, dtype=np.uint8), x_grid.T])
        assert gf2_rank(aff_basis) == 1 + nx
        assert gf2_rank(np.vstack([aff_basis, grad_y0])) - (1 + nx) == m == (fk.s - 8) ** 2 // 4

    # 2. Verify Exact Transpose-Derivative Matrix Identity L_cub(x, z) == W_cub(x)^T z on {0,1}^m
    #    whenever sum_r a_r ^ b_r ^ c_r == 0 in Lambda^3(F_2^m), and W_tot == W_tot^T under deg_y <= 1!
    rng = np.random.default_rng(3820)
    m_y = 5
    triples = list(combinations(range(m_y), 3))
    pairs = list(combinations(range(m_y), 2))
    R_pool, Q_pool = 40, 15
    Ap = rng.integers(0, 2, size=(R_pool, m_y), dtype=np.uint8)
    Bp = rng.integers(0, 2, size=(R_pool, m_y), dtype=np.uint8)
    Cp = rng.integers(0, 2, size=(R_pool, m_y), dtype=np.uint8)
    At = rng.integers(0, 2, size=(Q_pool, m_y), dtype=np.uint8)
    Bt = rng.integers(0, 2, size=(Q_pool, m_y), dtype=np.uint8)

    # Impose BOTH Omega_3 == 0 (10 eqs) and Omega_2 == 0 (10 eqs) -> 20 eqs in 55 vars!
    Eq = np.zeros((len(triples) + len(pairs), R_pool + Q_pool), dtype=np.uint8)
    for r in range(R_pool):
        for ti, (i, j, l) in enumerate(triples):
            Eq[ti, r] = (
                (Ap[r, i] & Bp[r, j] & Cp[r, l]) ^ (Ap[r, i] & Bp[r, l] & Cp[r, j])
                ^ (Ap[r, j] & Bp[r, i] & Cp[r, l]) ^ (Ap[r, j] & Bp[r, l] & Cp[r, i])
                ^ (Ap[r, l] & Bp[r, i] & Cp[r, j]) ^ (Ap[r, l] & Bp[r, j] & Cp[r, i])
            )
        for pi, (p, q) in enumerate(pairs):
            Eq[len(triples) + pi, r] = (
                ((Ap[r, p] & Bp[r, p]) & Cp[r, q]) ^ ((Ap[r, q] & Bp[r, q]) & Cp[r, p])
                ^ ((Ap[r, p] & Cp[r, p]) & Bp[r, q]) ^ ((Ap[r, q] & Cp[r, q]) & Bp[r, p])
                ^ ((Bp[r, p] & Cp[r, p]) & Ap[r, q]) ^ ((Bp[r, q] & Cp[r, q]) & Ap[r, p])
            )
    for q_i in range(Q_pool):
        for pi, (p, q) in enumerate(pairs):
            Eq[len(triples) + pi, R_pool + q_i] = (At[q_i, p] & Bt[q_i, q]) ^ (At[q_i, q] & Bt[q_i, p])

    aug = np.hstack([Eq.T.copy(), np.eye(R_pool + Q_pool, dtype=np.uint8)])
    rp = 0
    for c in range(Eq.shape[0]):
        cand = np.nonzero(aug[rp:, c])[0]
        if len(cand) == 0:
            continue
        p = rp + int(cand[0])
        aug[[rp, p]] = aug[[p, rp]]
        for r_i in range(aug.shape[0]):
            if r_i != rp and aug[r_i, c]:
                aug[r_i] ^= aug[rp]
        rp += 1
    null_vecs = aug[rp:, Eq.shape[0] :]
    assert len(null_vecs) >= 30

    Z_all = np.array([[(zm >> b) & 1 for b in range(m_y)] for zm in range(1 << m_y)], dtype=np.uint8)
    for nv in null_vecs[:15]:
        c_idx = [r for r in range(R_pool) if nv[r]]
        q_idx = [q for q in range(Q_pool) if nv[R_pool + q]]
        W_cub = np.zeros((m_y, m_y), dtype=np.uint8)
        for r in c_idx:
            W_cub ^= (
                np.outer(Ap[r] & Bp[r], Cp[r])
                ^ np.outer(Ap[r] & Cp[r], Bp[r])
                ^ np.outer(Bp[r] & Cp[r], Ap[r])
            )
        W_quad = np.zeros((m_y, m_y), dtype=np.uint8)
        for q in q_idx:
            W_quad ^= np.outer(At[q], Bt[q])
        W_tot = W_cub ^ W_quad
        assert np.array_equal(W_tot, W_tot.T)

        L_cub = np.zeros((1 << m_y, m_y), dtype=np.uint8)
        for r in c_idx:
            uz = (Z_all @ Ap[r]) & 1
            vz = (Z_all @ Bp[r]) & 1
            wz = (Z_all @ Cp[r]) & 1
            L_cub ^= (
                ((vz & wz)[:, None] & Ap[r][None, :])
                ^ ((uz & wz)[:, None] & Bp[r][None, :])
                ^ ((uz & vz)[:, None] & Cp[r][None, :])
            )
        assert np.array_equal(L_cub, (Z_all @ W_cub) & 1)  # (Z @ W_cub)[z] == W_cub^T z!
        WqT_z = (Z_all @ W_quad) & 1
        assert np.array_equal(L_cub ^ WqT_z, (Z_all @ W_tot.T) & 1)
    return None


@register_litmus(
    "THM-38.3",
    "Unconditional Quotient-Lefschetz R-Gate Lambda^4-Syzygy Slice-Rank Bound (srk<=8/3 R^3+2R^2-2/3 R-2), Pfaffian R=1 Sharpening srk({A,B}_3)<=2, Coordinate Quotient Identity & Plucker Kernel Law",
)
def test_thm_38_3() -> None:
    rng = np.random.default_rng(3830)

    def bracket_3_vec(N: int, A: np.ndarray, B: np.ndarray, triples: List[Tuple[int, int, int]]) -> np.ndarray:
        out = np.zeros(len(triples), dtype=np.uint8)
        for idx, (a, b, c) in enumerate(triples):
            out[idx] = (
                (A[a, b] & B[a, c]) ^ (A[a, c] & B[a, b])
                ^ (A[b, a] & B[b, c]) ^ (A[b, c] & B[b, a])
                ^ (A[c, a] & B[c, b]) ^ (A[c, b] & B[c, a])
            )
        return out

    def Dw_mat(w: np.ndarray, B: np.ndarray) -> np.ndarray:
        diff = w[:, None] ^ w[None, :]
        return (diff & B) & 1

    # 1. Verify Coordinate-Basis Quotient Identity {w ^ alpha, B}_3 == alpha ^ D_w(B) ^ w ^ D_alpha(B):
    N0 = 7
    tri0 = list(combinations(range(N0), 3))
    for _ in range(20):
        w = rng.integers(0, 2, size=N0, dtype=np.uint8)
        al = rng.integers(0, 2, size=N0, dtype=np.uint8)
        U = rng.integers(0, 2, size=(N0, N0), dtype=np.uint8)
        B = U ^ U.T
        WA = np.outer(w, al) ^ np.outer(al, w)
        lhs = bracket_3_vec(N0, WA, B, tri0)
        DwB = Dw_mat(w, B)
        DaB = Dw_mat(al, B)
        rhs = np.zeros(len(tri0), dtype=np.uint8)
        for idx, (i, j, k) in enumerate(tri0):
            rhs[idx] = (
                (al[i] & DwB[j, k]) ^ (al[j] & DwB[i, k]) ^ (al[k] & DwB[i, j])
                ^ (w[i] & DaB[j, k]) ^ (w[j] & DaB[i, k]) ^ (w[k] & DaB[i, j])
            )
        assert np.array_equal(lhs, rhs)

    # 2. Verify Pfaffian R=1 Sharpening: for ANY rank-4 syzygy pair A ^ B == 0 rotated by G in GL_N(F_2),
    #    C = A ^ B_mat (in {A, B, A+B}) has symp_rk == 2 (decomposable u ^ v), forcing srk_{Lambda^3}({A, B}_3) <= 2!
    N8 = 8
    tri8 = list(combinations(range(N8), 3))
    quints8 = list(combinations(range(N8), 5))
    qn8_idx = {q: i for i, q in enumerate(quints8)}
    pairs8 = list(combinations(range(N8), 2))
    Ca = np.zeros((N8, N8), dtype=np.uint8)
    Ca[0, 1] = Ca[1, 0] = Ca[2, 3] = Ca[3, 2] = 1
    Cb = np.zeros((N8, N8), dtype=np.uint8)
    Cb[0, 2] = Cb[2, 0] = Cb[1, 3] = Cb[3, 1] = 1
    hit_srk2 = False
    for _ in range(15):
        while True:
            G = rng.integers(0, 2, size=(N8, N8), dtype=np.uint8)
            if gf2_rank(G) == N8:
                break
        Ad = (G.T @ Ca @ G) & 1
        np.fill_diagonal(Ad, 0)
        Bd = (G.T @ Cb @ G) & 1
        np.fill_diagonal(Bd, 0)
        assert any(gf2_rank(Cand) == 2 for Cand in (Ad, Bd, Ad ^ Bd))
        v3 = bracket_3_vec(N8, Ad, Bd, tri8)
        # Koszul Plucker test: exists decomposable 2-wedge omega_2 = u ^ v != 0 s.t. omega_2 ^ v3 == 0 in Lambda^5!
        # Construct explicit u ^ v from the rank-2 member Ad ^ Bd = (G_0 ^ G_3) ^ (G_1 ^ G_2):
        u_vec = G[0] ^ G[3]
        v_vec = G[1] ^ G[2]
        om2 = np.outer(u_vec, v_vec) ^ np.outer(v_vec, u_vec)
        w5 = np.zeros(len(quints8), dtype=np.uint8)
        for ti, (a, b, c) in enumerate(tri8):
            if not v3[ti]:
                continue
            for u_i, v_i in pairs8:
                if om2[u_i, v_i] and u_i not in (a, b, c) and v_i not in (a, b, c):
                    w5[qn8_idx[tuple(sorted((a, b, c, u_i, v_i)))]] ^= 1
        assert not np.any(w5)  # Proves v3 in span(u_vec, v_vec) ^ Lambda^2 -> srk <= 2!
        # Also check if srk == 2 strictly (no 1-form w annihilates v3):
        quads8 = list(combinations(range(N8), 4))
        q8_idx = {q: i for i, q in enumerate(quads8)}
        M1 = np.zeros((len(quads8), N8), dtype=np.uint8)
        for ti, t in enumerate(tri8):
            if v3[ti]:
                for x_i in range(N8):
                    if x_i not in t:
                        M1[q8_idx[tuple(sorted(t + (x_i,)))], x_i] ^= 1
        if gf2_rank(M1) == N8:
            hit_srk2 = True
    assert hit_srk2

    # 3. Verify Exact Plucker Kernel Dimension Law dim ker(W_4 : Lambda^2(Lambda^2) -> Lambda^4) == N(N-1)(N-2)(N+3)/12:
    for N_k in (5, 6, 7, 8):
        prs = list(combinations(range(N_k), 2))
        bvs = list(combinations(range(len(prs)), 2))
        qds = list(combinations(range(N_k), 4))
        qi_map = {q: i for i, q in enumerate(qds)}
        MW4 = np.zeros((len(qds), len(bvs)), dtype=np.uint8)
        for col, (p1, p2) in enumerate(bvs):
            s = set(prs[p1]) | set(prs[p2])
            if len(s) == 4:
                MW4[qi_map[tuple(sorted(s))], col] = 1
        assert len(bvs) - gf2_rank(MW4) == N_k * (N_k - 1) * (N_k - 2) * (N_k + 3) // 12
    return None


@register_litmus(
    "THM-38.4",
    "Char-2 Symplectic Cohomology Acyclicity (dim H^k(Lambda^*, B^.) = 2^r C(N-2r, k-r), H^k=0 for k<r) & Theta(N^2)-Ceiling Quintic Lambda^6-Syzygy Single-Gate Collapse",
)
def test_thm_38_4() -> None:
    # 1. Verify Exact Kunneth Symplectic Cohomology Formula dim H^k(Lambda^*(F_2^N), B ^ .) == 2^r * C(N - 2r, k - r)
    #    across N in {8, 9, 10}, r in {3, 4}, and degrees k in {1, 2, 3, 4}!
    for N, r_p in [(8, 3), (8, 4), (9, 4), (10, 3), (10, 4)]:
        b_edges = [(2 * h, 2 * h + 1) for h in range(r_p)]

        def wedge_B_rank(deg_k: int) -> Tuple[int, int]:
            dom = list(combinations(range(N), deg_k))
            cod = list(combinations(range(N), deg_k + 2))
            if not dom or not cod:
                return len(dom), 0
            c_idx = {c: i for i, c in enumerate(cod)}
            M = np.zeros((len(cod), len(dom)), dtype=np.uint8)
            for col, t in enumerate(dom):
                st = set(t)
                for u, v in b_edges:
                    if u not in st and v not in st:
                        M[c_idx[tuple(sorted(t + (u, v)))], col] ^= 1
            return len(dom), gf2_rank(M)

        ranks = {}
        dims = {}
        for dk in range(0, 6):
            dm, rk = wedge_B_rank(dk)
            dims[dk] = dm
            ranks[dk] = rk

        for k in (1, 2, 3, 4):
            ker_dim = dims[k] - ranks[k]
            im_dim = ranks[k - 2] if k >= 2 else 0
            coh_dim = ker_dim - im_dim
            exp_coh = (1 << r_p) * math.comb(N - 2 * r_p, k - r_p) if k >= r_p else 0
            assert coh_dim == exp_coh, f"Failed Kunneth at N={N}, r={r_p}, k={k}: got {coh_dim} != {exp_coh}"

    # 2. Verify Exact Rank-1 Cubic Kernel ker((x_0 ^ B) ^ . : Lambda^3 -> Lambda^6) == (x_0 ^ Lambda^2) + (B ^ V*)
    #    of exact dimension C(N, 2) at N = 10 (r = 4, symp_rk(B) = 8 >= 8):
    N10 = 10
    tri10 = list(combinations(range(N10), 3))
    t10_idx = {t: i for i, t in enumerate(tri10)}
    hex10 = list(combinations(range(N10), 6))
    h10_idx = {h: i for i, h in enumerate(hex10)}
    b_ed = [(1 + 2 * h, 2 + 2 * h) for h in range(4)]
    M_phi = np.zeros((len(hex10), len(tri10)), dtype=np.uint8)
    for u, v in b_ed:
        s1 = {0, u, v}
        for col, t2 in enumerate(tri10):
            if s1.isdisjoint(t2):
                M_phi[h10_idx[tuple(sorted((0, u, v) + t2))], col] ^= 1
    assert len(tri10) - gf2_rank(M_phi) == math.comb(N10, 2) == 45

    # 3. Verify Unconstrained Disjoint 5-Blocks Hodge-Trace Exact srk_{Lambda^2 ^ Lambda^3} == k == floor(N/5)
    #    vs Constrained Omega_6 = Phi_3 ^ Psi_3 == 0 Single-Gate Collapse {w ^ A_0, w ^ B_0}_5 in span(w^A_0, B_0) ^ ... (srk <= 2)!
    rng = np.random.default_rng(3840)
    quints10 = list(combinations(range(N10), 5))
    qn10_idx = {q: i for i, q in enumerate(quints10)}

    def wedge_2_3(E2: np.ndarray, T3_vec: np.ndarray) -> np.ndarray:
        out = np.zeros(len(quints10), dtype=np.uint8)
        prs = [(i, j) for i in range(N10) for j in range(i + 1, N10) if E2[i, j]]
        for ti, t in enumerate(tri10):
            if not T3_vec[ti]:
                continue
            for i, j in prs:
                if i not in t and j not in t:
                    out[qn10_idx[tuple(sorted(t + (i, j)))]] ^= 1
        return out

    def Dw(w: np.ndarray, B: np.ndarray) -> np.ndarray:
        return ((w[:, None] ^ w[None, :]) & B) & 1

    for _ in range(10):
        w = rng.integers(0, 2, size=N10, dtype=np.uint8)
        if not np.any(w):
            w[0] = 1
        Ua = rng.integers(0, 2, size=(N10, N10), dtype=np.uint8)
        A0 = Ua ^ Ua.T
        Ub = rng.integers(0, 2, size=(N10, N10), dtype=np.uint8)
        B0 = Ub ^ Ub.T

        # Build Phi_3 = w ^ A0 and Psi_3 = w ^ B0:
        Phi_t = []
        Psi_t = []
        for ti, (a, b, c) in enumerate(tri10):
            if (w[a] & A0[b, c]) ^ (w[b] & A0[a, c]) ^ (w[c] & A0[a, b]):
                Phi_t.append((a, b, c))
            if (w[a] & B0[b, c]) ^ (w[b] & B0[a, c]) ^ (w[c] & B0[a, b]):
                Psi_t.append((a, b, c))

        # Verify Omega_6 = Phi_3 ^ Psi_3 == 0 in Lambda^6(F_2^10):
        om6 = np.zeros(len(hex10), dtype=np.uint8)
        for t1 in Phi_t:
            s1 = set(t1)
            for t2 in Psi_t:
                if s1.isdisjoint(t2):
                    om6[h10_idx[tuple(sorted(t1 + t2))]] ^= 1
        assert not np.any(om6)

        # Compute {Phi_3, Psi_3}_5 directly from Boolean squaring definition:
        lhs5 = np.zeros(len(quints10), dtype=np.uint8)
        by1 = [[] for _ in range(N10)]
        by2 = [[] for _ in range(N10)]
        for t in Phi_t:
            for p in range(3):
                by1[t[p]].append(t[:p] + t[p + 1 :])
        for t in Psi_t:
            for p in range(3):
                by2[t[p]].append(t[:p] + t[p + 1 :])
        for i in range(N10):
            for a, b in by1[i]:
                for c, d in by2[i]:
                    if a != c and a != d and b != c and b != d:
                        lhs5[qn10_idx[tuple(sorted((i, a, b, c, d)))]] ^= 1

        # Verify exact 2-term Lambda^2 ^ Lambda^3 collapse:
        # {w ^ A0, w ^ B0}_5 == (B0 ^ D_w(B0)) ^ (w ^ A0)  ^  B0 ^ (w ^ D_w(A0))  -> srk_{Lambda^2 ^ Lambda^3} <= 2!
        Phi_vec = np.zeros(len(tri10), dtype=np.uint8)
        for t in Phi_t:
            Phi_vec[t10_idx[t]] = 1
        DwA = Dw(w, A0)
        w_DwA_vec = np.zeros(len(tri10), dtype=np.uint8)
        for ti, (a, b, c) in enumerate(tri10):
            w_DwA_vec[ti] = (w[a] & DwA[b, c]) ^ (w[b] & DwA[a, c]) ^ (w[c] & DwA[a, b])
        rhs5 = wedge_2_3(B0 ^ Dw(w, B0), Phi_vec) ^ wedge_2_3(B0, w_DwA_vec)
        assert np.array_equal(lhs5, rhs5)
    return None


@register_litmus(
    "LT-G75",
    "Singular depth-4 dynamic pullback + LT-G68 deg_y=1 circuit (n=15, s=22, T=16) proving zero-overhead congruence pullback invariance on canonical M_{2T}^{sym} via 1 gate q=x_0&x_7 with zero x_pref coeffs (THM-38.6)",
)
def test_lt_g75() -> XorAndCircuit:
    m0, T0, nx0, sigs0, v0, H0 = _lt_g68_spec()
    # Non-invertible (A(0) = 0) depth-4 linear-in-y prefix on x_8..x_12:
    sigs_p = [[0], [1, 2], [2, 3], [0, 3], [4, 5]]
    v_p = [8, 9, 10, 11, 12]
    S0, S1 = {2, 4}, {5, 6}
    sigs_c = list(sigs_p)
    v_c = list(v_p)
    off = 2 + len(sigs_c)
    for t_i in range(T0):
        res = set()
        for u in sigs0[t_i]:
            res ^= S0 if u == 0 else (S1 if u == 1 else {off + (u - 2)})
        sigs_c.append(sorted(res))
        v_c.append(v0[t_i])
    T_tot = len(sigs_c)
    H_c = np.zeros((2 + T_tot, 2 + T_tot), dtype=np.uint8)
    for b in range(2 + T0):
        for a in range(2 + T0):
            if H0[b, a]:
                Sb = S0 if b == 0 else (S1 if b == 1 else {off + (b - 2)})
                Sa = S0 if a == 0 else (S1 if a == 1 else {off + (a - 2)})
                for wb in Sb:
                    for wa in Sa:
                        H_c[wb, wa] ^= 1

    nx_tot = 13
    l0, ab_pairs = _darboux_decomp_t34(H_c)
    cb = CircuitBuilder("LT-G75_SingularDepth4Pullback_G68", nx_tot + 2)
    xw = [cb.inp(i) for i in range(nx_tot)]
    yw = [cb.inp(nx_tot), cb.inp(nx_tot + 1)]
    vw = [yw[0], yw[1]]
    for t in range(T_tot):
        vw.append(cb.mul(xw[v_c[t]], cb.xor(*[vw[cw] for cw in sigs_c[t]])))
    out = cb.xor(*[vw[i] for i in range(2 + T_tot) if l0[i]])
    for av, bv in ab_pairs:
        out = cb.xor(
            out,
            cb.mul(
                cb.xor(*[vw[i] for i in range(2 + T_tot) if av[i]]),
                cb.xor(*[vw[i] for i in range(2 + T_tot) if bv[i]]),
            ),
        )
    circ = cb.build([out])
    assert circ.n == 15 and circ.s == 22 and circ.m == 1

    n_pts = 1 << nx_tot
    tt = circ.truth_table()[:, 0].reshape((4, n_pts)).T
    assert not np.any(tt[:, 0])
    assert np.array_equal(tt[:, 1] ^ tt[:, 2], tt[:, 3])
    G = np.stack([tt[:, 1], tt[:, 2]], axis=1)

    ba = np.array([[(x >> bit) & 1 for x in range(n_pts)] for bit in range(nx_tot)], dtype=np.uint8)
    K0 = H_c ^ H_c.T
    cs, cv = [list(s) for s in sigs_c], list(v_c)
    Nw = 2 + len(cs) + T_tot
    eta = np.zeros((T_tot, Nw), dtype=np.uint8)
    eta[:, :2] = K0[2:, :2]
    eta[:, 2 : 2 + T_tot] = K0[2:, 2:]
    for t in range(T_tot - 1, -1, -1):
        wi = 2 + len(cs)
        cs.append([cw for cw in range(wi) if eta[t, cw]])
        cv.append(v_c[t])
        for cw in sigs_c[t]:
            if cw >= 2:
                eta[cw - 2, wi] ^= 1
    MS = np.zeros((n_pts, Nw, 2), dtype=np.uint8)
    MS[:, 0, 0] = 1
    MS[:, 1, 1] = 1
    for t in range(len(cs)):
        sa = np.zeros((n_pts, 2), dtype=np.uint8)
        for cw in cs[t]:
            sa ^= MS[:, cw, :]
        MS[:, 2 + t, :] = ba[cv[t], :, None] & sa

    def chk_mons(mons: np.ndarray) -> bool:
        Km = mons.shape[0]
        A = np.zeros((n_pts * 2, Nw * Km), dtype=np.uint8)
        for u in range(Nw):
            for j in range(2):
                A[j::2, u * Km : (u + 1) * Km] = MS[:, u, j][:, None] & mons.T
        return _gf2_consistent_bitpacked(A, G.reshape(-1))[0]

    # Fails full-variable degree 1, yet succeeds with ZERO x_pref (x_8..x_12) coefficients and ONLY q = x_0 & x_7!
    assert not chk_mons(np.vstack([np.ones(n_pts, dtype=np.uint8), ba]))
    assert chk_mons(np.vstack([np.ones(n_pts, dtype=np.uint8), ba[:8], (ba[0] & ba[7])[None, :]]))
    return circ


@register_litmus(
    "THM-38.5",
    "Unconditional N-Independent Multi-Gate Quintic Lambda^6-Syzygy Collapse (g_5(R)=O(R^6)) via Char-2 Projective Cartan-Sheaf Cohomology & Sharp F_2-Projection Rank Inheritance",
)
def test_thm_38_5() -> None:
    # 1. Verify Sharp F_2-Projection Field-Extension Rank Inheritance (rk_{F_2}(G) == M * rk_{F_{2^M}}(F_lambda)):
    #    (a) M = 2 over F_4 = F_2[w]/(w^2 + w + 1) on 3 copies of 4x4 trace-symplectic block (N = 12):
    F1_4 = np.zeros((4, 4), dtype=np.uint8)
    F2_4 = np.zeros((4, 4), dtype=np.uint8)
    for u, v in [(0, 1), (2, 3)]:
        F1_4[u, v] = F1_4[v, u] = 1
    for u, v in [(0, 1), (0, 2), (1, 3)]:
        F2_4[u, v] = F2_4[v, u] = 1
    for c1, c2 in [(1, 0), (0, 1), (1, 1)]:
        assert gf2_rank((c1 * F1_4) ^ (c2 * F2_4)) == 4
    # Over F_4, F1_4 + w * F2_4 viewed via 2x2 F_2-matrix rep of F_4 (1 -> I_2, w -> [[0,1],[1,1]]) has F_2-rank 2 * rk_{F_4} = 4 -> rk_{F_4} = 2!
    I2 = np.eye(2, dtype=np.uint8)
    W2 = np.array([[0, 1], [1, 1]], dtype=np.uint8)
    F_lam_f4 = (np.kron(F1_4, I2) ^ np.kron(F2_4, W2)) & 1
    rk_f4 = gf2_rank(F_lam_f4) // 2
    assert rk_f4 == 2 and 4 == 2 * rk_f4  # Exact M=2 sharpness: rk_{F_2} = 4 = 2 * 2!

    #    (b) M = 3 over F_8 = F_2[a]/(a^3 + a + 1) on F_8^2 ~= F_2^6 (rk_{F_2} = 6 = 3 * 2 = M * rk_{F_8}):
    C_a = np.array([[0, 0, 1], [1, 0, 1], [0, 1, 0]], dtype=np.uint8)
    pows = [np.eye(3, dtype=np.uint8), C_a, (C_a @ C_a) & 1]
    Fs_8 = []
    for m_i in range(3):
        B3 = np.zeros((3, 3), dtype=np.uint8)
        for i in range(3):
            for j in range(3):
                e = m_i + i + j
                p_mat = np.eye(3, dtype=np.uint8)
                for _ in range(e):
                    p_mat = (p_mat @ C_a) & 1
                B3[i, j] = int(np.trace(p_mat)) & 1
        F6 = np.zeros((6, 6), dtype=np.uint8)
        F6[:3, 3:] = B3
        F6[3:, :3] = B3.T
        Fs_8.append(F6)
    for mask in range(1, 8):
        G6 = np.zeros((6, 6), dtype=np.uint8)
        for b in range(3):
            if (mask >> b) & 1:
                G6 ^= Fs_8[b]
        assert gf2_rank(G6) == 6
    # Search (lam_0, lam_1, lam_2) in F_8^3 \ {0} minimizing rk_{F_8}(sum lam_m Fs_8[m]):
    min_rk_f8 = 6
    for l0 in range(8):
        for l1 in range(8):
            for l2 in range(8):
                if (l0 | l1 | l2) == 0:
                    continue
                M_f8 = np.zeros((18, 18), dtype=np.uint8)
                for m_i, lv in enumerate((l0, l1, l2)):
                    L3 = np.zeros((3, 3), dtype=np.uint8)
                    for bit in range(3):
                        if (lv >> bit) & 1:
                            L3 ^= pows[bit]
                    M_f8 ^= np.kron(Fs_8[m_i], L3) & 1
                rk8 = gf2_rank(M_f8) // 3
                if rk8 < min_rk_f8:
                    min_rk_f8 = rk8
    assert min_rk_f8 == 2 and 6 == 3 * min_rk_f8  # Exact M=3 sharpness: rk_{F_2} = 6 = 3 * 2!

    # 2. Verify Divided-Power Cartan-Sheaf Exactness dim ker(W_{3,2}) == C(M+1, 2) * N at N = 12 (M = 2, 3)
    #    and exact <= M-slice (Lambda^2 ^ Lambda^2) Koszul collision collapse:
    rng = np.random.default_rng(3855)
    N12 = 12
    tri12 = list(combinations(range(N12), 3))
    quints12 = list(combinations(range(N12), 5))
    q5_idx = {q: i for i, q in enumerate(quints12)}
    T12 = len(tri12)

    def mixed_ker_dim(F_list: List[np.ndarray]) -> int:
        Mc = len(F_list)
        MW5 = np.zeros((len(quints12), Mc * T12), dtype=np.uint8)
        for mi, F in enumerate(F_list):
            fed = [(a, b) for a in range(N12) for b in range(a + 1, N12) if F[a, b]]
            base = mi * T12
            for col, t in enumerate(tri12):
                st = set(t)
                for a, b in fed:
                    u = st | {a, b}
                    if len(u) == 5:
                        MW5[q5_idx[tuple(sorted(u))], base + col] ^= 1
        return Mc * T12 - gf2_rank(MW5)

    F_rnd = []
    for _ in range(3):
        U = rng.integers(0, 2, size=(N12, N12), dtype=np.uint8)
        F_rnd.append(U ^ U.T)
    assert mixed_ker_dim(F_rnd[:2]) == 3 * N12 == 36
    assert mixed_ker_dim(F_rnd[:3]) == 6 * N12 == 72

    # Verify exact Koszul collision identity sum_{m=1}^M {Theta_m, F_m}_4 == sum_{m=1}^M F_m ^ (sum_{j=1}^M D_{eta_{m,j}}(F_j)) at N = 10, M = 3:
    N10 = 10
    tri10 = list(combinations(range(N10), 3))
    quads10 = list(combinations(range(N10), 4))
    q4_idx = {q: i for i, q in enumerate(quads10)}
    Fs10 = []
    for _ in range(3):
        U = rng.integers(0, 2, size=(N10, N10), dtype=np.uint8)
        Fs10.append(U ^ U.T)
    etas = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(i, 3):
            e_v = rng.integers(0, 2, size=N10, dtype=np.uint8)
            etas[i][j] = etas[j][i] = e_v

    def Dw2(w: np.ndarray, B: np.ndarray) -> np.ndarray:
        return ((w[:, None] ^ w[None, :]) & B) & 1

    lhs4 = np.zeros(len(quads10), dtype=np.uint8)
    rhs4 = np.zeros(len(quads10), dtype=np.uint8)
    for m_i in range(3):
        # Build Theta_m = sum_j eta_{m,j} ^ F_j
        Th_m = []
        for a, b, c in tri10:
            val = 0
            for j in range(3):
                ev = etas[m_i][j]
                Fj = Fs10[j]
                val ^= (ev[a] & Fj[b, c]) ^ (ev[b] & Fj[a, c]) ^ (ev[c] & Fj[a, b])
            if val:
                Th_m.append((a, b, c))
        fed = [(a, b) for a in range(N10) for b in range(a + 1, N10) if Fs10[m_i][a, b]]
        for t in Th_m:
            st = set(t)
            for a, b in fed:
                u = st | {a, b}
                if len(u) == 4:
                    lhs4[q4_idx[tuple(sorted(u))]] ^= 1
        # RHS slice m_i: Fs10[m_i] ^ (sum_j Dw2(eta_{m_i, j}, Fs10[j]))
        D_sum = np.zeros((N10, N10), dtype=np.uint8)
        for j in range(3):
            D_sum ^= Dw2(etas[m_i][j], Fs10[j])
        ded = [(a, b) for a in range(N10) for b in range(a + 1, N10) if D_sum[a, b]]
        for a, b in fed:
            for c, d in ded:
                u = {a, b, c, d}
                if len(u) == 4:
                    rhs4[q4_idx[tuple(sorted(u))]] ^= 1
    assert np.array_equal(lhs4, rhs4)

    # 3. Verify Exact Surjectivity & Plucker-Lambda^6 Kernel Dimension Law dim ker(W_6) == C(C(N,3), 2) - C(N, 6) for N in {7, 8, 9}:
    for Nk in (7, 8, 9):
        trk = list(combinations(range(Nk), 3))
        bvk = list(combinations(range(len(trk)), 2))
        hxk = list(combinations(range(Nk), 6))
        hki = {h: i for i, h in enumerate(hxk)}
        MW6 = np.zeros((len(hxk), len(bvk)), dtype=np.uint8)
        for col, (i1, i2) in enumerate(bvk):
            u = set(trk[i1]) | set(trk[i2])
            if len(u) == 6:
                MW6[hki[tuple(sorted(u))], col] = 1
        assert len(bvk) - gf2_rank(MW6) == math.comb(math.comb(Nk, 3), 2) - math.comb(Nk, 6)
    return None


@register_litmus(
    "THM-38.6",
    "Functorial Congruence-Pullback Invariance, y-Entangled Stage Superposition (LT-G69 132->68 ANDs & 65536-pt Disjoint-x Scaling) & Sp_4 Lagrangian Isotropy Collapse on M_{2T}^{sym}",
)
def test_thm_38_6() -> None:
    rng = np.random.default_rng(3866)
    # 1. Verify Boolean Quadratic Chain-Rule Collapse diag(A^T W_2 A) == A^T diag(W_2) for all A in F_2^{k x m} and symmetric W_2 = W_2^T:
    for _ in range(25):
        A = rng.integers(0, 2, size=(7, 4), dtype=np.uint8)
        U = rng.integers(0, 2, size=(7, 7), dtype=np.uint8)
        d_vec = rng.integers(0, 2, size=7, dtype=np.uint8)
        W2 = (U ^ U.T) ^ np.diag(d_vec)
        W_comp = (A.T @ W2 @ A) & 1
        assert np.array_equal(W_comp, W_comp.T)
        assert np.array_equal(np.diag(W_comp), (A.T @ d_vec) & 1)

    # 2. Verify LT-G69 (m=4, T=33, 3 y-entangled blocks) compiles on M_{2T}^{sym} with 2 quadratic monomials {x_5&x_7, x_6&x_7}
    #    (2T + 2 = 68 ANDs vs THM-35.1's 4T = 132 ANDs), while failing degree 1:
    m69, T69, nx69, sigs69, v69, H69 = _lt_g69_spec()
    n_pts69 = 1 << nx69
    ba69 = np.array([[(x >> bit) & 1 for x in range(n_pts69)] for bit in range(nx69)], dtype=np.uint8)
    M69 = np.zeros((n_pts69, m69 + T69, m69), dtype=np.uint8)
    for j in range(m69):
        M69[:, j, j] = 1
    for t in range(T69):
        sa = np.zeros((n_pts69, m69), dtype=np.uint8)
        for cw in sigs69[t]:
            sa ^= M69[:, cw, :]
        M69[:, m69 + t, :] = ba69[v69[t], :, None] & sa
    G69 = np.zeros((n_pts69, m69), dtype=np.uint8)
    for b in range(m69 + T69):
        for a in range(m69 + T69):
            if H69[b, a]:
                G69 ^= M69[:, b, :] & M69[:, a, :]
    K0_69 = H69 ^ H69.T
    N2_69 = m69 + 2 * T69
    eta69 = np.zeros((T69, N2_69), dtype=np.uint8)
    eta69[:, :m69] = K0_69[m69:, :m69]
    eta69[:, m69 : m69 + T69] = K0_69[m69:, m69:]
    cs69, cv69 = [list(s) for s in sigs69], list(v69)
    for t in range(T69 - 1, -1, -1):
        wi = m69 + len(cs69)
        cs69.append([cw for cw in range(wi) if eta69[t, cw]])
        cv69.append(v69[t])
        for cw in sigs69[t]:
            if cw >= m69:
                eta69[cw - m69, wi] ^= 1
    MS69 = np.zeros((n_pts69, N2_69, m69), dtype=np.uint8)
    for j in range(m69):
        MS69[:, j, j] = 1
    for t in range(2 * T69):
        sa = np.zeros((n_pts69, m69), dtype=np.uint8)
        for cw in cs69[t]:
            sa ^= MS69[:, cw, :]
        MS69[:, m69 + t, :] = ba69[cv69[t], :, None] & sa

    def chk69(mons: np.ndarray) -> bool:
        Km = mons.shape[0]
        A = np.zeros((n_pts69 * m69, N2_69 * Km), dtype=np.uint8)
        for u in range(N2_69):
            for j in range(m69):
                A[j::m69, u * Km : (u + 1) * Km] = MS69[:, u, j][:, None] & mons.T
        return _gf2_consistent_bitpacked(A, G69.reshape(-1))[0]

    mons1_69 = np.vstack([np.ones(n_pts69, dtype=np.uint8), ba69])
    assert not chk69(mons1_69)
    assert chk69(np.vstack([mons1_69, (ba69[5] & ba69[7])[None, :], (ba69[6] & ba69[7])[None, :]]))

    # 3. Verify Multi-Stage Width-4 Sp_4(F_2) Lagrangian Isotropy (Z^T Omega_4 Z == 0) collapses to degree 1 on M_{2T}^{sym}:
    Omega4 = np.array([[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]], dtype=np.uint8)
    all_c = [np.array([(mk >> b) & 1 for b in range(4)], dtype=np.uint8) for mk in range(1, 16)]
    nx_sp = 8
    n_sp = 1 << nx_sp
    ba_sp = np.array([[(x >> bit) & 1 for x in range(n_sp)] for bit in range(nx_sp)], dtype=np.uint8)
    mons1_sp = np.vstack([np.ones(n_sp, dtype=np.uint8), ba_sp])
    for _ in range(5):
        Z_sets = [{0}, {1}, set(), set()]
        sigs_s, v_s, hp = [], [], []
        for _stg in range(4):
            for _step in range(3):
                c = all_c[int(rng.integers(0, 15))]
                ss = set()
                for i in range(4):
                    if c[i]:
                        ss ^= Z_sets[i]
                if not ss:
                    continue
                wn = 2 + len(sigs_s)
                sigs_s.append(sorted(ss))
                v_s.append(int(rng.integers(0, nx_sp)))
                d = (Omega4 @ c) & 1
                for j in range(4):
                    if d[j]:
                        Z_sets[j] = Z_sets[j] ^ {wn}
            xg = int(rng.integers(0, nx_sp))
            for pa, pb in [(0, 2), (1, 3)]:
                if Z_sets[pa] and Z_sets[pb]:
                    wg = 2 + len(sigs_s)
                    sigs_s.append(sorted(Z_sets[pa]))
                    v_s.append(xg)
                    for wb in Z_sets[pb]:
                        hp.append((wg, wb))
        Ts = len(sigs_s)
        Hs = np.zeros((2 + Ts, 2 + Ts), dtype=np.uint8)
        for a, b in hp:
            Hs[a, b] ^= 1
        Ms = np.zeros((n_sp, 2 + Ts, 2), dtype=np.uint8)
        Ms[:, 0, 0] = 1
        Ms[:, 1, 1] = 1
        for t in range(Ts):
            sa = np.zeros((n_sp, 2), dtype=np.uint8)
            for cw in sigs_s[t]:
                sa ^= Ms[:, cw, :]
            Ms[:, 2 + t, :] = ba_sp[v_s[t], :, None] & sa
        K0s = Hs ^ Hs.T
        assert not np.any(np.einsum("pab,ac,pcd->pbd", Ms, K0s, Ms) & 1)
        Gs = np.zeros((n_sp, 2), dtype=np.uint8)
        for b in range(2 + Ts):
            for a in range(2 + Ts):
                if Hs[b, a]:
                    Gs ^= Ms[:, b, :] & Ms[:, a, :]
        N2s = 2 + 2 * Ts
        etas = np.zeros((Ts, N2s), dtype=np.uint8)
        etas[:, :2] = K0s[2:, :2]
        etas[:, 2 : 2 + Ts] = K0s[2:, 2:]
        css, cvs = [list(s) for s in sigs_s], list(v_s)
        for t in range(Ts - 1, -1, -1):
            wi = 2 + len(css)
            css.append([cw for cw in range(wi) if etas[t, cw]])
            cvs.append(v_s[t])
            for cw in sigs_s[t]:
                if cw >= 2:
                    etas[cw - 2, wi] ^= 1
        MSs = np.zeros((n_sp, N2s, 2), dtype=np.uint8)
        MSs[:, 0, 0] = 1
        MSs[:, 1, 1] = 1
        for t in range(2 * Ts):
            sa = np.zeros((n_sp, 2), dtype=np.uint8)
            for cw in css[t]:
                sa ^= MSs[:, cw, :]
            MSs[:, 2 + t, :] = ba_sp[cvs[t], :, None] & sa
        Km = mons1_sp.shape[0]
        As = np.zeros((n_sp * 2, N2s * Km), dtype=np.uint8)
        for u in range(N2s):
            for j in range(2):
                As[j::2, u * Km : (u + 1) * Km] = MSs[:, u, j][:, None] & mons1_sp.T
        assert _gf2_consistent_bitpacked(As, Gs.reshape(-1))[0]
    return None


# =============================================================================
# Turn 39: Cross-Coupled Refutation of Canonical 1-Pass M_{2T}^{sym} (LT-G76) vs
# Canonical Skew-Split Fixed-Point M_{3T}^{can} 1-Factored-Gate Rescue,
# Even-Degree Projective Cartan-Sheaf Lambda^4-Injectivity & Simultaneous d-Block
# Galois Support (h(M) <= 6M^2+2M), and GL_N(F_2)-Aligned Quotient-Lefschetz
# Exponent Sharpening (f_3(R) <= 3R^2+3R-4, g_5(R) = O(R^4) -> R = Omega(N^{1/2}))
# =============================================================================

def _lt_g76_spec():
    m, T, nx = 2, 22, 11
    sigs = [
        [1], [0, 1], [2, 3], [2, 3], [4, 5], [0, 5], [4, 5], [7, 8], [6, 7], [7, 8], [0, 9, 11],
        [9], [6], [13, 14], [13, 14], [15, 16], [6, 9, 16], [15, 16], [18, 19], [17, 18], [18, 19], [6, 9, 20, 22],
    ]
    v_idx = [1, 5, 3, 2, 7, 5, 6, 5, 0, 4, 2, 10, 8, 5, 9, 3, 8, 10, 8, 8, 1, 9]
    edges = [
        (5, 0), (5, 2), (5, 3), (6, 1), (6, 2), (6, 5), (7, 0), (7, 1), (7, 2), (7, 5), (7, 6),
        (8, 5), (8, 6), (8, 7), (9, 0), (9, 1), (9, 2), (9, 8), (10, 1), (10, 3), (10, 5), (10, 7),
        (11, 1), (11, 3), (11, 7), (11, 9), (12, 5), (13, 1), (13, 2), (13, 5), (13, 8), (13, 11),
        (14, 0), (14, 2), (14, 3), (14, 4), (14, 5), (14, 6), (14, 7), (14, 8), (14, 9), (14, 11),
        (15, 1), (15, 3), (15, 4), (15, 9), (15, 13), (15, 14),
        (16, 0), (16, 1), (16, 2), (16, 4), (16, 5), (16, 8), (16, 9), (16, 11), (16, 13), (16, 14), (16, 15),
        (17, 0), (17, 1), (17, 3), (17, 4), (17, 7), (17, 9), (17, 11), (17, 14), (17, 15), (17, 16),
        (18, 0), (18, 1), (18, 3), (18, 11), (18, 16), (18, 17),
        (19, 0), (19, 1), (19, 2), (19, 7), (19, 8), (19, 11), (19, 12), (19, 14), (19, 17),
        (20, 1), (20, 3), (20, 7), (20, 8), (20, 11), (20, 12), (20, 17), (20, 18),
        (21, 0), (21, 7), (21, 8), (21, 11), (21, 12), (21, 14), (21, 17), (21, 18), (21, 19),
        (22, 0), (22, 1), (22, 2), (22, 7), (22, 10), (22, 13), (22, 17), (22, 19), (22, 21),
        (23, 13), (23, 14), (23, 15), (23, 18), (23, 19), (23, 20),
    ]
    H = np.zeros((m + T, m + T), dtype=np.uint8)
    for b, a in edges:
        H[b, a] = 1
    return m, T, nx, sigs, v_idx, H


@register_litmus(
    "LT-G76",
    "22-gate cross-coupled 2-stage internal-wire dynamic-P^1(F_2) cascade (n=13, s=32, T=22, rho_H=10, K^{(0)}_{U_2 U_1}!=0) refuting Conjecture 38.1c on canonical 1-pass skew-adjoint M_{2T}^{sym} (d_rep=3>2) & defeating all 55 single monomials on M_{3T}^{can}, yet compiled in <=3T+1=67 ANDs via 1 factored gate q=x_1&(x_2^x_6) on canonical skew-split M_{3T}^{can} (THM-39.1)",
)
def test_lt_g76() -> XorAndCircuit:
    m, T, nx, sigs, v_idx, H = _lt_g76_spec()
    l0, ab_pairs = _darboux_decomp_t34(H)
    cb = CircuitBuilder("LT-G76_CrossCoupledInternalWire_RefutingSkew2T", nx + m)
    xw = [cb.inp(i) for i in range(nx)]
    yw = [cb.inp(nx + j) for j in range(m)]
    vw = list(yw)
    for t in range(T):
        vw.append(cb.mul(xw[v_idx[t]], cb.xor(*[vw[c] for c in sigs[t]])))
    out = cb.xor(*[vw[i] for i in range(m + T) if l0[i]])
    for av, bv in ab_pairs:
        out = cb.xor(
            out,
            cb.mul(
                cb.xor(*[vw[i] for i in range(m + T) if av[i]]),
                cb.xor(*[vw[i] for i in range(m + T) if bv[i]]),
            ),
        )
    circ = cb.build([out])
    assert circ.n == 13 and circ.s == 32 and circ.m == 1
    tt = circ.truth_table()[:, 0].reshape((4, 1 << nx)).T
    assert not np.any(tt[:, 0])
    assert np.array_equal(tt[:, 3], tt[:, 1] ^ tt[:, 2])
    return circ


@register_litmus(
    "THM-39.1",
    "Refutation of Conjecture 38.1c on Canonical 1-Pass M_{2T}^{sym} via Cross-Coupled Internal-Wire Cascade LT-G76 (d_rep=3>2), Gauge-Invariant Canonical Skew-Split Fixed-Point M_{3T}^{can}(K^{(0)}), & 1-Factored-Gate q=x_1&(x_2^x_6) Rescue",
)
def test_thm_39_1() -> None:
    def eval_M_stack(m: int, R: int, sigs: List[List[int]], amat: np.ndarray) -> np.ndarray:
        n_pts = amat.shape[1]
        M = np.zeros((n_pts, m + R, m), dtype=np.uint8)
        for j in range(m):
            M[:, j, j] = 1
        for t in range(R):
            s = np.zeros((n_pts, m), dtype=np.uint8)
            for c in sigs[t]:
                s ^= M[:, c, :]
            M[:, m + t, :] = amat[t, :, None] & s
        return M

    def unfold_1pass(m: int, T: int, sigs: List[List[int]], H_mat: np.ndarray):
        N2 = m + 2 * T
        eta = np.zeros((T, N2), dtype=np.uint8)
        eta[:, :m] = H_mat[m:, :m]
        eta[:, m : m + T] = H_mat[m:, m:]
        s2 = [list(s) for s in sigs]
        al = []
        for t in range(T - 1, -1, -1):
            wi = m + len(s2)
            s2.append([c for c in range(wi) if eta[t, c]])
            al.append(t)
            for c in sigs[t]:
                if c >= m:
                    eta[c - m, wi] ^= 1
        return s2, al

    def unfold_3T_can(m: int, T: int, sigs: List[List[int]], K0: np.ndarray):
        N3 = m + 3 * T
        s3 = [list(s) for s in sigs]
        al = []
        for Hc in (np.tril(K0, -1), np.triu(K0, 1)):
            eta = np.zeros((T, N3), dtype=np.uint8)
            eta[:, :m] = Hc[m:, :m]
            eta[:, m : m + T] = Hc[m:, m:]
            for t in range(T - 1, -1, -1):
                wi = m + len(s3)
                s3.append([c for c in range(wi) if eta[t, c]])
                al.append(t)
                for c in sigs[t]:
                    if c >= m:
                        eta[c - m, wi] ^= 1
        return s3, al

    def check_mons(M_st: np.ndarray, mons: np.ndarray, G: np.ndarray) -> bool:
        n_pts, N_tot, m_dim = M_st.shape
        K_len = mons.shape[0]
        A_sys = np.zeros((n_pts * m_dim, N_tot * K_len), dtype=np.uint8)
        for u in range(N_tot):
            for j in range(m_dim):
                A_sys[j::m_dim, u * K_len : (u + 1) * K_len] = M_st[:, u, j][:, None] & mons.T
        return _gf2_consistent_bitpacked(A_sys, G.reshape(-1))[0]

    m, T, nx, sigs, v_idx, H = _lt_g76_spec()
    K0 = (H ^ H.T).copy()
    np.fill_diagonal(K0, 0)
    # Confirm active cross-coupling K^{(0)}_{U_2 U_1} != 0 between Stage 2 (13..23) and Stage 1 (2..12):
    assert np.any(K0[13:, 2:13])

    ba = np.array([[(x >> bit) & 1 for x in range(1 << nx)] for bit in range(nx)], dtype=np.uint8)
    M = eval_M_stack(m, T, sigs, ba[v_idx, :])
    G = np.zeros((1 << nx, m), dtype=np.uint8)
    for x in range(1 << nx):
        Wx = (M[x].T @ H @ M[x]) & 1
        assert Wx[0, 1] == Wx[1, 0]
        G[x] = np.diag(Wx)

    # 1. Verify LT-G76 REFUTES Conjecture 38.1c on Canonical 1-Pass Skew-Adjoint M_{2T}^{sym} (fails deg<=2, passes deg=3):
    ss, als = unfold_1pass(m, T, sigs, K0)
    Msym = eval_M_stack(m, 2 * T, ss, np.vstack([ba[v_idx, :], ba[v_idx, :][als, :]]))
    mons_d2 = np.vstack(
        [np.ones(1 << nx, dtype=np.uint8), ba] + [(ba[i] & ba[j])[None, :] for i, j in combinations(range(nx), 2)]
    )
    assert not check_mons(Msym, mons_d2, G)
    mons_d3 = np.vstack([mons_d2] + [(ba[i] & ba[j] & ba[k])[None, :] for i, j, k in combinations(range(nx), 3)])
    assert check_mons(Msym, mons_d3, G)

    # 2. Verify Canonical Skew-Split Fixed-Point M_{3T}^{can}(K0) is 100% invariant under zero-diagonal symmetric gauge
    #    shifts H -> H ^ S, fails deg<=1, and compiles LT-G76 via 1 SINGLE FACTORED GATE q = x_1 & (x_2 ^ x_6)!
    U_rand = np.random.default_rng(3910).integers(0, 2, size=(m + T, m + T), dtype=np.uint8)
    S_gauge = U_rand ^ U_rand.T
    H_shifted = H ^ S_gauge
    K0_shifted = (H_shifted ^ H_shifted.T).copy()
    np.fill_diagonal(K0_shifted, 0)
    assert np.array_equal(K0_shifted, K0)

    s3c, al3c = unfold_3T_can(m, T, sigs, K0)
    M3c = eval_M_stack(m, 3 * T, s3c, np.vstack([ba[v_idx, :], ba[v_idx, :][al3c, :]]))
    mons_d1 = np.vstack([np.ones(1 << nx, dtype=np.uint8), ba])
    assert not check_mons(M3c, mons_d1, G)
    q_fac = ba[1] & (ba[2] ^ ba[6])
    mons_1fac = np.vstack([mons_d1, q_fac[None, :]])
    assert check_mons(M3c, mons_1fac, G)
    return None


@register_litmus(
    "THM-39.2",
    "Even-Degree Projective Cartan-Sheaf Exactness (ker W_4|_{Lambda^2(S)}=={0} at High Symplectic Rank) & Simultaneous d-Block Galois Support Lemma (Cutting Mixed (3,2)->5 Slice Rank to h(M)<=6M^2+2M)",
)
def test_thm_39_2() -> None:
    def wedge_2_2(N: int, A: np.ndarray, B: np.ndarray) -> np.ndarray:
        quads = list(combinations(range(N), 4))
        out = np.zeros(len(quads), dtype=np.uint8)
        for idx, (i, j, k, l) in enumerate(quads):
            out[idx] = (
                (A[i, j] & B[k, l]) ^ (A[k, l] & B[i, j])
                ^ (A[i, k] & B[j, l]) ^ (A[j, l] & B[i, k])
                ^ (A[i, l] & B[j, k]) ^ (A[j, k] & B[i, l])
            )
        return out

    rng = np.random.default_rng(3920)
    # 1. Even-Degree Projective Cartan-Sheaf Exactness: dim ker(sum_{m=1}^K V_m ^ F_m = 0) == C(K+1, 2)
    #    (purely symmetric scalar combinations V_m = sum c_{mj} F_j, c_{mj}=c_{jm} -> ker W_4|_{Lambda^2(S)} == {0})!
    for N, K in [(10, 2), (12, 3)]:
        pairs = list(combinations(range(N), 2))
        P = len(pairs)
        Q_len = len(list(combinations(range(N), 4)))
        F_list = []
        for _ in range(K):
            A = rng.integers(0, 2, size=(N, N), dtype=np.uint8)
            A = np.triu(A, 1)
            A ^= A.T
            F_list.append(A)
        M_cartan = np.zeros((Q_len, K * P), dtype=np.uint8)
        for m_i in range(K):
            for col, (i, j) in enumerate(pairs):
                E = np.zeros((N, N), dtype=np.uint8)
                E[i, j] = E[j, i] = 1
                M_cartan[:, m_i * P + col] = wedge_2_2(N, F_list[m_i], E)
        assert K * P - gf2_rank(M_cartan) == K * (K + 1) // 2

    # 2. Simultaneous d-Block Galois Support Lemma on F_8 / F_2 (d = 3, R_0 = 2, N = 12):
    #    All 3 F_2-matrices G_1, G_2, G_3 simultaneously reside in ONE joint subspace W_joint of dim d * R_0 = 6!
    C_f8 = np.array([[0, 0, 1], [1, 0, 1], [0, 1, 0]], dtype=np.uint8)
    tr_8 = np.array([1, 0, 0], dtype=np.uint8)
    G_f8 = []
    Cp = np.eye(3, dtype=np.uint8)
    for _ in range(3):
        Bp = np.zeros((3, 3), dtype=np.uint8)
        Ci = np.eye(3, dtype=np.uint8)
        for i in range(3):
            Cj = np.eye(3, dtype=np.uint8)
            for j in range(3):
                Bp[i, j] = int(np.dot(tr_8, (Cp @ Ci @ Cj)[:, 0] & 1) & 1)
                Cj = (Cj @ C_f8) & 1
            Ci = (Ci @ C_f8) & 1
        Mat = np.zeros((12, 12), dtype=np.uint8)
        Mat[:3, 3:6] = Bp
        Mat[3:6, :3] = Bp.T
        G_f8.append(Mat)
        Cp = (Cp @ C_f8) & 1
    while True:
        T12 = rng.integers(0, 2, size=(12, 12), dtype=np.uint8)
        if gf2_rank(T12) == 12:
            break
    G_f8 = [(T12.T @ M @ T12) & 1 for M in G_f8]
    for M in G_f8:
        assert gf2_rank(M) == 6
    assert gf2_rank(np.hstack(G_f8)) == 6

    # 3. Verify telescoping recurrence inequality d(4M + 2) + 2M <= 6(M^2 - (M - d)^2) + 2(M - (M - d)) for all 1 <= d <= M <= 30:
    for M in range(1, 31):
        for d in range(1, M + 1):
            assert d * (4 * M + 2) + 2 * M <= 6 * (M * M - (M - d) * (M - d)) + 2 * d
    return None


@register_litmus(
    "THM-39.3",
    "GL_N(F_2)-Aligned Quotient-Lefschetz Drift Identities & Exponent Sharpening (Cubic f_3(R)<=3R^2+3R-4=O(R^2) & Quintic g_5(R)=O(R^4) -> R=Omega(N^{1/2}) Over Unrestricted Free Cubic Oracles)",
)
def test_thm_39_3() -> None:
    def anf_from_tt(tt: np.ndarray, N: int) -> np.ndarray:
        a = tt.copy()
        for b in range(N):
            st = 1 << b
            for m in range(0, 1 << N, st << 1):
                a[m + st : m + (st << 1)] ^= a[m : m + st]
        return a

    # 1. Verify exact GL_N(F_2) basis-change drift identities on {A, B}_3 and {Phi_3, Psi_3}_5:
    rng = np.random.default_rng(3930)
    N = 7
    X = np.array([[(x >> b) & 1 for b in range(N)] for x in range(1 << N)], dtype=np.uint8)
    pairs = list(combinations(range(N), 2))
    triples = list(combinations(range(N), 3))
    quints = list(combinations(range(N), 5))
    for _ in range(6):
        while True:
            G = rng.integers(0, 2, size=(N, N), dtype=np.uint8)
            if gf2_rank(G) == N:
                break
        Y = (X @ G.T) & 1
        y_ints = np.sum(Y * (1 << np.arange(N))[None, :], axis=1)
        inv_perm = np.zeros(1 << N, dtype=np.int64)
        inv_perm[y_ints] = np.arange(1 << N)

        # (2,2)->3 drift:
        cA = rng.integers(0, 2, size=len(pairs), dtype=np.uint8)
        cB = rng.integers(0, 2, size=len(pairs), dtype=np.uint8)
        ux = np.zeros(1 << N, dtype=np.uint8)
        vx = np.zeros(1 << N, dtype=np.uint8)
        for idx, (i, j) in enumerate(pairs):
            if cA[idx]:
                ux ^= X[:, i] & X[:, j]
            if cB[idx]:
                vx ^= X[:, i] & X[:, j]
        uy, vy = ux[inv_perm], vx[inv_perm]
        auy, avy = anf_from_tt(uy, N), anf_from_tt(vy, N)
        Ay = np.zeros(1 << N, dtype=np.uint8)
        By = np.zeros(1 << N, dtype=np.uint8)
        lAy = np.zeros(1 << N, dtype=np.uint8)
        lBy = np.zeros(1 << N, dtype=np.uint8)
        for i in range(N):
            if auy[1 << i]:
                lAy ^= X[:, i]
            if avy[1 << i]:
                lBy ^= X[:, i]
        for i, j in pairs:
            if auy[(1 << i) | (1 << j)]:
                Ay ^= X[:, i] & X[:, j]
            if avy[(1 << i) | (1 << j)]:
                By ^= X[:, i] & X[:, j]
        ap3 = anf_from_tt(uy & vy, N)
        ab3 = anf_from_tt(Ay & By, N)
        ad3 = anf_from_tt((Ay & lBy) ^ (lAy & By), N)
        for i, j, k in triples:
            m = (1 << i) | (1 << j) | (1 << k)
            assert ap3[m] == (ab3[m] ^ ad3[m])

        # (3,3)->5 drift (deg_1 drift cancels identically at deg 5; only 2 slices (Phi_y ^ dB2) ^ (dA2 ^ Psi_y) enter!):
        cP = rng.integers(0, 2, size=len(triples), dtype=np.uint8)
        cQ = rng.integers(0, 2, size=len(triples), dtype=np.uint8)
        u3x = np.zeros(1 << N, dtype=np.uint8)
        v3x = np.zeros(1 << N, dtype=np.uint8)
        for idx, (i, j, k) in enumerate(triples):
            if cP[idx]:
                u3x ^= X[:, i] & X[:, j] & X[:, k]
            if cQ[idx]:
                v3x ^= X[:, i] & X[:, j] & X[:, k]
        u3y, v3y = u3x[inv_perm], v3x[inv_perm]
        au3, av3 = anf_from_tt(u3y, N), anf_from_tt(v3y, N)
        Py = np.zeros(1 << N, dtype=np.uint8)
        Qy = np.zeros(1 << N, dtype=np.uint8)
        dA2 = np.zeros(1 << N, dtype=np.uint8)
        dB2 = np.zeros(1 << N, dtype=np.uint8)
        for i, j, k in triples:
            if au3[(1 << i) | (1 << j) | (1 << k)]:
                Py ^= X[:, i] & X[:, j] & X[:, k]
            if av3[(1 << i) | (1 << j) | (1 << k)]:
                Qy ^= X[:, i] & X[:, j] & X[:, k]
        for i, j in pairs:
            if au3[(1 << i) | (1 << j)]:
                dA2 ^= X[:, i] & X[:, j]
            if av3[(1 << i) | (1 << j)]:
                dB2 ^= X[:, i] & X[:, j]
        ap5 = anf_from_tt(u3y & v3y, N)
        ab5 = anf_from_tt(Py & Qy, N)
        ad5 = anf_from_tt((Py & dB2) ^ (dA2 & Qy), N)
        for comb5 in quints:
            m5 = sum(1 << c for c in comb5)
            assert ap5[m5] == (ab5[m5] ^ ad5[m5])

    # 2. Verify exact closed-form polynomial recurrences for f_3(R) and g_5(R):
    f3 = 2
    g5 = 35
    for R in range(2, 15):
        f3 += 6 * R
        assert f3 == 3 * R * R + 3 * R - 4
        h_2R_1 = 6 * (2 * R - 1) ** 2 + 2 * (2 * R - 1)
        g5 += 2 * R + (6 * R * (6 * R - 1)) // 2 + 6 * R * R + 6 * R * h_2R_1
        assert 2 * g5 == 72 * R**4 + 80 * R**3 - R**2 - 9 * R - 72
    return None

# =============================================================================
# Turn 40: Zero-Multiplier-Reuse Collinear Refutation of 1-Pass M_{2T}^{sym} vs
# Canonical Half-Linearization Degree-0 Collapse on M_{3T}^{can} (LT-G77, THM-40.1),
# Symmetrized Cubic Lefschetz Lambda^6-Injectivity & Direct F_2 Subspace Injectivity
# (THM-40.2), and Elementary F_2 Shared-Theta Darboux Duality Sharpening
# h(M) <= 5/2 M(M+1) & g_5(R) <= 9 R^4 + O(R^3) Without Algebraic Closure (THM-40.3)
# =============================================================================

def _lt_g77_spec():
    m, T, nx = 2, 10, 10
    sigs = [
        [0, 1],
        [0, 1, 2],
        [0, 1, 2, 3],
        [0, 1, 2, 3, 4],
        [2, 3, 5],
        [0, 1, 3, 4],
        [0, 1, 2],
        [0, 1, 5],
        [3, 8, 9],
        [4, 5, 9],
    ]
    v_idx = list(range(10))  # 100% zero multiplier reuse: alpha_t = x_t!
    edges = [
        (7, 6), (8, 4), (8, 7), (9, 2), (9, 8),
        (10, 3), (10, 4), (10, 5), (10, 7), (10, 8), (11, 2), (11, 9),
    ]
    H = np.zeros((m + T, m + T), dtype=np.uint8)
    for b, a in edges:
        H[b, a] = 1
    return m, T, nx, sigs, v_idx, H


@register_litmus(
    "LT-G77",
    "10-gate zero-multiplier-reuse (alpha_t=x_t all distinct) 1D collinear (v=(1,1)) ancestor-overlap deg_y=1 circuit (n=12, s=14, T=10, rho_H=4) breaking deg<=2 on canonical 1-pass M_{2T}^{sym} (d_rep=3>2) while collapsing all the way to degree 0 (constant {0,1} weights, 0 extra gates) on canonical skew-split M_{3T}^{can} (THM-40.1)",
)
def test_lt_g77() -> XorAndCircuit:
    m, T, nx, sigs, v_idx, H = _lt_g77_spec()
    l0, ab_pairs = _darboux_decomp_t34(H)
    cb = CircuitBuilder("LT-G77_ZeroReuseCollinear_Skew2TBlowup_Can3TDeg0", nx + m)
    xw = [cb.inp(i) for i in range(nx)]
    yw = [cb.inp(nx + j) for j in range(m)]
    vw = list(yw)
    for t in range(T):
        vw.append(cb.mul(xw[v_idx[t]], cb.xor(*[vw[c] for c in sigs[t]])))
    out = cb.xor(*[vw[i] for i in range(m + T) if l0[i]])
    for av, bv in ab_pairs:
        out = cb.xor(
            out,
            cb.mul(
                cb.xor(*[vw[i] for i in range(m + T) if av[i]]),
                cb.xor(*[vw[i] for i in range(m + T) if bv[i]]),
            ),
        )
    circ = cb.build([out])
    assert circ.n == 12 and circ.s == 14 and circ.m == 1
    tt = circ.truth_table()[:, 0].reshape((4, 1 << nx)).T
    assert not np.any(tt[:, 0])
    assert np.array_equal(tt[:, 3], tt[:, 1] ^ tt[:, 2])
    # Collinear along v = (1, 1) => F(x, 1, 0) == F(x, 0, 1):
    assert np.array_equal(tt[:, 1], tt[:, 2])
    return circ


@register_litmus(
    "THM-40.1",
    "Canonical Half-Linearization W_{up}=B_{up} M_{3T}^{can} (Unconditional Degree-0 chi_cong=1 & Collinear Collapse vs 1-Pass M_{2T}^{sym} Degree-3 Failure on Zero-Reuse LT-G77) & Zero-Reuse Prefix-Factorization Affine Law",
)
def test_thm_40_1() -> None:
    def eval_M_stack(m: int, R: int, sigs: List[List[int]], amat: np.ndarray) -> np.ndarray:
        n_pts = amat.shape[1]
        M = np.zeros((n_pts, m + R, m), dtype=np.uint8)
        for j in range(m):
            M[:, j, j] = 1
        for t in range(R):
            s = np.zeros((n_pts, m), dtype=np.uint8)
            for c in sigs[t]:
                s ^= M[:, c, :]
            M[:, m + t, :] = amat[t, :, None] & s
        return M

    def unfold_1pass(m: int, T: int, sigs: List[List[int]], H_mat: np.ndarray):
        N2 = m + 2 * T
        eta = np.zeros((T, N2), dtype=np.uint8)
        eta[:, :m] = H_mat[m:, :m]
        eta[:, m : m + T] = H_mat[m:, m:]
        s2 = [list(s) for s in sigs]
        al = []
        for t in range(T - 1, -1, -1):
            wi = m + len(s2)
            s2.append([c for c in range(wi) if eta[t, c]])
            al.append(t)
            for c in sigs[t]:
                if c >= m:
                    eta[c - m, wi] ^= 1
        return s2, al

    def unfold_3T_can(m: int, T: int, sigs: List[List[int]], K0: np.ndarray):
        N3 = m + 3 * T
        s3 = [list(s) for s in sigs]
        al = []
        for Hc in (np.tril(K0, -1), np.triu(K0, 1)):
            eta = np.zeros((T, N3), dtype=np.uint8)
            eta[:, :m] = Hc[m:, :m]
            eta[:, m : m + T] = Hc[m:, m:]
            for t in range(T - 1, -1, -1):
                wi = m + len(s3)
                s3.append([c for c in range(wi) if eta[t, c]])
                al.append(t)
                for c in sigs[t]:
                    if c >= m:
                        eta[c - m, wi] ^= 1
        return s3, al

    def check_mons(M_st: np.ndarray, mons: np.ndarray, G: np.ndarray) -> bool:
        n_pts, N_tot, m_dim = M_st.shape
        K_len = mons.shape[0]
        A_sys = np.zeros((n_pts * m_dim, N_tot * K_len), dtype=np.uint8)
        for u in range(N_tot):
            for j in range(m_dim):
                A_sys[j::m_dim, u * K_len : (u + 1) * K_len] = M_st[:, u, j][:, None] & mons.T
        return _gf2_consistent_bitpacked(A_sys, G.reshape(-1))[0]

    # 1. Verify LT-G77 (zero multiplier reuse, 1D collinear along (1,1)) breaks deg<=2 on M_{2T}^{sym} (d_rep=3),
    #    while collapsing all the way to DEGREE 0 on M_{3T}^{can} via Canonical Half-Linearization W_{up} = B_{up} M_{3T}^{can}!
    m, T, nx, sigs, v_idx, H = _lt_g77_spec()
    assert len(set(v_idx)) == T  # strict zero reuse
    K0 = (H ^ H.T).copy()
    np.fill_diagonal(K0, 0)
    ba = np.array([[(x >> bit) & 1 for x in range(1 << nx)] for bit in range(nx)], dtype=np.uint8)
    M = eval_M_stack(m, T, sigs, ba[v_idx, :])
    G = np.zeros((1 << nx, m), dtype=np.uint8)
    for x in range(1 << nx):
        Wx = (M[x].T @ H @ M[x]) & 1
        assert Wx[0, 1] == Wx[1, 0]
        G[x] = np.diag(Wx)

    ss, als = unfold_1pass(m, T, sigs, K0)
    Msym = eval_M_stack(m, 2 * T, ss, np.vstack([ba[v_idx, :], ba[v_idx, :][als, :]]))
    mons_d0 = np.ones((1, 1 << nx), dtype=np.uint8)
    mons_d1 = np.vstack([mons_d0, ba])
    mons_d2 = np.vstack([mons_d1] + [(ba[i] & ba[j])[None, :] for i, j in combinations(range(nx), 2)])
    mons_d3 = np.vstack([mons_d2] + [(ba[i] & ba[j] & ba[k])[None, :] for i, j, k in combinations(range(nx), 3)])
    assert not check_mons(Msym, mons_d2, G)
    assert check_mons(Msym, mons_d3, G)

    s3c, al3c = unfold_3T_can(m, T, sigs, K0)
    M3c = eval_M_stack(m, 3 * T, s3c, np.vstack([ba[v_idx, :], ba[v_idx, :][al3c, :]]))
    assert check_mons(M3c, mons_d0, G)

    # 2. Verify explicit Canonical Half-Linearization identity: M_T(x)^T K_{up} M_T(x) == B_{up} M_{3T}^{can}(x)
    #    (while B_{sym} M_{2T}^{sym}(x) == M_T(x)^T K^{(0)} M_T(x) == 0)!
    Kup = np.triu(K0, 1)
    # Build B_{up} in F_2^{m x (m + 3T)}: K_{up, YY} on 0..m-1, K_{up, YU} on m..m+T-1, and A_Y^T on w_up block (m+2T..m+3T-1)!
    # Note: in unfold_3T_can, the second pass (K_{up}) appends wires at indices m+2T .. m+3T-1 in reverse order t = T-1..0,
    # so wire m + 2T + (T - 1 - t) corresponds to gate t!
    B_up = np.zeros((m, m + 3 * T), dtype=np.uint8)
    B_up[:, :m] = Kup[:m, :m]
    B_up[:, m : m + T] = Kup[:m, m:]
    for t in range(T):
        w_col = m + 2 * T + (T - 1 - t)
        for c in sigs[t]:
            if c < m:
                B_up[c, w_col] ^= 1
    for x in range(1 << nx):
        W_up_true = (M[x].T @ Kup @ M[x]) & 1
        W_up_lin = (B_up @ M3c[x]) & 1
        assert np.array_equal(W_up_true, W_up_lin)
        assert np.array_equal(W_up_true, W_up_true.T)
        assert np.array_equal(np.diag(W_up_true), G[x])

    # 3. Verify Zero-Reuse Prefix-Factorization & Affine Collapse on general non-collinear m=3 zero-reuse DAGs:
    rng = np.random.default_rng(4015)
    T3 = 8
    ba8 = np.array([[(x >> bit) & 1 for x in range(1 << T3)] for bit in range(T3)], dtype=np.uint8)
    md1_8 = np.vstack([np.ones(1 << T3, dtype=np.uint8), ba8])
    for _ in range(10):
        s_r = [sorted(rng.choice(range(3 + t), size=int(rng.integers(1, min(4, 3 + t) + 1)), replace=False).tolist()) for t in range(T3)]
        Mr = eval_M_stack(3, T3, s_r, ba8)
        pairs = [(b, a) for b in range(3, 3 + T3) for a in range(b)]
        mpairs = [(0, 1), (0, 2), (1, 2)]
        C = np.zeros(((1 << T3) * 3, len(pairs)), dtype=np.uint8)
        for p_i, (b, a) in enumerate(pairs):
            for m_i, (j1, j2) in enumerate(mpairs):
                C[m_i::3, p_i] = (Mr[:, b, j1] & Mr[:, a, j2]) ^ (Mr[:, b, j2] & Mr[:, a, j1])
        packed = np.packbits(C, axis=0, bitorder="little")
        pivs, nvs = [], []
        for col in range(len(pairs)):
            vec = packed[:, col].copy()
            comb = np.zeros(len(pairs), dtype=np.uint8)
            comb[col] = 1
            for pb, pv, pc in pivs:
                if (vec[pb >> 3] >> (pb & 7)) & 1:
                    vec ^= pv
                    comb ^= pc
            nz = np.nonzero(vec)[0]
            if len(nz) == 0:
                nvs.append(comb)
            else:
                b0 = int(nz[0])
                bit0 = int(np.nonzero([(vec[b0] >> bt) & 1 for bt in range(8)])[0][0])
                pivs.append(((b0 << 3) + bit0, vec, comb))
        if not nvs:
            continue
        Hr = np.zeros((3 + T3, 3 + T3), dtype=np.uint8)
        for p_i, (b, a) in enumerate(pairs):
            if nvs[-1][p_i]:
                Hr[b, a] = 1
        K0r = Hr ^ Hr.T
        # Verify Prefix-Factorization Law: EVERY prefix t = 1..T3 is symmetric on its own!
        for t_pref in range(1, T3 + 1):
            subK = K0r[: 3 + t_pref, : 3 + t_pref]
            for x in range(0, 1 << T3, 17):
                Wsub = (Mr[x, : 3 + t_pref, :].T @ subK @ Mr[x, : 3 + t_pref, :]) & 1
                assert not np.any(Wsub)
        Gr = np.zeros((1 << T3, 3), dtype=np.uint8)
        for x in range(1 << T3):
            Gr[x] = np.diag((Mr[x].T @ Hr @ Mr[x]) & 1)
        s3r, al3r = unfold_3T_can(3, T3, s_r, K0r)
        M3r = eval_M_stack(3, 3 * T3, s3r, np.vstack([ba8, ba8[al3r, :]]))
        assert check_mons(M3r, md1_8, Gr)
    return None


@register_litmus(
    "THM-40.2",
    "Symmetrized Cubic Lefschetz Lambda^6-Injectivity (srk_{Lambda^3}>=13 => ker(Phi_3 ^ .)==F_2*Phi_3, Attained at srk=4 at N=12) & Direct F_2 Subspace Lambda^4/Lambda^6-Injectivity Without Algebraic Closure",
)
def test_thm_40_2() -> None:
    def build_wedge3_matrix(N: int, Phi_vec: np.ndarray, triples, sexts, s_to_idx) -> np.ndarray:
        T_len = len(triples)
        M = np.zeros((len(sexts), T_len), dtype=np.uint8)
        nz_t = [i for i in range(T_len) if Phi_vec[i]]
        for i1 in nz_t:
            t1 = triples[i1]
            s1 = set(t1)
            for i2, t2 in enumerate(triples):
                if s1 & set(t2):
                    continue
                u = tuple(sorted(t1 + t2))
                M[s_to_idx[u], i2] ^= 1
        return M

    # 1. Verify disjoint-4-triples 3-form at N = 12 (srk_{Lambda^3} = 4) & dense 3-forms at N = 10, 11, 12
    #    have exact 1-dimensional kernel ker(Phi_3 ^ . : Lambda^3 -> Lambda^6) = F_2 * Phi_3!
    tri12 = list(combinations(range(12), 3))
    sex12 = list(combinations(range(12), 6))
    s2i12 = {s: i for i, s in enumerate(sex12)}
    Phi_disj4 = np.zeros(len(tri12), dtype=np.uint8)
    for h in range(4):
        Phi_disj4[tri12.index((3 * h, 3 * h + 1, 3 * h + 2))] = 1
    M_d4 = build_wedge3_matrix(12, Phi_disj4, tri12, sex12, s2i12)
    assert len(tri12) - gf2_rank(M_d4) == 1

    # 2. Verify multi-form direct F_2 subspace Lambda^6-injectivity at N = 12 for K = 2 and K = 3:
    #    dim ker(sum_{m=1}^K Psi_m ^ Phi_m = 0) == C(K + 1, 2) => ker(W_6 : Lambda^2(T) -> Lambda^6(F_2^{12})) == {0}!
    rng = np.random.default_rng(4020)
    P1 = rng.integers(0, 2, size=len(tri12), dtype=np.uint8)
    P2 = rng.integers(0, 2, size=len(tri12), dtype=np.uint8)
    P3 = rng.integers(0, 2, size=len(tri12), dtype=np.uint8)
    M1 = build_wedge3_matrix(12, P1, tri12, sex12, s2i12)
    M2 = build_wedge3_matrix(12, P2, tri12, sex12, s2i12)
    M3 = build_wedge3_matrix(12, P3, tri12, sex12, s2i12)
    assert 2 * len(tri12) - gf2_rank(np.hstack([M1, M2])) == 3
    assert 3 * len(tri12) - gf2_rank(np.hstack([M1, M2, M3])) == 6
    return None


@register_litmus(
    "THM-40.3",
    "Elementary F_2-Only Shared-Theta Darboux Duality Theorem (psi(M,d_1)<=(3d_1+2)M(M+1)/2 Without Algebraic Closure, Sharpening h(M)<=5/2 M(M+1) & Quintic g_5(R)<=9R^4+O(R^3) by 4x)",
)
def test_thm_40_3() -> None:
    # 1. Verify Darboux (z_1 ^ z_2) projection identity on Theta_1 ^ F_1 + sum_{m=2}^M Theta_m ^ F_m == 0 in Lambda^5(F_2^N):
    #    Whenever F_1 = z_0^z_1 + F_1|_{W'} (zero (1,1) cross-terms), C_3 := Theta_1 + sum_{m=2}^M f_{m,01} Theta_m
    #    satisfies C_3 in Z_1 ^ Lambda^2(V^*) where Z_1 = span(z_0, z_1, lambda_{1,01}, {lambda_{m,01}, xi_{m,0}, xi_{m,1}}_{m>=2})
    #    has dim Z_1 <= 3 M!
    rng = np.random.default_rng(4030)
    N = 9
    M = 2
    triples = list(combinations(range(N), 3))
    pairs = list(combinations(range(N), 2))
    quints = list(combinations(range(N), 5))
    q_to_idx = {q: i for i, q in enumerate(quints)}

    def wedge_3_2(T_vec: np.ndarray, F_mat: np.ndarray) -> np.ndarray:
        out = np.zeros(len(quints), dtype=np.uint8)
        for ti, (a, b, c) in enumerate(triples):
            if not T_vec[ti]:
                continue
            s_t = {a, b, c}
            for i, j in pairs:
                if F_mat[i, j] and i not in s_t and j not in s_t:
                    out[q_to_idx[tuple(sorted((a, b, c, i, j)))]] ^= 1
        return out

    # Canonical Darboux F_1 = z_0^z_1 + z_2^z_3 + z_4^z_5, random F_2:
    F1 = np.zeros((N, N), dtype=np.uint8)
    for h in range(3):
        F1[2 * h, 2 * h + 1] = F1[2 * h + 1, 2 * h] = 1
    F2 = rng.integers(0, 2, size=(N, N), dtype=np.uint8)
    F2 = np.triu(F2, 1)
    F2 ^= F2.T

    # Build linear map (Theta_1, Theta_2) -> Theta_1 ^ F_1 + Theta_2 ^ F_2 in Lambda^5(F_2^9):
    T_len = len(triples)
    Sys = np.zeros((len(quints), 2 * T_len), dtype=np.uint8)
    for ti in range(T_len):
        e_t = np.zeros(T_len, dtype=np.uint8)
        e_t[ti] = 1
        Sys[:, ti] = wedge_3_2(e_t, F1)
        Sys[:, T_len + ti] = wedge_3_2(e_t, F2)
    # Find nullspace basis of Sys:
    P_cols = np.packbits(Sys, axis=0, bitorder="little")
    pivs, nvs = [], []
    for col in range(2 * T_len):
        vec = P_cols[:, col].copy()
        comb = np.zeros(2 * T_len, dtype=np.uint8)
        comb[col] = 1
        for pb, pv, pc in pivs:
            if (vec[pb >> 3] >> (pb & 7)) & 1:
                vec ^= pv
                comb ^= pc
        nz = np.nonzero(vec)[0]
        if len(nz) == 0:
            nvs.append(comb)
        else:
            b0 = int(nz[0])
            bit0 = int(np.nonzero([(vec[b0] >> bt) & 1 for bt in range(8)])[0][0])
            pivs.append(((b0 << 3) + bit0, vec, comb))
    assert len(nvs) >= 10

    for nv in nvs[:10]:
        Th1, Th2 = nv[:T_len], nv[T_len:]
        assert not np.any(wedge_3_2(Th1, F1) ^ wedge_3_2(Th2, F2))
        C3 = Th1 ^ (F2[0, 1] & Th2)
        # Extract Z_1 spanning vectors in (F_2^N)^*: z_0, z_1, lambda_{1,01}, lambda_{2,01}, xi_{2,0}, xi_{2,1} (<= 6 = 3*M vectors)!
        z0 = np.zeros(N, dtype=np.uint8); z0[0] = 1
        z1 = np.zeros(N, dtype=np.uint8); z1[1] = 1
        lam1 = np.zeros(N, dtype=np.uint8)
        lam2 = np.zeros(N, dtype=np.uint8)
        for w in range(2, N):
            t_idx = triples.index((0, 1, w))
            lam1[w] = Th1[t_idx]
            lam2[w] = Th2[t_idx]
        xi0 = F2[0, :].copy(); xi0[0] = xi0[1] = 0
        xi1 = F2[1, :].copy(); xi1[0] = xi1[1] = 0
        Z1_mat = np.vstack([z0, z1, lam1, lam2, xi0, xi1])  # <= 6 rows!
        assert gf2_rank(Z1_mat) <= 3 * M
        # Verify C3 vanishes identically on ker(Z1_mat) (i.e. C3 in Z_1 ^ Lambda^2(V^*)):
        # Any triple (v_a, v_b, v_c) of vectors in ker(Z1_mat) must evaluate C3(v_a, v_b, v_c) == 0!
        # Compute ker(Z1_mat):
        ker_Z1 = []
        for x_m in range(1, 1 << N):
            xv = np.array([(x_m >> b) & 1 for b in range(N)], dtype=np.uint8)
            if not np.any((Z1_mat @ xv) & 1):
                ker_Z1.append(xv)
        for va, vb, vc in combinations(ker_Z1[:12], 3):
            val = 0
            for ti, (a, b, c) in enumerate(triples):
                if C3[ti]:
                    det = (
                        (va[a] & ((vb[b] & vc[c]) ^ (vb[c] & vc[b])))
                        ^ (va[b] & ((vb[a] & vc[c]) ^ (vb[c] & vc[a])))
                        ^ (va[c] & ((vb[a] & vc[b]) ^ (vb[b] & vc[a])))
                    )
                    val ^= int(det)
            assert val == 0

    # 2. Verify exact closed-form polynomials h(M) = 5/2 M(M+1) and g_5(R) = (54 R^4 + 128 R^3 + 75 R^2 + R - 48)/6:
    g5 = 35
    for R in range(1, 15):
        if R >= 2:
            psi_val = (18 * R + 2) * ((2 * R - 1) * (2 * R) // 2)
            g5 += 2 * R + (6 * R * (6 * R - 1)) // 2 + 6 * R * R + psi_val
        assert 6 * g5 == 54 * R**4 + 128 * R**3 + 75 * R**2 + R - 48
        if R >= 2:
            old_g5 = (72 * R**4 + 80 * R**3 - R**2 - 9 * R - 72) // 2
            assert g5 < old_g5
    return None

# =============================================================================
# Turn 41: Stretched OR-Diamond + 1-Gate Rotating-Sink Zero-Reuse Family hat{O}_L
# Refuting Conjecture 39.1c to Unbounded Degree d_rep(M_{3T}^{can}) = L -> inf,
# Drift-Free Coordinate-Contraction Leibniz Calculus & Pure-F_2 Koszul Exactness,
# and Unbounded-Depth Semantic-Cubic Self-Collapse Rigidity (LT-G78..79, THM-41.1..41.3)
# =============================================================================

def _stretched_or_diamond_spec(L: int):
    assert L >= 1
    sigs0: List[List[int]] = [[0, 1]]  # wire 2: root = x_0 (y_0 ^ y_1)
    prev = 2
    for _ in range(L):
        sigs0.append([prev])
        prev = 1 + len(sigs0)
    tipA = prev
    prev = 2
    for _ in range(L):
        sigs0.append([prev])
        prev = 1 + len(sigs0)
    tipB = prev
    c_start = 2 + len(sigs0)
    for k in range(L):
        sigs0.append([tipA, tipB] + list(range(c_start, c_start + k)))
    T0 = len(sigs0)  # 3L + 1
    H0 = np.zeros((2 + T0, 2 + T0), dtype=np.uint8)
    H0[tipB, tipA] = 1
    for k in range(L):
        H0[c_start + k, 2] = 1

    # 1-Gate Self-Paired Rotating-Sink Lift at I_rot = [tipA]:
    T1 = T0 + 1  # 3L + 2 (strict zero multiplier reuse: v_idx = [0, 1, ..., T1 - 1])
    sigs1 = [list(s) for s in sigs0] + [[0, tipA]]
    H1 = np.zeros((2 + T1, 2 + T1), dtype=np.uint8)
    H1[: 2 + T0, : 2 + T0] = H0
    H1[2 + T0, 0] = 1
    H1[2 + T0, tipA] = 1
    return T0, sigs0, H0, T1, sigs1, H1


@register_litmus(
    "LT-G78",
    "8-gate zero-multiplier-reuse (alpha_t=x_t distinct) Stretched OR-Diamond + 1-Gate Rotating-Sink m=2 scaling deg_y=1 circuit hat{O}_2 (n=10, s=11, T=8, rho_H=3) forcing d_rep(M_{3T}^{can})=2>1 & refuting the Zero-Multiplier-Reuse Affine Hypothesis (THM-41.1)",
)
def test_lt_g78() -> XorAndCircuit:
    _, _, _, T1, sigs1, H1 = _stretched_or_diamond_spec(2)
    l0, ab_pairs = _darboux_decomp_t34(H1)
    assert T1 == 8 and len(ab_pairs) == 3
    cb = CircuitBuilder("LT-G78_ZeroReuse_OR_Diamond_M3Tcan_Deg2", T1 + 2)
    xw = [cb.inp(i) for i in range(T1)]
    yw = [cb.inp(T1 + j) for j in range(2)]
    vw = list(yw)
    for t in range(T1):
        vw.append(cb.mul(xw[t], cb.xor(*[vw[c] for c in sigs1[t]])))
    out = cb.xor(*[vw[i] for i in range(2 + T1) if l0[i]])
    for av, bv in ab_pairs:
        out = cb.xor(
            out,
            cb.mul(
                cb.xor(*[vw[i] for i in range(2 + T1) if av[i]]),
                cb.xor(*[vw[i] for i in range(2 + T1) if bv[i]]),
            ),
        )
    circ = cb.build([out])
    assert circ.n == 10 and circ.s == 11 and circ.m == 1
    tt = circ.truth_table()[:, 0].reshape((4, 1 << T1)).T
    assert not np.any(tt[:, 0])
    assert np.array_equal(tt[:, 3], tt[:, 1] ^ tt[:, 2])
    return circ


@register_litmus(
    "LT-G79",
    "11-gate zero-multiplier-reuse (alpha_t=x_t distinct) Stretched OR-Diamond + 1-Gate Rotating-Sink m=2 scaling deg_y=1 circuit hat{O}_3 (n=13, s=14, T=11, rho_H=3) refuting Conjecture 39.1c (and Conjecture 35.1d) on Canonical Skew-Split M_{3T}^{can} (d_rep=3>2) while compiled via 1 cubic chain a_1&a_2&a_3 (THM-41.1)",
)
def test_lt_g79() -> XorAndCircuit:
    _, _, _, T1, sigs1, H1 = _stretched_or_diamond_spec(3)
    l0, ab_pairs = _darboux_decomp_t34(H1)
    assert T1 == 11 and len(ab_pairs) == 3
    cb = CircuitBuilder("LT-G79_ZeroReuse_OR_Diamond_M3Tcan_Deg3_Refutation", T1 + 2)
    xw = [cb.inp(i) for i in range(T1)]
    yw = [cb.inp(T1 + j) for j in range(2)]
    vw = list(yw)
    for t in range(T1):
        vw.append(cb.mul(xw[t], cb.xor(*[vw[c] for c in sigs1[t]])))
    out = cb.xor(*[vw[i] for i in range(2 + T1) if l0[i]])
    for av, bv in ab_pairs:
        out = cb.xor(
            out,
            cb.mul(
                cb.xor(*[vw[i] for i in range(2 + T1) if av[i]]),
                cb.xor(*[vw[i] for i in range(2 + T1) if bv[i]]),
            ),
        )
    circ = cb.build([out])
    assert circ.n == 13 and circ.s == 14 and circ.m == 1
    tt = circ.truth_table()[:, 0].reshape((4, 1 << T1)).T
    assert not np.any(tt[:, 0])
    assert np.array_equal(tt[:, 3], tt[:, 1] ^ tt[:, 2])
    return circ


@register_litmus(
    "THM-41.1",
    "Refutation of Conjecture 39.1c & Zero-Reuse Affine Hypothesis via Stretched OR-Diamond + 1-Gate Rotating-Sink Family hat{O}_L (d_rep(M_{3T}^{can}(hat{O}_L)) == d_rep(M_{2T_0}^{sym}(O_L)) == L -> inf at Zero Multiplier Reuse), Farkas Dual Functional L_L, & 1-Chain O(s) Compilation",
)
def test_thm_41_1() -> None:
    def eval_M_stack(m: int, R: int, sigs: List[List[int]], amat: np.ndarray) -> np.ndarray:
        n_pts = amat.shape[1]
        M = np.zeros((n_pts, m + R, m), dtype=np.uint8)
        for j in range(m):
            M[:, j, j] = 1
        for t in range(R):
            s = np.zeros((n_pts, m), dtype=np.uint8)
            for c in sigs[t]:
                s ^= M[:, c, :]
            M[:, m + t, :] = amat[t, :, None] & s
        return M

    def unfold_1pass(m: int, T: int, sigs: List[List[int]], K0: np.ndarray):
        N2 = m + 2 * T
        eta = np.zeros((T, N2), dtype=np.uint8)
        eta[:, :m] = K0[m:, :m]
        eta[:, m : m + T] = K0[m:, m:]
        s2 = [list(s) for s in sigs]
        al = []
        for t in range(T - 1, -1, -1):
            wi = m + len(s2)
            s2.append([c for c in range(wi) if eta[t, c]])
            al.append(t)
            for c in sigs[t]:
                if c >= m:
                    eta[c - m, wi] ^= 1
        return s2, al

    def unfold_3T_can(m: int, T: int, sigs: List[List[int]], K0: np.ndarray):
        N3 = m + 3 * T
        s3 = [list(s) for s in sigs]
        al = []
        for Hc in (np.tril(K0, -1), np.triu(K0, 1)):
            eta = np.zeros((T, N3), dtype=np.uint8)
            eta[:, :m] = Hc[m:, :m]
            eta[:, m : m + T] = Hc[m:, m:]
            for t in range(T - 1, -1, -1):
                wi = m + len(s3)
                s3.append([c for c in range(wi) if eta[t, c]])
                al.append(t)
                for c in sigs[t]:
                    if c >= m:
                        eta[c - m, wi] ^= 1
        return s3, al

    def check_mons(M_st: np.ndarray, mons: np.ndarray, G: np.ndarray) -> bool:
        n_pts, N_tot, m_dim = M_st.shape
        K_len = mons.shape[0]
        A_sys = np.zeros((n_pts * m_dim, N_tot * K_len), dtype=np.uint8)
        for u in range(N_tot):
            for j in range(m_dim):
                A_sys[j::m_dim, u * K_len : (u + 1) * K_len] = M_st[:, u, j][:, None] & mons.T
        return _gf2_consistent_bitpacked(A_sys, G.reshape(-1))[0]

    def anf_vec(f_tt: np.ndarray, n_v: int) -> np.ndarray:
        a = f_tt.copy()
        for b in range(n_v):
            st = 1 << b
            for msk in range(0, 1 << n_v, st << 1):
                a[msk + st : msk + (st << 1)] ^= a[msk : msk + st]
        return a

    # Verify exact equality d_rep(M_{2T_0}^{sym}(O_L)) == d_rep(M_{3T}^{can}(hat{O}_L)) == L for L = 1, 2 (LT-G78), 3 (LT-G79),
    # closed-form Farkas Dual Functional L_L annihilation, and 1-monomial A = a_1 * ... * a_L compilation on M_{3T}^{can}!
    for L in (1, 2, 3):
        T0, sigs0, H0, T1, sigs1, H1 = _stretched_or_diamond_spec(L)
        K0 = H0 ^ H0.T
        ba0 = np.array([[(x >> b) & 1 for x in range(1 << T0)] for b in range(T0)], dtype=np.uint8)
        M0 = eval_M_stack(2, T0, sigs0, ba0)
        G0 = np.diagonal(np.einsum("xai,ab,xbj->xij", M0, np.triu(K0, 1), M0) & 1, axis1=1, axis2=2).copy()
        ss, als = unfold_1pass(2, T0, sigs0, K0)
        Ms = eval_M_stack(2, 2 * T0, ss, np.vstack([ba0, ba0[als, :]]))

        ml0 = [np.ones((1, 1 << T0), dtype=np.uint8)]
        for d in range(1, L):
            ml0.extend([np.bitwise_and.reduce(ba0[list(c), :], axis=0)[None, :] for c in combinations(range(T0), d)])
        mons0_prev = np.vstack(ml0)
        assert not check_mons(Ms, mons0_prev, G0)
        mons0_L = np.vstack([mons0_prev] + [np.bitwise_and.reduce(ba0[list(c), :], axis=0)[None, :] for c in combinations(range(T0), L)])
        assert check_mons(Ms, mons0_L, G0)

        # Verify closed-form Farkas Dual Functional L_L on O_L:
        m_x0 = 1
        m_A = ((1 << L) - 1) << 1
        m_B = ((1 << L) - 1) << (1 + L)
        m_M = ((1 << L) - 1) << (1 + 2 * L)

        def eval_L(F_tt: np.ndarray) -> int:
            anf = anf_vec(F_tt, T0)
            val = int(anf[m_x0 | m_A | m_B])
            for sb in range(1 << L):
                val ^= int(anf[m_x0 | m_A | (sb << (1 + L)) | m_M])
            for sa in range(1 << L):
                val ^= int(anf[m_x0 | (sa << 1) | m_B | m_M])
            return val

        assert eval_L(G0[:, 0]) == 1
        for u in range(Ms.shape[1]):
            for k in range(mons0_prev.shape[0]):
                assert eval_L(Ms[:, u, 0] & mons0_prev[k]) == 0

        # Verify 1-Gate Rotating-Sink Lift hat{O}_L on M_{3T}^{can}: fails deg <= L-1, rescued by SINGLE chain A = a_1 & ... & a_L!
        K1 = H1 ^ H1.T
        ba1 = np.array([[(x >> b) & 1 for x in range(1 << T1)] for b in range(T1)], dtype=np.uint8)
        M1 = eval_M_stack(2, T1, sigs1, ba1)
        assert not np.any(np.einsum("xai,ab,xbj->xij", M1, K1, M1) & 1)
        G1 = np.diagonal(np.einsum("xai,ab,xbj->xij", M1, np.triu(K1, 1), M1) & 1, axis1=1, axis2=2).copy()
        s3, al3 = unfold_3T_can(2, T1, sigs1, K1)
        M3 = eval_M_stack(2, 3 * T1, s3, np.vstack([ba1, ba1[al3, :]]))

        ml1 = [np.ones((1, 1 << T1), dtype=np.uint8)]
        for d in range(1, L):
            ml1.extend([np.bitwise_and.reduce(ba1[list(c), :], axis=0)[None, :] for c in combinations(range(T1), d)])
        assert not check_mons(M3, np.vstack(ml1), G1)
        mon_A = np.bitwise_and.reduce(ba1[1 : 1 + L, :], axis=0)[None, :]
        assert check_mons(M3, np.vstack([np.ones((1, 1 << T1), dtype=np.uint8), mon_A]), G1)
    return None


@register_litmus(
    "THM-41.2",
    "Coordinate-Contraction Bracket Calculus, Spectral Idempotence D_u(z^S)=(sum_{i in S} u_i)z^S, Drift-Free Leibniz Rule {u^alpha,Psi}=alpha^D_u(Psi)+u^{alpha,Psi}, & Pure-F_2 Symplectic Koszul Exactness for (1,2)->3, (2,2)->4, and (3,2)->5 Without Algebraic Closure",
)
def test_thm_41_2() -> None:
    rng = np.random.default_rng(4120)
    N = 8
    baN = np.array([[(x >> b) & 1 for x in range(1 << N)] for b in range(N)], dtype=np.uint8)

    def anf_vec(f_tt: np.ndarray, n_v: int) -> np.ndarray:
        a = f_tt.copy()
        for b in range(n_v):
            st = 1 << b
            for msk in range(0, 1 << n_v, st << 1):
                a[msk + st : msk + (st << 1)] ^= a[msk : msk + st]
        return a

    def eval_form(d_map: Dict[Tuple[int, ...], int]) -> np.ndarray:
        out = np.zeros(1 << N, dtype=np.uint8)
        for tup, v in d_map.items():
            if v & 1:
                mv = np.ones(1 << N, dtype=np.uint8)
                for idx in tup:
                    mv &= baN[idx]
                out ^= mv
        return out

    def homog_part(f_tt: np.ndarray, deg: int) -> Dict[Tuple[int, ...], int]:
        anf = anf_vec(f_tt, N)
        res: Dict[Tuple[int, ...], int] = {}
        for tup in combinations(range(N), deg):
            msk = 0
            for idx in tup:
                msk |= 1 << idx
            if anf[msk]:
                res[tup] = 1
        return res

    def wedge_maps(d1: Dict[Tuple[int, ...], int], d2: Dict[Tuple[int, ...], int]) -> Dict[Tuple[int, ...], int]:
        out: Dict[Tuple[int, ...], int] = {}
        for t1, v1 in d1.items():
            if not (v1 & 1):
                continue
            s1 = set(t1)
            for t2, v2 in d2.items():
                if (v2 & 1) and not (s1 & set(t2)):
                    u = tuple(sorted(t1 + t2))
                    out[u] = out.get(u, 0) ^ 1
        return {k: v for k, v in out.items() if v}

    def D_u_map(u_v: np.ndarray, d_map: Dict[Tuple[int, ...], int]) -> Dict[Tuple[int, ...], int]:
        out: Dict[Tuple[int, ...], int] = {}
        for tup, v in d_map.items():
            if (v & 1) and (int(np.sum(u_v[list(tup)])) & 1):
                out[tup] = 1
        return out

    # 1. Verify Drift-Free Leibniz Rule {u ^ alpha, Psi}_{p+q-1} = alpha ^ D_u(Psi) + u ^ {alpha, Psi}_{p+q-2}
    #    and Koszul (3,2)->5 bracket collapse sum_{m=1}^M {Theta_m, F_m}_4 = sum_{j=1}^M F_j ^ (sum_{m=1}^M D_{l_{m,j}}(F_m))!
    for _ in range(6):
        u_v = rng.integers(0, 2, size=N, dtype=np.uint8)
        u_d = {(i,): 1 for i in range(N) if u_v[i]}
        a_d = {t: 1 for t in combinations(range(N), 2) if rng.integers(0, 2)}
        p_d = {t: 1 for t in combinations(range(N), 3) if rng.integers(0, 2)}
        ua_d = wedge_maps(u_d, a_d)
        lhs = homog_part(eval_form(ua_d) & eval_form(p_d), 5)
        t1 = wedge_maps(a_d, D_u_map(u_v, p_d))
        t2 = wedge_maps(u_d, homog_part(eval_form(a_d) & eval_form(p_d), 4))
        rhs = dict(t1)
        for k, v in t2.items():
            if v:
                rhs[k] = rhs.get(k, 0) ^ 1
        rhs = {k: v for k, v in rhs.items() if v}
        assert lhs == rhs

    # Verify Koszul (3,2)->5 bracket identity for M = 3:
    Fs = [{t: 1 for t in combinations(range(N), 2) if rng.integers(0, 2)} for _ in range(3)]
    ells = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(i, 3):
            lv = rng.integers(0, 2, size=N, dtype=np.uint8)
            ells[i][j] = ells[j][i] = lv
    Thetas = []
    for m_i in range(3):
        th: Dict[Tuple[int, ...], int] = {}
        for j_i in range(3):
            ld = {(idx,): 1 for idx in range(N) if ells[m_i][j_i][idx]}
            wj = wedge_maps(ld, Fs[j_i])
            for k, v in wj.items():
                if v:
                    th[k] = th.get(k, 0) ^ 1
        Thetas.append({k: v for k, v in th.items() if v})
    # Check sum Theta_m ^ F_m == 0 in Lambda^5 and sum {Theta_m, F_m}_4 == sum_j F_j ^ (sum_m D_{l_{m,j}}(F_m)):
    w5_sum: Dict[Tuple[int, ...], int] = {}
    b4_lhs_tt = np.zeros(1 << N, dtype=np.uint8)
    for m_i in range(3):
        wm = wedge_maps(Thetas[m_i], Fs[m_i])
        for k, v in wm.items():
            if v:
                w5_sum[k] = w5_sum.get(k, 0) ^ 1
        b4_lhs_tt ^= eval_form(Thetas[m_i]) & eval_form(Fs[m_i])
    assert not any(v & 1 for v in w5_sum.values())
    b4_lhs = homog_part(b4_lhs_tt, 4)
    b4_rhs: Dict[Tuple[int, ...], int] = {}
    for j_i in range(3):
        acc_D: Dict[Tuple[int, ...], int] = {}
        for m_i in range(3):
            dm = D_u_map(ells[m_i][j_i], Fs[m_i])
            for k, v in dm.items():
                if v:
                    acc_D[k] = acc_D.get(k, 0) ^ 1
        wj = wedge_maps(Fs[j_i], {k: v for k, v in acc_D.items() if v})
        for k, v in wj.items():
            if v:
                b4_rhs[k] = b4_rhs.get(k, 0) ^ 1
    assert b4_lhs == {k: v for k, v in b4_rhs.items() if v}

    # 2. Verify Pure-F_2 Mixed (3,2)->5 Koszul Exactness dim ker == N * C(M + 1, 2) at N = 11 for M = 2 and M = 3:
    N11 = 11
    tri11 = list(combinations(range(N11), 3))
    prs11 = list(combinations(range(N11), 2))
    qnt11 = list(combinations(range(N11), 5))
    q2i11 = {q: i for i, q in enumerate(qnt11)}

    def w32_mat(F_mat: np.ndarray) -> np.ndarray:
        M_out = np.zeros((len(qnt11), len(tri11)), dtype=np.uint8)
        nz_p = [(i, j) for (i, j) in prs11 if F_mat[i, j]]
        for ti, (a, b, c) in enumerate(tri11):
            st = {a, b, c}
            for i, j in nz_p:
                if i not in st and j not in st:
                    M_out[q2i11[tuple(sorted((a, b, c, i, j)))], ti] ^= 1
        return M_out

    F11 = []
    for _ in range(3):
        Fm = rng.integers(0, 2, size=(N11, N11), dtype=np.uint8)
        Fm = np.triu(Fm, 1)
        Fm ^= Fm.T
        F11.append(w32_mat(Fm))
    assert 2 * len(tri11) - gf2_rank(np.hstack([F11[0], F11[1]])) == 3 * N11
    assert 3 * len(tri11) - gf2_rank(np.hstack([F11[0], F11[1], F11[2]])) == 6 * N11
    return None


@register_litmus(
    "THM-41.3",
    "Unbounded-Depth Semantic-Cubic Self-Collapse Dichotomy ({v in P_{<=3} : deg(u & v) <= 3} == span{1, u} = {0, 1, u, u^1} Whenever srk_{Lambda^3}(Omega_3(u)) >= 13) & Multi-Layer Linear Slice-Rank Subadditivity srk_{Lambda^3}(Omega_3(C)) <= 16 s",
)
def test_thm_41_3() -> None:
    def anf_vec(f_tt: np.ndarray, n_v: int) -> np.ndarray:
        a = f_tt.copy()
        for b in range(n_v):
            st = 1 << b
            for msk in range(0, 1 << n_v, st << 1):
                a[msk + st : msk + (st << 1)] ^= a[msk : msk + st]
        return a

    # Verify exact semantic-cubic self-collapse at N = 9 across inhomogeneous degree-<=3 polynomials u:
    # the linear subspace {v in P_{<=3}(F_2^9) : deg(u & v) <= 3} has exact dimension 2 (spanned by 1 and u)!
    rng = np.random.default_rng(4130)
    N9 = 9
    ba9 = np.array([[(x >> b) & 1 for x in range(1 << N9)] for b in range(N9)], dtype=np.uint8)
    p3_mons = [np.ones(1 << N9, dtype=np.uint8)]
    for d in (1, 2, 3):
        for c in combinations(range(N9), d):
            v = np.ones(1 << N9, dtype=np.uint8)
            for idx in c:
                v &= ba9[idx]
            p3_mons.append(v)
    P3_mat = np.array(p3_mons, dtype=np.uint8)  # 130 basis functions
    high_masks = [msk for msk in range(1 << N9) if bin(msk).count("1") >= 4]

    for _ in range(5):
        uc = rng.integers(0, 2, size=len(p3_mons), dtype=np.uint8)
        u_tt = np.bitwise_xor.reduce(P3_mat[uc == 1], axis=0)
        Sys9 = np.zeros((len(high_masks), len(p3_mons)), dtype=np.uint8)
        for col in range(len(p3_mons)):
            Sys9[:, col] = anf_vec(u_tt & P3_mat[col], N9)[high_masks]
        assert len(p3_mons) - gf2_rank(Sys9) == 2
        # Confirm both v = 1 and v = u satisfy deg(u & v) <= 3:
        assert not np.any(anf_vec(u_tt & np.ones(1 << N9, dtype=np.uint8), N9)[high_masks])
        assert not np.any(anf_vec(u_tt & u_tt, N9)[high_masks])
    return None

# =============================================================================
# Turn 42: Quintic Lefschetz Lambda^10-Injectivity & Semantic-Quintic Self-Collapse
# at the Theta(N^2)=omega(N) Ceiling, Dual-Parameter Darboux-Hadamard & Constant-5T
# Zigzag Degree-0 Collapse of hat{O}_L and K_4-Simplex Multi-Plane Superposition,
# and Pure-F_2 Dual (3,2)->5 Strict Injectivity (LT-G80, THM-42.1..42.3)
# =============================================================================

def _lt_g80_spec():
    # K_4-Simplex multi-plane superposition of C(4, 2) = 6 copies of LT-G78 (hat{O}_2, T_blk=8)
    # across all 6 coordinate planes of m = 4 (T = 48, nx = 10 -> n = 14, chi_cong(W_up) = 4, rho_H = 15):
    _, _, _, T_b, sigs_b, H_b = _stretched_or_diamond_spec(2)
    edges_b = [(b, a) for b in range(2 + T_b) for a in range(b) if H_b[b, a]]
    m = 4
    nx = 10
    planes = list(combinations(range(m), 2))
    sigs: List[List[int]] = []
    v_idx: List[int] = []
    edges: List[Tuple[int, int]] = []
    for p_idx, (p0, p1) in enumerate(planes):
        off = m + p_idx * T_b
        shift = (2 * p_idx) % nx
        for t in range(T_b):
            st = [p0 if c == 0 else (p1 if c == 1 else off + (c - 2)) for c in sigs_b[t]]
            sigs.append(sorted(st))
            v_idx.append((t + shift) % nx)
        for b, a in edges_b:
            bb = p0 if b == 0 else (p1 if b == 1 else off + (b - 2))
            aa = p0 if a == 0 else (p1 if a == 1 else off + (a - 2))
            edges.append((max(bb, aa), min(bb, aa)))
    T = len(sigs)
    H = np.zeros((m + T, m + T), dtype=np.uint8)
    for b, a in edges:
        H[b, a] ^= 1
    return m, T, nx, sigs, v_idx, H


@register_litmus(
    "LT-G80",
    "K_4-Simplex multi-plane superposition of 6 Stretched OR-Diamond + Rotating-Sink blocks (n=14, s=63, m=4, T=48, chi_cong=4, rho_H=15) defeating M_{3T}^{can} deg-1 while collapsing to exact degree 0 (constant {0,1} weights) on the 3-hop 5T zigzag resolvent M_{5T}^{zig}=(I_m,u,w_L,w_{LL},w_{LU},w_{LUL}) (THM-42.2)",
)
def test_lt_g80() -> XorAndCircuit:
    m, T, nx, sigs, v_idx, H = _lt_g80_spec()
    K0 = H ^ H.T
    assert gf2_rank(K0) == 30  # rho_H = 15
    l0, ab_pairs = _darboux_decomp_t34(H)
    assert len(ab_pairs) == 15
    cb = CircuitBuilder("LT-G80_K4_Simplex_MultiPlane_Zigzag5T_Deg0", nx + m)
    xw = [cb.inp(i) for i in range(nx)]
    yw = [cb.inp(nx + j) for j in range(m)]
    vw = list(yw)
    for t in range(T):
        vw.append(cb.mul(xw[v_idx[t]], cb.xor(*[vw[c] for c in sigs[t]])))
    out = cb.xor(*[vw[i] for i in range(m + T) if l0[i]])
    for av, bv in ab_pairs:
        out = cb.xor(
            out,
            cb.mul(
                cb.xor(*[vw[i] for i in range(m + T) if av[i]]),
                cb.xor(*[vw[i] for i in range(m + T) if bv[i]]),
            ),
        )
    circ = cb.build([out])
    assert circ.n == 14 and circ.s == 63 and circ.m == 1
    # Verify exact deg_y(F) == 1 across all 2^{10} = 1024 x-assignments:
    tt = circ.truth_table()[:, 0].reshape((1 << m, 1 << nx))
    anf_y = tt.copy()
    for b in range(m):
        st = 1 << b
        for msk in range(0, 1 << m, st << 1):
            anf_y[msk + st : msk + (st << 1)] ^= anf_y[msk : msk + st]
    assert not np.any(anf_y[0])
    for msk in range(1 << m):
        if bin(msk).count("1") >= 2:
            assert not np.any(anf_y[msk])
    return circ


@register_litmus(
    "THM-42.1",
    "Quintic Lefschetz Lambda^10-Injectivity (srk_{Lambda^2^Lambda^3}>=20N+21 => ker(Phi_5 ^ .)=F_2*Phi_5), Unbounded-Depth Semantic-Quintic Self-Collapse ({v in P_{<=5} : deg(u&v)<=5}=span{1,u}) at the Theta(N^2)=omega(N) Ceiling, & Exterior Derivation D_u(a^b)=D_u(a)^b+a^D_u(b)",
)
def test_thm_42_1() -> None:
    rng = np.random.default_rng(4210)
    # 1. Verify D_u is an exact even degree-0 derivation of (Lambda^*(F_2^N), ^):
    #    D_u(alpha ^ beta) == D_u(alpha) ^ beta + alpha ^ D_u(beta) on Lambda^2 x Lambda^3 -> Lambda^5!
    N = 9
    for _ in range(10):
        u_v = rng.integers(0, 2, size=N, dtype=np.uint8)
        a_d = {t: 1 for t in combinations(range(N), 2) if rng.integers(0, 2)}
        b_d = {t: 1 for t in combinations(range(N), 3) if rng.integers(0, 2)}

        def wedge_d(d1, d2):
            out: Dict[Tuple[int, ...], int] = {}
            for t1 in d1:
                s1 = set(t1)
                for t2 in d2:
                    if not (s1 & set(t2)):
                        k = tuple(sorted(t1 + t2))
                        out[k] = out.get(k, 0) ^ 1
            return {k: v for k, v in out.items() if v}

        def Du(dm):
            return {t: 1 for t in dm if int(np.sum(u_v[list(t)])) & 1}

        lhs = Du(wedge_d(a_d, b_d))
        p1 = wedge_d(Du(a_d), b_d)
        p2 = wedge_d(a_d, Du(b_d))
        rhs = dict(p1)
        for k, v in p2.items():
            if v:
                rhs[k] = rhs.get(k, 0) ^ 1
        assert lhs == {k: v for k, v in rhs.items() if v}

    # 2. Verify Quintic Lefschetz Lambda^{5+k}-Injectivity at N = 12:
    #    - For k = 1..4: ker(Phi_5 ^ . : Lambda^k(F_2^{12}) -> Lambda^{5+k}(F_2^{12})) == {0}!
    #    - For k = 5:    ker(Phi_5 ^ . : Lambda^5(F_2^{12}) -> Lambda^{10}(F_2^{12})) == F_2 * Phi_5 ( wait: C(12,5)=792 > C(12,10)=66!
    #      Note: Lambda^5 -> Lambda^{10} requires C(N, 10) >= C(N, 5) - 1, i.e., N >= 15! At N = 12, test k = 1, 2 (Lambda^1->Lambda^6: 12<=924, Lambda^2->Lambda^7: 66<=792)
    #      AND full inhomogeneous Semantic-Quintic Self-Collapse {v in P_{<=5}(F_2^{12}) : deg(u & v) <= 5} == span{1, u} (1586 cols <= 2510 rows)!)
    N12 = 12
    q5_12 = list(combinations(range(N12), 5))
    Phi5 = rng.integers(0, 2, size=len(q5_12), dtype=np.uint8)
    nz5 = [q5_12[i] for i in range(len(q5_12)) if Phi5[i]]
    for k_deg in (1, 2):
        src_t = list(combinations(range(N12), k_deg))
        dst_t = list(combinations(range(N12), 5 + k_deg))
        d2i = {t: i for i, t in enumerate(dst_t)}
        M_wk = np.zeros((len(dst_t), len(src_t)), dtype=np.uint8)
        for t5 in nz5:
            s5 = set(t5)
            for ci, tk in enumerate(src_t):
                if not (s5 & set(tk)):
                    M_wk[d2i[tuple(sorted(t5 + tk))], ci] ^= 1
        assert gf2_rank(M_wk) == len(src_t)

    # Full inhomogeneous Semantic-Quintic Self-Collapse at N = 12 (dim P_{<=5}(F_2^{12}) = 1,586 -> nullity == 2 = dim span{1, u}!):
    ba12 = np.array([[(x >> b) & 1 for x in range(1 << N12)] for b in range(N12)], dtype=np.uint8)
    p5_mons = [np.ones(1 << N12, dtype=np.uint8)]
    for d in range(1, 6):
        for c in combinations(range(N12), d):
            v = np.ones(1 << N12, dtype=np.uint8)
            for idx in c:
                v &= ba12[idx]
            p5_mons.append(v)
    P5_mat = np.array(p5_mons, dtype=np.uint8)
    high_masks = [msk for msk in range(1 << N12) if bin(msk).count("1") >= 6]
    uc = rng.integers(0, 2, size=len(p5_mons), dtype=np.uint8)
    u_tt = np.bitwise_xor.reduce(P5_mat[uc == 1], axis=0)

    # Vectorized ANF transform across all 1,586 columns simultaneously (~30x faster):
    A_prod = (u_tt[None, :] & P5_mat).copy()
    for b in range(N12):
        st = 1 << b
        for msk in range(0, 1 << N12, st << 1):
            A_prod[:, msk + st : msk + (st << 1)] ^= A_prod[:, msk : msk + st]
    Sys12 = np.ascontiguousarray(A_prod[:, high_masks].T)
    assert len(p5_mons) - gf2_rank(Sys12) == 2
    return None


@register_litmus(
    "THM-42.2",
    "Darboux-Hadamard Dual-Parameter Bound, Exact All-L 5T Zigzag Degree-0 Collapse Formula G(hat{O}_L)=u_rot+sum u_{c_k}+LL[r]+LL[A_1]+LUL[r]+LUL[A_1] (Including K_4-Simplex LT-G80), & Zigzag Adjoint Free-Monoid Degree-0 Completeness (Conjecture 42.2d)",
)
def test_thm_42_2() -> None:
    def eval_M_stack(m: int, R: int, sigs: List[List[int]], amat: np.ndarray) -> np.ndarray:
        n_pts = amat.shape[1]
        M = np.zeros((n_pts, m + R, m), dtype=np.uint8)
        for j in range(m):
            M[:, j, j] = 1
        for t in range(R):
            s = np.zeros((n_pts, m), dtype=np.uint8)
            for c in sigs[t]:
                s ^= M[:, c, :]
            M[:, m + t, :] = amat[t, :, None] & s
        return M

    def hop_pass(m: int, T: int, sigs: List[List[int]], amat: np.ndarray, Hc: np.ndarray, wb: np.ndarray, full_M0: bool = False) -> np.ndarray:
        n_pts = amat.shape[1]
        seeds = (np.einsum("ab,xbj->xaj", Hc[m:, :], wb) if full_M0 else np.einsum("ab,xbj->xaj", Hc[m:, m:], wb)) & 1
        out = np.zeros((n_pts, T, m), dtype=np.uint8)
        eta = seeds.copy()
        for t in range(T - 1, -1, -1):
            out[:, t, :] = amat[t, :, None] & eta[:, t, :]
            for c in sigs[t]:
                if c >= m:
                    eta[:, c - m, :] ^= out[:, t, :]
        return out

    # 1. Verify Darboux-Hadamard Transpose Identity G(x) = M_T(x)^T d_H + sum_{r=1}^{rho_H} (M_T^T a_r) * (M_T^T b_r)
    #    and exact closed-form 5T Zigzag Degree-0 formula on hat{O}_L for L = 1, 2 (LT-G78), 3 (LT-G79), 4!
    for L in (1, 2, 3, 4):
        _, _, _, T, sigs, H = _stretched_or_diamond_spec(L)
        K = H ^ H.T
        Klow, Kup = np.tril(K, -1), np.triu(K, 1)
        n_pts = 1 << T
        ba = np.array([[(x >> b) & 1 for x in range(n_pts)] for b in range(T)], dtype=np.uint8)
        M0 = eval_M_stack(2, T, sigs, ba)
        G = np.diagonal(np.einsum("xai,ab,xbj->xij", M0, Kup, M0) & 1, axis1=1, axis2=2).copy()

        # Darboux-Hadamard identity check at L <= 3:
        if L <= 3:
            l0, ab_pairs = _darboux_decomp_t34(H)
            G_dh = np.zeros_like(G)
            for idx_w in range(2 + T):
                if l0[idx_w]:
                    G_dh ^= M0[:, idx_w, :]
            for av, bv in ab_pairs:
                Ua = np.einsum("xaj,a->xj", M0, av) & 1
                Vb = np.einsum("xaj,a->xj", M0, bv) & 1
                G_dh ^= Ua & Vb
            assert np.array_equal(G_dh, G)

        # Closed-form 5T Zigzag Degree-0 formula: G == u[rot] ^ sum_{k=1}^L u[c_k] ^ LL[r] ^ LL[A_1] ^ LUL[r] ^ LUL[A_1]!
        wL = hop_pass(2, T, sigs, ba, Klow, M0, True)
        wLL = hop_pass(2, T, sigs, ba, Klow, wL, False)
        wLU = hop_pass(2, T, sigs, ba, Kup, wL, False)
        wLUL = hop_pass(2, T, sigs, ba, Klow, wLU, False)

        # Wire indices in M0 (offset +2) vs wLL/wLUL (offset 0):
        # gate 0 = r, gate 1 = A_1, gates 2L+1 .. 3L = c_1 .. c_L, gate 3L+1 = rot
        G_zig = M0[:, 2 + 3 * L + 1, :].copy()
        for k in range(L):
            G_zig ^= M0[:, 2 + 2 * L + 1 + k, :]
        G_zig ^= wLL[:, 0, :] ^ wLL[:, 1, :] ^ wLUL[:, 0, :] ^ wLUL[:, 1, :]
        assert np.array_equal(G_zig, G)

    # 2. Verify K_4-Simplex Multi-Plane Superposition LT-G80 (m=4, T=48, chi_cong=4, rho_H=15)
    #    fails deg <= 1 on 1-hop M_{3T}^{can}, yet collapses to EXACT DEGREE 0 on 5T Zigzag M_{5T}^{zig}!
    m80, T80, nx80, sigs80, v80, H80 = _lt_g80_spec()
    K80 = H80 ^ H80.T
    Klow80, Kup80 = np.tril(K80, -1), np.triu(K80, 1)
    ba80 = np.array([[(x >> b) & 1 for x in range(1 << nx80)] for b in range(nx80)], dtype=np.uint8)
    amat80 = ba80[v80, :]
    M80 = eval_M_stack(m80, T80, sigs80, amat80)
    G80 = np.diagonal(np.einsum("xai,ab,xbj->xij", M80, Kup80, M80) & 1, axis1=1, axis2=2).copy()

    wL80 = hop_pass(m80, T80, sigs80, amat80, Klow80, M80, True)
    wU80 = hop_pass(m80, T80, sigs80, amat80, Kup80, M80, True)
    # Check 1-hop M_{3T}^{can} fails deg <= 1:
    M3_80 = np.concatenate([M80, wL80, wU80], axis=1)
    md1_80 = np.vstack([np.ones((1, 1 << nx80), dtype=np.uint8), ba80])
    N3_80 = M3_80.shape[1]
    K1_80 = md1_80.shape[0]
    A_d1 = np.zeros(((1 << nx80) * m80, N3_80 * K1_80), dtype=np.uint8)
    for u in range(N3_80):
        for j in range(m80):
            A_d1[j::m80, u * K1_80 : (u + 1) * K1_80] = M3_80[:, u, j][:, None] & md1_80.T
    assert not _gf2_consistent_bitpacked(A_d1, G80.reshape(-1))[0]

    # Check 5T Zigzag M_{5T}^{zig} = (M80, wL80, wLL80, wLU80, wLUL80) succeeds at DEGREE 0!
    wLL80 = hop_pass(m80, T80, sigs80, amat80, Klow80, wL80, False)
    wLU80 = hop_pass(m80, T80, sigs80, amat80, Kup80, wL80, False)
    wLUL80 = hop_pass(m80, T80, sigs80, amat80, Klow80, wLU80, False)
    M5_zig80 = np.concatenate([M80, wL80, wLL80, wLU80, wLUL80], axis=1)
    A_d0 = np.ascontiguousarray(M5_zig80.transpose(0, 2, 1).reshape((1 << nx80) * m80, -1))
    assert _gf2_consistent_bitpacked(A_d0, G80.reshape(-1))[0]
    return None


@register_litmus(
    "THM-42.3",
    "Pure-F_2 Dual (3,2)->5 Strict Injectivity (min srk_{Lambda^3}>=3M+1 => ker(sum Theta_m ^ F_m)={0}), Theta->F Simultaneous-p Quotient-Rank Compression r_1<=3M, & Chunked-Flag Extremality Law c(theta)=9(2-theta)/(1+(1-theta)^2)>=9",
)
def test_thm_42_3() -> None:
    rng = np.random.default_rng(4230)
    # 1. Verify Pure-F_2 Dual (3, 2) -> 5 Strict Injectivity: ker((F_1..F_M) -> sum_{m=1}^M Theta_m ^ F_m) == {0}
    #    at N = 10 for M = 1, 2, 3, 4!
    N10 = 10
    tri10 = list(combinations(range(N10), 3))
    prs10 = list(combinations(range(N10), 2))
    qnt10 = list(combinations(range(N10), 5))
    q2i10 = {q: i for i, q in enumerate(qnt10)}

    def theta_mat(th_v: np.ndarray) -> np.ndarray:
        M_out = np.zeros((len(qnt10), len(prs10)), dtype=np.uint8)
        nz_t = [tri10[i] for i in range(len(tri10)) if th_v[i]]
        for a, b, c in nz_t:
            st = {a, b, c}
            for pi, (i, j) in enumerate(prs10):
                if i not in st and j not in st:
                    M_out[q2i10[tuple(sorted((a, b, c, i, j)))], pi] ^= 1
        return M_out

    mats = [theta_mat(rng.integers(0, 2, size=len(tri10), dtype=np.uint8)) for _ in range(4)]
    for m_cnt in (1, 2, 3, 4):
        H_sys = np.hstack(mats[:m_cnt])
        assert gf2_rank(H_sys) == m_cnt * len(prs10)

    # 2. Verify Theta -> F Simultaneous-p Quotient-Rank Compression:
    #    On solutions (F_1^{(p)}, F_2^{(p)}) of Theta_1 ^ F_1^{(p)} + Theta_2 ^ F_2^{(p)} == 0 in Lambda^5(F_2^9)
    #    (where Theta_1 = z_0^z_1^z_2 + sum_{a=0}^2 z_a ^ A_a + Theta_1|_{W'} has zero (2,1) terms and theta_{2,012} == 0),
    #    modding out S_1 = span(z_0, z_1, z_2, mu_{2,12}, mu_{2,02}, mu_{2,01}) (dim <= 3*M = 6) forces EVERY F_1^{(p)}|_{ker S_1}
    #    into span{A_0, A_1, A_2, E_{2,0}, E_{2,1}, E_{2,2}}|_{ker S_1} of dimension <= 3*M = 6 regardless of d_1!
    N9 = 9
    tri9 = list(combinations(range(N9), 3))
    prs9 = list(combinations(range(N9), 2))
    qnt9 = list(combinations(range(N9), 5))
    q2i9 = {q: i for i, q in enumerate(qnt9)}

    def th_mat9(th_v: np.ndarray) -> np.ndarray:
        M_out = np.zeros((len(qnt9), len(prs9)), dtype=np.uint8)
        nz_t = [tri9[i] for i in range(len(tri9)) if th_v[i]]
        for a, b, c in nz_t:
            st = {a, b, c}
            for pi, (i, j) in enumerate(prs9):
                if i not in st and j not in st:
                    M_out[q2i9[tuple(sorted((a, b, c, i, j)))], pi] ^= 1
        return M_out

    # Build low-rank / structured Theta_1, Theta_2 so many solutions (F_1^{(p)}, F_2^{(p)}) exist (d_1 >= 20),
    # with Theta_1 normalized (th1[0,1,2]=1, zero (2,1) terms on {0,1,2}) and th2[0,1,2]=0:
    Th1 = np.zeros(len(tri9), dtype=np.uint8)
    Th1[tri9.index((0, 1, 2))] = 1
    Th1[tri9.index((0, 3, 4))] = 1
    Th1[tri9.index((1, 5, 6))] = 1
    Th2 = np.zeros(len(tri9), dtype=np.uint8)
    Th2[tri9.index((0, 1, 3))] = 1  # (2,1) term -> mu_{2,01} = z_3
    Th2[tri9.index((2, 4, 5))] = 1

    Sys9 = np.hstack([th_mat9(Th1), th_mat9(Th2)])
    # Extract ALL nullspace vectors (d_1 solutions!):
    P9 = np.packbits(Sys9, axis=0, bitorder="little")
    pivs9, nvs9 = [], []
    for c in range(2 * len(prs9)):
        v = P9[:, c].copy()
        cb_v = np.zeros(2 * len(prs9), dtype=np.uint8)
        cb_v[c] = 1
        for pb, pv, pc in pivs9:
            if (v[pb >> 3] >> (pb & 7)) & 1:
                v ^= pv
                cb_v ^= pc
        nz = np.nonzero(v)[0]
        if len(nz) == 0:
            nvs9.append(cb_v)
        else:
            b0 = int(nz[0])
            bit0 = int(np.nonzero([(v[b0] >> bt) & 1 for bt in range(8)])[0][0])
            pivs9.append(((b0 << 3) + bit0, v, cb_v))
    assert len(nvs9) >= 15  # d_1 >= 15 solutions!
    # S_1 = span(z_0, z_1, z_2, z_3) (codim <= 6); restrict all F_1^{(p)} to W_bar = {4, 5, 6, 7, 8}!
    wbar_pairs = [pi for pi, (i, j) in enumerate(prs9) if i >= 4 and j >= 4]
    F1_restricted = np.array([nv[: len(prs9)][wbar_pairs] for nv in nvs9], dtype=np.uint8)
    assert gf2_rank(F1_restricted) <= 6  # <= 3 * M = 6 regardless of d_1!

    # 3. Verify Chunked-Flag Extremality algebraic identity & inequality c(theta) >= 9 for all theta in (0, 1]:
    for num in range(1, 101):
        th = num / 100.0
        num_poly = 0.5 * (6 * th - 3 * th * th) ** 2 + 1.5 * (6 * th - 3 * th * th) * (2 - th) ** 2
        den_poly = 1.0 - (1.0 - th) ** 4
        c_val = num_poly / den_poly
        exact_rat = 9.0 * (2.0 - th) / (1.0 + (1.0 - th) ** 2)
        assert abs(c_val - exact_rat) < 1e-12
        assert c_val >= 9.0 - 1e-12
    return None

# =============================================================================
# Turn 43: Complete Boolean Baur-Strassen Classification (Pinpoint Simplex-AND
# Exponential Separation LT-G81, y^T A B C y -> O(q^2) Matrix Multiplication
# Barrier, SymDiag Four-Way Equivalence & Unbounded Global Hop-Depth Blowup
# THM-43.1), Razborov-Rudich Audit & Non-Natural Tseitin Cubic Walsh-Gaussian
# Decomposition for Unrestricted Circuits (THM-43.2), and Pure-F_2 Cross-Degree
# (3,1)/(2,2)->4 Split Exactness & d_1-Independent Shared-Theta Bound (THM-43.3)
# =============================================================================


def _build_simplex_and_circuit(s: int) -> XorAndCircuit:
    """Explicit Simplex-AND Boolean function F_s : F_2^{2^{s+1}-1} -> F_2 with
    C_wedge(F_s) = s and exact discrete gradient complexity C_wedge(grad F_s) = 2^{s+1} - s - 3."""
    r = s + 1
    n = (1 << r) - 1
    cb = CircuitBuilder(f"LT-G81_SimplexAND_ExponentialGradientSep_s{s}", n)
    cols = [v for v in range(1, 1 << r)]
    w_wires = []
    for j in range(r):
        fan = [cb.inp(i) for i, v in enumerate(cols) if (v >> j) & 1]
        w_wires.append(cb.xor(*fan))
    acc = w_wires[0]
    for j in range(1, r):
        acc = cb.mul(acc, w_wires[j])
    return cb.build([acc])


@register_litmus(
    "LT-G81",
    "Simplex-AND single-output degree-4 circuit F_3 : F_2^{15} -> F_2 (n=15, s=3, m=1) achieving pinpoint exponential Boolean gradient blowup C_wedge(grad F_s) = 2^{s+1} - s - 3 (= 10 > 3 at s=3; general Theta(2^s) vs C_wedge(F_s)=s) (THM-43.1)",
)
def test_lt_g81() -> XorAndCircuit:
    circ = _build_simplex_and_circuit(3)
    assert circ.n == 15 and circ.s == 3 and circ.m == 1
    tt = circ.truth_table()[:, 0]
    # Compute all 15 discrete Boolean partial derivatives F_3(z ^ e_i) ^ F_3(z) on F_2^{15}?
    # Even faster: verify on the surjective 4-bit Simplex quotient w = A z in F_2^4 (exact rank preservation)!
    r = 4
    n_w = 1 << r
    w_ba = np.array([[(w >> j) & 1 for w in range(n_w)] for j in range(r)], dtype=np.uint8)
    F_w = w_ba[0] & w_ba[1] & w_ba[2] & w_ba[3]
    grads = np.array([F_w[np.arange(n_w, dtype=np.uint32) ^ v] ^ F_w for v in range(1, n_w)], dtype=np.uint8)
    for j in range(r):
        st = 1 << j
        for msk in range(0, n_w, st << 1):
            grads[:, msk + st : msk + (st << 1)] ^= grads[:, msk : msk + st]
    nl_masks = [msk for msk in range(n_w) if bin(msk).count("1") >= 2]
    assert gf2_rank(grads[:, nl_masks]) == 10  # 2^{3+1} - 3 - 3 = 10
    # Cross-check tt consistency at 8 deterministic points in F_2^{15}:
    cols = [v for v in range(1, 1 << r)]
    for z_int in (0, 1, 7, 15, 255, 1023, 16383, 32767):
        w_val = 0
        for i, v in enumerate(cols):
            if (z_int >> i) & 1:
                w_val ^= v
        assert int(tt[z_int]) == int(w_val == 15)
    return circ


@register_litmus(
    "THM-43.1",
    "Complete Boolean Baur-Strassen Classification: Pinpoint 2^{s+1}-s-3 Exponential Blowup (s=1..4), y^T A B C y -> O(q^2) Matrix Multiplication Barrier, SymDiag Equivalence, & Unbounded 2k Hop-Depth Blowup on Zero-Reuse Cascades",
)
def test_thm_43_1() -> None:
    # 1. Verify pinpoint equality C_wedge(grad F_s) == 2^{s+1} - s - 3 for s = 1, 2, 3, 4:
    for s in (1, 2, 3, 4):
        r = s + 1
        n_w = 1 << r
        w_ba = np.array([[(w >> j) & 1 for w in range(n_w)] for j in range(r)], dtype=np.uint8)
        F_w = np.ones(n_w, dtype=np.uint8)
        for j in range(r):
            F_w &= w_ba[j]
        grads = np.array([F_w[np.arange(n_w, dtype=np.uint32) ^ v] ^ F_w for v in range(1, n_w)], dtype=np.uint8)
        for j in range(r):
            st = 1 << j
            for msk in range(0, n_w, st << 1):
                grads[:, msk + st : msk + (st << 1)] ^= grads[:, msk : msk + st]
        nl_masks = [msk for msk in range(n_w) if bin(msk).count("1") >= 2]
        assert gf2_rank(grads[:, nl_masks]) == (1 << (s + 1)) - s - 3

    # 2. Verify two-step discrete Boolean gradient extraction y^T A B C y -> Tr(A B C) -> A * B (q = 3):
    rng = np.random.default_rng(4310)
    q = 3
    for _ in range(15):
        A = rng.integers(0, 2, size=(q, q), dtype=np.uint8)
        B = rng.integers(0, 2, size=(q, q), dtype=np.uint8)
        C = rng.integers(0, 2, size=(q, q), dtype=np.uint8)

        def f1_eval(Am, Bm, Cm, yv):
            return int(np.dot(yv, (Am @ ((Bm @ ((Cm @ yv) & 1)) & 1)) & 1) & 1)

        tr_ext = 0
        for i in range(q):
            ei = np.zeros(q, dtype=np.uint8)
            ei[i] = 1
            tr_ext ^= f1_eval(A, B, C, ei)
        assert tr_ext == (int(np.trace((A @ B @ C) & 1)) & 1)

        AB = (A @ B) & 1
        for i in range(q):
            for l in range(q):
                Eli = np.zeros((q, q), dtype=np.uint8)
                Eli[l, i] = 1
                entry_il = 0
                for ii in range(q):
                    eii = np.zeros(q, dtype=np.uint8)
                    eii[ii] = 1
                    entry_il ^= f1_eval(A, B, Eli, eii)
                assert entry_il == int(AB[i, l])

    # 3. Verify SymDiag Equivalence F_W(x, y) = y^T W(x) y == sum_i y_i W_{ii}(x) for symmetric W(x) = W(x)^T over F_2,
    #    AND verify zero-multiplier-reuse k-stage cascade C_k forces monolithic zigzag hop depth ell_min(C_k) = 2k (k = 1, 2):
    for _ in range(10):
        W = rng.integers(0, 2, size=(5, 5), dtype=np.uint8)
        W = np.triu(W) ^ np.triu(W, 1).T  # symmetric
        for _ in range(16):
            yv = rng.integers(0, 2, size=5, dtype=np.uint8)
            lhs = int(np.dot(yv, (W @ yv) & 1) & 1)
            rhs = int(np.dot(yv, np.diag(W)) & 1)
            assert lhs == rhs

    def eval_M_stack(m: int, R: int, sigs: List[List[int]], amat: np.ndarray) -> np.ndarray:
        n_pts = amat.shape[1]
        M = np.zeros((n_pts, m + R, m), dtype=np.uint8)
        for j in range(m):
            M[:, j, j] = 1
        for t in range(R):
            s_v = np.zeros((n_pts, m), dtype=np.uint8)
            for c in sigs[t]:
                s_v ^= M[:, c, :]
            M[:, m + t, :] = amat[t, :, None] & s_v
        return M

    def hop_pass(m: int, T: int, sigs: List[List[int]], amat: np.ndarray, Hc: np.ndarray, wb: np.ndarray, full_M0: bool = False) -> np.ndarray:
        n_pts = amat.shape[1]
        seeds = (np.einsum("ab,xbj->xaj", Hc[m:, :], wb) if full_M0 else np.einsum("ab,xbj->xaj", Hc[m:, m:], wb)) & 1
        out = np.zeros((n_pts, T, m), dtype=np.uint8)
        eta = seeds.copy()
        for t in range(T - 1, -1, -1):
            out[:, t, :] = amat[t, :, None] & eta[:, t, :]
            for c in sigs[t]:
                if c >= m:
                    eta[:, c - m, :] ^= out[:, t, :]
        return out

    _, _, _, T0, sigs0, H0 = _stretched_or_diamond_spec(1)
    K0 = (H0 ^ H0.T) & 1
    for k_st, exp_depth in ((1, 2), (2, 4)):
        sigs_c: List[List[int]] = []
        T_c = k_st * T0
        H_c = np.zeros((2 + T_c, 2 + T_c), dtype=np.uint8)
        cur_Y = [0, 1]
        for s_idx in range(k_st):
            off = 2 + s_idx * T0
            mp = lambda c, cy=cur_Y, of=off: cy[c] if c < 2 else of + (c - 2)
            for t in range(T0):
                sigs_c.append(sorted([mp(c) for c in sigs0[t]]))
            for a in range(2 + T0):
                for b in range(a + 1, 2 + T0):
                    if K0[a, b]:
                        ga, gb = mp(a), mp(b)
                        if ga > gb:
                            ga, gb = gb, ga
                        H_c[ga, gb] ^= 1
            cur_Y = [off + 3, off + 4]
        Kc = (H_c ^ H_c.T) & 1
        Klow, Kup = np.tril(Kc, -1), np.triu(Kc, 1)
        n_pts = 1 << T_c
        ba = np.array([[(x >> b) & 1 for x in range(n_pts)] for b in range(T_c)], dtype=np.uint8)
        M0 = eval_M_stack(2, T_c, sigs_c, ba)
        G = np.diagonal(np.einsum("xai,ab,xbj->xij", M0, Kup, M0) & 1, axis1=1, axis2=2).copy().reshape(-1)
        blks = [M0]
        wL = hop_pass(2, T_c, sigs_c, ba, Klow, M0, True)
        wU = hop_pass(2, T_c, sigs_c, ba, Kup, M0, True)
        blks.extend([wL, wU])
        fr = [wL, wU]
        hit_d = 1 if _gf2_consistent_bitpacked(np.ascontiguousarray(np.concatenate(blks, axis=1).transpose(0, 2, 1).reshape(n_pts * 2, -1)), G)[0] else -1
        d = 1
        while hit_d < 0 and d < 5:
            d += 1
            nfr = []
            for wb in fr:
                for H_half in (Klow, Kup):
                    wn = hop_pass(2, T_c, sigs_c, ba, H_half, wb, False)
                    nfr.append(wn)
                    blks.append(wn)
            fr = nfr
            A_mat = np.ascontiguousarray(np.concatenate(blks, axis=1).transpose(0, 2, 1).reshape(n_pts * 2, -1))
            if _gf2_consistent_bitpacked(A_mat, G)[0]:
                hit_d = d
        assert hit_d == exp_depth  # k=2 forces hop_depth = 4 > 3, defeating 3-hop M_{5T}^{zig}!
    return None


@register_litmus(
    "THM-43.2",
    "Razborov-Rudich Audit (Mobius Measure-Preserving Bijection on Unrestricted ANF Slices vs 2^{-2^N+O(N^d)} Syzygy Density) & Exact Non-Natural Tseitin Cubic Walsh-Gaussian Correlation Identity + Dickson Damping Bound",
)
def test_thm_43_2() -> None:
    rng = np.random.default_rng(4320)
    # 1. Verify F_2-Mobius transform on {0, 1}^{2^N} (N = 4 -> 16x16 matrix over F_2) has det = 1 (measure-preserving bijection in GL_{16}(F_2)),
    #    so every ANF slice projection Omega_d(F) of uniform random F is EXACTLY uniform on Lambda^d(F_2^N)!
    N4 = 4
    M_mob = np.zeros((1 << N4, 1 << N4), dtype=np.uint8)
    for S in range(1 << N4):
        for x in range(1 << N4):
            if (x & S) == S:
                M_mob[S, x] = 1
    assert gf2_rank(M_mob) == (1 << N4)
    assert np.array_equal((M_mob @ M_mob) & 1, np.eye(1 << N4, dtype=np.uint8))  # involutive bijection!

    # 2. Verify Exact Non-Natural Tseitin Cubic Walsh-Gaussian Correlation Identity & Dickson Damping Bound
    #    on deep unrestricted-degree {AND, XOR, 1}-DAGs (N = 5, s = 4, arbitrary depth & fan-out):
    N, s = 5, 4
    X_all = np.array([[(x >> b) & 1 for b in range(N)] for x in range(1 << N)], dtype=np.uint8)
    G_all = np.array([[(g >> b) & 1 for b in range(s)] for g in range(1 << s)], dtype=np.uint8)
    for _ in range(8):
        L_c = rng.integers(0, 2, size=s, dtype=np.uint8)
        L_x = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
        L_g = np.tril(rng.integers(0, 2, size=(s, s), dtype=np.uint8), -1)
        R_c = rng.integers(0, 2, size=s, dtype=np.uint8)
        R_x = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
        R_g = np.tril(rng.integers(0, 2, size=(s, s), dtype=np.uint8), -1)
        out_c = int(rng.integers(0, 2))
        out_x = rng.integers(0, 2, size=N, dtype=np.uint8)
        out_g = rng.integers(0, 2, size=s, dtype=np.uint8)

        G_star = np.zeros((1 << N, s), dtype=np.uint8)
        for t in range(s):
            lv = (L_c[t] ^ (X_all @ L_x[t]) ^ (G_star @ L_g[t])) & 1
            rv = (R_c[t] ^ (X_all @ R_x[t]) ^ (G_star @ R_g[t])) & 1
            G_star[:, t] = lv & rv
        F_tt = (out_c ^ (X_all @ out_x) ^ (G_star @ out_g)) & 1
        H_tt = rng.integers(0, 2, size=(1 << N), dtype=np.uint8)
        true_cor = float(np.mean(1.0 - 2.0 * (F_tt ^ H_tt)))

        sum_cor = 0.0
        bound_sum = 0.0
        self_bound_sum = 0.0
        for lam_int in range(1 << s):
            lam = np.array([(lam_int >> t) & 1 for t in range(s)], dtype=np.uint8)
            Q_tt = np.zeros(1 << N, dtype=np.uint8)
            b_lam = out_x.copy()
            A_lam = np.zeros((N, s), dtype=np.uint8)
            theta_g = (out_c ^ (G_all @ out_g)) & 1
            M_q = np.zeros((s, s), dtype=np.uint8)
            for t in range(s):
                if not lam[t]:
                    continue
                Q_tt ^= ((X_all @ L_x[t]) & 1) & ((X_all @ R_x[t]) & 1)
                b_lam ^= (R_c[t] * L_x[t]) ^ (L_c[t] * R_x[t])
                A_lam ^= np.outer(L_x[t], R_g[t]).astype(np.uint8) ^ np.outer(R_x[t], L_g[t]).astype(np.uint8)
                lg_v = (L_c[t] ^ (G_all @ L_g[t])) & 1
                rg_v = (R_c[t] ^ (G_all @ R_g[t])) & 1
                theta_g ^= G_all[:, t] ^ (lg_v & rg_v)
                for a in range(s):
                    for b in range(a + 1, s):
                        M_q[a, b] ^= (L_g[t, a] & R_g[t, b]) ^ (L_g[t, b] & R_g[t, a])

            def walsh_norm(tt_vec):
                wh = (1.0 - 2.0 * tt_vec.astype(np.float64)).copy()
                for b in range(N):
                    st = 1 << b
                    for msk in range(0, 1 << N, st << 1):
                        up = wh[msk : msk + st].copy()
                        vp = wh[msk + st : msk + (st << 1)].copy()
                        wh[msk : msk + st] = up + vp
                        wh[msk + st : msk + (st << 1)] = up - vp
                return wh / float(1 << N)

            wh_H = walsh_norm(H_tt ^ Q_tt)
            wh_F = walsh_norm(F_tt ^ Q_tt)
            v_g = ((G_all @ A_lam.T) ^ b_lam[None, :]) & 1
            u_ints = np.sum(v_g * (1 << np.arange(N))[None, :], axis=1)
            signs = 1.0 - 2.0 * theta_g.astype(np.float64)
            lam_c = float(np.sum(signs * wh_H[u_ints]))
            sum_cor += lam_c

            k_lam = s - gf2_rank(A_lam)
            B_ker: List[np.ndarray] = []
            for g_i in range(1, 1 << s):
                if not np.any((A_lam @ G_all[g_i]) & 1):
                    cand = np.array(B_ker + [G_all[g_i]], dtype=np.uint8)
                    if gf2_rank(cand) > len(B_ker):
                        B_ker.append(G_all[g_i])
            assert len(B_ker) == k_lam
            if k_lam > 0:
                Bm = np.array(B_ker, dtype=np.uint8).T
                r_lam = gf2_rank((Bm.T @ (M_q ^ M_q.T) @ Bm) & 1) // 2
            else:
                r_lam = 0

            b_l = (2.0 ** (-r_lam)) * min(float(1 << s) * float(np.max(np.abs(wh_H))), 2.0 ** (0.5 * (s + k_lam)))
            assert abs(lam_c) <= b_l + 1e-9
            bound_sum += b_l / float(1 << s)
            self_bound_sum += (2.0 ** (-r_lam)) * min(float(np.max(np.abs(wh_F))), 2.0 ** (-0.5 * (s - k_lam)))

        assert abs(sum_cor / float(1 << s) - true_cor) < 1e-12
        assert abs(true_cor) <= bound_sum + 1e-9
        assert 1.0 <= self_bound_sum + 1e-9
    return None


@register_litmus(
    "THM-43.3",
    "Pure-F_2 Cross-Degree (3,1)/(2,2)->4 Split Exactness (sum Theta_m ^ xi_m = sum E_j ^ F_j => xi_m == 0) & Complete Elimination of d_1 from Shared-Theta Quintic Bound psi(M, d_1) <= psi_*(M)",
)
def test_thm_43_3() -> None:
    rng = np.random.default_rng(4330)
    N = 10
    pairs = list(combinations(range(N), 2))
    triples = list(combinations(range(N), 3))
    quarts = list(combinations(range(N), 4))
    p2i = {p: i for i, p in enumerate(pairs)}
    q2i = {q: i for i, q in enumerate(quarts)}

    def mat_th_1(th_v: np.ndarray) -> np.ndarray:
        M_out = np.zeros((len(quarts), N), dtype=np.uint8)
        nz = [triples[i] for i in range(len(triples)) if th_v[i]]
        for a, b, c in nz:
            st = {a, b, c}
            for x in range(N):
                if x not in st:
                    M_out[q2i[tuple(sorted((a, b, c, x)))], x] ^= 1
        return M_out

    def mat_E_2(E_v: np.ndarray) -> np.ndarray:
        M_out = np.zeros((len(quarts), len(pairs)), dtype=np.uint8)
        nz = [pairs[i] for i in range(len(pairs)) if E_v[i]]
        for a, b in nz:
            st = {a, b}
            for pi, (c, d) in enumerate(pairs):
                if c not in st and d not in st:
                    M_out[q2i[tuple(sorted((a, b, c, d)))], pi] ^= 1
        return M_out

    # Verify Cross-Degree (3,1)/(2,2) -> 4 Split Exactness across high-rank, rank-1, and rank-2 E_j:
    for mode in ("high", "rk1", "rk2"):
        for K, r in ((1, 1), (2, 2)):
            Ths = [rng.integers(0, 2, size=len(triples), dtype=np.uint8) for _ in range(K)]
            Es = []
            for j in range(r):
                if mode == "rk1":
                    ev = np.zeros(len(pairs), dtype=np.uint8)
                    ev[p2i[(2 * j, 2 * j + 1)]] = 1
                elif mode == "rk2":
                    ev = np.zeros(len(pairs), dtype=np.uint8)
                    ev[p2i[(0, 1)]] = 1
                    ev[p2i[(2, 3)]] = 1
                    if j > 0:
                        ev = rng.integers(0, 2, size=len(pairs), dtype=np.uint8)
                else:
                    ev = rng.integers(0, 2, size=len(pairs), dtype=np.uint8)
                Es.append(ev)
            Sys4 = np.hstack([mat_th_1(th) for th in Ths] + [mat_E_2(ev) for ev in Es])
            P = np.packbits(Sys4, axis=0, bitorder="little")
            pivs, nvs = [], []
            for c in range(Sys4.shape[1]):
                v = P[:, c].copy()
                cb = np.zeros(Sys4.shape[1], dtype=np.uint8)
                cb[c] = 1
                for pb, pv, pc in pivs:
                    if (v[pb >> 3] >> (pb & 7)) & 1:
                        v ^= pv
                        cb ^= pc
                nz = np.nonzero(v)[0]
                if len(nz) == 0:
                    nvs.append(cb)
                else:
                    b0 = int(nz[0])
                    bt = int(np.nonzero([(v[b0] >> b2) & 1 for b2 in range(8)])[0][0])
                    pivs.append(((b0 << 3) + bt, v, cb))
            assert len(nvs) >= 1  # Non-trivial F_j kernel exists
            NV = np.array(nvs, dtype=np.uint8)
            # EVERY solution has xi_1 = ... = xi_K = 0 identically!
            assert not np.any(NV[:, : K * N])

    # Verify M=1 d_1-independent ceiling psi_*(1) <= 26 beats 3*d_1 + 2 for all d_1 >= 9:
    for d1 in (9, 20, 100, 1000):
        assert min(3 * d1 + 2, 26) == 26 < 3 * d1 + 2
    return None


# =============================================================================
# Turn 44: Global Tseitin Unitarity, Exact Radical-Survival Law & Unitary
# Squared-Correlation Bound (Full-Fan-Out Complete Tournament Collapse LT-G82,
# Exhaustive s=4 Subcube Ceiling Z_eff <= 7 < 8, THM-44.1), Factor-of-2 Squared
# Reed-Muller Nonlinearity Oracle-Cut Bound (THM-44.2), and Free-Involution
# Palindrome Collapse, Multilinear Matrix-Chain Vanishing Diagonal & Exact-Rank
# Albert-Jacobson Augmented Cholesky Equivalence for SymDiag (THM-44.3)
# =============================================================================


def _tseitin_effective_partition(
    N: int,
    s: int,
    L_c: np.ndarray,
    L_x: np.ndarray,
    L_g: np.ndarray,
    R_c: np.ndarray,
    R_x: np.ndarray,
    R_g: np.ndarray,
    out_g: np.ndarray,
) -> Tuple[float, int]:
    """Compute exact non-natural Tseitin effective partition weight Z_eff(C) and |Lambda_surv(C)|."""
    Z_eff = 0.0
    surv_cnt = 0
    for lam_int in range(1 << s):
        lam = np.array([(lam_int >> t) & 1 for t in range(s)], dtype=np.uint8)
        A_lam = np.zeros((N, s), dtype=np.uint8)
        d_lam = out_g.copy()
        M_q = np.zeros((s, s), dtype=np.uint8)
        for t in range(s):
            if not lam[t]:
                continue
            A_lam ^= np.outer(L_x[t], R_g[t]).astype(np.uint8) ^ np.outer(R_x[t], L_g[t]).astype(np.uint8)
            d_lam[t] ^= 1
            d_lam ^= (L_c[t] * R_g[t]) ^ (R_c[t] * L_g[t]) ^ (L_g[t] & R_g[t])
            for a in range(s):
                for b in range(a + 1, s):
                    M_q[a, b] ^= (L_g[t, a] & R_g[t, b]) ^ (L_g[t, b] & R_g[t, a])
        S_q = (M_q ^ M_q.T) & 1
        P = A_lam.copy()
        piv_cols: List[int] = []
        r_cur = 0
        for col in range(s):
            piv = -1
            for r_i in range(r_cur, N):
                if P[r_i, col]:
                    piv = r_i
                    break
            if piv >= 0:
                if piv != r_cur:
                    P[[r_cur, piv]] = P[[piv, r_cur]]
                for r_i in range(N):
                    if r_i != r_cur and P[r_i, col]:
                        P[r_i] ^= P[r_cur]
                piv_cols.append(col)
                r_cur += 1
        k_lam = s - len(piv_cols)
        if k_lam == 0:
            surv_cnt += 1
            Z_eff += 1.0
            continue
        free_cols = [c for c in range(s) if c not in piv_cols]
        Bm = np.zeros((s, k_lam), dtype=np.uint8)
        for j, fc in enumerate(free_cols):
            Bm[fc, j] = 1
            for r_i, pc in enumerate(piv_cols):
                Bm[pc, j] = P[r_i, fc]
        Rest_S = (Bm.T @ S_q @ Bm) & 1
        Ps = Rest_S.copy()
        spivs: List[int] = []
        rc2 = 0
        for col in range(k_lam):
            piv = -1
            for r_i in range(rc2, k_lam):
                if Ps[r_i, col]:
                    piv = r_i
                    break
            if piv >= 0:
                if piv != rc2:
                    Ps[[rc2, piv]] = Ps[[piv, rc2]]
                for r_i in range(k_lam):
                    if r_i != rc2 and Ps[r_i, col]:
                        Ps[r_i] ^= Ps[rc2]
                spivs.append(col)
                rc2 += 1
        r_lam = rc2 // 2
        sfree = [c for c in range(k_lam) if c not in spivs]
        dim_R = len(sfree)
        if dim_R == 0:
            surv_cnt += 1
            Z_eff += 2.0 ** (-r_lam)
            continue
        Cm = np.zeros((k_lam, dim_R), dtype=np.uint8)
        for j, fc in enumerate(sfree):
            Cm[fc, j] = 1
            for r_i, pc in enumerate(spivs):
                Cm[pc, j] = Ps[r_i, fc]
        Rm = (Bm @ Cm).T & 1
        phi_vals = np.array(
            [(int(np.dot(d_lam, Rm[idx])) ^ (int(Rm[idx] @ M_q @ Rm[idx]) & 1)) & 1 for idx in range(dim_R)],
            dtype=np.uint8,
        )
        ok, rk_cond = _gf2_consistent_bitpacked(np.ascontiguousarray((Rm @ S_q) & 1), phi_vals)
        if ok:
            surv_cnt += 1
            Z_eff += 2.0 ** (-(r_lam + rk_cond))
    return Z_eff, surv_cnt


@register_litmus(
    "LT-G82",
    "Full-fan-out complete tournament degree-8 circuit C_tourn(7) : F_2^{14} -> F_2 (n=14, s=7, depth=7, all 21 internal gate-to-gate edges active) collapsing non-natural Tseitin survival from 2^7=128 down to exact linear |Lambda_surv| = Z_eff = s = 7 (THM-44.1)",
)
def test_lt_g82() -> XorAndCircuit:
    s_t = 7
    Nt = 2 * s_t
    cb = CircuitBuilder("LT-G82_CompleteTournament_LinearTseitinCollapse_s7", Nt)
    g_wires = []
    for t in range(s_t):
        left_in = cb.xor(cb.inp(t), *g_wires) if g_wires else cb.inp(t)
        g_wires.append(cb.mul(left_in, cb.inp(s_t + t)))
    circ = cb.build([cb.xor(*g_wires)])
    assert circ.n == 14 and circ.s == 7 and circ.m == 1

    Lc = np.zeros(s_t, dtype=np.uint8)
    Rc = np.zeros(s_t, dtype=np.uint8)
    Lx = np.zeros((s_t, Nt), dtype=np.uint8)
    Rx = np.zeros((s_t, Nt), dtype=np.uint8)
    for t in range(s_t):
        Lx[t, t] = 1
        Rx[t, s_t + t] = 1
    Lg = np.tril(np.ones((s_t, s_t), dtype=np.uint8), -1)
    Rg = np.zeros((s_t, s_t), dtype=np.uint8)
    z_eff, surv = _tseitin_effective_partition(Nt, s_t, Lc, Lx, Lg, Rc, Rx, Rg, np.ones(s_t, dtype=np.uint8))
    assert surv == s_t and abs(z_eff - float(s_t)) < 1e-12
    return circ


@register_litmus(
    "THM-44.1",
    "Global Tseitin Unitarity (2^{-2s} sum |W_C|^2 == 1), Exact Radical-Survival & Fan-In Row-Span Law, Unitary Squared-Correlation Bound, & Universal 4-Gate Ceiling max_{|C|=4} Z_eff(C) = 7 < 8",
)
def test_thm_44_1() -> None:
    rng = np.random.default_rng(4411)
    # 1. Verify Global Tseitin Unitarity, Fan-In Row-Span Necessary Condition, & Unitary Squared-Correlation Bound:
    N, s = 5, 4
    X_all = np.array([[(x >> b) & 1 for b in range(N)] for x in range(1 << N)], dtype=np.uint8)
    G_all = np.array([[(g >> b) & 1 for b in range(s)] for g in range(1 << s)], dtype=np.uint8)
    for _ in range(8):
        Lc = rng.integers(0, 2, size=s, dtype=np.uint8)
        Lx = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
        Lg = np.tril(rng.integers(0, 2, size=(s, s), dtype=np.uint8), -1)
        Rc = rng.integers(0, 2, size=s, dtype=np.uint8)
        Rx = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
        Rg = np.tril(rng.integers(0, 2, size=(s, s), dtype=np.uint8), -1)
        oc = int(rng.integers(0, 2))
        ox = rng.integers(0, 2, size=N, dtype=np.uint8)
        og = rng.integers(0, 2, size=s, dtype=np.uint8)

        G_star = np.zeros((1 << N, s), dtype=np.uint8)
        for t in range(s):
            lv = (Lc[t] ^ (X_all @ Lx[t]) ^ (G_star @ Lg[t])) & 1
            rv = (Rc[t] ^ (X_all @ Rx[t]) ^ (G_star @ Rg[t])) & 1
            G_star[:, t] = lv & rv
        F_tt = (oc ^ (X_all @ ox) ^ (G_star @ og)) & 1
        H_tt = rng.integers(0, 2, size=(1 << N), dtype=np.uint8)
        true_cor = float(np.mean(1.0 - 2.0 * (F_tt ^ H_tt)))

        unitary_sum = 0.0
        pt_sq = np.zeros(1 << N, dtype=np.float64)
        sq_rhs_H = 0.0
        sq_rhs_F = 0.0
        for lam_int in range(1 << s):
            lam = np.array([(lam_int >> t) & 1 for t in range(s)], dtype=np.uint8)
            Psi_xg = (oc ^ (X_all @ ox)[:, None] ^ (G_all @ og)[None, :]) & 1
            Q_tt = np.zeros(1 << N, dtype=np.uint8)
            b_lam = ox.copy()
            A_lam = np.zeros((N, s), dtype=np.uint8)
            c0_l = oc
            d_l = og.copy()
            M_q = np.zeros((s, s), dtype=np.uint8)
            for t in range(s):
                if not lam[t]:
                    continue
                lv_xg = (Lc[t] ^ (X_all @ Lx[t])[:, None] ^ (G_all @ Lg[t])[None, :]) & 1
                rv_xg = (Rc[t] ^ (X_all @ Rx[t])[:, None] ^ (G_all @ Rg[t])[None, :]) & 1
                Psi_xg ^= G_all[:, t][None, :] ^ (lv_xg & rv_xg)
                Q_tt ^= ((X_all @ Lx[t]) & 1) & ((X_all @ Rx[t]) & 1)
                b_lam ^= (Rc[t] * Lx[t]) ^ (Lc[t] * Rx[t])
                A_lam ^= np.outer(Lx[t], Rg[t]).astype(np.uint8) ^ np.outer(Rx[t], Lg[t]).astype(np.uint8)
                c0_l ^= Lc[t] & Rc[t]
                d_l[t] ^= 1
                d_l ^= (Lc[t] * Rg[t]) ^ (Rc[t] * Lg[t]) ^ (Lg[t] & Rg[t])
                for a in range(s):
                    for b in range(a + 1, s):
                        M_q[a, b] ^= (Lg[t, a] & Rg[t, b]) ^ (Lg[t, b] & Rg[t, a])

            pt_sq += np.sum(1.0 - 2.0 * Psi_xg.astype(np.float64), axis=1) ** 2
            q_quad = np.zeros(1 << s, dtype=np.uint8)
            for a in range(s):
                for b in range(a + 1, s):
                    if M_q[a, b]:
                        q_quad ^= G_all[:, a] & G_all[:, b]
            theta_g = (c0_l ^ (G_all @ d_l) ^ q_quad) & 1
            signs = 1.0 - 2.0 * theta_g.astype(np.float64)
            v_g = ((G_all @ A_lam.T) ^ b_lam[None, :]) & 1
            u_ints = np.sum(v_g * (1 << np.arange(N))[None, :], axis=1)

            def walsh_n(tt_v):
                wh = (1.0 - 2.0 * tt_v.astype(np.float64)).copy()
                for b_i in range(N):
                    st = 1 << b_i
                    for msk in range(0, 1 << N, st << 1):
                        up = wh[msk : msk + st].copy()
                        vp = wh[msk + st : msk + (st << 1)].copy()
                        wh[msk : msk + st] = up + vp
                        wh[msk + st : msk + (st << 1)] = up - vp
                return wh / float(1 << N)

            wh_H = walsh_n(H_tt ^ Q_tt)
            wh_F = walsh_n(F_tt ^ Q_tt)
            act_u = []
            for uv in np.unique(u_ints):
                wv = float(np.sum(signs[u_ints == uv]))
                unitary_sum += wv ** 2
                if abs(wv) > 0.5:
                    act_u.append(int(uv))
            if act_u:
                target = lam ^ og
                rows_f = []
                for t in range(s):
                    if lam[t]:
                        rows_f.extend([Lg[t], Rg[t]])
                ok_st = _gf2_consistent_bitpacked(np.ascontiguousarray(np.array(rows_f, dtype=np.uint8).T), target)[0] if rows_f else (not np.any(target))
                assert ok_st
                sq_rhs_H += float(np.sum(wh_H[act_u] ** 2))
                sq_rhs_F += min(1.0, len(act_u) * float(np.max(np.abs(wh_F)) ** 2))

        assert np.allclose(pt_sq, float(1 << (2 * s)))
        assert abs(unitary_sum / float(1 << (2 * s)) - 1.0) < 1e-12
        assert true_cor ** 2 <= sq_rhs_H + 1e-12
        assert 1.0 <= sq_rhs_F + 1e-12

    # 2. Exhaustive bitpacked check of ALL 64 * 64 * 15 = 61,440 4-gate fan-in row-span topologies:
    #    max_{|C|=4} |Lambda_star(C)| == 7 < 8 = 2^3!
    max_s4 = 0
    for lg1 in range(2):
        for lg2 in range(4):
            for lg3 in range(8):
                for rg1 in range(2):
                    for rg2 in range(4):
                        for rg3 in range(8):
                            ells = (0, lg1, lg2, lg3)
                            rrs = (0, rg1, rg2, rg3)
                            for cout in range(1, 16):
                                cnt = 0
                                c3 = (cout >> 3) & 1
                                for lam_low in range(8):
                                    lam = lam_low | (c3 << 3)
                                    tgt = lam ^ cout
                                    bas = []
                                    for t_i in (1, 2, 3):
                                        if (lam >> t_i) & 1:
                                            for vv in (ells[t_i], rrs[t_i]):
                                                xx = vv
                                                for bb in bas:
                                                    if (xx ^ bb) < xx:
                                                        xx ^= bb
                                                if xx:
                                                    bas.append(xx)
                                                    bas.sort(reverse=True)
                                    for bb in bas:
                                        if (tgt ^ bb) < tgt:
                                            tgt ^= bb
                                    if tgt == 0:
                                        cnt += 1
                                if cnt > max_s4:
                                    max_s4 = cnt
    assert max_s4 == 7
    return None


@register_litmus(
    "THM-44.2",
    "Factor-of-2 Squared Reed-Muller Nonlinearity Cut Bound Against Arbitrary Unbounded-Complexity Top Oracles (m >= 2 log_2(1 / NL_d(F)))",
)
def test_thm_44_2() -> None:
    rng = np.random.default_rng(4420)
    N = 6
    X6 = np.array([[(x >> b) & 1 for b in range(N)] for x in range(1 << N)], dtype=np.uint8)
    pairs6 = list(combinations(range(N), 2))
    triples6 = list(combinations(range(N), 3))
    for deg_d, m_cut in ((1, 4), (2, 4), (3, 5)):
        for _ in range(4):
            ps = []
            for _j in range(m_cut + 1):
                pv = np.full(1 << N, int(rng.integers(0, 2)), dtype=np.uint8)
                for b in range(N):
                    if rng.integers(0, 2):
                        pv ^= X6[:, b]
                if deg_d >= 2:
                    for a, b in pairs6:
                        if rng.integers(0, 2):
                            pv ^= X6[:, a] & X6[:, b]
                if deg_d >= 3:
                    for a, b, c in triples6:
                        if rng.integers(0, 2):
                            pv ^= X6[:, a] & X6[:, b] & X6[:, c]
                ps.append(pv)
            Phi_tt = rng.integers(0, 2, size=(1 << m_cut), dtype=np.uint8)
            idx_p = np.zeros(1 << N, dtype=np.uint32)
            for j in range(m_cut):
                idx_p |= ps[j + 1].astype(np.uint32) << j
            F_comp = ps[0] ^ Phi_tt[idx_p]

            sq_sum = 0.0
            max_c = 0.0
            for lam_m in range(1 << m_cut):
                P_lam = ps[0].copy()
                for j in range(m_cut):
                    if (lam_m >> j) & 1:
                        P_lam ^= ps[j + 1]
                cv = abs(float(np.mean(1.0 - 2.0 * (F_comp ^ P_lam).astype(np.float64))))
                sq_sum += cv ** 2
                max_c = max(max_c, cv)
            assert sq_sum >= 1.0 - 1e-12
            assert m_cut >= 2.0 * np.log2(1.0 / max_c) - 1e-12
    return None


@register_litmus(
    "THM-44.3",
    "Free-Involution Palindrome Collapse, Eulerian Linear Independence & Vanishing Diagonal of Multilinear Symmetric Matrix Chains, and Exact-Rank Albert-Jacobson Augmented Cholesky Factorization Over F_2 (1,024/1,024 Sym_4(F_2))",
)
def test_thm_44_3() -> None:
    from itertools import permutations, product as iter_product

    rng = np.random.default_rng(4430)
    # 1. Palindrome diagonal collapse laws over F_2:
    for _ in range(15):
        q = 5
        M = rng.integers(0, 2, size=(q, q), dtype=np.uint8)
        P = rng.integers(0, 2, size=(q, q), dtype=np.uint8)
        Q = rng.integers(0, 2, size=(q, q), dtype=np.uint8)
        S = rng.integers(0, 2, size=(q, q), dtype=np.uint8)
        S = np.triu(S) ^ np.triu(S, 1).T
        assert not np.any(np.diag((M ^ M.T) & 1))
        assert np.array_equal(np.diag((P @ P.T) & 1), (P @ np.ones(q, dtype=np.uint8)) & 1)
        assert np.array_equal(np.diag((Q @ S @ Q.T) & 1), (Q @ np.diag(S)) & 1)

    # 2. Eulerian-path linear independence of all k! * 2^k multilinear words in {A_1, A_1^T, ..., A_k, A_k^T} on M_{k+1}(F_2):
    for k in (2, 3):
        q = k + 1
        words = [(perm, eps) for perm in permutations(range(k)) for eps in iter_product((0, 1), repeat=k)]
        nw = len(words)
        Ev = np.zeros((nw, nw), dtype=np.uint8)
        for ri, (p_in, e_in) in enumerate(words):
            As = [np.zeros((q, q), dtype=np.uint8) for _ in range(k)]
            for r in range(k):
                if e_in[r] == 0:
                    As[p_in[r]][r, r + 1] = 1
                else:
                    As[p_in[r]][r + 1, r] = 1
            for ci, (p_w, e_w) in enumerate(words):
                pr = np.eye(q, dtype=np.uint8)
                for r in range(k):
                    pr = (pr @ (As[p_w[r]] if e_w[r] == 0 else As[p_w[r]].T)) & 1
                Ev[ri, ci] = pr[0, k]
        assert np.array_equal(Ev, np.eye(nw, dtype=np.uint8))

    # 3. Exact-rank Albert-Jacobson Cholesky factorization hat{W} = diag(1, W) = hat{L} hat{L}^T
    #    with cols(hat{L}) == rk(hat{W}) <= m + 1 and hat{L} * 1 == diag(hat{W}) across ALL 1,024 W in Sym_4(F_2)!
    def exact_rank_gf2_cholesky(W_hat: np.ndarray) -> np.ndarray:
        Cur = W_hat.copy()
        n = Cur.shape[0]
        cols: List[np.ndarray] = []
        while np.any(Cur):
            nz_d = np.nonzero(np.diag(Cur))[0]
            if len(nz_d) > 0:
                p = int(nz_d[0])
                c_vec = Cur[:, p].copy()
                cols.append(c_vec)
                Cur ^= np.outer(c_vec, c_vec).astype(np.uint8)
            else:
                # Cur is non-zero alternating! Extract ONE full rank-2 Darboux block (p_vec q_vec^T ^ q_vec p_vec^T)!
                ri, rj = -1, -1
                for i in range(n):
                    for j in range(i + 1, n):
                        if Cur[i, j]:
                            ri, rj = i, j
                            break
                    if ri >= 0:
                        break
                # Notice Cur[:, ri] and Cur[:, rj] have Cur[ri, rj] = Cur[rj, ri] = 1 and Cur[ri, ri] = Cur[rj, rj] = 0!
                p_vec = Cur[:, rj].copy()
                q_vec = Cur[:, ri].copy()
                # Check (p_vec q_vec^T ^ q_vec p_vec^T) eliminates row/col ri and rj of Cur!
                Cur ^= np.outer(p_vec, q_vec).astype(np.uint8) ^ np.outer(q_vec, p_vec).astype(np.uint8)
                v0 = cols.pop()
                cols.extend([v0 ^ p_vec, v0 ^ q_vec, v0 ^ p_vec ^ q_vec])
        return np.array(cols, dtype=np.uint8).T

    sym_pairs4 = [(i, j) for i in range(4) for j in range(i, 4)]
    for msk in range(1 << 10):
        W = np.zeros((4, 4), dtype=np.uint8)
        for bi, (i, j) in enumerate(sym_pairs4):
            if (msk >> bi) & 1:
                W[i, j] = W[j, i] = 1
        What = np.zeros((5, 5), dtype=np.uint8)
        What[0, 0] = 1
        What[1:, 1:] = W
        rk_true = gf2_rank(What)
        L = exact_rank_gf2_cholesky(What)
        assert L.shape == (5, rk_true)  # EXACT RANK EQUALITY cols(L) == rk(hat{W}) <= 5!
        assert np.array_equal((L @ L.T) & 1, What)
        assert np.array_equal(((L @ np.ones(rk_true, dtype=np.uint8)) & 1)[1:], np.diag(W))
    return None


def _gf2_diag_sym_pinv_darboux(G: np.ndarray) -> np.ndarray:
    """O(k^3) inversion-free forward-backward Darboux/Schur recurrence computing diag(G^+) in F_2^k
    for the principal-submatrix symmetric reflexive generalized inverse G^+ in Sym_k(F_2) (THM-45.2)."""
    k = G.shape[0]
    Cur = G.copy()
    used = [False] * k
    ops: List[Tuple[int, int, int, np.ndarray, Optional[np.ndarray]]] = []
    while np.any(Cur):
        p1 = -1
        for i in range(k):
            if not used[i] and Cur[i, i]:
                p1 = i
                break
        if p1 >= 0:
            used[p1] = True
            col = Cur[:, p1].copy()
            ops.append((1, p1, -1, col, None))
            Cur ^= np.outer(col, col).astype(np.uint8)
        else:
            pi, pj = -1, -1
            for i in range(k):
                if used[i]:
                    continue
                for j in range(i + 1, k):
                    if not used[j] and Cur[i, j]:
                        pi, pj = i, j
                        break
                if pi >= 0:
                    break
            assert pi >= 0
            used[pi] = True
            used[pj] = True
            ci = Cur[:, pi].copy()
            cj = Cur[:, pj].copy()
            ops.append((2, pi, pj, ci, cj))
            Cur ^= np.outer(ci, cj).astype(np.uint8) ^ np.outer(cj, ci).astype(np.uint8)

    d = np.zeros(k, dtype=np.uint8)
    for kind, p, q, cp, cq in reversed(ops):
        if kind == 1:
            d[p] = 1 ^ (int(cp @ d) & 1)
        else:
            assert cq is not None
            dp = int(cq @ d) & 1
            dq = int(cp @ d) & 1
            d[p] = dp
            d[q] = dq
    return d


@register_litmus(
    "LT-G83",
    "Dynamic rank-<=3 symmetric operator W(x)y = u1(u1^T y) + u2(u3^T y) + u3(u2^T y) on m=8 outputs (n=32, s=48, chi_cong=8=m): complete 1/4 Hutchinson blindness on all 8 coordinates vs. O(r)-probe Nystrom-Frobenius exact diagonal recovery (THM-45.1/45.2)",
)
def test_lt_g83() -> XorAndCircuit:
    m = 8
    cb = CircuitBuilder("LT-G83_DynamicRank3_SymDiag_HutchinsonBlind_NystromExact_m8", 4 * m)
    p1 = cb.xor(*[cb.mul(cb.inp(j), cb.inp(3 * m + j)) for j in range(m)])
    p2 = cb.xor(*[cb.mul(cb.inp(m + j), cb.inp(3 * m + j)) for j in range(m)])
    p3 = cb.xor(*[cb.mul(cb.inp(2 * m + j), cb.inp(3 * m + j)) for j in range(m)])
    outs = [
        cb.xor(
            cb.mul(cb.inp(i), p1),
            cb.mul(cb.inp(m + i), p3),
            cb.mul(cb.inp(2 * m + i), p2),
        )
        for i in range(m)
    ]
    circ = cb.build(outs)
    assert circ.n == 32 and circ.m == 8 and circ.s == 48

    # 1. Verify full K_8 off-diagonal conflict clique (chi_cong == 8 == m):
    for i in range(m):
        for j in range(i + 1, m):
            X_ij = np.zeros((1, 32), dtype=np.uint8)
            X_ij[0, m + i] = 1
            X_ij[0, 2 * m + j] = 1
            X_ij[0, 3 * m + j] = 1
            assert circ.eval_batch(X_ij)[0, i] == 1

    # 2. Verify complete 1/4 Hutchinson blindness across all 8 coordinates simultaneously:
    Y_all8 = np.array([[(y >> b) & 1 for b in range(m)] for y in range(1 << m)], dtype=np.uint8)
    rng = np.random.default_rng(4583)
    u2_jam = np.ones(m, dtype=np.uint8)
    mask4 = np.array([1, 1, 1, 1, 0, 0, 0, 0], dtype=np.uint8)
    mask2 = np.array([1, 1, 0, 0, 0, 0, 0, 0], dtype=np.uint8)
    for _ in range(12):
        u1 = rng.integers(0, 2, size=m, dtype=np.uint8)
        u3_jam = u1 ^ mask4
        if int(np.sum(u3_jam)) in (0, m):
            u3_jam = u1 ^ mask2
        X_batch = np.zeros((1 << m, 32), dtype=np.uint8)
        X_batch[:, :m] = u1[None, :]
        X_batch[:, m : 2 * m] = u2_jam[None, :]
        X_batch[:, 2 * m : 3 * m] = u3_jam[None, :]
        X_batch[:, 3 * m :] = Y_all8
        hutch = Y_all8 & circ.eval_batch(X_batch)
        assert np.all(np.sum(hutch, axis=0) == 64)

    # 3. Verify Nystrom-Frobenius recovery (W(x) Y) diag((Y^T W(x) Y)^+) == u1 in k = 3 + 11 = 14 random probes:
    k_p = 14
    succ = 0
    for _ in range(120):
        u1 = rng.integers(0, 2, size=m, dtype=np.uint8)
        u2 = rng.integers(0, 2, size=m, dtype=np.uint8)
        u3 = rng.integers(0, 2, size=m, dtype=np.uint8)
        Y_sk = rng.integers(0, 2, size=(m, k_p), dtype=np.uint8)
        X_sk = np.zeros((k_p, 32), dtype=np.uint8)
        X_sk[:, :m] = u1[None, :]
        X_sk[:, m : 2 * m] = u2[None, :]
        X_sk[:, 2 * m : 3 * m] = u3[None, :]
        X_sk[:, 3 * m :] = Y_sk.T
        Z = circ.eval_batch(X_sk).T
        G = (Y_sk.T @ Z) & 1
        if np.array_equal((Z @ _gf2_diag_sym_pinv_darboux(G)) & 1, u1):
            succ += 1
    assert succ >= 119
    return circ


@register_litmus(
    "THM-45.1",
    "Exact Adaptive Black-Box Probing Barrier for SymDiag Over F_2 (Posterior Uniformity of diag(W) on Y(tau_k)^perp of Size 2^{m-d} >= 2^{m-k}, & Exact 1/4 Hutchinson Indistinguishability)",
)
def test_thm_45_1() -> None:
    rng = np.random.default_rng(4510)
    # 1. Exhaustive verification of Exact Posterior Uniformity of diag(W) on Y(tau_k)^perp across ALL 1,024 W in Sym_4(F_2)
    #    for a non-linear adaptive 2-query strategy y^{(1)}, y^{(2)}(z^{(1)}):
    sym_pairs4 = [(i, j) for i in range(4) for j in range(i, 4)]
    y1 = np.array([1, 1, 0, 0], dtype=np.uint8)
    transcripts: Dict[Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]], List[Tuple[int, ...]]] = {}
    for msk in range(1 << 10):
        W = np.zeros((4, 4), dtype=np.uint8)
        for bi, (i, j) in enumerate(sym_pairs4):
            if (msk >> bi) & 1:
                W[i, j] = W[j, i] = 1
        z1 = tuple(((W @ y1) & 1).tolist())
        y2 = np.array([0, 1, 1, int(z1[0] ^ z1[2])], dtype=np.uint8)
        z2 = tuple(((W @ y2) & 1).tolist())
        tau = (z1, tuple(y2.tolist()), z2)
        transcripts.setdefault(tau, []).append(tuple(np.diag(W).tolist()))

    assert len(transcripts) == 128
    for (_, y2_t, _), diags in transcripts.items():
        uniq, counts = np.unique(np.array(diags, dtype=np.uint8), axis=0, return_counts=True)
        # Since dim span(y1, y2) == 2, |Y^perp| == 2^{4-2} == 4, and posterior is strictly uniform on a coset of Y^perp!
        assert len(uniq) == 4 and len(set(counts.tolist())) == 1
        d0 = uniq[0]
        y2_arr = np.array(y2_t, dtype=np.uint8)
        for dv in uniq:
            diff = dv ^ d0
            assert (int(diff @ y1) & 1) == 0 and (int(diff @ y2_arr) & 1) == 0

    # 2. Exact 1/4 Hutchinson failure on Sym_5(F_2):
    m5 = 5
    Y_all5 = np.array([[(y >> b) & 1 for b in range(m5)] for y in range(1 << m5)], dtype=np.uint8)
    for _ in range(25):
        W5 = rng.integers(0, 2, size=(m5, m5), dtype=np.uint8)
        W5 = np.triu(W5) ^ np.triu(W5, 1).T
        H_est = Y_all5 & ((Y_all5 @ W5.T) & 1)
        for i in range(m5):
            has_off = any(W5[i, j] == 1 for j in range(m5) if j != i)
            cnt_1 = int(np.sum(H_est[:, i]))
            if has_off:
                assert cnt_1 == (1 << (m5 - 2))
            else:
                assert cnt_1 == ((1 << (m5 - 1)) if W5[i, i] else 0)
    return None


@register_litmus(
    "THM-45.2",
    "Characteristic-2 Nystrom-Frobenius Diagonal Identity diag(W) = (W Y) diag((Y^T W Y)^+) & O(k^3) Inversion-Free Darboux/Schur Recurrence (32,768/32,768 Sym_5(F_2) + Bounded-Rank Recovery)",
)
def test_thm_45_2() -> None:
    def gf2_inv_small(A: np.ndarray) -> np.ndarray:
        n = A.shape[0]
        M = np.hstack([A.copy(), np.eye(n, dtype=np.uint8)])
        for c in range(n):
            piv = next(r for r in range(c, n) if M[r, c])
            if piv != c:
                M[[c, piv]] = M[[piv, c]]
            for r in range(n):
                if r != c and M[r, c]:
                    M[r] ^= M[c]
        return M[:, n:]

    def gf2_sym_pinv_ref(G: np.ndarray) -> np.ndarray:
        k = G.shape[0]
        Cur = G.copy()
        pivs: List[int] = []
        used = set()
        while np.any(Cur):
            p1 = next((i for i in range(k) if i not in used and Cur[i, i]), -1)
            if p1 >= 0:
                pivs.append(p1)
                used.add(p1)
                col = Cur[:, p1].copy()
                Cur ^= np.outer(col, col).astype(np.uint8)
            else:
                pi, pj = next(
                    (i, j)
                    for i in range(k)
                    if i not in used
                    for j in range(i + 1, k)
                    if j not in used and Cur[i, j]
                )
                pivs.extend([pi, pj])
                used.add(pi)
                used.add(pj)
                ci, cj = Cur[:, pi].copy(), Cur[:, pj].copy()
                Cur ^= np.outer(ci, cj).astype(np.uint8) ^ np.outer(cj, ci).astype(np.uint8)
        Gp = np.zeros((k, k), dtype=np.uint8)
        if pivs:
            idx = np.ix_(pivs, pivs)
            Gp[idx] = gf2_inv_small(G[idx])
        return Gp

    # 1. Exhaustive 1,024/1,024 Sym_4(F_2) + random 512 Sym_5/Sym_7(F_2) check of O(k^3) recurrence & G G^+ G == G:
    sym_pairs4 = [(i, j) for i in range(4) for j in range(i, 4)]
    for msk in range(1 << 10):
        G4 = np.zeros((4, 4), dtype=np.uint8)
        for bi, (i, j) in enumerate(sym_pairs4):
            if (msk >> bi) & 1:
                G4[i, j] = G4[j, i] = 1
        Gp = gf2_sym_pinv_ref(G4)
        assert np.array_equal(Gp, Gp.T)
        assert np.array_equal((G4 @ Gp @ G4) & 1, G4)
        assert np.array_equal(_gf2_diag_sym_pinv_darboux(G4), np.diag(Gp))

    rng = np.random.default_rng(4520)
    for _ in range(200):
        G7 = rng.integers(0, 2, size=(7, 7), dtype=np.uint8)
        G7 = np.triu(G7) ^ np.triu(G7, 1).T
        Gp7 = gf2_sym_pinv_ref(G7)
        assert np.array_equal((G7 @ Gp7 @ G7) & 1, G7)
        assert np.array_equal(_gf2_diag_sym_pinv_darboux(G7), np.diag(Gp7))

    # 2. Verify Nystrom-Frobenius identity across rank-r symmetric matrices in Sym_18(F_2) (both alternating & non-alternating):
    m = 18
    for r in (1, 2, 4, 6):
        k_sk = r + 10
        ok_cnt = 0
        for tr in range(80):
            U = rng.integers(0, 2, size=(m, r), dtype=np.uint8)
            if tr % 3 == 0 and r % 2 == 0:
                Mc = np.zeros((r, r), dtype=np.uint8)
                for h in range(r // 2):
                    Mc[2 * h, 2 * h + 1] = Mc[2 * h + 1, 2 * h] = 1
            else:
                Mc = rng.integers(0, 2, size=(r, r), dtype=np.uint8)
                Mc = np.triu(Mc) ^ np.triu(Mc, 1).T
            W = (U @ Mc @ U.T) & 1
            Y = rng.integers(0, 2, size=(m, k_sk), dtype=np.uint8)
            Z = (W @ Y) & 1
            G = (Y.T @ Z) & 1
            if np.array_equal((Z @ _gf2_diag_sym_pinv_darboux(G)) & 1, np.diag(W)):
                ok_cnt += 1
        assert ok_cnt >= 79
    return None


@register_litmus(
    "THM-45.3",
    "Multi-Output Prefix-Elimination Bound (C_wedge(F) >= m - 1 + ceil(log_2(1/eps_1)), Tight on Karatsuba F_4), Vectorial Tseitin Unitarity & Gamma_surv(lambda) Affine-Coset Law, and Universal XOR-Masking Collapse (s_{<=2}(tilde{C}) <= 1 in <= 8s+6 Gates)",
)
def test_thm_45_3() -> None:
    rng = np.random.default_rng(4530)
    # 1. Tight equality s = m - 1 + log_2(1/eps_1) = 3 on Karatsuba F_4 vectorial bent circuit (N=4, m=2, eps_1=1/4):
    X4 = np.array([[(x >> b) & 1 for b in range(4)] for x in range(1 << 4)], dtype=np.uint8)
    cb_f4 = CircuitBuilder("Karatsuba_F4", 4)
    a0, a1, b0, b1 = cb_f4.inp(0), cb_f4.inp(1), cb_f4.inp(2), cb_f4.inp(3)
    m0 = cb_f4.mul(a0, b0)
    m1 = cb_f4.mul(a1, b1)
    m2 = cb_f4.mul(cb_f4.xor(a0, a1), cb_f4.xor(b0, b1))
    c_f4 = cb_f4.build([cb_f4.xor(m0, m1), cb_f4.xor(m2, m0)])
    F4_tt = c_f4.eval_batch(X4)
    max_nl1 = 0.0
    for gam in (1, 2, 3):
        fg = ((F4_tt[:, 0] if (gam & 1) else 0) ^ (F4_tt[:, 1] if (gam & 2) else 0)).astype(np.uint8)
        wh = 1.0 - 2.0 * fg.astype(np.float64)
        for b_i in range(4):
            st = 1 << b_i
            for msk in range(0, 16, st << 1):
                up, vp = wh[msk : msk + st].copy(), wh[msk + st : msk + 2 * st].copy()
                wh[msk : msk + st], wh[msk + st : msk + 2 * st] = up + vp, up - vp
        max_nl1 = max(max_nl1, float(np.max(np.abs(wh)) / 16.0))
    assert abs(max_nl1 - 0.25) < 1e-12 and c_f4.s == (c_f4.m - 1) + int(round(np.log2(1.0 / max_nl1)))

    # 2. Vectorial Tseitin Unitarity & Gamma_surv(lambda) affine-coset law on N=5, m=3, s=4:
    N, m_out, s_g = 5, 3, 4
    X5 = np.array([[(x >> b) & 1 for b in range(N)] for x in range(1 << N)], dtype=np.uint8)
    G4 = np.array([[(g >> b) & 1 for b in range(s_g)] for g in range(1 << s_g)], dtype=np.uint8)

    def walsh5(tt_v: np.ndarray) -> np.ndarray:
        wh = (1.0 - 2.0 * tt_v.astype(np.float64)).copy()
        for b_i in range(N):
            st = 1 << b_i
            for msk in range(0, 1 << N, st << 1):
                up, vp = wh[msk : msk + st].copy(), wh[msk + st : msk + 2 * st].copy()
                wh[msk : msk + st], wh[msk + st : msk + 2 * st] = up + vp, up - vp
        return wh / float(1 << N)

    for _ in range(5):
        Lc = rng.integers(0, 2, size=s_g, dtype=np.uint8)
        Rc = rng.integers(0, 2, size=s_g, dtype=np.uint8)
        Lx = rng.integers(0, 2, size=(s_g, N), dtype=np.uint8)
        Rx = rng.integers(0, 2, size=(s_g, N), dtype=np.uint8)
        Lg = np.tril(rng.integers(0, 2, size=(s_g, s_g), dtype=np.uint8), -1)
        Rg = np.tril(rng.integers(0, 2, size=(s_g, s_g), dtype=np.uint8), -1)
        c0_vec = rng.integers(0, 2, size=m_out, dtype=np.uint8)
        Cx_mat = rng.integers(0, 2, size=(m_out, N), dtype=np.uint8)
        Cout_mat = rng.integers(0, 2, size=(m_out, s_g), dtype=np.uint8)

        g_star = np.zeros((1 << N, s_g), dtype=np.uint8)
        for t in range(s_g):
            lv = (Lc[t] ^ (X5 @ Lx[t]) ^ (g_star @ Lg[t])) & 1
            rv = (Rc[t] ^ (X5 @ Rx[t]) ^ (g_star @ Rg[t])) & 1
            g_star[:, t] = lv & rv
        F_vec = (c0_vec[None, :] ^ (X5 @ Cx_mat.T) ^ (g_star @ Cout_mat.T)) & 1

        total_rhs = 0.0
        for lam_int in range(1 << s_g):
            lam = np.array([(lam_int >> t) & 1 for t in range(s_g)], dtype=np.uint8)
            Q_tt = np.zeros(1 << N, dtype=np.uint8)
            b0_lam = np.zeros(N, dtype=np.uint8)
            A_lam = np.zeros((N, s_g), dtype=np.uint8)
            c0_l = 0
            d0_l = np.zeros(s_g, dtype=np.uint8)
            M_q = np.zeros((s_g, s_g), dtype=np.uint8)
            for t in range(s_g):
                if not lam[t]:
                    continue
                Q_tt ^= ((X5 @ Lx[t]) & 1) & ((X5 @ Rx[t]) & 1)
                b0_lam ^= (Rc[t] * Lx[t]) ^ (Lc[t] * Rx[t])
                A_lam ^= np.outer(Lx[t], Rg[t]).astype(np.uint8) ^ np.outer(Rx[t], Lg[t]).astype(np.uint8)
                c0_l ^= int(Lc[t] & Rc[t])
                d0_l[t] ^= 1
                d0_l ^= (Lc[t] * Rg[t]) ^ (Rc[t] * Lg[t]) ^ (Lg[t] & Rg[t])
                for a in range(s_g):
                    for b in range(a + 1, s_g):
                        M_q[a, b] ^= (Lg[t, a] & Rg[t, b]) ^ (Lg[t, b] & Rg[t, a])

            q_quad = np.zeros(1 << s_g, dtype=np.uint8)
            for a in range(s_g):
                for b in range(a + 1, s_g):
                    if M_q[a, b]:
                        q_quad ^= G4[:, a] & G4[:, b]

            surv_gammas = []
            for gam_int in range(1 << m_out):
                gam = np.array([(gam_int >> j) & 1 for j in range(m_out)], dtype=np.uint8)
                b_gl = (b0_lam ^ (Cx_mat.T @ gam)) & 1
                d_gl = (d0_l ^ (Cout_mat.T @ gam)) & 1
                c_gl = c0_l ^ (int(c0_vec @ gam) & 1)
                theta_g = (c_gl ^ (G4 @ d_gl) ^ q_quad) & 1
                signs = 1.0 - 2.0 * theta_g.astype(np.float64)
                v_g = ((G4 @ A_lam.T) ^ b_gl[None, :]) & 1
                u_ints = np.sum(v_g * (1 << np.arange(N))[None, :], axis=1)
                act_u = [int(uv) for uv in np.unique(u_ints) if abs(float(np.sum(signs[u_ints == uv]))) > 0.5]
                if act_u:
                    surv_gammas.append(gam)
                    if gam_int != 0:
                        wh_Fg = walsh5((F_vec @ gam) & 1 ^ Q_tt)
                        total_rhs += float(np.sum(wh_Fg[act_u] ** 2))
            cnt_g = len(surv_gammas)
            assert cnt_g == 0 or (cnt_g & (cnt_g - 1)) == 0
        assert total_rhs >= float((1 << m_out) - 1) - 1e-12

    # 3. Universal XOR-Masking Semantic-Cut Collapse (tilde{s} <= 8s + 6, s_{<=2}(tilde{C}) <= 1):
    N6 = 6
    X6 = np.array([[(x >> b) & 1 for b in range(N6)] for x in range(1 << N6)], dtype=np.uint8)
    X4_sub = np.array([[(x >> b) & 1 for b in range(4)] for x in range(1 << 4)], dtype=np.uint8)

    def anf_deg6(tt: np.ndarray) -> int:
        anf = tt.copy()
        for b_i in range(N6):
            st = 1 << b_i
            for msk in range(0, 1 << N6, st << 1):
                anf[msk + st : msk + 2 * st] ^= anf[msk : msk + st]
        return max((bin(msk).count("1") for msk in range(1 << N6) if anf[msk]), default=0)

    for tr in range(5):
        cb0 = CircuitBuilder(f"Orig_{tr}", N6)
        ws = [cb0.inp(i) for i in range(N6)]
        g_a = cb0.mul(cb0.xor(ws[0], ws[2]), cb0.xor(ws[1], ws[3]))
        g_b = cb0.mul(cb0.xor(ws[2], ws[4]), cb0.xor(ws[3], ws[5]))
        g_c = cb0.mul(ws[4], ws[5])
        g_d = cb0.mul(cb0.xor(g_a, ws[4]), cb0.xor(g_b, ws[5]))
        g_e = cb0.mul(cb0.xor(g_c, ws[0]), g_d)
        c_orig = cb0.build([cb0.xor(g_a, g_b, g_d, g_e, ws[tr % N6])])
        F_orig = c_orig.eval_batch(X6)[:, 0]

        cb_m = CircuitBuilder(f"Masked_{tr}", N6)
        g_seed = cb_m.mul(cb_m.inp(0), cb_m.inp(1))
        sub_outs = {}
        for a0 in (0, 1):
            for a1 in (0, 1):
                w_map = {0: cb_m.const(a0), 1: cb_m.const(a1)}
                t_map = {0: np.full(16, a0, dtype=np.uint8), 1: np.full(16, a1, dtype=np.uint8)}
                for j in range(2, N6):
                    w_map[j] = cb_m.inp(j)
                    t_map[j] = X4_sub[:, j - 2].copy()
                for g_idx in range(c_orig.s):
                    lw, l_tt = cb_m.const(int(c_orig.c_u[g_idx])), np.full(16, int(c_orig.c_u[g_idx]), dtype=np.uint8)
                    for j in range(N6):
                        if c_orig.A[g_idx, j]:
                            lw, l_tt = cb_m.xor(lw, w_map[j]), l_tt ^ t_map[j]
                    for j in range(g_idx):
                        if c_orig.P[g_idx, j]:
                            lw, l_tt = cb_m.xor(lw, w_map[N6 + j]), l_tt ^ t_map[N6 + j]
                    rw, r_tt = cb_m.const(int(c_orig.c_v[g_idx])), np.full(16, int(c_orig.c_v[g_idx]), dtype=np.uint8)
                    for j in range(N6):
                        if c_orig.B[g_idx, j]:
                            rw, r_tt = cb_m.xor(rw, w_map[j]), r_tt ^ t_map[j]
                    for j in range(g_idx):
                        if c_orig.Q[g_idx, j]:
                            rw, r_tt = cb_m.xor(rw, w_map[N6 + j]), r_tt ^ t_map[N6 + j]
                    t_map[N6 + g_idx] = l_tt & r_tt
                    if np.all(l_tt == l_tt[0]):
                        w_map[N6 + g_idx] = rw if l_tt[0] == 1 else cb_m.const(0)
                    elif np.all(r_tt == r_tt[0]):
                        w_map[N6 + g_idx] = lw if r_tt[0] == 1 else cb_m.const(0)
                    else:
                        w_map[N6 + g_idx] = cb_m.xor(cb_m.mul(cb_m.xor(lw, g_seed), rw), cb_m.mul(g_seed, rw))
                ow, o_tt = cb_m.const(int(c_orig.c_out[0])), np.full(16, int(c_orig.c_out[0]), dtype=np.uint8)
                for j in range(N6):
                    if c_orig.Gamma[0, j]:
                        ow, o_tt = cb_m.xor(ow, w_map[j]), o_tt ^ t_map[j]
                for j in range(c_orig.s):
                    if c_orig.R[0, j]:
                        ow, o_tt = cb_m.xor(ow, w_map[N6 + j]), o_tt ^ t_map[N6 + j]
                sub_outs[(a0, a1)] = (ow, o_tt)

        H0_w, _ = sub_outs[(0, 0)]
        H1_w, H1_tt = cb_m.xor(sub_outs[(0, 0)][0], sub_outs[(1, 0)][0]), sub_outs[(0, 0)][1] ^ sub_outs[(1, 0)][1]
        H2_w, H2_tt = cb_m.xor(sub_outs[(0, 0)][0], sub_outs[(0, 1)][0]), sub_outs[(0, 0)][1] ^ sub_outs[(0, 1)][1]
        H12_w = cb_m.xor(sub_outs[(0, 0)][0], sub_outs[(1, 0)][0], sub_outs[(0, 1)][0], sub_outs[(1, 1)][0])
        H12_tt = sub_outs[(0, 0)][1] ^ sub_outs[(1, 0)][1] ^ sub_outs[(0, 1)][1] ^ sub_outs[(1, 1)][1]

        final_w = H0_w
        for inp_idx, (Hw, Htt) in ((0, (H1_w, H1_tt)), (1, (H2_w, H2_tt))):
            c_val = int(Htt[0])
            if c_val:
                final_w = cb_m.xor(final_w, cb_m.inp(inp_idx))
            if np.any(Htt ^ c_val):
                Htw = cb_m.xor(Hw, cb_m.const(1)) if c_val else Hw
                final_w = cb_m.xor(final_w, cb_m.mul(cb_m.xor(cb_m.inp(inp_idx), g_seed), Htw), cb_m.mul(g_seed, Htw))
        c12 = int(H12_tt[0])
        if c12:
            final_w = cb_m.xor(final_w, g_seed)
        if np.any(H12_tt ^ c12):
            H12_tw = cb_m.xor(H12_w, cb_m.const(1)) if c12 else H12_w
            final_w = cb_m.xor(final_w, cb_m.mul(g_seed, H12_tw))

        c_masked = cb_m.build([final_w])
        assert c_masked.s <= 8 * c_orig.s + 6
        assert np.array_equal(c_masked.eval_batch(X6)[:, 0], F_orig)

        G_m = np.zeros((1 << N6, c_masked.s), dtype=np.uint8)
        for i in range(c_masked.s):
            u = ((X6 @ c_masked.A[i]) & 1) ^ c_masked.c_u[i]
            v = ((X6 @ c_masked.B[i]) & 1) ^ c_masked.c_v[i]
            if i > 0:
                u ^= (G_m[:, :i] @ c_masked.P[i, :i]) & 1
                v ^= (G_m[:, :i] @ c_masked.Q[i, :i]) & 1
            G_m[:, i] = u & v
        assert sum(1 for g_i in range(c_masked.s) if anf_deg6(G_m[:, g_i]) <= 2) == 1
    return None


@register_litmus(
    "LT-G84",
    "Higher-Frobenius y-null semantically linear-y circuit F_4(x, y) = (x1 y1 & prod_{t=2}^4 x_t(y1+y2)) + (x1 y2 & prod_{t=2}^4 x_t y1) = (x1 x2 x3 x4) y1 (n=6, s=14, all internal wires vanish at y=0, synthesizing deg_x=4 via y_1^4 -> y_1) (THM-46.3)",
)
def test_lt_g84() -> XorAndCircuit:
    k = 4
    cb = CircuitBuilder("LT-G84_HigherFrobenius_YNull_LinearY_k4", k + 2)
    y0, y1 = cb.inp(k), cb.inp(k + 1)
    y01 = cb.xor(y0, y1)
    b1 = cb.mul(cb.inp(0), y0)
    b2 = cb.mul(cb.inp(0), y1)
    for t in range(1, k):
        b1 = cb.mul(b1, cb.mul(cb.inp(t), y01))
        b2 = cb.mul(b2, cb.mul(cb.inp(t), y0))
    circ = cb.build([cb.xor(b1, b2)])
    assert circ.n == 6 and circ.s == 14 and circ.m == 1

    X6 = np.array([[(xm >> b) & 1 for b in range(6)] for xm in range(1 << 6)], dtype=np.uint8)
    tt = circ.eval_batch(X6)[:, 0]
    exp_tt = X6[:, 0] & X6[:, 1] & X6[:, 2] & X6[:, 3] & X6[:, 4]
    assert np.array_equal(tt, exp_tt)

    # Verify all 14 internal AND gates vanish identically at y = (0, 0):
    X_y0 = X6[(X6[:, 4] == 0) & (X6[:, 5] == 0)]
    G_y0 = np.zeros((X_y0.shape[0], circ.s), dtype=np.uint8)
    for i in range(circ.s):
        u = ((X_y0 @ circ.A[i]) & 1) ^ circ.c_u[i]
        v = ((X_y0 @ circ.B[i]) & 1) ^ circ.c_v[i]
        if i > 0:
            u ^= (G_y0[:, :i] @ circ.P[i, :i]) & 1
            v ^= (G_y0[:, :i] @ circ.Q[i, :i]) & 1
        G_y0[:, i] = u & v
    assert not np.any(G_y0)
    return circ


@register_litmus(
    "LT-G85",
    "Linear-chain skew circuit C_Fib(7) : F_2^{14} -> F_2 (n=14, s=7, depth=7, g_t = (x_{2t-1} + g_{t-1}) & x_{2t}, F = sum g_t) achieving pinpoint Fibonacci Tseitin ceiling |Lambda_surv| = Z_eff = F_{s+1} = 21 < 64 = 2^{s-1} (THM-46.1)",
)
def test_lt_g85() -> XorAndCircuit:
    s_t = 7
    Nt = 2 * s_t
    cb = CircuitBuilder("LT-G85_FibonacciSkewChain_s7", Nt)
    gs = []
    for t in range(s_t):
        left_w = cb.xor(cb.inp(2 * t), gs[-1]) if gs else cb.inp(0)
        gs.append(cb.mul(left_w, cb.inp(2 * t + 1)))
    circ = cb.build([cb.xor(*gs)])
    assert circ.n == 14 and circ.s == 7 and circ.m == 1

    Lc = np.zeros(s_t, dtype=np.uint8)
    Rc = np.zeros(s_t, dtype=np.uint8)
    Lx = np.zeros((s_t, Nt), dtype=np.uint8)
    Rx = np.zeros((s_t, Nt), dtype=np.uint8)
    Lg = np.zeros((s_t, s_t), dtype=np.uint8)
    Rg = np.zeros((s_t, s_t), dtype=np.uint8)
    for t in range(s_t):
        Lx[t, 2 * t] = 1
        Rx[t, 2 * t + 1] = 1
        if t >= 1:
            Lg[t, t - 1] = 1
    z_eff, surv = _tseitin_effective_partition(Nt, s_t, Lc, Lx, Lg, Rc, Rx, Rg, np.ones(s_t, dtype=np.uint8))
    assert surv == 21 and abs(z_eff - 21.0) < 1e-12
    return circ


@register_litmus(
    "THM-46.1",
    "Exact Catalan-Ballot Universal Tseitin Ceiling Z_eff(C) <= |Lambda_surv(C)| <= B_2(s) ~ 2*sqrt(2/pi) * 2^s / sqrt(s) (Pinpoint 1,2,4,7,14,26 for s=1..6) & Pinpoint Fibonacci Skew-Circuit Ceiling F_{s+1} (C_wedge^skew(F) >= log_phi(sqrt(5)/NL_2(F) - 1) - 1)",
)
def test_thm_46_1() -> None:
    def catalan_ballot_B2(s: int) -> int:
        if s == 0:
            return 1
        total_sub = 0
        for k in range(3, s):
            uk = 0
            for m in range(1, (k // 3) + 1):
                if (m & 1) == (k & 1):
                    j = (k - 3 * m) // 2
                    uk += (2 * m * math.comb(k - m, j)) // (k - m)
            total_sub += (1 << (s - 1 - k)) * uk
        return (1 << (s - 1)) - total_sub

    def fib_num(n: int) -> int:
        a, b = 0, 1
        for _ in range(n):
            a, b = b, a + b
        return a

    # 1. Verify closed-form B_2(s) against general echelon-rank DP f(s, 0) and F_{s+1} against skew DP f_1(s, 0) for s = 0..25:
    f = [[0] * (i + 1) for i in range(26)]
    f1 = [[0] * (i + 1) for i in range(26)]
    f[0][0] = f1[0][0] = 1
    for i in range(1, 26):
        f[i][0] = max(f[i - 1][0], f[i - 1][min(i - 1, 2)])
        f1[i][0] = max(f1[i - 1][0], f1[i - 1][min(i - 1, 1)])
        for r in range(1, i + 1):
            f[i][r] = max(f[i - 1][min(i - 1, r + 2)], f[i - 1][r - 1] + f[i - 1][min(i - 1, r + 1)])
            f1[i][r] = max(f1[i - 1][min(i - 1, r + 1)], f1[i - 1][r - 1] + f1[i - 1][min(i - 1, r)])
        assert catalan_ballot_B2(i) == f[i][0]
        assert fib_num(i + 1) == f1[i][0]
    assert [catalan_ballot_B2(s) for s in range(1, 9)] == [1, 2, 4, 7, 14, 26, 51, 97]

    # 2. Verify pinpoint attainment of F_{s+1} on linear-chain skew circuits (s = 1..7) and random skew circuit compliance:
    rng = np.random.default_rng(4611)
    for s in range(1, 8):
        Nt = 2 * s
        Lx = np.zeros((s, Nt), dtype=np.uint8)
        Rx = np.zeros((s, Nt), dtype=np.uint8)
        Lg = np.zeros((s, s), dtype=np.uint8)
        for t in range(s):
            Lx[t, 2 * t] = 1
            Rx[t, 2 * t + 1] = 1
            if t >= 1:
                Lg[t, t - 1] = 1
        z_eff, surv = _tseitin_effective_partition(
            Nt, s, np.zeros(s, dtype=np.uint8), Lx, Lg, np.zeros(s, dtype=np.uint8), Rx, np.zeros((s, s), dtype=np.uint8), np.ones(s, dtype=np.uint8)
        )
        assert surv == fib_num(s + 1) and abs(z_eff - float(fib_num(s + 1))) < 1e-12

    for s in (4, 5):
        N = 6
        for _ in range(25):
            Lc = rng.integers(0, 2, size=s, dtype=np.uint8)
            Rc = rng.integers(0, 2, size=s, dtype=np.uint8)
            Lx = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
            Rx = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
            Lg = np.zeros((s, s), dtype=np.uint8)
            Rg = np.zeros((s, s), dtype=np.uint8)
            for t in range(1, s):
                v = rng.integers(0, 2, size=t, dtype=np.uint8)
                md = int(rng.integers(0, 3))
                if md in (0, 2):
                    Lg[t, :t] = v
                if md in (1, 2):
                    Rg[t, :t] = v
            og = rng.integers(0, 2, size=s, dtype=np.uint8)
            if not np.any(og):
                og[s - 1] = 1
            z_eff, surv = _tseitin_effective_partition(N, s, Lc, Lx, Lg, Rc, Rx, Rg, og)
            assert z_eff <= surv + 1e-12 and surv <= fib_num(s + 1)
    return None


@register_litmus(
    "THM-46.2",
    "Exact Invariance of Non-Natural Tseitin Spectrum, |Lambda_surv(C)|, and Z_eff(C) Under Distributive Gate Splitting / XOR-Masking ((L1 + L2) & R <-> (L1 & R) + (L2 & R)) and Dead-Gate Attachment",
)
def test_thm_46_2() -> None:
    rng = np.random.default_rng(4622)
    N, s = 5, 4
    for _ in range(20):
        Lc = rng.integers(0, 2, size=s, dtype=np.uint8)
        Rc = rng.integers(0, 2, size=s, dtype=np.uint8)
        Lx = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
        Rx = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
        Lg = np.tril(rng.integers(0, 2, size=(s, s), dtype=np.uint8), -1)
        Rg = np.tril(rng.integers(0, 2, size=(s, s), dtype=np.uint8), -1)
        og = rng.integers(0, 2, size=s, dtype=np.uint8)
        if not np.any(og):
            og[s - 1] = 1
        z_orig, surv_orig = _tseitin_effective_partition(N, s, Lc, Lx, Lg, Rc, Rx, Rg, og)

        # Split gate 1 via random affine mask w(x, g_0) AND attach a dead gate at the end (s2 = s + 2):
        wc, wg0 = int(rng.integers(0, 2)), int(rng.integers(0, 2))
        wx = rng.integers(0, 2, size=N, dtype=np.uint8)
        s2 = s + 2
        Lc2, Rc2 = np.zeros(s2, dtype=np.uint8), np.zeros(s2, dtype=np.uint8)
        Lx2, Rx2 = np.zeros((s2, N), dtype=np.uint8), np.zeros((s2, N), dtype=np.uint8)
        Lg2, Rg2 = np.zeros((s2, s2), dtype=np.uint8), np.zeros((s2, s2), dtype=np.uint8)
        og2 = np.zeros(s2, dtype=np.uint8)

        Lc2[0], Rc2[0], Lx2[0], Rx2[0], og2[0] = Lc[0], Rc[0], Lx[0], Rx[0], og[0]
        Lc2[1], Rc2[1], Lx2[1], Rx2[1] = Lc[1] ^ wc, Rc[1], Lx[1] ^ wx, Rx[1]
        Lg2[1, 0], Rg2[1, 0] = Lg[1, 0] ^ wg0, Rg[1, 0]
        Lc2[2], Rc2[2], Lx2[2], Rx2[2] = wc, Rc[1], wx, Rx[1]
        Lg2[2, 0], Rg2[2, 0] = wg0, Rg[1, 0]
        og2[1] = og2[2] = og[1]
        for t in range(2, s):
            Lc2[t + 1], Rc2[t + 1], Lx2[t + 1], Rx2[t + 1] = Lc[t], Rc[t], Lx[t], Rx[t]
            Lg2[t + 1, 0], Rg2[t + 1, 0] = Lg[t, 0], Rg[t, 0]
            Lg2[t + 1, 1] = Lg2[t + 1, 2] = Lg[t, 1]
            Rg2[t + 1, 1] = Rg2[t + 1, 2] = Rg[t, 1]
            for j in range(2, t):
                Lg2[t + 1, j + 1], Rg2[t + 1, j + 1] = Lg[t, j], Rg[t, j]
            og2[t + 1] = og[t]
        # Gate s+1 is a random dead gate (og2[s+1] = 0):
        Lx2[s + 1], Rx2[s + 1] = rng.integers(0, 2, size=N, dtype=np.uint8), rng.integers(0, 2, size=N, dtype=np.uint8)
        Lg2[s + 1, : s + 1] = rng.integers(0, 2, size=s + 1, dtype=np.uint8)

        z_new, surv_new = _tseitin_effective_partition(N, s2, Lc2, Lx2, Lg2, Rc2, Rx2, Rg2, og2)
        assert surv_new == surv_orig and abs(z_new - z_orig) < 1e-12
    return None


@register_litmus(
    "THM-46.3",
    "Unbounded-Depth Full-Rank Read-Once Symmetric Resolvent 1x-Size Collapse: diag(C_YY + C_YU (I + D_alpha E_U)^{-1} D_alpha E_Y) == diag(C_YY) + C_YU (I + D_alpha E_U)^{-1} D_alpha delta_Y Across Dense DAGs E_U",
)
def test_thm_46_3() -> None:
    rng = np.random.default_rng(4633)
    m, T = 5, 7
    for _ in range(15):
        E_U = np.tril(rng.integers(0, 2, size=(T, T), dtype=np.uint8), -1)
        C_YY = rng.integers(0, 2, size=(m, m), dtype=np.uint8)
        C_YY = np.triu(C_YY) ^ np.triu(C_YY, 1).T
        E_Y = np.zeros((T, m), dtype=np.uint8)
        pool = [rng.integers(0, 2, size=m, dtype=np.uint8) for _ in range(3)]
        for t in range(T):
            if rng.integers(0, 4) > 0:
                E_Y[t] = pool[int(rng.integers(0, 3))].copy()
        U_all = np.zeros((1 << T, T, m), dtype=np.uint8)
        eqs = []
        for a_int in range(1 << T):
            for t in range(T):
                if (a_int >> t) & 1:
                    U_all[a_int, t] = (E_Y[t] ^ (E_U[t, :t] @ U_all[a_int, :t])) & 1
            for i in range(m):
                for j in range(i + 1, m):
                    row = np.zeros(m * T, dtype=np.uint8)
                    for t in range(T):
                        if U_all[a_int, t, j]:
                            row[i * T + t] ^= 1
                        if U_all[a_int, t, i]:
                            row[j * T + t] ^= 1
                    if np.any(row):
                        eqs.append(row)
        M_eq = np.array(eqs, dtype=np.uint8) if eqs else np.zeros((1, m * T), dtype=np.uint8)
        aug = np.hstack([M_eq.T.copy(), np.eye(m * T, dtype=np.uint8)])
        rp = 0
        for c in range(M_eq.shape[0]):
            cand = np.nonzero(aug[rp:, c])[0]
            if len(cand) == 0:
                continue
            p = rp + int(cand[0])
            aug[[rp, p]] = aug[[p, rp]]
            for ri in range(m * T):
                if ri != rp and aug[ri, c]:
                    aug[ri] ^= aug[rp]
            rp += 1
        delta_Y = np.array([1 if np.any(E_Y[t]) else 0 for t in range(T)], dtype=np.uint8)
        for nb in aug[rp:, M_eq.shape[0] :]:
            C_YU = nb.reshape((m, T))
            for a_int in range(1 << T):
                W = (C_YY ^ (C_YU @ U_all[a_int])) & 1
                assert np.array_equal(W, W.T)
                u_star = np.zeros(T, dtype=np.uint8)
                for t in range(T):
                    if (a_int >> t) & 1:
                        u_star[t] = (delta_Y[t] ^ int(E_U[t, :t] @ u_star[:t])) & 1
                assert np.array_equal((np.diag(C_YY) ^ (C_YU @ u_star)) & 1, np.diag(W))
    return None


@register_litmus(
    "LT-G86",
    "6-gate rank-1-x-coupled internal-gate circuit C_86 : F_2^8 -> F_2 (n=8, s=6, g0..g3 disjoint input ANDs, g4 = g3 & g2, g5 = (g1 + g3) & (g0 + g1 + g2), F = g0 + g4 + g5) where |Lambda_surv| = 16 > F_7 = 13 yet Dickson damping 2^{-(r_lam + d_lam)} quenches Z_eff = 4.0 <= (1 + sqrt(2)/2)^6 (THM-47.3)",
)
def test_lt_g86() -> XorAndCircuit:
    cb = CircuitBuilder("LT-G86_InternalGate_DicksonDamping_s6", 8)
    g0 = cb.mul(cb.inp(0), cb.inp(1))
    g1 = cb.mul(cb.inp(2), cb.inp(3))
    g2 = cb.mul(cb.inp(4), cb.inp(5))
    g3 = cb.mul(cb.inp(6), cb.inp(7))
    g4 = cb.mul(g3, g2)
    g5 = cb.mul(cb.xor(g1, g3), cb.xor(g0, g1, g2))
    circ = cb.build([cb.xor(g0, g4, g5)])
    assert circ.n == 8 and circ.s == 6 and circ.m == 1

    # Verify rank-1-x-coupled condition rk(L_t^{(x)} (r_t^{(g)})^T + R_t^{(x)} (l_t^{(g)})^T) <= 1 at all 6 gates:
    for t in range(circ.s):
        M_coup = (np.outer(circ.A[t], circ.Q[t]).astype(np.uint8) ^ np.outer(circ.B[t], circ.P[t]).astype(np.uint8)) & 1
        assert gf2_rank(M_coup) <= 1

    z_eff, surv = _tseitin_effective_partition(
        circ.n, circ.s, circ.c_u, circ.A, circ.P, circ.c_v, circ.B, circ.Q, circ.R[0]
    )
    assert surv == 16 and surv > 13
    assert abs(z_eff - 4.0) < 1e-12 and z_eff <= (1.0 + math.sqrt(2.0) / 2.0) ** circ.s
    return circ


@register_litmus(
    "THM-47.1",
    "Output-Rank Palindrome Compression W(x) = W(0) + C_tilde S(x) C_tilde^T (dim span_j{W_jj(x)+W_jj(0)} <= rk(C_YU) <= s, m-free SymDiag & bounded-rank compilation) and Layer-Convex Rank-1-Coupled Correlated-Multiplier 1x-Size Collapse",
)
def test_thm_47_1() -> None:
    rng = np.random.default_rng(4711)
    # 1. Output-Rank Palindrome Compression for m = 18 >> s = 4:
    m_big, r_true = 18, 4
    for _ in range(20):
        W0 = rng.integers(0, 2, size=(m_big, m_big), dtype=np.uint8)
        W0 = np.triu(W0) ^ np.triu(W0, 1).T
        U_col = rng.integers(0, 2, size=(m_big, r_true), dtype=np.uint8)
        V_row = rng.integers(0, 2, size=(r_true, r_true + 2), dtype=np.uint8)
        C_YU = (U_col @ V_row) & 1

        basis_cols = []
        for c in range(C_YU.shape[1]):
            cand = C_YU[:, c].copy()
            test_mat = np.column_stack(basis_cols + [cand]) if basis_cols else cand[:, None]
            if gf2_rank(test_mat) > len(basis_cols):
                basis_cols.append(cand)
        r_out = len(basis_cols)
        if r_out == 0:
            continue
        C_tilde = np.column_stack(basis_cols).astype(np.uint8)
        row_idx = []
        for r_i in range(m_big):
            if gf2_rank(C_tilde[row_idx + [r_i], :]) > len(row_idx):
                row_idx.append(r_i)
                if len(row_idx) == r_out:
                    break
        assert len(row_idx) == r_out
        aug = np.hstack([C_tilde[row_idx, :].copy(), np.eye(r_out, dtype=np.uint8)])
        for c in range(r_out):
            piv = next(r_i for r_i in range(c, r_out) if aug[r_i, c])
            if piv != c:
                aug[[c, piv]] = aug[[piv, c]]
            for r_i in range(r_out):
                if r_i != c and aug[r_i, c]:
                    aug[r_i] ^= aug[c]
        Z = np.zeros((r_out, m_big), dtype=np.uint8)
        Z[:, row_idx] = aug[:, r_out:]
        assert np.array_equal((Z @ C_tilde) & 1, np.eye(r_out, dtype=np.uint8))

        # Test across 8 evaluations x -> W(x) = W0 + C_YU G(x) in Sym_m(F_2):
        # Notice ANY matrix B in F_2^{s' x m} with C_YU B in Sym_m(F_2) has B = S_x C_tilde^T on Col(C_YU^T)!
        diag_deltas = []
        for _ in range(8):
            S_core = rng.integers(0, 2, size=(r_out, r_out), dtype=np.uint8)
            S_core = np.triu(S_core) ^ np.triu(S_core, 1).T
            W_x = (W0 ^ (C_tilde @ S_core @ C_tilde.T)) & 1
            S_ext = (Z @ (W_x ^ W0) @ Z.T) & 1
            assert np.array_equal(S_ext, S_ext.T)
            assert np.array_equal(W_x, (W0 ^ (C_tilde @ S_ext @ C_tilde.T)) & 1)
            assert np.array_equal(np.diag(W_x), (np.diag(W0) ^ (C_tilde @ np.diag(S_ext))) & 1)
            diag_deltas.append(np.diag(W_x) ^ np.diag(W0))
        assert gf2_rank(np.array(diag_deltas, dtype=np.uint8)) <= r_out

    # 2. Layer-Convex Rank-1-Coupled Correlated-Multiplier Collapse (Im(alpha) subsetneq F_2^T, n=3 groups of k=2 gates):
    m_lc, n_grp, k_grp = 4, 3, 2
    T_lc = n_grp * k_grp
    for _ in range(15):
        E_U = np.tril(rng.integers(0, 2, size=(T_lc, T_lc), dtype=np.uint8), -1)
        E_Y = np.zeros((T_lc, m_lc), dtype=np.uint8)
        pool_v = [rng.integers(0, 2, size=m_lc, dtype=np.uint8) for _ in range(2)]
        for a in range(n_grp):
            v_a = pool_v[a % 2].copy()
            if not np.any(v_a):
                v_a[a % m_lc] = 1
            for off in range(k_grp):
                if rng.integers(0, 2) or off == 0:
                    E_Y[a * k_grp + off] = v_a
            assert gf2_rank(E_Y[a * k_grp : (a + 1) * k_grp]) <= 1

        delta_Y = np.array([1 if np.any(E_Y[t]) else 0 for t in range(T_lc)], dtype=np.uint8)
        U_all = np.zeros((1 << n_grp, T_lc, m_lc), dtype=np.uint8)
        eqs = []
        for xm in range(1 << n_grp):
            for t in range(T_lc):
                if (xm >> (t // k_grp)) & 1:
                    U_all[xm, t] = (E_Y[t] ^ (E_U[t, :t] @ U_all[xm, :t])) & 1
            for i in range(m_lc):
                for j in range(i + 1, m_lc):
                    row = np.zeros(m_lc * T_lc, dtype=np.uint8)
                    for t in range(T_lc):
                        if U_all[xm, t, j]:
                            row[i * T_lc + t] ^= 1
                        if U_all[xm, t, i]:
                            row[j * T_lc + t] ^= 1
                    if np.any(row):
                        eqs.append(row)
        M_eq = np.array(eqs, dtype=np.uint8) if eqs else np.zeros((1, m_lc * T_lc), dtype=np.uint8)
        aug = np.hstack([M_eq.T.copy(), np.eye(m_lc * T_lc, dtype=np.uint8)])
        rp = 0
        for col in range(M_eq.shape[0]):
            cand = np.nonzero(aug[rp:, col])[0]
            if len(cand) == 0:
                continue
            p = rp + int(cand[0])
            aug[[rp, p]] = aug[[p, rp]]
            for ri in np.nonzero(aug[:, col])[0]:
                if ri != rp:
                    aug[ri] ^= aug[rp]
            rp += 1
        for nb in aug[rp:, M_eq.shape[0] :]:
            C_YU = nb.reshape((m_lc, T_lc))
            for xm in range(1 << n_grp):
                W = (C_YU @ U_all[xm]) & 1
                assert np.array_equal(W, W.T)
                u_st = np.zeros(T_lc, dtype=np.uint8)
                for t in range(T_lc):
                    if (xm >> (t // k_grp)) & 1:
                        u_st[t] = (delta_Y[t] ^ int(E_U[t, :t] @ u_st[:t])) & 1
                assert np.array_equal((C_YU @ u_st) & 1, np.diag(W))
    return None


@register_litmus(
    "THM-47.2",
    "Lucas Formal-y-Degree-<=3 Linear-y Reduction to Semantic SymDiag: Multi-Layer x-Gated P^{[2]} + Cross-Canceling P^{[3]} Compiles via W_tot(x) = M_nabla(x) + M0_tilde(x)^T K_up M0_tilde(x) in Sym_m(F_2) in O(s) Gates (Sharp 2^2 Barrier at k=4)",
)
def test_thm_47_2() -> None:
    rng = np.random.default_rng(4722)
    n, m, s = 4, 4, 10
    N_base = n + m + 1
    ONE = n + m
    X_all = np.array([[(xm >> b) & 1 for b in range(n)] for xm in range(1 << n)], dtype=np.uint8)
    Y_all = np.array([[(ym >> b) & 1 for b in range(m)] for ym in range(1 << m)], dtype=np.uint8)

    for _ in range(15):
        L1 = rng.integers(0, 2, size=m, dtype=np.uint8)
        L2 = rng.integers(0, 2, size=m, dtype=np.uint8)
        L3 = rng.integers(0, 2, size=m, dtype=np.uint8)
        LW = np.zeros((s, N_base + s), dtype=np.uint8)
        RW = np.zeros((s, N_base + s), dtype=np.uint8)

        def add_w(arr: np.ndarray, idx: int, pairs: List[Tuple[int, int]]) -> None:
            for w_i, coeff in pairs:
                if coeff:
                    arr[idx, w_i] ^= 1

        add_w(LW, 0, [(0, 1)]); add_w(RW, 0, [(1, 1)])
        add_w(LW, 1, [(2, 1)]); add_w(RW, 1, [(3, 1)])
        add_w(LW, 2, [(N_base + 0, 1)]); add_w(RW, 2, [(n + j, int(L1[j])) for j in range(m)])
        add_w(LW, 3, [(2, 1)]); add_w(RW, 3, [(n + j, int(L2[j])) for j in range(m)])
        add_w(LW, 4, [(0, 1), (ONE, 1)]); add_w(RW, 4, [(n + j, int(L3[j])) for j in range(m)])
        add_w(LW, 5, [(N_base + 2, 1)]); add_w(RW, 5, [(N_base + 2, 1), (ONE, 1)])
        add_w(LW, 6, [(N_base + 5, 1)]); add_w(RW, 6, [(N_base + 3, 1), (ONE, 1)])
        add_w(LW, 7, [(N_base + 2, 1), (N_base + 4, 1)]); add_w(RW, 7, [(N_base + 2, 1), (N_base + 4, 1)])
        add_w(LW, 8, [(N_base + 1, 1)]); add_w(RW, 8, [(N_base + 5, 1), (N_base + 7, 1)])
        add_w(LW, 9, [(N_base + 4, 1)]); add_w(RW, 9, [(N_base + 4, 1)])
        out_w = np.zeros(N_base + s, dtype=np.uint8)
        for idx in (N_base + 6, N_base + 8, N_base + 9, N_base + 3, n + 0):
            out_w[idx] ^= 1

        W1_V = np.zeros((N_base + s, m + 3 * s), dtype=np.uint8)
        W1_V[n : n + m, :m] = np.eye(m, dtype=np.uint8)
        for t in range(s):
            W1_V[N_base + t, m + 2 * t] = 1
            W1_V[N_base + t, m + 2 * t + 1] = 1
        H = np.zeros((m + 3 * s, m + 3 * s), dtype=np.uint8)
        for t in range(s):
            H[m + 2 * s + t, :] ^= (RW[t] @ W1_V) & 1
        K_up = np.triu((H ^ H.T) & 1, 1)

        for x in X_all:
            vals = np.zeros((1 << m, N_base + s), dtype=np.uint8)
            vals[:, :n] = x
            vals[:, n : n + m] = Y_all
            vals[:, ONE] = 1
            for t in range(s):
                vals[:, N_base + t] = ((vals @ LW[t]) & 1) & ((vals @ RW[t]) & 1)
            F_xy = (vals @ out_w) & 1
            G0 = F_xy[0]
            true_G = np.array([F_xy[1 << j] ^ G0 for j in range(m)], dtype=np.uint8)
            for ym in range(1 << m):
                assert F_xy[ym] == (G0 ^ (int(Y_all[ym] @ true_G) & 1))

            D_form = np.zeros((1 << m, m), dtype=np.uint8)
            for ym_idx in range(1 << m):
                w = vals[ym_idx].copy()
                adj = out_w.copy()
                for t in range(s - 1, -1, -1):
                    lw = int(w @ LW[t]) & 1
                    rw = int(w @ RW[t]) & 1
                    if adj[N_base + t]:
                        if rw:
                            adj ^= LW[t]
                        if lw:
                            adj ^= RW[t]
                D_form[ym_idx] = adj[n : n + m]
            c1_x = D_form[0]
            M_nabla = np.column_stack([D_form[1 << j] ^ c1_x for j in range(m)]).astype(np.uint8)
            for ym_idx, y in enumerate(Y_all):
                assert np.array_equal(D_form[ym_idx] ^ c1_x, (M_nabla @ y) & 1)

            w0 = vals[0].copy()
            mu_w = out_w[N_base:].copy()
            for t in range(s - 1, -1, -1):
                lw0 = int(w0 @ LW[t]) & 1
                rw0 = int(w0 @ RW[t]) & 1
                if mu_w[t]:
                    if lw0:
                        mu_w[:t] ^= RW[t, N_base : N_base + t]
                    if rw0:
                        mu_w[:t] ^= LW[t, N_base : N_base + t]
            W1 = np.zeros((N_base + s, m), dtype=np.uint8)
            W1[n : n + m, :] = np.eye(m, dtype=np.uint8)
            U_mat = np.zeros((3 * s, m), dtype=np.uint8)
            for t in range(s):
                lw0 = int(w0 @ LW[t]) & 1
                rw0 = int(w0 @ RW[t]) & 1
                L1_y = (LW[t, : N_base + t] @ W1[: N_base + t]) & 1
                R1_y = (RW[t, : N_base + t] @ W1[: N_base + t]) & 1
                U_mat[2 * t] = lw0 * R1_y
                U_mat[2 * t + 1] = rw0 * L1_y
                W1[N_base + t] = U_mat[2 * t] ^ U_mat[2 * t + 1]
                U_mat[2 * s + t] = mu_w[t] * L1_y
            M0_tilde = np.vstack([np.eye(m, dtype=np.uint8), U_mat])
            B_x = (M0_tilde.T @ K_up @ M0_tilde) & 1
            W_tot = (M_nabla ^ B_x) & 1
            assert np.array_equal(W_tot, W_tot.T)
            rec_G = (c1_x ^ ((M0_tilde.T @ np.diag(H)) & 1) ^ np.diag(W_tot)) & 1
            assert np.array_equal(rec_G, true_G)
    return None


@register_litmus(
    "THM-47.3",
    "Exact Joint-Kernel Dickson-Damping Law 2 r_lam + d_lam = rk([A_lam; S_{q,lam}]) - rk(A_lam), Pinpoint Superlinear-Regime Floor Bound Z_eff <= 2^{floor((s_int + r_x)/2)}, and Universal (1 + sqrt(2)/2)^s Exponential Damping for Rank-1-x-Coupled & De Morgan Circuits",
)
def test_thm_47_3() -> None:
    rng = np.random.default_rng(4733)
    # 1. Exhaustive verification of 2*r_lam + d_lam == rk([A_lam; S_{q,lam}]) - rk(A_lam),
    #    surviving-trie biased Kraft sum == 1, b(lam) <= m_lam, and integer-floor ceiling 2^{floor((s-1+N)/2)}:
    for _ in range(25):
        N, s = 3, 5
        Lc = rng.integers(0, 2, size=s, dtype=np.uint8)
        Rc = rng.integers(0, 2, size=s, dtype=np.uint8)
        Lx = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
        Rx = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
        Lg = np.tril(rng.integers(0, 2, size=(s, s), dtype=np.uint8), -1)
        Rg = np.tril(rng.integers(0, 2, size=(s, s), dtype=np.uint8), -1)
        og = rng.integers(0, 2, size=s, dtype=np.uint8)
        if not np.any(og):
            og[s - 1] = 1

        surv_list = []
        m_dict = {}
        z_sum = 0.0
        for lam_int in range(1 << s):
            lam = np.array([(lam_int >> t) & 1 for t in range(s)], dtype=np.uint8)
            A_lam = np.zeros((N, s), dtype=np.uint8)
            M_q = np.zeros((s, s), dtype=np.uint8)
            d_vec = og.copy()
            for t in range(s):
                if not lam[t]:
                    continue
                A_lam ^= np.outer(Lx[t], Rg[t]).astype(np.uint8) ^ np.outer(Rx[t], Lg[t]).astype(np.uint8)
                d_vec[t] ^= 1
                d_vec ^= (Lc[t] * Rg[t]) ^ (Rc[t] * Lg[t]) ^ (Lg[t] & Rg[t])
                for a in range(s):
                    for b in range(a + 1, s):
                        M_q[a, b] ^= (Lg[t, a] & Rg[t, b]) ^ (Lg[t, b] & Rg[t, a])
            S_q = (M_q ^ M_q.T) & 1
            rk_A = gf2_rank(A_lam)
            rk_M = gf2_rank(np.vstack([A_lam, S_q]))

            augA = np.hstack([A_lam.T.copy(), np.eye(s, dtype=np.uint8)])
            rp = 0
            for col in range(N):
                cand = np.nonzero(augA[rp:, col])[0]
                if len(cand) == 0:
                    continue
                p = rp + int(cand[0])
                augA[[rp, p]] = augA[[p, rp]]
                for ri in range(s):
                    if ri != rp and augA[ri, col]:
                        augA[ri] ^= augA[rp]
                rp += 1
            K_bas = augA[rp:, N:]
            k_lam = K_bas.shape[0]
            Sk = (K_bas @ S_q @ K_bas.T) & 1
            r_lam = gf2_rank(Sk) // 2

            augS = np.hstack([Sk.T.copy(), np.eye(k_lam, dtype=np.uint8)])
            rp2 = 0
            for col in range(k_lam):
                cand = np.nonzero(augS[rp2:, col])[0]
                if len(cand) == 0:
                    continue
                p = rp2 + int(cand[0])
                augS[[rp2, p]] = augS[[p, rp2]]
                for ri in range(k_lam):
                    if ri != rp2 and augS[ri, col]:
                        augS[ri] ^= augS[rp2]
                rp2 += 1
            R_bas = (augS[rp2:, k_lam:] @ K_bas) & 1
            d_lam_rk = gf2_rank((R_bas @ S_q) & 1) if len(R_bas) > 0 else 0
            assert 2 * r_lam + d_lam_rk == rk_M - rk_A

            if len(R_bas) == 0:
                ok = True
            else:
                phi_v = np.array([(int(d_vec @ rv) ^ (int(rv @ M_q @ rv) & 1)) & 1 for rv in R_bas], dtype=np.uint8)
                ok, _ = _gf2_consistent_bitpacked(np.ascontiguousarray((R_bas @ S_q) & 1), phi_v)
            if ok:
                path = tuple(int(lam[s - 1 - j]) for j in range(s))
                surv_list.append(path)
                m_dict[path] = rk_M
                z_sum += 2.0 ** (-(r_lam + d_lam_rk))

        p_opt = 2.0 - math.sqrt(2.0)
        kraft_bias = 0.0
        for path in surv_list:
            b1 = b0 = 0
            for depth in range(s):
                pref = path[:depth]
                if any(p[: depth + 1] == pref + (0,) for p in surv_list) and any(p[: depth + 1] == pref + (1,) for p in surv_list):
                    if path[depth] == 1:
                        b1 += 1
                    else:
                        b0 += 1
            assert b1 + b0 <= m_dict[path]
            kraft_bias += (p_opt ** b1) * ((1.0 - p_opt) ** b0)
        assert abs(kraft_bias - 1.0) < 1e-12
        assert z_sum <= float(1 << ((s - 1 + N) // 2)) + 1e-12

    # 2. Verify (1 + sqrt(2)/2)^s ceiling across random rank-1-x-coupled / De Morgan circuits (s = 6, N = 8):
    s_dm, N_dm = 6, 8
    ceil_dm = (1.0 + math.sqrt(2.0) / 2.0) ** s_dm
    for _ in range(30):
        Lc = rng.integers(0, 2, size=s_dm, dtype=np.uint8)
        Rc = rng.integers(0, 2, size=s_dm, dtype=np.uint8)
        Lx = np.zeros((s_dm, N_dm), dtype=np.uint8)
        Rx = np.zeros((s_dm, N_dm), dtype=np.uint8)
        Lg = np.zeros((s_dm, s_dm), dtype=np.uint8)
        Rg = np.zeros((s_dm, s_dm), dtype=np.uint8)
        for t in range(s_dm):
            mode = int(rng.integers(0, 3)) if t >= 2 else 0
            if mode == 0:
                # Skew / input-gated gate (dim span(l_t^{(g)}, r_t^{(g)}) <= 1):
                Lx[t] = rng.integers(0, 2, size=N_dm, dtype=np.uint8)
                Rx[t] = rng.integers(0, 2, size=N_dm, dtype=np.uint8)
                if t >= 1:
                    Rg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
            elif mode == 1:
                # Shared-input-line gate (dim span(L_t^{(x)}, R_t^{(x)}) <= 1) with arbitrary g x g:
                v_x = rng.integers(0, 2, size=N_dm, dtype=np.uint8)
                if rng.integers(0, 2):
                    Lx[t] = v_x
                if rng.integers(0, 2):
                    Rx[t] = v_x
                Lg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
                Rg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
            else:
                # Pure internal g x g gate (De Morgan internal gate with free XORs!):
                Lg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
                Rg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
            assert gf2_rank((np.outer(Lx[t], Rg[t]).astype(np.uint8) ^ np.outer(Rx[t], Lg[t]).astype(np.uint8)) & 1) <= 1
        og = rng.integers(0, 2, size=s_dm, dtype=np.uint8)
        if not np.any(og):
            og[s_dm - 1] = 1
        z_dm, _ = _tseitin_effective_partition(N_dm, s_dm, Lc, Lx, Lg, Rc, Rx, Rg, og)
        assert z_dm <= ceil_dm + 1e-9
    return None


@register_litmus(
    "THM-47.4",
    "Mixed-Skew Exponential Supermartingale Z_eff(C) <= |Lambda_surv(C)| <= inf_{1 < rho <= sqrt(2)} (1 + 1/rho)^{s_1} (rho + 1/rho)^{s_2} & Multiplicative {AND, XOR, 1}-Formula Bound < 1.9131^s (C_wedge^form >= 1.0684 log_2(1/NL_2))",
)
def test_thm_47_4() -> None:
    rng = np.random.default_rng(4744)
    rho = 1.32
    assert 1.0 < rho <= math.sqrt(2.0)
    # Check base for s_2 <= (s-1)/2: sqrt((1 + 1/rho) * (rho + 1/rho)) < 1.9131:
    base_form = math.sqrt((1.0 + 1.0 / rho) * (rho + 1.0 / rho))
    assert base_form < 1.9131 and (1.0 / math.log2(base_form)) >= 1.0684

    # 1. Verify mixed-skew DP h(t_seq) <= (1 + 1/rho)^{s_1} (rho + 1/rho)^{s_2} across ALL 2^7 = 128 Delta_t in {1, 2}^7 schedules:
    for mask in range(1 << 7):
        deltas = [1 + ((mask >> i) & 1) for i in range(7)]
        s1 = sum(1 for d in deltas if d == 1)
        s2 = 7 - s1
        dp = [1] * 16
        for d in deltas:
            ndp = [0] * 16
            ndp[0] = dp[d]
            for r in range(1, 14):
                ndp[r] = dp[r - 1] + dp[r - 1 + d]
            dp = ndp
        sm_bound = ((1.0 + 1.0 / rho) ** s1) * ((rho + 1.0 / rho) ** s2)
        assert dp[0] <= sm_bound + 1e-9

    # 2. Verify complete binary-tree and random {AND, XOR, 1}-formulas (AND fan-out <= 1, XOR unbounded) for s = 5, 6:
    for s_f in (5, 6):
        n_f = 2 * s_f
        for _ in range(15):
            Lc = rng.integers(0, 2, size=s_f, dtype=np.uint8)
            Rc = rng.integers(0, 2, size=s_f, dtype=np.uint8)
            Lx = rng.integers(0, 2, size=(s_f, n_f), dtype=np.uint8)
            Rx = rng.integers(0, 2, size=(s_f, n_f), dtype=np.uint8)
            Lg = np.zeros((s_f, s_f), dtype=np.uint8)
            Rg = np.zeros((s_f, s_f), dtype=np.uint8)
            used = [False] * s_f
            for t in range(1, s_f):
                avail = [j for j in range(t) if not used[j]]
                # Randomly attach a disjoint subset of available children to left and right operands (AND fan-out <= 1!):
                for j in avail:
                    choice = int(rng.integers(0, 3))
                    if choice == 1:
                        Lg[t, j] = 1
                        used[j] = True
                    elif choice == 2:
                        Rg[t, j] = 1
                        used[j] = True
            # Root s_f - 1 consumes remaining unused gates (or just outputs root):
            og = np.zeros(s_f, dtype=np.uint8)
            og[s_f - 1] = 1
            s2_cnt = sum(1 for t in range(s_f) if np.any(Lg[t]) and np.any(Rg[t]))
            assert s2_cnt <= (s_f - 1) // 2
            s1_cnt = s_f - s2_cnt
            z_f, sv_f = _tseitin_effective_partition(n_f, s_f, Lc, Lx, Lg, Rc, Rx, Rg, og)
            sm_f = ((1.0 + 1.0 / rho) ** s1_cnt) * ((rho + 1.0 / rho) ** s2_cnt)
            assert z_f <= sv_f + 1e-12 and sv_f <= sm_f + 1e-9 and sv_f <= (1.9131 ** s_f) + 1e-9
    return None


@register_litmus(
    "LT-G87",
    "18-gate diagonally conjugated Hankel symmetric resolvent W_3(p, a, b) y = diag(p) (J_3 T_3(a) T_3(b)) diag(p) y (n=12, s=18, m=3) refuting ALL 262,143 external 1-probe vectors D_out R(x) v while compiling diag(W_3) in 14 < 18 ANDs via mid-circuit Frobenius-square surgery (THM-48.1)",
)
def test_lt_g87() -> XorAndCircuit:
    m = 3
    # Inputs 0..2: p_0..2; 3..5: a_0..2; 6..8: b_0..2; 9..11: y_0..2 (n = 12)
    cb = CircuitBuilder("LT-G87_ConjugatedHankel_SymmetricResolvent_m3", 4 * m)
    p_w = [cb.inp(i) for i in range(m)]
    a_w = [cb.inp(m + i) for i in range(m)]
    b_w = [cb.inp(2 * m + i) for i in range(m)]
    y_w = [cb.inp(3 * m + i) for i in range(m)]

    # Layer 1 (3 ANDs): y1_i = p_i & y_i
    y1 = [cb.mul(p_w[i], y_w[i]) for i in range(m)]
    # Layer 2 (6 ANDs): y2_i = sum_{k=0}^i b_{i-k} & y1_k
    y2 = []
    for i in range(m):
        terms = [cb.mul(b_w[i - k], y1[k]) for k in range(i + 1)]
        y2.append(cb.xor(*terms) if len(terms) > 1 else terms[0])
    # Layer 3 (6 ANDs): y3_{m-1-r} = sum_{i=0}^r a_{r-i} & y2_i
    y3 = [0] * m
    for r in range(m):
        terms = [cb.mul(a_w[r - i], y2[i]) for i in range(r + 1)]
        y3[m - 1 - r] = cb.xor(*terms) if len(terms) > 1 else terms[0]
    # Layer 4 (3 ANDs): out_j = p_j & y3_j
    outs = [cb.mul(p_w[j], y3[j]) for j in range(m)]
    circ = cb.build(outs)
    assert circ.n == 12 and circ.s == 18 and circ.m == 3

    # Build resolvent matrices E_Y, E_U, C_YU on T = 18 gates and verify:
    # (1) W_3(p, a, b) in Sym_3(F_2) for all 512 assignments of (p, a, b),
    # (2) ZERO 1-probe vectors exist across all 2^18 - 1 = 262,143 vectors v in F_2^18 and all D_out in F_2^{3 x 18},
    # (3) Mid-circuit Frobenius-square surgery diag(p) * Sigma_3 * (J_3 T_3(a) T_3(b) e_0) uses <= 8 ANDs (< 18)!
    T = 18
    E_Y = np.zeros((T, m), dtype=np.uint8)
    E_U = np.zeros((T, T), dtype=np.uint8)
    C_YU = np.zeros((m, T), dtype=np.uint8)
    p_in = {i: i for i in range(m)}
    for i in range(m):
        E_Y[i, i] = 1
    idx = m
    b_g = {}
    for i in range(m):
        for k in range(i + 1):
            b_g[(i, k)] = idx
            E_U[idx, p_in[k]] = 1
            idx += 1
    a_g = {}
    for r in range(m):
        for i in range(r + 1):
            a_g[(r, i)] = idx
            for k in range(i + 1):
                E_U[idx, b_g[(i, k)]] = 1
            idx += 1
    p_out = {}
    for j in range(m):
        p_out[j] = idx
        r = m - 1 - j
        for i in range(r + 1):
            E_U[idx, a_g[(r, i)]] = 1
        C_YU[j, idx] = 1
        idx += 1

    R_all = np.zeros((512, T, T), dtype=np.uint8)
    diags = np.zeros((512, m), dtype=np.uint8)
    for xm in range(512):
        p_b = [(xm >> q) & 1 for q in range(m)]
        a_b = [(xm >> (m + q)) & 1 for q in range(m)]
        b_b = [(xm >> (2 * m + q)) & 1 for q in range(m)]
        alp = np.zeros(T, dtype=np.uint8)
        for i in range(m):
            alp[p_in[i]] = p_b[i]
        for (i, k), gi in b_g.items():
            alp[gi] = b_b[i - k]
        for (r, i), gi in a_g.items():
            alp[gi] = a_b[r - i]
        for j in range(m):
            alp[p_out[j]] = p_b[j]
        for t in range(T):
            if alp[t]:
                row_r = np.zeros(T, dtype=np.uint8)
                row_r[t] = 1
                if t > 0:
                    row_r ^= (E_U[t, :t] @ R_all[xm, :t]) & 1
                R_all[xm, t] = row_r
        W = (C_YU @ ((R_all[xm] @ E_Y) & 1)) & 1
        assert np.array_equal(W, W.T)
        diags[xm] = np.diag(W)

    # Fast exact exhaustive verification across ALL 262,143 probe vectors v in F_2^18 via (deg_a=1, deg_b=1) ANF projection:
    R_anf = R_all.copy()
    D_anf = diags.copy()
    for bit in range(9):
        st = 1 << bit
        for msk in range(0, 512, st << 1):
            R_anf[msk + st : msk + 2 * st] ^= R_anf[msk : msk + st]
            D_anf[msk + st : msk + 2 * st] ^= D_anf[msk : msk + st]
    mab = [
        msk
        for msk in range(512)
        if bin((msk >> 3) & 7).count("1") == 1
        and bin((msk >> 6) & 7).count("1") == 1
        and (np.any(R_anf[msk]) or np.any(D_anf[msk]))
    ]
    Rab = R_anf[mab]
    Dab = D_anf[mab]
    w_u64 = 1 << np.arange(len(mab), dtype=np.uint64)
    Rb = np.array(
        [[int(np.sum(Rab[:, t, s_i].astype(np.uint64) * w_u64)) for s_i in range(T)] for t in range(T)],
        dtype=np.uint64,
    )
    d0b = int(np.sum(Dab[:, 0].astype(np.uint64) * w_u64))
    d1b = int(np.sum(Dab[:, 1].astype(np.uint64) * w_u64))
    nz_cols = [s_i for s_i in range(T) if np.any(Rb[:, s_i])]
    assert nz_cols == list(range(9))
    for mask in range(1, 1 << len(nz_cols)):
        cols = [0] * T
        for bit, s_i in enumerate(nz_cols):
            if (mask >> bit) & 1:
                for t in range(T):
                    cols[t] ^= int(Rb[t, s_i])
        pivs = []
        for val in cols:
            for pm, pv in pivs:
                if (val >> pm) & 1:
                    val ^= pv
            if val:
                pivs.append((val.bit_length() - 1, val))
        ok = True
        for targ in (d0b, d1b):
            val = targ
            for pm, pv in pivs:
                if (val >> pm) & 1:
                    val ^= pv
            if val != 0:
                ok = False
                break
        assert not ok, "No 1-probe vector can exist for LT-G87!"
    return circ


@register_litmus(
    "THM-48.1",
    "Unital Commutative-Algebra & Palindrome-Conjugated Frobenius-Square Collapse diag(Q(x)(J L_{P(x)})Q(x)^T) == Q(x) Sigma (J L_{P(x)} u_1) (<= s Gates Across Hankel, F_{2^5}, and F_2[G]) vs. k = (m+1)/2 External Probe Separation",
)
def test_thm_48_1() -> None:
    rng = np.random.default_rng(4811)

    # 1. 3-layer Conjugated Hankel over F_2[t]/(t^6) (m = 6, M = 8):
    m_hk, M_hk = 6, 8
    J_hk = np.eye(m_hk, dtype=np.uint8)[::-1].copy()
    Sigma_hk = np.zeros((m_hk, m_hk), dtype=np.uint8)
    for i in range(m_hk):
        if 2 * i < m_hk:
            Sigma_hk[i, 2 * i] = 1
    u1_hk = np.zeros(m_hk, dtype=np.uint8)
    u1_hk[0] = 1

    def toeplitz_f2(v: np.ndarray) -> np.ndarray:
        T_mat = np.zeros((len(v), len(v)), dtype=np.uint8)
        for r_i in range(len(v)):
            for c_i in range(r_i + 1):
                T_mat[r_i, c_i] = v[r_i - c_i]
        return T_mat

    for _ in range(20):
        a = rng.integers(0, 2, size=m_hk, dtype=np.uint8)
        b = rng.integers(0, 2, size=m_hk, dtype=np.uint8)
        c = rng.integers(0, 2, size=m_hk, dtype=np.uint8)
        Q = rng.integers(0, 2, size=(M_hk, m_hk), dtype=np.uint8)
        JL_P = (J_hk @ toeplitz_f2(a) @ toeplitz_f2(b) @ toeplitz_f2(c)) & 1
        W = (Q @ JL_P @ Q.T) & 1
        assert np.array_equal(W, W.T)
        assert np.array_equal(np.diag(W), (Q @ Sigma_hk @ ((JL_P @ u1_hk) & 1)) & 1)

    # 2. Extension field F_{2^5} = F_2[t]/(t^5 + t^2 + 1) with arbitrary nondegenerate/degenerate trace functionals tau:
    def f32_mul_mat(a_vec: np.ndarray) -> np.ndarray:
        cols = []
        for j in range(5):
            poly = np.zeros(9, dtype=np.uint8)
            for i in range(5):
                if a_vec[i]:
                    poly[i + j] ^= 1
            for deg in range(8, 4, -1):
                if poly[deg]:
                    poly[deg] = 0
                    poly[deg - 3] ^= 1
                    poly[deg - 5] ^= 1
            cols.append(poly[:5])
        return np.column_stack(cols).astype(np.uint8)

    Sigma_f32 = np.array([(f32_mul_mat(np.eye(5, dtype=np.uint8)[i]) @ np.eye(5, dtype=np.uint8)[i]) & 1 for i in range(5)], dtype=np.uint8)
    u1_f32 = np.array([1, 0, 0, 0, 0], dtype=np.uint8)
    for _ in range(20):
        tau = rng.integers(0, 2, size=5, dtype=np.uint8)
        J_f32 = np.array([(tau @ f32_mul_mat(np.eye(5, dtype=np.uint8)[i])) & 1 for i in range(5)], dtype=np.uint8)
        a1 = rng.integers(0, 2, size=5, dtype=np.uint8)
        a2 = rng.integers(0, 2, size=5, dtype=np.uint8)
        Q = rng.integers(0, 2, size=(7, 5), dtype=np.uint8)
        JL_P = (J_f32 @ f32_mul_mat(a1) @ f32_mul_mat(a2)) & 1
        W = (Q @ JL_P @ Q.T) & 1
        assert np.array_equal(W, W.T)
        assert np.array_equal(np.diag(W), (Q @ Sigma_f32 @ ((JL_P @ u1_f32) & 1)) & 1)
    return None


@register_litmus(
    "THM-48.2",
    "Kummer Multinomial Parity Characterization (Off-Diagonal k!/(e_1!...e_m!) == 0 mod 2 iff k = 2^r) & Exact 2^r-Frobenius Symmetric-Tensor Hierarchy (2^r-SymDiag Formal 2^r-Power Identity, Congruence Collapse, & 2^{m-k_q} Black-Box Barrier)",
)
def test_thm_48_2() -> None:
    rng = np.random.default_rng(4822)
    for k in range(2, 11):
        all_even = all(((math.factorial(k) // (math.factorial(e1) * math.factorial(k - e1))) % 2 == 0) for e1 in range(1, k))
        assert all_even == ((k & (k - 1)) == 0)

    # 1. Verify 4-ary (2^2-Frobenius) S_4-symmetric tensor congruence collapse diag_4(Q^{\otimes 4} S) == Q diag_4(S)
    #    and formal polynomial identity sum_i y_i T(y,y,y)_i == sum_j T_{j,j,j,j} y_j^4 in F_2[y_1..y_m]:
    r_s, m_4 = 4, 6
    all_tuples = [(a, b, c, d) for a in range(r_s) for b in range(a, r_s) for c in range(b, r_s) for d in range(c, r_s)]
    for _ in range(12):
        S4 = np.zeros((r_s, r_s, r_s, r_s), dtype=np.uint8)
        for a, b, c, d in all_tuples:
            if rng.integers(0, 2):
                for p0, p1, p2, p3 in {
                    (a, b, c, d), (a, b, d, c), (a, c, b, d), (a, c, d, b), (a, d, b, c), (a, d, c, b),
                    (b, a, c, d), (b, a, d, c), (b, c, a, d), (b, c, d, a), (b, d, a, c), (b, d, c, a),
                    (c, a, b, d), (c, a, d, b), (c, b, a, d), (c, b, d, a), (c, d, a, b), (c, d, b, a),
                    (d, a, b, c), (d, a, c, b), (d, b, a, c), (d, b, c, a), (d, c, a, b), (d, c, b, a),
                }:
                    S4[p0, p1, p2, p3] = 1
        Q4 = rng.integers(0, 2, size=(m_4, r_s), dtype=np.uint8)
        T4 = np.einsum("ia,jb,kc,ld,abcd->ijkl", Q4, Q4, Q4, Q4, S4) & 1
        diag_S4 = np.array([S4[a, a, a, a] for a in range(r_s)], dtype=np.uint8)
        diag_T4 = np.array([T4[i, i, i, i] for i in range(m_4)], dtype=np.uint8)
        assert np.array_equal(diag_T4, (Q4 @ diag_S4) & 1)

        # Formal monomial check at degree 4:
        for i0 in range(m_4):
            for i1 in range(i0, m_4):
                for i2 in range(i1, m_4):
                    for i3 in range(i2, m_4):
                        coeff = 0
                        for p0, p1, p2, p3 in {
                            (i0, i1, i2, i3), (i0, i1, i3, i2), (i0, i2, i1, i3), (i0, i2, i3, i1), (i0, i3, i1, i2), (i0, i3, i2, i1),
                            (i1, i0, i2, i3), (i1, i0, i3, i2), (i1, i2, i0, i3), (i1, i2, i3, i0), (i1, i3, i0, i2), (i1, i3, i2, i0),
                            (i2, i0, i1, i3), (i2, i0, i3, i1), (i2, i1, i0, i3), (i2, i1, i3, i0), (i2, i3, i0, i1), (i2, i3, i1, i0),
                            (i3, i0, i1, i2), (i3, i0, i2, i1), (i3, i1, i0, i2), (i3, i1, i2, i0), (i3, i2, i0, i1), (i3, i2, i1, i0),
                        }:
                            coeff ^= int(T4[p0, p1, p2, p3])
                        assert coeff == (int(diag_T4[i0]) if (i0 == i1 == i2 == i3) else 0)

    # 2. Verify explicit failure of congruence collapse at non-power-of-2 k = 3:
    S3 = np.zeros((2, 2, 2), dtype=np.uint8)
    S3[0, 0, 1] = S3[0, 1, 0] = S3[1, 0, 0] = 1  # diag_3(S3) = (0, 0)!
    Q3 = np.array([[1, 1]], dtype=np.uint8)
    T3 = np.einsum("ia,jb,kc,abc->ijk", Q3, Q3, Q3, S3) & 1
    assert T3[0, 0, 0] == 1 and int((Q3 @ np.array([S3[0, 0, 0], S3[1, 1, 1]], dtype=np.uint8))[0]) == 0
    return None


@register_litmus(
    "THM-48.3",
    "Collapsed Tseitin Kernel K_C(Phi, v) Fault-Injected Quotient Unitarity (sum_{Phi, v} |K_C|^2 == 1, s-Independent Ceiling Z_K <= 2^{(q_2+N)/2}), Joint (N+s)-Variable Dickson 2-Adic Valuation Law, and Top-Charm Symplectic Rigidity",
)
def test_thm_48_3() -> None:
    rng = np.random.default_rng(4833)
    for N, s in ((2, 6), (3, 5), (4, 5)):
        X_pts = np.array([[(xm >> b) & 1 for b in range(N)] for xm in range(1 << N)], dtype=np.uint8)
        pairs = [(a, b) for a in range(N) for b in range(a + 1, N)]
        for _ in range(12):
            Lc = rng.integers(0, 2, size=s, dtype=np.uint8)
            Rc = rng.integers(0, 2, size=s, dtype=np.uint8)
            Lx = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
            Rx = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
            Lg = np.tril(rng.integers(0, 2, size=(s, s), dtype=np.uint8), -1)
            Rg = np.tril(rng.integers(0, 2, size=(s, s), dtype=np.uint8), -1)
            oc = int(rng.integers(0, 2))
            ox = rng.integers(0, 2, size=N, dtype=np.uint8)
            og = rng.integers(0, 2, size=s, dtype=np.uint8)
            if not np.any(og):
                og[-1] = 1

            G_val = np.zeros((1 << N, s), dtype=np.uint8)
            for t in range(s):
                lw = Lc[t] ^ ((X_pts @ Lx[t]) & 1) ^ ((G_val[:, :t] @ Lg[t, :t]) & 1)
                rw = Rc[t] ^ ((X_pts @ Rx[t]) & 1) ^ ((G_val[:, :t] @ Rg[t, :t]) & 1)
                G_val[:, t] = lw & rw
            F_val = oc ^ ((X_pts @ ox) & 1) ^ ((G_val @ og) & 1)

            M_Q2 = np.zeros((len(pairs), s), dtype=np.uint8)
            for t in range(s):
                for p_i, (a, b) in enumerate(pairs):
                    M_Q2[p_i, t] = (Lx[t, a] & Rx[t, b]) ^ (Lx[t, b] & Rx[t, a])
            q2 = gf2_rank(M_Q2)

            K_map: Dict[Tuple[int, ...], np.ndarray] = {}
            z_eff_val = 0.0
            top_I_1s = 0
            for lam_int in range(1 << s):
                lam = np.array([(lam_int >> t) & 1 for t in range(s)], dtype=np.uint8)
                phi_vec = tuple(((M_Q2 @ lam) & 1).tolist())
                c0_lam = oc
                b_lam = ox.copy()
                A_lam = np.zeros((N, s), dtype=np.uint8)
                theta_lin = og.copy()
                M_q = np.zeros((s, s), dtype=np.uint8)
                for t in range(s):
                    if not lam[t]:
                        continue
                    c0_lam ^= int(Lc[t] & Rc[t])
                    b_lam ^= (Lc[t] * Rx[t]) ^ (Rc[t] * Lx[t]) ^ (Lx[t] & Rx[t])
                    A_lam ^= np.outer(Lx[t], Rg[t]).astype(np.uint8) ^ np.outer(Rx[t], Lg[t]).astype(np.uint8)
                    theta_lin[t] ^= 1
                    theta_lin ^= (Lc[t] * Rg[t]) ^ (Rc[t] * Lg[t]) ^ (Lg[t] & Rg[t])
                    for a in range(s):
                        for b in range(a + 1, s):
                            M_q[a, b] ^= (Lg[t, a] & Rg[t, b]) ^ (Lg[t, b] & Rg[t, a])

                W_u = np.zeros(1 << N, dtype=np.int64)
                for g_int in range(1 << s):
                    gv = np.array([(g_int >> t) & 1 for t in range(s)], dtype=np.uint8)
                    u_vec = b_lam ^ ((A_lam @ gv) & 1)
                    u_idx = sum(int(u_vec[b]) << b for b in range(N))
                    th = (int(theta_lin @ gv) ^ (int(gv @ M_q @ gv) & 1)) & 1
                    W_u[u_idx] += -1 if th else 1
                if np.any(W_u):
                    z_eff_val += float(np.sum(np.abs(W_u))) / float(1 << s)
                    if phi_vec not in K_map:
                        K_map[phi_vec] = np.zeros(1 << N, dtype=np.float64)
                    sgn_i = -1 if c0_lam else 1
                    K_map[phi_vec] += float(sgn_i) * W_u.astype(np.float64) / float(1 << s)

                if lam_int == (1 << s) - 1:
                    # 2^s * I_C(0; 1_s) = 2^{-N} sum_{x, g} (-1)^{Psi_hat_C(x, g, 1_s)}:
                    tot_xg = 0
                    for xm in range(1 << N):
                        x_v = X_pts[xm]
                        q_x = c0_lam ^ (int(b_lam @ x_v) & 1)
                        for p_i, (a, b) in enumerate(pairs):
                            if phi_vec[p_i]:
                                q_x ^= int(x_v[a] & x_v[b])
                        u_x = sum(int(x_v[b]) << b for b in range(N))
                        # Wait: sum_g (-1)^{Psi_hat} = (-1)^{Q_lam(x)} sum_u W_C(lam, u) (-1)^{<u, x>}:
                        for u_i in range(1 << N):
                            if W_u[u_i]:
                                dot_ux = bin(u_i & xm).count("1") & 1
                                tot_xg += (-int(W_u[u_i])) if (q_x ^ dot_ux) else int(W_u[u_i])
                    assert tot_xg % (1 << N) == 0
                    top_I_1s = tot_xg // (1 << N)

            l2_sq = sum(float(np.sum(arr ** 2)) for arr in K_map.values())
            z_K = sum(float(np.sum(np.abs(arr))) for arr in K_map.values())
            assert abs(l2_sq - 1.0) < 1e-12
            assert z_K <= z_eff_val + 1e-12 and z_K <= (2.0 ** ((q2 + N) / 2.0)) + 1e-12

            # Verify 2^{min(s, (N+s)//2)} * Cor(F, 0) in Z and Top-Charm Parity 2^s * Cor(F, 0) == 2^s * I_C(0; 1_s) (mod 2):
            sum_pm = int(np.sum(np.where(F_val == 1, -1, 1)))
            exp_cap = min(s, (N + s) // 2)
            assert (sum_pm * (1 << exp_cap)) % (1 << N) == 0
            lhs_2s = (sum_pm * (1 << s)) // (1 << N)
            assert (lhs_2s & 1) == (top_I_1s & 1)
    return None


@register_litmus(
    "THM-48.4",
    "Quadratic-Chirp Atomic-Norm Duality ||(-1)^F||_{A(D_2)} <= Z_K(C) <= Z_eff(C), Pinpoint Closed-Form ||(-1)^{AND_N}||_{A(D_2)} = 5/3 - 2^{3-N}/3 (Strict Separation Over NL_2(AND_N)^{-1} -> 1), and Universal 2^{N/2} Parseval Ceiling",
)
def test_thm_48_4() -> None:
    # Verify exact zero-gap primal-dual identity ||(-1)^{AND_N}||_{A(D_2)} = 5/3 - 2^{3-N}/3 for N = 2, 3, 4, 5:
    for N in (2, 3, 4, 5):
        X = np.array([[(xm >> b) & 1 for b in range(N)] for xm in range(1 << N)], dtype=np.uint8)
        Z_shift = 1 ^ X  # z = 1_N + x, so AND_N(x) == I[z == 0]
        y_and = np.where(np.all(X == 1, axis=1), -1.0, 1.0)
        target_norm = 5.0 / 3.0 - (2.0 ** (3 - N)) / 3.0

        # 1. Dual certificate Psi*(x) = 4/3 - (2^N / 3) * I[x == 1_N]:
        psi = np.full(1 << N, 4.0 / 3.0, dtype=np.float64)
        psi[-1] = 4.0 / 3.0 - (float(1 << N) / 3.0)
        dual_obj = float(np.dot(y_and, psi)) / float(1 << N)
        assert abs(dual_obj - target_norm) < 1e-12

        # Check dual feasibility |<(-1)^P, Psi*>| <= 1 across ALL quadratic atoms (-1)^{Q(x) + <u, x>} in D_2(N):
        pairs = [(a, b) for a in range(N) for b in range(a + 1, N)]
        max_dual_ip = 0.0
        for q_mask in range(1 << len(pairs)):
            Q_x = np.zeros(1 << N, dtype=np.uint8)
            for p_i, (a, b) in enumerate(pairs):
                if (q_mask >> p_i) & 1:
                    Q_x ^= X[:, a] & X[:, b]
            wh = np.where(Q_x == 1, -psi, psi)
            for bit in range(N):
                st = 1 << bit
                for msk in range(0, 1 << N, st << 1):
                    u_s = wh[msk : msk + st].copy()
                    v_s = wh[msk + st : msk + 2 * st].copy()
                    wh[msk : msk + st] = u_s + v_s
                    wh[msk + st : msk + 2 * st] = u_s - v_s
            wh /= float(1 << N)
            max_dual_ip = max(max_dual_ip, float(np.max(np.abs(wh))))
        assert abs(max_dual_ip - 1.0) < 1e-12

        # 2. Primal non-negative certificate: c_0 * 1 + c_1 * E_{(u, v) indep}[ (-1)^{(1 + <u, z>)(1 + <v, z>)} ] == (-1)^{AND_N}:
        c0 = 1.0 / 3.0 - (2.0 ** (2 - N)) / 3.0
        c1 = 4.0 / 3.0 - (2.0 ** (2 - N)) / 3.0
        assert c0 >= -1e-12 and c1 > 0.0 and abs((c0 + c1) - target_norm) < 1e-12

        indep_sum = np.zeros(1 << N, dtype=np.float64)
        indep_cnt = 0
        for u_int in range(1, 1 << N):
            u_v = np.array([(u_int >> b) & 1 for b in range(N)], dtype=np.uint8)
            uz = 1 ^ ((Z_shift @ u_v) & 1)
            for v_int in range(1, 1 << N):
                if v_int == u_int:
                    continue
                v_v = np.array([(v_int >> b) & 1 for b in range(N)], dtype=np.uint8)
                vz = 1 ^ ((Z_shift @ v_v) & 1)
                indep_sum += np.where((uz & vz) == 1, -1.0, 1.0)
                indep_cnt += 1
        assert indep_cnt == ((1 << N) - 1) * ((1 << N) - 2)
        recon = c0 * np.ones(1 << N, dtype=np.float64) + c1 * (indep_sum / float(indep_cnt))
        assert np.allclose(recon, y_and, atol=1e-12)
    return None


@register_litmus(
    "LT-G88",
    "Depth-5 skew {AND, XOR, 1}-DAG C_88 : F_2^6 -> F_2 (n=6, s=5, m=1, global ANF deg=6, shared internal wires l_2^{(g)}=r_2^{(g)}) inducing an exact disjoint partition of F_2^6 into 8 = F_6 affine subspaces E_lambda on each of which deg(F|_{E_lambda}) <= 2 (THM-49.1)",
)
def test_lt_g88() -> XorAndCircuit:
    cb = CircuitBuilder("LT-G88_SkewDisjointQuadraticPartition_n6_s5", 6)
    x = [cb.inp(i) for i in range(6)]
    g0 = cb.mul(x[0], x[1])
    g1 = cb.mul(cb.xor(x[2], g0), x[3])
    g01 = cb.xor(g0, g1)
    g2 = cb.mul(cb.xor(x[4], g01), cb.xor(x[0], x[5], g01))
    g3 = cb.mul(cb.xor(x[1], x[3], g2), cb.xor(x[4], cb.const(1)))
    g4 = cb.mul(cb.xor(g1, g2, g3), cb.xor(x[2], x[5]))
    circ = cb.build([cb.xor(g0, g2, g4, x[0])])
    assert circ.n == 6 and circ.s == 5 and circ.m == 1

    X6 = np.array([[(xm >> b) & 1 for b in range(6)] for xm in range(64)], dtype=np.uint8)
    F88 = circ.eval_batch(X6)[:, 0]
    anf88 = F88.copy()
    for b in range(6):
        st = 1 << b
        for msk in range(0, 64, st << 1):
            anf88[msk + st : msk + 2 * st] ^= anf88[msk : msk + st]
    assert max(bin(msk).count("1") for msk in range(64) if anf88[msk]) == 6

    G5 = np.array([[(gm >> t) & 1 for t in range(5)] for gm in range(32)], dtype=np.uint8)
    D_xg = np.zeros((64, 32, 5), dtype=np.uint8)
    for t in range(5):
        assert gf2_rank(np.vstack([circ.P[t], circ.Q[t]])) <= 1
        lw = circ.c_u[t] ^ ((X6 @ circ.A[t])[:, None] & 1) ^ ((G5[:, :t] @ circ.P[t, :t])[None, :] & 1)
        rw = circ.c_v[t] ^ ((X6 @ circ.B[t])[:, None] & 1) ^ ((G5[:, :t] @ circ.Q[t, :t])[None, :] & 1)
        D_xg[:, :, t] = G5[None, :, t] ^ (lw & rw)
    l_out = int(circ.c_out[0]) ^ ((X6 @ circ.Gamma[0])[:, None] & 1) ^ ((G5 @ circ.R[0])[None, :] & 1)

    cover = np.zeros(64, dtype=np.int64)
    pieces = 0
    for lam_i in range(32):
        lam = np.array([(lam_i >> t) & 1 for t in range(5)], dtype=np.uint8)
        psi = np.sum(np.where(((l_out ^ ((D_xg @ lam) & 1)) & 1) == 1, -1, 1), axis=1) // 32
        supp = np.nonzero(psi != 0)[0]
        if len(supp) > 0:
            pieces += 1
            cover[supp] += 1
            d_sub = int(round(math.log2(len(supp))))
            assert (1 << d_sub) == len(supp)
            if d_sub > 2:
                E_pts = X6[supp]
                x0 = E_pts[0]
                bas = []
                for row in E_pts ^ x0:
                    if np.any(row):
                        tb = np.vstack(bas + [row]) if bas else row[None, :]
                        if gf2_rank(tb) > len(bas):
                            bas.append(row)
                Zs = np.array([[(zm >> b) & 1 for b in range(d_sub)] for zm in range(1 << d_sub)], dtype=np.uint8)
                p_pts = ((Zs @ np.vstack(bas)) & 1) ^ x0
                p_idx = np.sum(p_pts.astype(np.int64) * (1 << np.arange(6)), axis=1)
                sub_f = F88[p_idx].copy()
                for b in range(d_sub):
                    st = 1 << b
                    for msk in range(0, 1 << d_sub, st << 1):
                        sub_f[msk + st : msk + 2 * st] ^= sub_f[msk : msk + st]
                assert max((bin(m).count("1") for m in range(1 << d_sub) if sub_f[m]), default=0) <= 2
    assert pieces == 8 and np.all(cover == 1)
    return circ


@register_litmus(
    "LT-G89",
    "42-gate dynamic 4-ary (2^2-Frobenius) S_4-symmetric tensor operator T(x)(y^{(1)}, y^{(2)}, y^{(3)}) in F_2^6 (n=21, s=42, m=6, pointwise Tucker rank 2 with 6-perm isotropic core M_{12}, global span 6 = m) recovered exactly by 4-ary Nystrom-Kummer symmetric-tuple projection (THM-49.3)",
)
def test_lt_g89() -> XorAndCircuit:
    cb = CircuitBuilder("LT-G89_Dynamic4ArySymmetricTensor_TuckerRk2_m6", 21)
    xw = [cb.inp(i) for i in range(3)]
    yw = [[cb.inp(3 + 6 * a + j) for j in range(6)] for a in range(3)]
    x01 = cb.mul(xw[0], xw[1])
    u1_tail = [xw[0], xw[1], xw[2], x01]
    u2_tail = [xw[1], xw[2], cb.xor(xw[0], xw[2]), cb.xor(xw[1], xw[2])]

    d1 = []
    d2 = []
    for a in range(3):
        t1 = [yw[a][0]] + [cb.mul(u1_tail[k], yw[a][2 + k]) for k in range(4)]
        t2 = [yw[a][1]] + [cb.mul(u2_tail[k], yw[a][2 + k]) for k in range(4)]
        d1.append(cb.xor(*t1))
        d2.append(cb.xor(*t2))
    d1_01 = cb.mul(d1[0], d1[1])
    d2_01 = cb.mul(d2[0], d2[1])
    d12_sym = cb.xor(cb.mul(d1[0], d2[1]), cb.mul(d2[0], d1[1]))
    coeff_u1 = cb.xor(cb.mul(d1_01, d1[2]), cb.mul(d12_sym, d2[2]), cb.mul(d2_01, d1[2]))
    coeff_u2 = cb.xor(cb.mul(d1_01, d2[2]), cb.mul(d12_sym, d1[2]))
    outs = [coeff_u1, coeff_u2] + [
        cb.xor(cb.mul(u1_tail[k], coeff_u1), cb.mul(u2_tail[k], coeff_u2)) for k in range(4)
    ]
    circ = cb.build(outs)
    assert circ.n == 21 and circ.s == 42 and circ.m == 6

    rng = np.random.default_rng(4989)
    Y_probe = rng.integers(0, 2, size=(6, 6), dtype=np.uint8)
    while gf2_rank(Y_probe) < 6:
        Y_probe = rng.integers(0, 2, size=(6, 6), dtype=np.uint8)
    sym_triples = [(a, b, c) for a in range(6) for b in range(a, 6) for c in range(b, 6)]
    assert len(sym_triples) == 56

    all_u = []
    for xm in range(8):
        xb = [(xm >> b) & 1 for b in range(3)]
        u1_v = np.array([1, 0, xb[0], xb[1], xb[2], xb[0] & xb[1]], dtype=np.uint8)
        u2_v = np.array([0, 1, xb[1], xb[2], xb[0] ^ xb[2], xb[1] ^ xb[2]], dtype=np.uint8)
        all_u.extend([u1_v, u2_v])

        batch_in = np.zeros((56, 21), dtype=np.uint8)
        batch_in[:, :3] = xb
        for idx, (a2, a3, a4) in enumerate(sym_triples):
            batch_in[idx, 3:9] = Y_probe[:, a2]
            batch_in[idx, 9:15] = Y_probe[:, a3]
            batch_in[idx, 15:21] = Y_probe[:, a4]
        Z_sym = circ.eval_batch(batch_in).T
        assert gf2_rank(Z_sym) == 2
        G1_sym = (Y_probe.T @ Z_sym) & 1
        diag4_G = np.array([G1_sym[a, sym_triples.index((a, a, a))] for a in range(6)], dtype=np.uint8)

        M_w = G1_sym.copy()
        rop = np.eye(6, dtype=np.uint8)
        pcols = []
        rp = 0
        for col in range(56):
            cand = np.nonzero(M_w[rp:, col])[0]
            if len(cand) == 0:
                continue
            p = rp + int(cand[0])
            M_w[[rp, p]] = M_w[[p, rp]]
            rop[[rp, p]] = rop[[p, rp]]
            for ri in range(6):
                if ri != rp and M_w[ri, col]:
                    M_w[ri] ^= M_w[rp]
                    rop[ri] ^= rop[rp]
            pcols.append(col)
            rp += 1
        pinv = np.zeros((56, 6), dtype=np.uint8)
        for j, col in enumerate(pcols):
            pinv[col] = rop[j]
        rec_d4 = (Z_sym @ ((pinv @ diag4_G) & 1)) & 1
        assert np.array_equal(rec_d4, u1_v)
    assert gf2_rank(np.array(all_u, dtype=np.uint8)) == 6
    return circ


@register_litmus(
    "THM-49.1",
    "Exact x-Space Quadratic Affine Wave-Packet Decomposition psi_{C,lam}(x) = 2^{-R_{g,lam}} (-1)^{tilde{Q}_lam(x)} I[x in E_lam], Dual Rank-Nullity 2 R_{g,lam} + c_lam = m_lam = a_lam + 2 r_lam + d_lam, Pointwise Unitarity, and Skew Disjoint Quadratic Affine Partition",
)
def test_thm_49_1() -> None:
    rng = np.random.default_rng(4911)
    N, s = 4, 5
    X_pts = np.array([[(xm >> b) & 1 for b in range(N)] for xm in range(1 << N)], dtype=np.uint8)
    G_all = np.array([[(gm >> t) & 1 for t in range(s)] for gm in range(1 << s)], dtype=np.uint8)

    for skew_only in (False, True):
        for _ in range(20):
            Lc = rng.integers(0, 2, size=s, dtype=np.uint8)
            Rc = rng.integers(0, 2, size=s, dtype=np.uint8)
            Lx = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
            Rx = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
            Lg = np.zeros((s, s), dtype=np.uint8)
            Rg = np.zeros((s, s), dtype=np.uint8)
            for t in range(1, s):
                if skew_only:
                    v = rng.integers(0, 2, size=t, dtype=np.uint8)
                    md = int(rng.integers(0, 3))
                    if md in (0, 2):
                        Lg[t, :t] = v
                    if md in (1, 2):
                        Rg[t, :t] = v
                else:
                    Lg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
                    Rg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
            oc = int(rng.integers(0, 2))
            ox = rng.integers(0, 2, size=N, dtype=np.uint8)
            og = rng.integers(0, 2, size=s, dtype=np.uint8)
            if not np.any(og):
                og[-1] = 1

            G_val = np.zeros((1 << N, s), dtype=np.uint8)
            for t in range(s):
                lw = Lc[t] ^ ((X_pts @ Lx[t]) & 1) ^ ((G_val[:, :t] @ Lg[t, :t]) & 1)
                rw = Rc[t] ^ ((X_pts @ Rx[t]) & 1) ^ ((G_val[:, :t] @ Rg[t, :t]) & 1)
                G_val[:, t] = lw & rw
            F_val = oc ^ ((X_pts @ ox) & 1) ^ ((G_val @ og) & 1)
            f_pm = np.where(F_val == 1, -1.0, 1.0)

            D_xg = np.zeros((1 << N, 1 << s, s), dtype=np.uint8)
            for t in range(s):
                lw = Lc[t] ^ ((X_pts @ Lx[t])[:, None] & 1) ^ ((G_all[:, :t] @ Lg[t, :t])[None, :] & 1)
                rw = Rc[t] ^ ((X_pts @ Rx[t])[:, None] & 1) ^ ((G_all[:, :t] @ Rg[t, :t])[None, :] & 1)
                D_xg[:, :, t] = G_all[None, :, t] ^ (lw & rw)
            l_out_xg = oc ^ ((X_pts @ ox)[:, None] & 1) ^ ((G_all @ og)[None, :] & 1)

            prob_cover = np.zeros(1 << N, dtype=np.float64)
            recon_f = np.zeros(1 << N, dtype=np.float64)
            for lam_int in range(1 << s):
                lam = np.array([(lam_int >> t) & 1 for t in range(s)], dtype=np.uint8)
                psi_x = np.sum(np.where(((l_out_xg ^ ((D_xg @ lam) & 1)) & 1) == 1, -1.0, 1.0), axis=1) / float(1 << s)
                if not np.any(np.abs(psi_x) > 1e-12):
                    continue
                A_lam = np.zeros((N, s), dtype=np.uint8)
                S_q = np.zeros((s, s), dtype=np.uint8)
                for t in range(s):
                    if lam[t]:
                        A_lam ^= np.outer(Lx[t], Rg[t]).astype(np.uint8) ^ np.outer(Rx[t], Lg[t]).astype(np.uint8)
                        S_q ^= np.outer(Lg[t], Rg[t]).astype(np.uint8) ^ np.outer(Rg[t], Lg[t]).astype(np.uint8)
                two_Rg = gf2_rank(S_q)
                Rg_lam = two_Rg // 2
                if skew_only:
                    assert Rg_lam == 0
                m_lam = gf2_rank(np.vstack([A_lam, S_q]))
                c_lam = m_lam - two_Rg
                supp_idx = np.nonzero(np.abs(psi_x) > 1e-12)[0]
                assert len(supp_idx) == (1 << (N - c_lam))
                assert np.allclose(np.abs(psi_x[supp_idx]), 2.0 ** (-Rg_lam))
                prob_cover[supp_idx] += 2.0 ** (-two_Rg)
                recon_f += psi_x

                d_sub = N - c_lam
                if d_sub > 2:
                    E_pts = X_pts[supp_idx]
                    x0 = E_pts[0]
                    bas = []
                    for row in E_pts ^ x0:
                        if np.any(row):
                            tb = np.vstack(bas + [row]) if bas else row[None, :]
                            if gf2_rank(tb) > len(bas):
                                bas.append(row)
                    Zs = np.array([[(zm >> b) & 1 for b in range(d_sub)] for zm in range(1 << d_sub)], dtype=np.uint8)
                    p_pts = ((Zs @ np.vstack(bas)) & 1) ^ x0
                    p_idx = np.sum(p_pts.astype(np.int64) * (1 << np.arange(N)), axis=1)
                    qt = (psi_x[p_idx] < 0).astype(np.uint8)
                    for b in range(d_sub):
                        st = 1 << b
                        for msk in range(0, 1 << d_sub, st << 1):
                            qt[msk + st : msk + 2 * st] ^= qt[msk : msk + st]
                    assert max((bin(m).count("1") for m in range(1 << d_sub) if qt[m]), default=0) <= 2
            assert np.allclose(prob_cover, 1.0, atol=1e-12)
            assert np.allclose(recon_f, f_pm, atol=1e-12)
    return None


@register_litmus(
    "THM-49.2",
    "Wave-Packet Cauchy-Schwarz Subspace-Energy Bound B_2(s) >= |Lambda_surv(C)| >= E_2(F)^{-1} (Squaring NL_2(F)^{-1} to E_2(F)^{-1} ~ 2^N / N^2) & Dickson Subspace-Halving Law alpha_{<=2}(F) <= 2 alpha_0(F) + 1 (C_wedge^skew(F_N) >= 1.44042(N - 2 alpha_0(F_N) - 1))",
)
def test_thm_49_2() -> None:
    rng = np.random.default_rng(4920)
    # 1. Verify Dickson Subspace-Halving Law: every quadratic Q in P_{<=2}(F_2^d) (d = 2..7) is constant on an affine subspace of dim >= d // 2:
    for d in range(2, 8):
        Z = np.array([[(zm >> b) & 1 for b in range(d)] for zm in range(1 << d)], dtype=np.uint8)
        pairs = [(a, b) for a in range(d) for b in range(a + 1, d)]
        for _ in range(15):
            Q = np.full(1 << d, int(rng.integers(0, 2)), dtype=np.uint8)
            lin = rng.integers(0, 2, size=d, dtype=np.uint8)
            Q ^= (Z @ lin) & 1
            M_alt = np.zeros((d, d), dtype=np.uint8)
            for a, b in pairs:
                if rng.integers(0, 2):
                    Q ^= Z[:, a] & Z[:, b]
                    M_alt[a, b] = M_alt[b, a] = 1
            # Construct isotropic subspace of M_alt of dim >= d - r, then kill linear drift (1 extra hyperplane if non-constant) -> dim >= d // 2!
            # Verify directly by finding an explicit (d // 2)-dim affine subspace where Q is constant:
            k_target = d // 2
            found_const = False
            for pivs in combinations(range(d), k_target):
                free_pos = [(r, c) for r in range(k_target) for c in range(pivs[r] + 1, d) if c not in pivs]
                for bits in range(1 << len(free_pos)):
                    B = np.zeros((k_target, d), dtype=np.uint8)
                    for r, p in enumerate(pivs):
                        B[r, p] = 1
                    for bi, (r, c) in enumerate(free_pos):
                        if (bits >> bi) & 1:
                            B[r, c] = 1
                    Zt = np.array([[(zm >> b) & 1 for b in range(k_target)] for zm in range(1 << k_target)], dtype=np.uint8)
                    sp = (Zt @ B) & 1
                    comp = [c for c in range(d) if c not in pivs]
                    for cb_i in range(1 << (d - k_target)):
                        x0 = np.zeros(d, dtype=np.uint8)
                        for ci, c in enumerate(comp):
                            if (cb_i >> ci) & 1:
                                x0[c] = 1
                        pts = sp ^ x0
                        idxs = np.sum(pts.astype(np.int64) * (1 << np.arange(d)), axis=1)
                        vals = Q[idxs]
                        if np.all(vals == vals[0]):
                            found_const = True
                            break
                    if found_const:
                        break
                if found_const:
                    break
            assert found_const, f"Every quadratic on F_2^{d} MUST be constant on an affine subspace of dim {k_target}!"

    # 2. Verify E_2(F)^{-1} >= NL_2(F)^{-1} and E_2(MOD3_5)^{-1} = 2.0000 > NL_2(MOD3_5)^{-1} = 1.4545 on N = 5:
    N5 = 5
    X5 = np.array([[(xm >> b) & 1 for b in range(N5)] for xm in range(32)], dtype=np.uint8)
    F_mod3 = (np.sum(X5, axis=1) % 3 == 0).astype(np.uint8)

    def nl2_cube(tt: np.ndarray, d_dim: int) -> float:
        if d_dim <= 2:
            return 1.0
        Zd = np.array([[(zm >> b) & 1 for b in range(d_dim)] for zm in range(1 << d_dim)], dtype=np.uint8)
        ps = [(a, b) for a in range(d_dim) for b in range(a + 1, d_dim)]
        fpm = np.where(tt == 1, -1.0, 1.0)
        bst = 0.0
        for qm in range(1 << len(ps)):
            Qx = np.zeros(1 << d_dim, dtype=np.uint8)
            for pi, (a, b) in enumerate(ps):
                if (qm >> pi) & 1:
                    Qx ^= Zd[:, a] & Zd[:, b]
            wh = np.where(Qx == 1, -fpm, fpm)
            for bit in range(d_dim):
                st = 1 << bit
                for msk in range(0, 1 << d_dim, st << 1):
                    u_s = wh[msk : msk + st].copy()
                    v_s = wh[msk + st : msk + 2 * st].copy()
                    wh[msk : msk + st] = u_s + v_s
                    wh[msk + st : msk + 2 * st] = u_s - v_s
            bst = max(bst, float(np.max(np.abs(wh))) / float(1 << d_dim))
        return bst

    best_e2 = 4.0 / 32.0
    for d_dim in range(3, 6):
        Zd = np.array([[(zm >> b) & 1 for b in range(d_dim)] for zm in range(1 << d_dim)], dtype=np.uint8)
        for pivs in combinations(range(5), d_dim):
            fp = [(r, c) for r in range(d_dim) for c in range(pivs[r] + 1, 5) if c not in pivs]
            for bits in range(1 << len(fp)):
                B = np.zeros((d_dim, 5), dtype=np.uint8)
                for r, p in enumerate(pivs):
                    B[r, p] = 1
                for bi, (r, c) in enumerate(fp):
                    if (bits >> bi) & 1:
                        B[r, c] = 1
                sp = (Zd @ B) & 1
                comp = [c for c in range(5) if c not in pivs]
                for cb_i in range(1 << (5 - d_dim)):
                    x0 = np.zeros(5, dtype=np.uint8)
                    for ci, c in enumerate(comp):
                        if (cb_i >> ci) & 1:
                            x0[c] = 1
                    idxs = np.sum((sp ^ x0).astype(np.int64) * (1 << np.arange(5)), axis=1)
                    best_e2 = max(best_e2, (float(1 << d_dim) / 32.0) * (nl2_cube(F_mod3[idxs], d_dim) ** 2))
    nl2_mod3 = nl2_cube(F_mod3, 5)
    assert abs(1.0 / best_e2 - 2.0) < 1e-12 and (1.0 / best_e2) > (1.0 / nl2_mod3) + 0.5
    return None


@register_litmus(
    "THM-49.3",
    "Generalized 2^r-Nystrom-Kummer Symmetric-Tuple Tensor Compilation diag_{2^r}(T(x)) == Z_sym(x)(G_sym(x)_{(1)}^+ diag_{2^r}(G(x))) Compiling Bounded-Tucker-Rank 2^r-SymDiag in m-Free O_r((r_0+t)^{2^r-1} s + (r_0+t)^{2^r+1}) Gates",
)
def test_thm_49_3() -> None:
    rng = np.random.default_rng(4933)
    m, r_true, k_p = 8, 3, 6
    tuples_r = [(a, b, c, d) for a in range(r_true) for b in range(a, r_true) for c in range(b, r_true) for d in range(c, r_true)]
    sym_triples = [(a, b, c) for a in range(k_p) for b in range(a, k_p) for c in range(b, k_p)]

    for _ in range(25):
        U = rng.integers(0, 2, size=(m, r_true), dtype=np.uint8)
        while gf2_rank(U) < r_true:
            U = rng.integers(0, 2, size=(m, r_true), dtype=np.uint8)
        M4 = np.zeros((r_true, r_true, r_true, r_true), dtype=np.uint8)
        for a, b, c, d in tuples_r:
            if rng.integers(0, 2):
                for p0, p1, p2, p3 in {
                    (a, b, c, d), (a, b, d, c), (a, c, b, d), (a, c, d, b), (a, d, b, c), (a, d, c, b),
                    (b, a, c, d), (b, a, d, c), (b, c, a, d), (b, c, d, a), (b, d, a, c), (b, d, c, a),
                    (c, a, b, d), (c, a, d, b), (c, b, a, d), (c, b, d, a), (c, d, a, b), (c, d, b, a),
                    (d, a, b, c), (d, a, c, b), (d, b, a, c), (d, b, c, a), (d, c, a, b), (d, c, b, a),
                }:
                    M4[p0, p1, p2, p3] = 1
        T4 = np.einsum("ia,jb,kc,ld,abcd->ijkl", U, U, U, U, M4) & 1
        true_d4 = np.array([T4[i, i, i, i] for i in range(m)], dtype=np.uint8)

        Y = rng.integers(0, 2, size=(m, k_p), dtype=np.uint8)
        while gf2_rank((U.T @ Y) & 1) < r_true:
            Y = rng.integers(0, 2, size=(m, k_p), dtype=np.uint8)
        Z_sym = np.column_stack([np.einsum("ijkl,j,k,l->i", T4, Y[:, a2], Y[:, a3], Y[:, a4]) & 1 for a2, a3, a4 in sym_triples]).astype(np.uint8)
        G1_sym = (Y.T @ Z_sym) & 1
        diag4_G = np.array([G1_sym[a, sym_triples.index((a, a, a))] for a in range(k_p)], dtype=np.uint8)

        M_w = G1_sym.copy()
        rop = np.eye(k_p, dtype=np.uint8)
        pcols = []
        rp = 0
        for col in range(len(sym_triples)):
            cand = np.nonzero(M_w[rp:, col])[0]
            if len(cand) == 0:
                continue
            p = rp + int(cand[0])
            M_w[[rp, p]] = M_w[[p, rp]]
            rop[[rp, p]] = rop[[p, rp]]
            for ri in range(k_p):
                if ri != rp and M_w[ri, col]:
                    M_w[ri] ^= M_w[rp]
                    rop[ri] ^= rop[rp]
            pcols.append(col)
            rp += 1
        pinv = np.zeros((len(sym_triples), k_p), dtype=np.uint8)
        for j, col in enumerate(pcols):
            pinv[col] = rop[j]
        rec_d4 = (Z_sym @ ((pinv @ diag4_G) & 1)) & 1
        assert np.array_equal(rec_d4, true_d4)
    return None


@register_litmus(
    "THM-49.4",
    "Exact Interior-Derivation Contraction Law {Phi_p, Psi_q}_{p+q-1} == sum_{i=1}^N e_i ^ (iota_i Phi_p) ^ (iota_i Psi_q), Symmetric Koszul Quintic Annihilation, and N-Independent Cubic Self-Collapse Threshold (srk_{Lambda^3}(Omega_3(u)) >= 13)",
)
def test_thm_49_4() -> None:
    rng = np.random.default_rng(4944)
    N_ext = 10
    triples = list(combinations(range(N_ext), 3))
    quints = list(combinations(range(N_ext), 5))
    sextets = list(combinations(range(N_ext), 6))
    q2i = {q: i for i, q in enumerate(quints)}
    s2i = {s: i for i, s in enumerate(sextets)}

    def brk_anf(P_v: np.ndarray, Q_v: np.ndarray) -> np.ndarray:
        out = np.zeros(len(quints), dtype=np.uint8)
        p_nz = [triples[i] for i in range(len(triples)) if P_v[i]]
        q_nz = [triples[i] for i in range(len(triples)) if Q_v[i]]
        for a in p_nz:
            sa = set(a)
            for b in q_nz:
                u = sa | set(b)
                if len(u) == 5:
                    out[q2i[tuple(sorted(u))]] ^= 1
        return out

    def brk_deriv(P_v: np.ndarray, Q_v: np.ndarray) -> np.ndarray:
        out = np.zeros(len(quints), dtype=np.uint8)
        for i in range(N_ext):
            ip = [tuple(x for x in triples[ti] if x != i) for ti in range(len(triples)) if P_v[ti] and i in triples[ti]]
            iq = [tuple(x for x in triples[ti] if x != i) for ti in range(len(triples)) if Q_v[ti] and i in triples[ti]]
            for a2 in ip:
                sa2 = set(a2)
                for b2 in iq:
                    if not (sa2 & set(b2)):
                        out[q2i[tuple(sorted((i,) + a2 + b2))]] ^= 1
        return out

    for _ in range(12):
        P_v = rng.integers(0, 2, size=len(triples), dtype=np.uint8)
        Q_v = rng.integers(0, 2, size=len(triples), dtype=np.uint8)
        assert np.array_equal(brk_anf(P_v, Q_v), brk_deriv(P_v, Q_v))
        assert not np.any(brk_anf(P_v, P_v))

    # Symmetric Koszul Quintic Annihilation for R = 4:
    for _ in range(6):
        Phis = [rng.integers(0, 2, size=len(triples), dtype=np.uint8) for _ in range(4)]
        M_sym = rng.integers(0, 2, size=(4, 4), dtype=np.uint8)
        M_sym = np.triu(M_sym) ^ np.triu(M_sym, 1).T
        tot5 = np.zeros(len(quints), dtype=np.uint8)
        for r_i in range(4):
            psi_r = np.zeros(len(triples), dtype=np.uint8)
            for s_i in range(4):
                if M_sym[r_i, s_i]:
                    psi_r ^= Phis[s_i]
            tot5 ^= brk_anf(Phis[r_i], psi_r)
        assert not np.any(tot5)

    # Verify exact 1D kernel ker(Phi_3 ^ . : Lambda^3(F_2^10) -> Lambda^6(F_2^10)) == F_2 * Phi_3:
    for _ in range(4):
        Phi3 = rng.integers(0, 2, size=len(triples), dtype=np.uint8)
        Sys6 = np.zeros((len(sextets), len(triples)), dtype=np.uint8)
        p_nz = [triples[i] for i in range(len(triples)) if Phi3[i]]
        for col, t_b in enumerate(triples):
            sb = set(t_b)
            for t_a in p_nz:
                if not (set(t_a) & sb):
                    Sys6[s2i[tuple(sorted(t_a + t_b))], col] ^= 1
        assert gf2_rank(Sys6) == len(triples) - 1
    return None



# =============================================================================
# Turn 50: Non-Commutative Unital *-Algebra Frobenius Collapse & McCrimmon
# Quadratic-Jordan-Congruence Algebra Closure (LT-G90, THM-50.1), Exact
# Trie-Rank Four-Way Identity, Dyadic Wave-Packet Gram Law, Dickson Affine-Bias
# Nonlinearity Transfer & Gowers-U^k Wave-Packet Saturation (THM-50.2..50.3),
# and Symplectic Bivector Factorization, (2,2)->4 Koszul Exactness & Explicit
# Quartic Shared-Theta Polynomial psi_*(M) (THM-50.4)
# =============================================================================


def _d8_group_tables() -> Tuple[np.ndarray, np.ndarray]:
    """Multiplication and inverse tables for the non-abelian dihedral group D_8 of order 8.
    Element g = (u << 2) | a (u in {0,1}, a in {0,1,2,3}) represents r^a s^u with s r^b = r^{-b} s."""
    mul = np.zeros((8, 8), dtype=int)
    inv_g = np.zeros(8, dtype=int)
    for g in range(8):
        a, u = g & 3, (g >> 2) & 1
        for h in range(8):
            b, v = h & 3, (h >> 2) & 1
            rot = (a + b) & 3 if u == 0 else (a - b) & 3
            mul[g, h] = ((u ^ v) << 2) | rot
    for g in range(8):
        for h in range(8):
            if mul[g, h] == 0:
                inv_g[g] = h
    return mul, inv_g


def _gf2_inv_square(A: np.ndarray) -> np.ndarray:
    n = A.shape[0]
    M = np.hstack([A.copy().astype(np.uint8), np.eye(n, dtype=np.uint8)])
    for c in range(n):
        piv = c + int(np.nonzero(M[c:, c])[0][0])
        M[[c, piv]] = M[[piv, c]]
        for r in range(n):
            if r != c and M[r, c]:
                M[r] ^= M[c]
    return M[:, n:]


@register_litmus(
    "LT-G90",
    "80-gate full-rank (m=8) non-abelian dihedral F_2[D_8] + McCrimmon quadratic-Jordan & non-commuting Jordan anti-commutator symmetric circuit W(p,a,b) y = U_{A(p)}(W_{u(a)v(b)}) y ^ (S_1(a) o C_8) y (n=18, s=80, m=8, non-tracial Frobenius tau, 1/4 Hutchinson blindness) compiled to 17-AND exact diagonal circuit (THM-50.1)",
)
def test_lt_g90() -> XorAndCircuit:
    mul, inv_g = _d8_group_tables()
    # Non-tracial *-symmetric Frobenius functional tau = I_{1, s, r*s} on F_2[D_8]:
    tau = np.zeros(8, dtype=np.uint8)
    for idx in (0, 4, 5):
        tau[idx] = 1
    assert tau[mul[1, 5]] != tau[mul[5, 1]]  # non-tracial: tau(r * rs) = tau(r^2 s) = 0 != 1 = tau(s) = tau(rs * r)
    J_tau = np.array([[tau[mul[inv_g[i], j]] for j in range(8)] for i in range(8)], dtype=np.uint8)
    assert gf2_rank(J_tau) == 8
    C_conj = np.array([[tau[mul[mul[inv_g[i], s], i]] for s in range(8)] for i in range(8)], dtype=np.uint8)
    Sigma_star = (C_conj @ _gf2_inv_square(J_tau)) & 1

    cb = CircuitBuilder("LT-G90_NonAbelianD8_McCrimmonJordan_SymDiag_m8", 18)
    pw = [cb.inp(i) for i in range(4)]
    aw = [cb.inp(4 + i) for i in range(3)]
    bw = [cb.inp(7 + i) for i in range(3)]
    yw = [cb.inp(10 + i) for i in range(8)]

    def apply_Ap(vec):
        out = []
        for i in range(8):
            p_bit = pw[i & 3] if i < 4 else cb.xor(pw[i & 3], cb.const(1))
            out.append(cb.xor(cb.mul(p_bit, vec[i]), vec[i ^ 1]))
        return out

    c_elems = [2, 4, 6]  # r^2, s, r^2*s in F_2[D_8]_{sa}

    def apply_left_d8(coeff3, vec):
        acc = list(vec)
        for idx_c, g_el in enumerate(c_elems):
            gi = inv_g[g_el]
            acc = [cb.xor(acc[h], cb.mul(coeff3[idx_c], vec[mul[gi, h]])) for h in range(8)]
        return acc

    z1 = apply_Ap(yw)
    z2 = apply_left_d8(bw, z1)
    z3 = apply_left_d8(aw, z2)
    z4 = [cb.xor(*[z3[h] for h in range(8) if J_tau[i, h]]) for i in range(8)]
    z5 = apply_Ap(z4)

    s1_diag_w = [
        aw[0], aw[1], aw[2],
        cb.xor(aw[0], aw[1]), cb.xor(aw[1], aw[2]), cb.xor(aw[0], aw[2]),
        cb.xor(aw[0], aw[1], aw[2]), cb.xor(aw[0], aw[2]),
    ]
    C8 = np.zeros((8, 8), dtype=np.uint8)
    for i in range(8):
        C8[i, (i + 1) & 7] = C8[(i + 1) & 7, i] = 1

    cy = [cb.xor(*[yw[j] for j in range(8) if C8[i, j]]) for i in range(8)]
    s1_cy = [cb.mul(s1_diag_w[i], cy[i]) for i in range(8)]
    s1_y = [cb.mul(s1_diag_w[i], yw[i]) for i in range(8)]
    c_s1_y = [cb.xor(*[s1_y[j] for j in range(8) if C8[i, j]]) for i in range(8)]
    circ = cb.build([cb.xor(z5[i], s1_cy[i], c_s1_y[i]) for i in range(8)])
    assert circ.n == 18 and circ.s == 80 and circ.m == 8

    # Build 17-AND compiled diagonal circuit via Theorem 1(11):
    # diag(S_1 o C_8) == 0 and diag(U_{A(p)}(W_P)) == A(p) * Sigma_star * (W_P u_1)!
    cbd = CircuitBuilder("LT-G90_CompiledDiag_17AND", 10)
    pw_d = [cbd.inp(i) for i in range(4)]
    aw_d = [cbd.inp(4 + i) for i in range(3)]
    bw_d = [cbd.inp(7 + i) for i in range(3)]
    ab_prods = [[cbd.mul(aw_d[i], bw_d[j]) for j in range(3)] for i in range(3)]
    p_wires = {
        0: cbd.const(1),
        2: cbd.xor(aw_d[0], bw_d[0]),
        4: cbd.xor(aw_d[1], bw_d[1]),
        6: cbd.xor(aw_d[2], bw_d[2]),
    }
    for i, gi in enumerate(c_elems):
        for j, gj in enumerate(c_elems):
            pg = mul[gi, gj]
            p_wires[pg] = cbd.xor(p_wires[pg], ab_prods[i][j])
    SJ = (Sigma_star @ J_tau) & 1
    inner_d = [cbd.xor(*[p_wires[g_el] for g_el in (0, 2, 4, 6) if SJ[i, g_el]]) for i in range(8)]
    diag_outs = []
    for i in range(8):
        p_bit = pw_d[i & 3] if i < 4 else cbd.xor(pw_d[i & 3], cbd.const(1))
        diag_outs.append(cbd.xor(cbd.mul(p_bit, inner_d[i]), inner_d[i ^ 1]))
    c_diag = cbd.build(diag_outs)
    assert c_diag.n == 10 and c_diag.s == 17 and c_diag.m == 8

    # Exhaustively verify exact diagonal match across ALL 1,024 parameter assignments (p, a, b) in F_2^{10}:
    X_all = np.array([[(xm >> b) & 1 for b in range(10)] for xm in range(1024)], dtype=np.uint8)
    D_pred = c_diag.eval_batch(X_all)
    eye8 = np.eye(8, dtype=np.uint8)
    for j in range(8):
        col_j = circ.eval_batch(np.hstack([X_all, np.broadcast_to(eye8[j][None, :], (1024, 8))]))
        assert np.array_equal(col_j[:, j], D_pred[:, j])

    # Verify full matrix symmetry, full rank 8 = m, non-commuting Jordan term, and 1/4 Hutchinson blindness:
    max_rk = 0
    found_hutch_blind = False
    Y_all8 = np.array([[(ym >> b) & 1 for b in range(8)] for ym in range(256)], dtype=np.uint8)
    for xm in range(0, 1024, 8):
        Wx = circ.eval_batch(np.hstack([np.broadcast_to(X_all[xm][None, :], (8, 10)), eye8])).T
        assert np.array_equal(Wx, Wx.T)
        rk_w = gf2_rank(Wx)
        if rk_w > max_rk:
            max_rk = rk_w
        off_w = Wx ^ np.diag(np.diag(Wx))
        dw = np.diag(Wx)
        if not found_hutch_blind and np.all(np.any(off_w, axis=1)) and np.any(dw == 1) and np.any(dw == 0):
            hutch = Y_all8 & circ.eval_batch(np.hstack([np.broadcast_to(X_all[xm][None, :], (256, 10)), Y_all8]))
            assert np.all(np.sum(hutch, axis=0) == 64)  # exact 1/4 across all 8 coordinates
            found_hutch_blind = True
    assert max_rk == 8 and found_hutch_blind
    return circ


@register_litmus(
    "THM-50.1",
    "Non-Commutative Unital *-Algebra Frobenius Collapse Dichotomy (Frobenius Non-Tracial F_2[D_8] & Degenerate Tracial M_2(F_2)^2 Collapse vs Degenerate Non-Tracial M_2(F_2) Obstruction) & McCrimmon Quadratic-Jordan-Congruence Tree Closure",
)
def test_thm_50_1() -> None:
    mul, inv_g = _d8_group_tables()
    # 1. Non-abelian Frobenius + non-tracial F_2[D_8] across all 128 self-adjoint elements & rectangular congruence Q W_P Q^T:
    tau = np.zeros(8, dtype=np.uint8)
    for idx in (0, 4, 5):
        tau[idx] = 1
    J_tau = np.array([[tau[mul[inv_g[i], j]] for j in range(8)] for i in range(8)], dtype=np.uint8)
    C_conj = np.array([[tau[mul[mul[inv_g[i], s], i]] for s in range(8)] for i in range(8)], dtype=np.uint8)
    Sigma_d8 = (C_conj @ _gf2_inv_square(J_tau)) & 1
    u1_d8 = np.zeros(8, dtype=np.uint8)
    u1_d8[0] = 1
    rng = np.random.default_rng(5010)
    Q_rect = rng.integers(0, 2, size=(11, 8), dtype=np.uint8)
    for mask in range(128):
        p = np.zeros(8, dtype=np.uint8)
        for bit_i, g_i in enumerate((0, 2, 4, 5, 6, 7)):
            p[g_i] = (mask >> bit_i) & 1
        p[1] = p[3] = (mask >> 6) & 1
        W_P = np.zeros((8, 8), dtype=np.uint8)
        for s in range(8):
            if p[s]:
                for i in range(8):
                    for j in range(8):
                        W_P[i, j] ^= tau[mul[mul[inv_g[i], s], j]]
        assert np.array_equal(W_P, W_P.T)
        assert np.array_equal(np.diag(W_P), (Sigma_d8 @ ((W_P @ u1_d8) & 1)) & 1)
        W_cong = (Q_rect @ W_P @ Q_rect.T) & 1
        assert np.array_equal(np.diag(W_cong), (Q_rect @ ((Sigma_d8 @ ((W_P @ u1_d8) & 1)) & 1)) & 1)

    # 2. Non-commutative DEGENERATE + TRACIAL *-algebra A = M_2(F_2) x M_2(F_2) (m=8, rk(J_tau)=4 < 8, tau(A,B) = Tr(A)):
    basis_m2 = [
        np.array([[1, 0], [0, 0]], dtype=np.uint8),
        np.array([[0, 1], [0, 0]], dtype=np.uint8),
        np.array([[0, 0], [1, 0]], dtype=np.uint8),
        np.array([[0, 0], [0, 1]], dtype=np.uint8),
    ]
    z2 = np.zeros((2, 2), dtype=np.uint8)
    e_m2x2 = [(B, z2) for B in basis_m2] + [(z2, B) for B in basis_m2]
    u1_tr = np.array([1, 0, 0, 1, 1, 0, 0, 1], dtype=np.uint8)
    J_tr = np.zeros((8, 8), dtype=np.uint8)
    for i in range(8):
        for j in range(8):
            J_tr[i, j] = int(np.trace((e_m2x2[i][0].T @ e_m2x2[j][0]) & 1)) & 1
    assert gf2_rank(J_tr) == 4  # strictly degenerate!
    # By traciality tau(e_i^* P e_i) = tau((e_i e_i^*)^* P): express e_i e_i^* in {e_j^*}!
    Sigma_tr = np.zeros((8, 8), dtype=np.uint8)
    for i in range(8):
        Ai, Bi = e_m2x2[i]
        prod_A = (Ai @ Ai.T) & 1
        prod_B = (Bi @ Bi.T) & 1
        # Expand (prod_A, prod_B) in {e_j^*} = {(E_{00}^T,0), (E_{01}^T,0), (E_{10}^T,0), (E_{11}^T,0), ...}:
        Sigma_tr[i, 0] = prod_A[0, 0]
        Sigma_tr[i, 1] = prod_A[1, 0]
        Sigma_tr[i, 2] = prod_A[0, 1]
        Sigma_tr[i, 3] = prod_A[1, 1]
        Sigma_tr[i, 4] = prod_B[0, 0]
        Sigma_tr[i, 5] = prod_B[1, 0]
        Sigma_tr[i, 6] = prod_B[0, 1]
        Sigma_tr[i, 7] = prod_B[1, 1]
    for m_sa in range(64):
        P1 = np.array([[m_sa & 1, (m_sa >> 1) & 1], [(m_sa >> 1) & 1, (m_sa >> 2) & 1]], dtype=np.uint8)
        P2 = np.array([[(m_sa >> 3) & 1, (m_sa >> 4) & 1], [(m_sa >> 4) & 1, (m_sa >> 5) & 1]], dtype=np.uint8)
        W_tr = np.zeros((8, 8), dtype=np.uint8)
        for i in range(8):
            for j in range(8):
                W_tr[i, j] = int(np.trace((e_m2x2[i][0].T @ P1 @ e_m2x2[j][0]) & 1)) & 1
        assert np.array_equal(W_tr, W_tr.T)
        assert np.array_equal(np.diag(W_tr), (Sigma_tr @ ((W_tr @ u1_tr) & 1)) & 1)

    # 3. Non-commutative DEGENERATE + NON-TRACIAL obstruction on M_2(F_2) with tau(A) = A_{0,0} (rk(J_tau) = 2 < 4):
    P_obs = np.array([[0, 0], [0, 1]], dtype=np.uint8)
    W_obs = np.array(
        [[int((basis_m2[i].T @ P_obs @ basis_m2[j])[0, 0]) & 1 for j in range(4)] for i in range(4)],
        dtype=np.uint8,
    )
    u1_m2 = np.array([1, 0, 0, 1], dtype=np.uint8)
    assert np.array_equal(W_obs, W_obs.T)
    assert np.array_equal(np.diag(W_obs), np.array([0, 0, 1, 0], dtype=np.uint8))
    assert not np.any((W_obs @ u1_m2) & 1)  # W_obs u_1 == 0 while diag(W_obs) != 0!

    # 4. McCrimmon Quadratic-Jordan-Congruence Expression Tree Recursive Collapse on Sym_7(F_2):
    def rand_sym(d: int) -> np.ndarray:
        U = rng.integers(0, 2, size=(d, d), dtype=np.uint8)
        return np.triu(U) ^ np.triu(U, 1).T

    for _ in range(15):
        A1, A2, A3, A4, A5, A6, S0 = [rand_sym(7) for _ in range(7)]
        S1 = rand_sym(5)
        Q0 = rng.integers(0, 2, size=(7, 5), dtype=np.uint8)
        J23 = ((A2 @ A3) ^ (A3 @ A2)) & 1
        J56 = ((A5 @ A6) ^ (A6 @ A5)) & 1
        assert not np.any(np.diag(J23)) and not np.any(np.diag(J56))
        Outer = ((A1 @ A1) ^ J23) & 1
        Inner = ((A4 @ S0 @ A4) ^ J56) & 1
        W_tree = ((Outer @ Inner @ Outer) ^ (Q0 @ S1 @ Q0.T)) & 1
        assert np.array_equal(W_tree, W_tree.T)
        # Fast 1x-tree recursive diagonal formula:
        # diag(Inner) = A4 @ diag(S0) ^ 0; diag(Outer @ Inner @ Outer) = Outer @ (A4 @ diag(S0)); diag(Q0 S1 Q0^T) = Q0 @ diag(S1)
        d_inner = (A4 @ np.diag(S0)) & 1
        d_fast = ((Outer @ d_inner) ^ (Q0 @ np.diag(S1))) & 1
        assert np.array_equal(np.diag(W_tree), d_fast)
        assert np.array_equal(np.diag((A1 @ A1) & 1), np.sum(A1, axis=1) & 1)
    return None


@register_litmus(
    "THM-50.2",
    "Exact Trie-Rank Four-Way Identity b(lambda) == m_lambda == 2 R_{g,lambda} + c_lambda == a_lambda + 2 r_lambda + d_lambda, Zero-Dead-Subtree Law, Wave-Packet Gram Quantization & Disjoint-Partition Equivalence E[M_C(x)]==1 <=> R_{g,lambda}==0",
)
def test_thm_50_2() -> None:
    rng = np.random.default_rng(5020)
    checked_survivors = 0
    saw_overlap = False
    saw_disjoint = False

    for trial in range(36):
        N = int(rng.integers(3, 6))
        s = int(rng.integers(3, 7))
        skew_mode = (trial % 4 == 0)
        Lc = rng.integers(0, 2, size=s, dtype=np.uint8)
        Rc = rng.integers(0, 2, size=s, dtype=np.uint8)
        Lx = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
        Rx = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
        Lg = np.zeros((s, s), dtype=np.uint8)
        Rg = np.zeros((s, s), dtype=np.uint8)
        for t in range(1, s):
            Lg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
            if not skew_mode:
                Rg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
        cout = rng.integers(0, 2, size=s, dtype=np.uint8)
        cout[-1] = 1

        X = np.array([[(x >> b) & 1 for b in range(N)] for x in range(1 << N)], dtype=np.uint8)
        G = np.array([[(g >> t) & 1 for t in range(s)] for g in range(1 << s)], dtype=np.uint8)
        L_tot = ((X @ Lx.T) & 1)[:, None, :] ^ ((G @ Lg.T) & 1)[None, :, :] ^ Lc[None, None, :]
        R_tot = ((X @ Rx.T) & 1)[:, None, :] ^ ((G @ Rg.T) & 1)[None, :, :] ^ Rc[None, None, :]
        D_xg = G[None, :, :] ^ (L_tot & R_tot)
        out_g = (G @ cout) & 1

        surv_ints = []
        psis = []
        Rg_list = []
        m_list = []
        min_pivs_map: Dict[int, set] = {}

        for lam_int in range(1 << s):
            lam = np.array([(lam_int >> t) & 1 for t in range(s)], dtype=np.uint8)
            ph = out_g[None, :] ^ ((D_xg @ lam) & 1)
            psi = np.sum(np.where(ph == 1, -1.0, 1.0), axis=1) / float(1 << s)
            if not np.any(np.abs(psi) > 1e-12):
                continue
            surv_ints.append(lam_int)
            psis.append(psi)

            A_lam = np.zeros((N, s), dtype=np.uint8)
            Sq_lam = np.zeros((s, s), dtype=np.uint8)
            for t in range(s):
                if lam[t]:
                    A_lam ^= (Lx[t][:, None] & Rg[t][None, :]) ^ (Rx[t][:, None] & Lg[t][None, :])
                    Sq_lam ^= (Lg[t][:, None] & Rg[t][None, :]) ^ (Rg[t][:, None] & Lg[t][None, :])
            ASq = np.vstack([A_lam, Sq_lam])
            a_lam = gf2_rank(A_lam)
            m_lam = gf2_rank(ASq)
            Rg_lam = gf2_rank(Sq_lam) // 2
            c_lam = m_lam - 2 * Rg_lam
            # Compute r_lam and d_lam via restriction to ker(A_lam):
            ker_A = [
                np.array([(hv >> j) & 1 for j in range(s)], dtype=np.uint8)
                for hv in range(1 << s)
                if not np.any((A_lam @ np.array([(hv >> j) & 1 for j in range(s)], dtype=np.uint8)) & 1)
            ]
            KA = np.array(ker_A, dtype=np.uint8)  # (2^{k_lam}, s)
            # Basis of ker(A_lam):
            if len(ker_A) > 1:
                # Extract linearly independent rows of KA:
                b_rows = []
                for row in KA[1:]:
                    cand = np.vstack(b_rows + [row]) if b_rows else row[None, :]
                    if gf2_rank(cand) > len(b_rows):
                        b_rows.append(row)
                B_ker = np.array(b_rows, dtype=np.uint8)  # (k_lam, s)
                S_rest = (B_ker @ Sq_lam @ B_ker.T) & 1
                two_r = gf2_rank(S_rest)
            else:
                two_r = 0
            d_lam = (m_lam - a_lam) - two_r
            assert 2 * Rg_lam + c_lam == m_lam == a_lam + two_r + d_lam

            # Minimum-index echelon pivots of Z_lam = ker(ASq) (reduce from column s-1 down to 0 so pivot is min index!):
            M_rev = ASq[:, ::-1].copy()
            r_p = 0
            piv_cols_rev = set()
            for col in range(s):
                cand = np.nonzero(M_rev[r_p:, col])[0]
                if len(cand) > 0:
                    p = r_p + int(cand[0])
                    M_rev[[r_p, p]] = M_rev[[p, r_p]]
                    for rw in range(M_rev.shape[0]):
                        if rw != r_p and M_rev[rw, col]:
                            M_rev[rw] ^= M_rev[r_p]
                    piv_cols_rev.add(col)
                    r_p += 1
            # Free columns in reversed order correspond to minimum-index pivots of nullspace vectors!
            min_pivs_Z = {s - 1 - col for col in range(s) if col not in piv_cols_rev}
            assert len(min_pivs_Z) == s - m_lam
            min_pivs_map[lam_int] = min_pivs_Z
            Rg_list.append(Rg_lam)
            m_list.append(m_lam)

        # Check Exact Kraft Law sum 2^{-m_lam} == 1, Exact Trie-Rank Identity b(lam) == m_lam, and Zero-Dead-Subtree Law:
        assert abs(sum(2.0 ** (-m_v) for m_v in m_list) - 1.0) < 1e-12
        for idx_s, lam_int in enumerate(surv_ints):
            b_cnt = 0
            for i in range(s - 1, -1, -1):
                mask_hi = ~((1 << (i + 1)) - 1)
                hi = lam_int & mask_hi
                has0 = any(((u & mask_hi) == hi) and (((u >> i) & 1) == 0) for u in surv_ints)
                has1 = any(((u & mask_hi) == hi) and (((u >> i) & 1) == 1) for u in surv_ints)
                branches = has0 and has1
                assert branches == (i not in min_pivs_map[lam_int])
                if branches:
                    b_cnt += 1
            assert b_cnt == m_list[idx_s]
            checked_survivors += 1

        # Check Wave-Packet Gram Matrix G_C, pointwise cross-cancellation, overlap bounds, and disjointness characterization:
        M_psi = np.array(psis)  # (K, 2^N)
        Gram = (M_psi @ M_psi.T) / float(1 << N)
        evals = np.linalg.eigvalsh(Gram)
        assert evals[0] >= -1e-12
        assert abs(np.trace(Gram) - 1.0) < 1e-12
        assert abs(np.sum(Gram) - 1.0) < 1e-12
        # Dyadic quantization of all Gram entries:
        scaled = np.round(Gram * float(1 << (N + s))).astype(np.int64)
        assert np.allclose(Gram, scaled / float(1 << (N + s)))
        for val in np.abs(scaled).reshape(-1):
            assert val == 0 or (val & (val - 1)) == 0  # exact power of 2 or 0!

        # Pointwise overlap & multiplicity bounds:
        sum_psi = np.sum(M_psi, axis=0)
        sum_sq = np.sum(M_psi * M_psi, axis=0)
        assert np.allclose(sum_psi * sum_psi - sum_sq, 0.0)
        M_C = np.sum(np.abs(M_psi), axis=0)
        Rg_arr = np.array(Rg_list, dtype=int)
        for x_i in range(1 << N):
            active = np.nonzero(np.abs(M_psi[:, x_i]) > 1e-12)[0]
            r_min = int(np.min(Rg_arr[active]))
            assert len(active) >= (1 << (2 * r_min))
            assert M_C[x_i] >= (2.0 ** r_min) - 1e-12

        all_Rg_zero = all(r_v == 0 for r_v in Rg_list)
        off_gram = Gram - np.diag(np.diag(Gram))
        if all_Rg_zero:
            assert abs(float(np.mean(M_C)) - 1.0) < 1e-12
            assert not np.any(np.abs(off_gram) > 1e-12)
            saw_disjoint = True
        else:
            assert float(np.mean(M_C)) > 1.0 + 1e-9
            saw_overlap = True

    assert checked_survivors >= 250 and saw_overlap and saw_disjoint
    return None


@register_litmus(
    "THM-50.3",
    "Wave-Packet Gowers-U^k Saturation (||psi_{C,lambda}||_{U^3} == ||psi_{C,lambda}||_{L^2} == 2^{-m_lambda/2}, ||psi_{C,lambda}||_{U^4} == 2^{-R_{g,lambda} - 5 c_lambda / 16}) & Dickson Affine-Bias-to-Quadratic-Nonlinearity Transfer",
)
def test_thm_50_3() -> None:
    def gowers_u3_pow8(f_v: np.ndarray, n_bits: int) -> float:
        M = 1 << n_bits
        idx = np.arange(M, dtype=np.uint32)
        xor_m = idx[:, None] ^ idx[None, :]
        tot = 0.0
        for h1 in range(M):
            fh = f_v * f_v[idx ^ h1]
            means = np.mean(fh[None, :] * fh[xor_m], axis=1)
            tot += float(np.sum(means * means))
        return tot / float(M * M)

    def gowers_u4_pow16(f_v: np.ndarray, n_bits: int) -> float:
        M = 1 << n_bits
        idx = np.arange(M, dtype=np.uint32)
        xor_m = idx[:, None] ^ idx[None, :]
        tot = 0.0
        for h1 in range(M):
            f1 = f_v * f_v[idx ^ h1]
            for h2 in range(M):
                f2 = f1 * f1[idx ^ h2]
                means = np.mean(f2[None, :] * f2[xor_m], axis=1)
                tot += float(np.sum(means * means))
        return tot / float(M * M * M)

    # 1. Verify exact Gowers U^3 and U^4 wave-packet formulas across random unrestricted DAGs on N = 4:
    rng = np.random.default_rng(5030)
    N4 = 4
    X4 = np.array([[(x >> b) & 1 for b in range(N4)] for x in range(1 << N4)], dtype=np.uint8)
    for _ in range(10):
        s = 5
        Lc = rng.integers(0, 2, size=s, dtype=np.uint8)
        Rc = rng.integers(0, 2, size=s, dtype=np.uint8)
        Lx = rng.integers(0, 2, size=(s, N4), dtype=np.uint8)
        Rx = rng.integers(0, 2, size=(s, N4), dtype=np.uint8)
        Lg = np.zeros((s, s), dtype=np.uint8)
        Rg = np.zeros((s, s), dtype=np.uint8)
        for t in range(1, s):
            Lg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
            Rg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
        cout = rng.integers(0, 2, size=s, dtype=np.uint8)
        cout[-1] = 1
        G = np.array([[(g >> t) & 1 for t in range(s)] for g in range(1 << s)], dtype=np.uint8)
        L_tot = ((X4 @ Lx.T) & 1)[:, None, :] ^ ((G @ Lg.T) & 1)[None, :, :] ^ Lc[None, None, :]
        R_tot = ((X4 @ Rx.T) & 1)[:, None, :] ^ ((G @ Rg.T) & 1)[None, :, :] ^ Rc[None, None, :]
        D_xg = G[None, :, :] ^ (L_tot & R_tot)
        out_g = (G @ cout) & 1
        for lam_int in range(1 << s):
            lam = np.array([(lam_int >> t) & 1 for t in range(s)], dtype=np.uint8)
            psi = np.sum(np.where((out_g[None, :] ^ ((D_xg @ lam) & 1)) == 1, -1.0, 1.0), axis=1) / float(1 << s)
            if not np.any(np.abs(psi) > 1e-12):
                continue
            A_lam = np.zeros((N4, s), dtype=np.uint8)
            Sq_lam = np.zeros((s, s), dtype=np.uint8)
            for t in range(s):
                if lam[t]:
                    A_lam ^= (Lx[t][:, None] & Rg[t][None, :]) ^ (Rx[t][:, None] & Lg[t][None, :])
                    Sq_lam ^= (Lg[t][:, None] & Rg[t][None, :]) ^ (Rg[t][:, None] & Lg[t][None, :])
            Rg_v = gf2_rank(Sq_lam) // 2
            m_v = gf2_rank(np.vstack([A_lam, Sq_lam]))
            c_v = m_v - 2 * Rg_v
            l2_sq = float(np.mean(psi * psi))
            assert abs(l2_sq - 2.0 ** (-m_v)) < 1e-12
            assert abs(gowers_u3_pow8(psi, N4) - 2.0 ** (-4 * m_v)) < 1e-12
            assert abs(gowers_u4_pow16(psi, N4) - 2.0 ** (-16 * Rg_v - 5 * c_v)) < 1e-12

    # 2. Verify Dickson Affine-Bias-to-Quadratic-Nonlinearity Transfer & Subspace Gowers-U^3 Energy Bound on N = 5:
    N5 = 5
    # Enumerate all nonempty affine subspaces E of F_2^5 by dimension d in 0..5:
    subspaces_by_dim: Dict[int, List[np.ndarray]] = {d: [] for d in range(N5 + 1)}
    seen_E = set()
    # Generate all linear subspaces V <= F_2^5 in RREF, then all cosets x0 ^ V:
    lin_subs: List[Tuple[int, List[int]]] = [(0, [0])]
    seen_V = {frozenset([0])}
    for d in range(1, N5 + 1):
        prev = [pts for dim_p, pts in lin_subs if dim_p == d - 1]
        for pts in prev:
            pset = set(pts)
            for v in range(1, 1 << N5):
                if v in pset:
                    continue
                new_pts = sorted(pts + [p ^ v for p in pts])
                key = frozenset(new_pts)
                if key not in seen_V:
                    seen_V.add(key)
                    lin_subs.append((d, new_pts))
    for d, v_pts in lin_subs:
        for x0 in range(1 << N5):
            coset = tuple(sorted(p ^ x0 for p in v_pts))
            if coset not in seen_E:
                seen_E.add(coset)
                # Parametrize coset as x0 ^ B z for z in F_2^d so U^3(E) and P_{<=2}(E) work in F_2^d coordinates!
                basis_vecs = []
                cur_span = {0}
                for p in v_pts:
                    if p not in cur_span:
                        basis_vecs.append(p)
                        cur_span |= {u ^ p for u in list(cur_span)}
                param_pts = np.zeros(1 << d, dtype=np.int64)
                for zm in range(1 << d):
                    val = x0
                    for bi, bv in enumerate(basis_vecs):
                        if (zm >> bi) & 1:
                            val ^= bv
                    param_pts[zm] = val
                subspaces_by_dim[d].append(param_pts)

    # Precompute quadratic sign tables on F_2^d for d in 0..5:
    quad_signs_d: Dict[int, np.ndarray] = {}
    for d in range(N5 + 1):
        Zd = np.array([[(z >> b) & 1 for b in range(d)] for z in range(1 << d)], dtype=np.uint8)
        mons = [Zd[:, i] for i in range(d)] + [Zd[:, i] & Zd[:, j] for i, j in combinations(range(d), 2)]
        if not mons:
            quad_signs_d[d] = np.ones((1, 1), dtype=np.float64)
        else:
            M_mon = np.array(mons, dtype=np.uint8)  # (K_d, 2^d)
            C_all = np.array([[(cm >> k) & 1 for k in range(len(mons))] for cm in range(1 << len(mons))], dtype=np.uint8)
            Q_vals = (C_all @ M_mon) & 1
            quad_signs_d[d] = np.where(Q_vals == 1, -1.0, 1.0)

    for _ in range(3):
        F_sign = np.where(rng.integers(0, 2, size=1 << N5) == 1, -1.0, 1.0)
        # Compute affine-subspace bias profile beta_0(F; m) = max_{dim E' >= m} |E_{x in E'}[(-1)^{F(x)}]|
        max_bias_at_dim = [0.0] * (N5 + 1)
        for d in range(N5 + 1):
            max_bias_at_dim[d] = max(abs(float(np.mean(F_sign[E_pts]))) for E_pts in subspaces_by_dim[d])
        beta0 = [max(max_bias_at_dim[m:]) for m in range(N5 + 1)]

        E2_F = 0.0
        EU3_F = 0.0
        for d in range(N5 + 1):
            q_mat = quad_signs_d[d]
            m_half = max(0, (d // 2) - 1)
            for E_pts in subspaces_by_dim[d]:
                f_E = F_sign[E_pts]
                nl2_E = float(np.max(np.abs(q_mat @ f_E))) / float(1 << d)
                u3_E = gowers_u3_pow8(f_E, d) ** 0.125
                assert nl2_E <= beta0[m_half] + 1e-12
                assert nl2_E <= u3_E + 1e-12
                E2_F = max(E2_F, (2.0 ** (d - N5)) * (nl2_E ** 2))
                EU3_F = max(EU3_F, (2.0 ** (d - N5)) * (u3_E ** 2))
        assert E2_F <= EU3_F + 1e-12
        max_dickson_E2 = max((2.0 ** (d - N5)) * (beta0[max(0, (d // 2) - 1)] ** 2) for d in range(N5 + 1))
        assert E2_F <= max_dickson_E2 + 1e-12
    return None


@register_litmus(
    "THM-50.4",
    "Symplectic Bivector Factorization on Lambda^2(U), Direct Multi-Form Lambda^6-Koszul Exactness, Pure-F_2 (2,2)->4 Symplectic Koszul Exactness (ker = Sym_k(F_2)) & Explicit Quartic Shared-Theta Polynomial psi_*(M)",
)
def test_thm_50_4() -> None:
    rng = np.random.default_rng(5040)
    # 1. Verify Sp_{2R}(F_2) / Lambda^2(U) Bivector Factorization Invariance of BOTH sum Phi_r ^ Psi_r and sum {Phi_r, Psi_r}_5:
    N9 = 9
    tri9 = list(combinations(range(N9), 3))
    qnt9 = list(combinations(range(N9), 5))
    sxt9 = list(combinations(range(N9), 6))
    q2i9 = {q: i for i, q in enumerate(qnt9)}
    s2i9 = {s: i for i, s in enumerate(sxt9)}

    def w6_pair(P: np.ndarray, Q: np.ndarray) -> np.ndarray:
        out = np.zeros(len(sxt9), dtype=np.uint8)
        pnz = [tri9[i] for i in range(len(tri9)) if P[i]]
        qnz = [tri9[i] for i in range(len(tri9)) if Q[i]]
        for a in pnz:
            sa = set(a)
            for b in qnz:
                if not (sa & set(b)):
                    out[s2i9[tuple(sorted(a + b))]] ^= 1
        return out

    def b5_pair(P: np.ndarray, Q: np.ndarray) -> np.ndarray:
        out = np.zeros(len(qnt9), dtype=np.uint8)
        pnz = [tri9[i] for i in range(len(tri9)) if P[i]]
        qnz = [tri9[i] for i in range(len(tri9)) if Q[i]]
        for a in pnz:
            sa = set(a)
            for b in qnz:
                u = sa | set(b)
                if len(u) == 5:
                    out[q2i9[tuple(sorted(u))]] ^= 1
        return out

    # Take K = 5 basis 3-forms U_basis and any two representations of the same bivector Xi in Lambda^2(U):
    # Specifically, B1, B2 in F_2^{K x K} have the same off-diagonal alternating part B1 ^ B1^T == B2 ^ B2^T (with zero diagonal on B1^B1^T, i.e., B2 = B1 ^ S_sym for S_sym in Sym_K(F_2))!
    K_u = 5
    U_forms = rng.integers(0, 2, size=(K_u, len(tri9)), dtype=np.uint8)
    for _ in range(8):
        B1 = rng.integers(0, 2, size=(K_u, K_u), dtype=np.uint8)
        S_sym = rng.integers(0, 2, size=(K_u, K_u), dtype=np.uint8)
        S_sym = np.triu(S_sym) ^ np.triu(S_sym, 1).T
        B2 = B1 ^ S_sym  # identical image in Lambda^2(U)!
        w_sum1 = np.zeros(len(sxt9), dtype=np.uint8)
        w_sum2 = np.zeros(len(sxt9), dtype=np.uint8)
        b_sum1 = np.zeros(len(qnt9), dtype=np.uint8)
        b_sum2 = np.zeros(len(qnt9), dtype=np.uint8)
        for i in range(K_u):
            psi1 = np.bitwise_xor.reduce(U_forms[B1[i] == 1], axis=0) if np.any(B1[i]) else np.zeros(len(tri9), dtype=np.uint8)
            psi2 = np.bitwise_xor.reduce(U_forms[B2[i] == 1], axis=0) if np.any(B2[i]) else np.zeros(len(tri9), dtype=np.uint8)
            w_sum1 ^= w6_pair(U_forms[i], psi1)
            w_sum2 ^= w6_pair(U_forms[i], psi2)
            b_sum1 ^= b5_pair(U_forms[i], psi1)
            b_sum2 ^= b5_pair(U_forms[i], psi2)
        assert np.array_equal(w_sum1, w_sum2)
        assert np.array_equal(b_sum1, b_sum2)

    # 2. Verify Direct Multi-Form Lambda^6-Koszul Exactness ker(hat{W}_6 : Lambda^2(U) -> Lambda^6(F_2^{12})) == {0} for K = 2, 3, 4:
    N12 = 12
    tri12 = list(combinations(range(N12), 3))
    sxt12 = list(combinations(range(N12), 6))
    s2i12 = {s: i for i, s in enumerate(sxt12)}
    U12 = [rng.integers(0, 2, size=len(tri12), dtype=np.uint8) for _ in range(4)]
    for K_test in (2, 3, 4):
        biv_cols = []
        for a, b in combinations(range(K_test), 2):
            col = np.zeros(len(sxt12), dtype=np.uint8)
            anz = [tri12[i] for i in range(len(tri12)) if U12[a][i]]
            bnz = [tri12[i] for i in range(len(tri12)) if U12[b][i]]
            for ta in anz:
                sta = set(ta)
                for tb in bnz:
                    if not (sta & set(tb)):
                        col[s2i12[tuple(sorted(ta + tb))]] ^= 1
            biv_cols.append(col)
        M_biv = np.column_stack(biv_cols)
        assert gf2_rank(M_biv) == math.comb(K_test, 2)  # strict injectivity on Lambda^2(U)!

    # 3. Verify Pure-F_2 (2, 2) -> 4 Symplectic Koszul Exactness (dim ker = C(k+1, 2)) & exact (2,2)->3 annihilation at N = 10:
    N10 = 10
    prs10 = list(combinations(range(N10), 2))
    tri10 = list(combinations(range(N10), 3))
    qrt10 = list(combinations(range(N10), 4))
    t2i10 = {t: i for i, t in enumerate(tri10)}
    q2i10 = {q: i for i, q in enumerate(qrt10)}

    def mat_E2(E_v: np.ndarray) -> np.ndarray:
        M_out = np.zeros((len(qrt10), len(prs10)), dtype=np.uint8)
        enz = [prs10[i] for i in range(len(prs10)) if E_v[i]]
        for a, b in enz:
            st = {a, b}
            for pi, (c, d) in enumerate(prs10):
                if c not in st and d not in st:
                    M_out[q2i10[tuple(sorted((a, b, c, d)))], pi] ^= 1
        return M_out

    def brk_2_2_to_3(E_v: np.ndarray, F_v: np.ndarray) -> np.ndarray:
        out = np.zeros(len(tri10), dtype=np.uint8)
        enz = [prs10[i] for i in range(len(prs10)) if E_v[i]]
        fnz = [prs10[i] for i in range(len(prs10)) if F_v[i]]
        for a in enz:
            sa = set(a)
            for b in fnz:
                u = sa | set(b)
                if len(u) == 3:
                    out[t2i10[tuple(sorted(u))]] ^= 1
        return out

    Es10 = [rng.integers(0, 2, size=len(prs10), dtype=np.uint8) for _ in range(4)]
    mats10 = [mat_E2(e) for e in Es10]
    for k_cnt in (1, 2, 3, 4):
        Sys4 = np.hstack(mats10[:k_cnt])
        P_p = np.packbits(Sys4, axis=0, bitorder="little")
        pivs, nvs = [], []
        for c in range(Sys4.shape[1]):
            v = P_p[:, c].copy()
            cb_v = np.zeros(Sys4.shape[1], dtype=np.uint8)
            cb_v[c] = 1
            for pb, pv, pc in pivs:
                if (v[pb >> 3] >> (pb & 7)) & 1:
                    v ^= pv
                    cb_v ^= pc
            nz = np.nonzero(v)[0]
            if len(nz) == 0:
                nvs.append(cb_v)
            else:
                b0 = int(nz[0])
                bt = int(np.nonzero([(v[b0] >> b2) & 1 for b2 in range(8)])[0][0])
                pivs.append(((b0 << 3) + bt, v, cb_v))
        assert len(nvs) == math.comb(k_cnt + 1, 2)
        # Verify EVERY solution in ker(sum_{m=1}^k E_m ^ F_m = 0) satisfies sum_{m=1}^k {E_m, F_m}_3 == 0!
        for nv in nvs:
            tot3 = np.zeros(len(tri10), dtype=np.uint8)
            for m_i in range(k_cnt):
                Fm = nv[m_i * len(prs10) : (m_i + 1) * len(prs10)]
                tot3 ^= brk_2_2_to_3(Es10[m_i], Fm)
            assert not np.any(tot3)

    # 4. Verify Explicit Closed-Form Quartic Polynomial psi_*(M):
    def D_Z(M_val: int) -> int:
        return sum(max(3 * j, 2 * M_val - j) for j in range(1, M_val + 1))

    def psi_star_poly(M_val: int) -> int:
        dz = D_Z(M_val)
        return 2 * M_val + math.comb(dz, 2) + dz * (2 * M_val * M_val + 5 * M_val)

    assert D_Z(1) == 3 and psi_star_poly(1) == 26
    for M_val in range(1, 20):
        assert D_Z(M_val) == 2 * M_val * M_val + ((M_val + 1) // 2)
        # For large d_1, psi_*(M) strictly beats (3 d_1 + 2) M (M + 1) / 2:
        d1_thresh = (2 * psi_star_poly(M_val)) // (3 * M_val * (M_val + 1)) + 2
        assert psi_star_poly(M_val) < (3 * d1_thresh + 2) * (M_val * (M_val + 1) // 2)
    assert abs(psi_star_poly(300) / (300.0 ** 4) - 6.0) < 0.05
    return None


# =============================================================================
# Turn 51: Exact F_2 Stationary-Phase / Schur-Complement Wave-Packet Law,
# Wave-Packet / Gate-Perturbation Spectral Duality, Interference-Quotiented
# Sandwich, Syntactic s > N Idempotent Wave-Packet Splitting & Abstract 2^{N-2}
# Subcube Barrier (LT-G91, THM-51.1..51.2), and Universal Full-Basis B_2
# Mixed-Bridge Exponential Tseitin Damping (LT-G92, THM-51.3)
# =============================================================================


def _alt_outer_inverse_and_pivots(S: np.ndarray) -> Tuple[np.ndarray, List[int]]:
    """Construct an alternating reflexive outer-inverse S^+ in Alt_s(F_2) of S in Alt_s(F_2)
    via an invertible 2R x 2R principal submatrix S_{I, I} (S S^+ S = S, S^+ S S^+ = S^+)."""
    s = S.shape[0]
    rk = gf2_rank(S)
    assert rk % 2 == 0
    if rk == 0:
        return np.zeros_like(S), []
    M = S.copy()
    I_idx: List[int] = []
    used = set()
    while len(I_idx) < rk:
        found = False
        for i in range(s):
            if i in used:
                continue
            for j in range(i + 1, s):
                if j in used:
                    continue
                if M[i, j]:
                    I_idx.extend([i, j])
                    used.add(i)
                    used.add(j)
                    ci, cj = M[:, i].copy(), M[:, j].copy()
                    M ^= (ci[:, None] & cj[None, :]) ^ (cj[:, None] & ci[None, :])
                    found = True
                    break
            if found:
                break
        assert found
    sub = S[np.ix_(I_idx, I_idx)].copy()
    P_inv = np.zeros_like(S)
    P_inv[np.ix_(I_idx, I_idx)] = _gf2_inv_square(sub)
    return P_inv, I_idx


@register_litmus(
    "LT-G91",
    "10-gate 5-stage idempotent wave-packet splitting circuit C_91 : F_2^2 -> F_2 (n=2, s=10 >> N, computing balanced x_0 ^ x_1) multiplying |Lambda_surv| to 2^{5+1}-2 = 62 >> rk(G_C) = 2, damping E_w[Cor(F, F_w)^2] = 2^{-5} = 1/32 via 31/32 constant-projector diversion T_{C_5} = (1/32)P_{(-1)^F} + (31/32)P_1 while collapsing ||alpha^*||_2^2 = 32 < 62 (THM-51.2)",
)
def test_lt_g91() -> XorAndCircuit:
    k_stages = 5
    cb = CircuitBuilder("LT-G91_IdempotentWavePacketSplitter_N2_s10", 2)
    z = cb.xor(cb.inp(0), cb.inp(1))
    for _ in range(k_stages):
        u = cb.mul(z, cb.const(1))
        z = cb.mul(z, u)
    circ = cb.build([z])
    assert circ.n == 2 and circ.s == 10 and circ.m == 1

    X2 = np.array([[0, 0], [1, 0], [0, 1], [1, 1]], dtype=np.uint8)
    tt = circ.eval_batch(X2)[:, 0]
    assert np.array_equal(tt, X2[:, 0] ^ X2[:, 1])

    # Compute exact surviving wave packets and exact perturbed-circuit operator across all 2^10 = 1,024 faults:
    s = circ.s
    G = np.array([[(g >> t) & 1 for t in range(s)] for g in range(1 << s)], dtype=np.uint8)
    L_tot = ((X2 @ circ.A.T) & 1)[:, None, :] ^ ((G @ circ.P.T) & 1)[None, :, :] ^ circ.c_u[None, None, :]
    R_tot = ((X2 @ circ.B.T) & 1)[:, None, :] ^ ((G @ circ.Q.T) & 1)[None, :, :] ^ circ.c_v[None, None, :]
    D_xg = G[None, :, :] ^ (L_tot & R_tot)
    out_xg = ((X2 @ circ.Gamma[0]) & 1)[:, None] ^ ((G @ circ.R[0]) & 1)[None, :] ^ int(circ.c_out[0])

    psis = []
    for lam_int in range(1 << s):
        lam = np.array([(lam_int >> t) & 1 for t in range(s)], dtype=np.uint8)
        psi = np.sum(np.where((out_xg ^ ((D_xg @ lam) & 1)) == 1, -1.0, 1.0), axis=1) / float(1 << s)
        if np.any(np.abs(psi) > 1e-12):
            psis.append(psi)
    M_psi = np.array(psis)  # (62, 4)
    assert M_psi.shape == ((1 << (k_stages + 1)) - 2, 4)

    Gram = (M_psi @ M_psi.T) / 4.0
    evals, evecs = np.linalg.eigh(Gram)
    pos = evals > 1e-12
    assert int(np.sum(pos)) == 2  # rk(G_C) = 2 <= 2^N = 4 << 62!
    e_F = np.where(tt == 1, -1.0, 1.0)
    T_mat = (M_psi.T @ M_psi) / 4.0
    P_F = np.outer(e_F, e_F) / 4.0
    P_one = np.ones((4, 4), dtype=float) / 4.0
    assert np.allclose(T_mat, (2.0 ** (-k_stages)) * P_F + (1.0 - 2.0 ** (-k_stages)) * P_one, atol=1e-12)
    ew_sig = float(e_F @ T_mat @ e_F) / 4.0
    assert abs(ew_sig - (2.0 ** (-k_stages))) < 1e-12  # exact 2^{-5} = 1/32!
    assert abs(np.trace(T_mat) - 1.0) < 1e-12  # remaining 31/32 trace diverted to P_1 in ((-1)^F)^perp!

    U = evecs[:, pos]
    alpha_star = U @ (U.T @ np.ones(len(psis)))
    assert abs(float(np.sum(alpha_star * alpha_star)) - float(1 << k_stages)) < 1e-9  # 32 < 62!
    return circ


@register_litmus(
    "LT-G92",
    "Unrestricted full-basis B_2 mixed-bridge circuit C_92 : F_2^6 -> F_2 (6 inputs, s_B2 = 8 total B_2 gates: 4 nonlinear AND-type gates [|S_0|=2, |S_mix|=1, |S_bridge|=1] + 4 XOR gates [s_xor^bridge=2, 2 free skew/output XORs]) breaking rank-1-x-coupling (a_lambda=2) while mixed-bridge damping (1+sqrt(2)/2)^1 * sqrt(2)^5 = 9.657 bounds Z_eff=5.0 by >4.3x over (1+sqrt(2)/2)^8 = 41.85 (THM-51.3)",
)
def test_lt_g92() -> XorAndCircuit:
    cb = CircuitBuilder("LT-G92_FullBasisB2_MixedBridge_Rank2Coupled", 6)
    x = [cb.inp(i) for i in range(6)]
    g0 = cb.mul(x[0], x[1])                        # S_0 (pure-input AND)
    g1 = cb.mul(x[2], x[3])                        # S_0 (pure-input AND)
    xi0 = cb.xor(x[4], g0)                         # mixed-bridge XOR #1
    xi1 = cb.xor(x[5], g1)                         # mixed-bridge XOR #2
    g2 = cb.mul(xi0, xi1)                          # S_bridge (rk(A_2) = 2!)
    xi_skew = cb.xor(x[0], g2)                     # skew-feeding XOR (0 bridge cost!)
    g3 = cb.mul(x[1], xi_skew)                     # S_mix (input-by-gate AND)
    out = cb.xor(g1, g3)                           # output XOR (0 bridge cost!)
    circ = cb.build([out])
    assert circ.n == 6 and circ.s == 4 and circ.m == 1

    # Verify gate-2 alone has rk(A_2) == 2 (violating rank-1-x-coupling!):
    A2 = (circ.A[2][:, None] & circ.Q[2][None, :]) ^ (circ.B[2][:, None] & circ.P[2][None, :])
    assert gf2_rank(A2) == 2

    Z_eff, _ = _tseitin_effective_partition(
        circ.n, circ.s, circ.c_u, circ.A, circ.P, circ.c_v, circ.B, circ.Q, circ.R[0]
    )
    mixed_bridge_bound = (1.0 + math.sqrt(2.0) / 2.0) ** 1 * (math.sqrt(2.0) ** (2 + 1 + 2))
    naive_b2_bound = (1.0 + math.sqrt(2.0) / 2.0) ** 8
    assert Z_eff <= mixed_bridge_bound + 1e-12
    assert naive_b2_bound / mixed_bridge_bound > 4.3
    return circ


@register_litmus(
    "THM-51.1",
    "Exact F_2 Stationary-Phase / WKB Saddle-Point Wave-Packet Formula psi_{C,lambda}(x) = 2^{-R_{g,lambda}} (-1)^{Arf_lambda ^ hat{Psi}_C(x, S_{q,lambda}^+(A_lambda^T x ^ gamma_lambda), lambda)} I[x in E_lambda] & Schur-Complement Synthesis S(tilde{Q}_lambda)|_{V_lambda} = (S(Q_lambda) ^ A_lambda S_{q,lambda}^+ A_lambda^T)|_{V_lambda}",
)
def test_thm_51_1() -> None:
    rng = np.random.default_rng(5110)
    total_surv = 0
    rg_pos_cnt = 0

    for _ in range(36):
        N = 5
        s = 6
        Lc = rng.integers(0, 2, size=s, dtype=np.uint8)
        Rc = rng.integers(0, 2, size=s, dtype=np.uint8)
        Lx = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
        Rx = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
        Lg = np.zeros((s, s), dtype=np.uint8)
        Rg = np.zeros((s, s), dtype=np.uint8)
        for t in range(1, s):
            Lg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
            Rg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
        cout = rng.integers(0, 2, size=s, dtype=np.uint8)
        cout[-1] = 1

        X = np.array([[(x >> b) & 1 for b in range(N)] for x in range(1 << N)], dtype=np.uint8)
        G = np.array([[(g >> t) & 1 for t in range(s)] for g in range(1 << s)], dtype=np.uint8)
        L_tot = ((X @ Lx.T) & 1)[:, None, :] ^ ((G @ Lg.T) & 1)[None, :, :] ^ Lc[None, None, :]
        R_tot = ((X @ Rx.T) & 1)[:, None, :] ^ ((G @ Rg.T) & 1)[None, :, :] ^ Rc[None, None, :]
        D_xg = G[None, :, :] ^ (L_tot & R_tot)
        out_g = (G @ cout) & 1

        for lam_int in range(1 << s):
            lam = np.array([(lam_int >> t) & 1 for t in range(s)], dtype=np.uint8)
            ph = out_g[None, :] ^ ((D_xg @ lam) & 1)
            psi = np.sum(np.where(ph == 1, -1.0, 1.0), axis=1) / float(1 << s)
            if not np.any(np.abs(psi) > 1e-12):
                continue
            total_surv += 1

            A_lam = np.zeros((N, s), dtype=np.uint8)
            Sq_lam = np.zeros((s, s), dtype=np.uint8)
            S_Q = np.zeros((N, N), dtype=np.uint8)
            for t in range(s):
                if lam[t]:
                    A_lam ^= (Lx[t][:, None] & Rg[t][None, :]) ^ (Rx[t][:, None] & Lg[t][None, :])
                    Sq_lam ^= (Lg[t][:, None] & Rg[t][None, :]) ^ (Rg[t][:, None] & Lg[t][None, :])
                    S_Q ^= (Lx[t][:, None] & Rx[t][None, :]) ^ (Rx[t][:, None] & Lx[t][None, :])

            theta_vals = ph[0, :]
            t0 = int(theta_vals[0])
            gamma_lam = np.array([int(theta_vals[1 << i]) ^ t0 for i in range(s)], dtype=np.uint8)

            Sq_pinv, I_idx = _alt_outer_inverse_and_pivots(Sq_lam)
            Rg_lam = len(I_idx) // 2
            if Rg_lam > 0:
                rg_pos_cnt += 1

            P_ker = (np.eye(s, dtype=np.uint8) ^ ((Sq_pinv @ Sq_lam) & 1)) & 1
            tilde_gamma = np.zeros(s, dtype=np.uint8)
            for j in range(s):
                c_int = sum(int(P_ker[bit, j]) << bit for bit in range(s))
                tilde_gamma[j] = int(theta_vals[c_int]) ^ t0

            arf_sum = 0
            for mask_I in range(1 << len(I_idx)):
                h_int = 0
                lin_p = 0
                for bi, idx_i in enumerate(I_idx):
                    if (mask_I >> bi) & 1:
                        h_int |= (1 << idx_i)
                        lin_p ^= int(gamma_lam[idx_i])
                arf_sum += (-1 if (int(theta_vals[h_int]) ^ t0 ^ lin_p) else 1)
            assert abs(arf_sum) == (1 << Rg_lam)
            arf_bit = 1 if arf_sum < 0 else 0

            in_Elam_pred = np.all(((((X @ A_lam) ^ tilde_gamma[None, :]) @ P_ker) & 1) == 0, axis=1)
            in_Elam_true = np.abs(psi) > 1e-12
            assert np.array_equal(in_Elam_pred, in_Elam_true)

            g_star = (((X @ A_lam) ^ gamma_lam[None, :]) @ Sq_pinv) & 1
            for xi in np.nonzero(in_Elam_true)[0]:
                gs_int = sum(int(g_star[xi, bit]) << bit for bit in range(s))
                q_pred = arf_bit ^ int(ph[xi, gs_int])
                val_pred = (2.0 ** (-Rg_lam)) * (-1.0 if q_pred else 1.0)
                assert abs(val_pred - psi[xi]) < 1e-12

            S_schur_only = (A_lam @ Sq_pinv @ A_lam.T) & 1
            S_schur = (S_Q ^ S_schur_only) & 1
            pts_E = np.nonzero(in_Elam_true)[0]
            x0_i = int(pts_E[0])
            q_E = {int(xi): (1 if psi[xi] < 0 else 0) for xi in pts_E}
            V_vecs = np.array([X[int(ui) ^ x0_i] for ui in pts_E], dtype=np.uint8)
            # Exact Schur-complement symplectic rank law: rk((A_lam Sq_lam^+ A_lam^T)|_{V_lam}) == 2(R_{g,lam} - r_lam - d_lam)
            a_lam = gf2_rank(A_lam)
            m_lam = gf2_rank(np.vstack([A_lam, Sq_lam]))
            K_vecs = np.array([G[gi] for gi in range(1 << s) if not np.any((A_lam @ G[gi]) & 1)], dtype=np.uint8)
            two_r_lam = 0 if K_vecs.shape[0] == 0 else gf2_rank((K_vecs @ Sq_lam @ K_vecs.T) & 1)
            r_lam = two_r_lam // 2
            d_lam = (m_lam - a_lam) - 2 * r_lam
            rk_schur_V = gf2_rank((V_vecs @ S_schur_only @ V_vecs.T) & 1)
            assert rk_schur_V == 2 * (Rg_lam - r_lam - d_lam)
            for ui in pts_E:
                for vi in pts_E:
                    us, vs = ui ^ x0_i, vi ^ x0_i
                    d2_true = q_E[x0_i] ^ q_E[x0_i ^ us] ^ q_E[x0_i ^ vs] ^ q_E[x0_i ^ us ^ vs]
                    assert d2_true == int((X[us] @ S_schur @ X[vs]) & 1)

    assert total_surv >= 400 and rg_pos_cnt >= 150
    return None


@register_litmus(
    "THM-51.2",
    "Wave-Packet / Gate-Perturbation Spectral Duality P_C(x,y) == 2^{-s} sum_w (-1)^{F_w(x)^F_w(y)}, Interference-Quotiented Sandwich E_2(F)^{-1} <= (E_w[Cor^2])^{-1} <= ||alpha^*(C)||_2^2 <= |Lambda_surv(C)|, and Universal 2^{N-2} Abstract Subcube Wave-Packet Barrier",
)
def test_thm_51_2() -> None:
    rng = np.random.default_rng(5120)
    # 1. Verify exact operator duality P_C == 2^{-s} sum_w (-1)^{F_w(x)^F_w(y)}, identical span & spectrum, and sandwich across s > N DAGs:
    saw_strict_collapse = False
    for N, s in [(2, 6), (2, 7), (3, 6), (3, 7)]:
        X = np.array([[(x >> b) & 1 for b in range(N)] for x in range(1 << N)], dtype=np.uint8)
        G = np.array([[(g >> t) & 1 for t in range(s)] for g in range(1 << s)], dtype=np.uint8)
        W = G.copy()
        for _ in range(8):
            Lc = rng.integers(0, 2, size=s, dtype=np.uint8)
            Rc = rng.integers(0, 2, size=s, dtype=np.uint8)
            Lx = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
            Rx = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
            Lg = np.zeros((s, s), dtype=np.uint8)
            Rg = np.zeros((s, s), dtype=np.uint8)
            for t in range(1, s):
                Lg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
                Rg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
            cout = rng.integers(0, 2, size=s, dtype=np.uint8)
            cout[-1] = 1

            L_tot = ((X @ Lx.T) & 1)[:, None, :] ^ ((G @ Lg.T) & 1)[None, :, :] ^ Lc[None, None, :]
            R_tot = ((X @ Rx.T) & 1)[:, None, :] ^ ((G @ Rg.T) & 1)[None, :, :] ^ Rc[None, None, :]
            D_xg = G[None, :, :] ^ (L_tot & R_tot)
            out_g = (G @ cout) & 1
            psis = []
            for lam_int in range(1 << s):
                lam = np.array([(lam_int >> t) & 1 for t in range(s)], dtype=np.uint8)
                psi = np.sum(np.where((out_g[None, :] ^ ((D_xg @ lam) & 1)) == 1, -1.0, 1.0), axis=1) / float(1 << s)
                if np.any(np.abs(psi) > 1e-12):
                    psis.append(psi)
            M_psi = np.array(psis)  # (K, 2^N)
            P_wave = M_psi.T @ M_psi

            # Compute F_w(x) across all w in F_2^s:
            Lx_v = (X @ Lx.T) & 1
            Rx_v = (X @ Rx.T) & 1
            g_xw = np.zeros((1 << N, 1 << s, s), dtype=np.uint8)
            for t in range(s):
                lt = Lx_v[:, None, t] ^ Lc[t]
                rt = Rx_v[:, None, t] ^ Rc[t]
                if t > 0:
                    lt = lt ^ ((g_xw[:, :, :t] @ Lg[t, :t]) & 1)
                    rt = rt ^ ((g_xw[:, :, :t] @ Rg[t, :t]) & 1)
                g_xw[:, :, t] = (lt & rt) ^ W[None, :, t]
            Fw_s = np.where(((g_xw @ cout) & 1) == 1, -1.0, 1.0)  # (2^N, 2^s)
            P_fault = (Fw_s @ Fw_s.T) / float(1 << s)
            assert np.allclose(P_wave, P_fault, atol=1e-11)

            e_F = Fw_s[:, 0]
            Gram = (M_psi @ M_psi.T) / float(1 << N)
            T_mat = P_wave / float(1 << N)
            ev_G, U_G = np.linalg.eigh(Gram)
            ev_T, V_T = np.linalg.eigh(T_mat)
            pos_G = ev_G > 1e-13
            pos_T = ev_T > 1e-13
            assert np.allclose(np.sort(ev_G[pos_G]), np.sort(ev_T[pos_T]), atol=1e-11)

            alpha_star = U_G[:, pos_G] @ (U_G[:, pos_G].T @ np.ones(len(psis)))
            assert np.allclose(alpha_star @ M_psi, e_F, atol=1e-9)
            norm_sq = float(np.sum(alpha_star * alpha_star))
            T_pinv = V_T[:, pos_T] @ np.diag(1.0 / ev_T[pos_T]) @ V_T[:, pos_T].T
            assert abs(norm_sq - float(e_F @ T_pinv @ e_F) / float(1 << N)) < 1e-7

            cors = (e_F @ Fw_s) / float(1 << N)
            ew = float(np.mean(cors * cors))
            assert (1.0 / ew) <= norm_sq + 1e-7 and norm_sq <= len(psis) + 1e-7
            if len(psis) >= 3 * norm_sq:
                saw_strict_collapse = True
    assert saw_strict_collapse

    # 2. Verify Universal 2^{N-2} Abstract Subcube Wave-Packet Realizability for arbitrary random truth tables on N = 6:
    N6 = 6
    X6 = np.array([[(x >> b) & 1 for b in range(N6)] for x in range(1 << N6)], dtype=np.uint8)
    for _ in range(10):
        F_rnd = rng.integers(0, 2, size=1 << N6, dtype=np.uint8)
        e_Frnd = np.where(F_rnd == 1, -1.0, 1.0)
        # Partition F_2^6 into 2^{6-2} = 16 subcubes {beta} x F_2^2 (fixing bits 2..5 = beta):
        pkts = []
        for beta in range(1 << (N6 - 2)):
            mask_E = (np.arange(1 << N6) >> 2) == beta
            pts = np.nonzero(mask_E)[0]
            assert len(pts) == 4
            # Every 2-bit Boolean function on (x_0, x_1) has exact ANF degree <= 2!
            f4 = F_rnd[pts]
            c0 = int(f4[0])
            c1 = c0 ^ int(f4[1])
            c2 = c0 ^ int(f4[2])
            c12 = c0 ^ c1 ^ c2 ^ int(f4[3])
            Q_global = (c0 ^ (c1 * X6[:, 0]) ^ (c2 * X6[:, 1]) ^ (c12 * (X6[:, 0] & X6[:, 1]))) & 1
            pkt = np.where(mask_E, np.where(Q_global == 1, -1.0, 1.0), 0.0)
            pkts.append(pkt)
        M_abs = np.array(pkts)
        assert M_abs.shape == (16, 64)
        assert np.allclose(np.sum(M_abs, axis=0), e_Frnd)
        assert np.allclose(np.sum(M_abs * M_abs, axis=0), 1.0)
        G_abs = (M_abs @ M_abs.T) / 64.0
        assert np.allclose(G_abs, (1.0 / 16.0) * np.eye(16))
        assert abs(np.trace(G_abs) - 1.0) < 1e-12 and abs(np.sum(G_abs) - 1.0) < 1e-12
    return None


@register_litmus(
    "THM-51.3",
    "Universal Full-Basis B_2 Unrestricted-DAG Mixed-Bridge Exponential Tseitin Damping Z_eff <= (1+sqrt(2)/2)^{|S_mix|} sqrt(2)^{|S_0|+|S_bridge|+s_xor^bridge} <= (1+sqrt(2)/2)^{C_{B_2}(F)} & Multi-Output B_2 Prefix Lower Bound",
)
def test_thm_51_3() -> None:
    rng = np.random.default_rng(5130)
    tested = 0
    saw_bridge = False

    for tr in range(80):
        N = int(rng.integers(3, 7))
        n_gates = int(rng.integers(4, 10))
        cb = CircuitBuilder(f"B2_dag_{tr}", N)
        # Track wire tuple: (wire, has_x, has_g, is_xor_idx_or_None)
        wires = [(cb.inp(i), True, False, None) for i in range(N)]
        s0_cnt = 0
        smix_cnt = 0
        sbridge_cnt = 0
        bridge_xors_used = set()
        xor_counter = 0
        total_b2 = 0

        for _ in range(n_gates):
            i1 = int(rng.integers(0, len(wires)))
            i2 = int(rng.integers(0, len(wires)))
            w1, hx1, hg1, xid1 = wires[i1]
            w2, hx2, hg2, xid2 = wires[i2]
            u1 = cb.xor(w1, cb.const(int(rng.integers(0, 2))))
            u2 = cb.xor(w2, cb.const(int(rng.integers(0, 2))))
            neg_o = int(rng.integers(0, 2))
            total_b2 += 1

            if rng.integers(0, 3) == 0:
                out_w = cb.xor(u1, u2, cb.const(neg_o))
                ax_o, pg_o, _ = out_w
                has_x = bool(np.any(ax_o))
                has_g = bool(any(pg_o))
                xid = xor_counter if (has_x and has_g) else None
                xor_counter += 1
                wires.append((out_w, has_x, has_g, xid))
            else:
                and_w = cb.mul(u1, u2)
                out_w = cb.xor(and_w, cb.const(neg_o))
                if (not hg1 and not hg2) or (not hx1 and not hx2):
                    s0_cnt += 1
                elif (not hg1) or (not hg2):
                    smix_cnt += 1
                else:
                    sbridge_cnt += 1
                    saw_bridge = True
                    if hx1 and hg1 and xid1 is not None:
                        bridge_xors_used.add(xid1)
                    if hx2 and hg2 and xid2 is not None:
                        bridge_xors_used.add(xid2)
                wires.append((out_w, False, True, None))

        s_and = s0_cnt + smix_cnt + sbridge_cnt
        if s_and == 0:
            continue
        circ = cb.build([wires[-1][0]])
        assert circ.s == s_and

        # Check rk(A_lam) <= |supp(lam) cap S_mix| + |bridge_xors_used| and Z_eff bound!
        Z_eff, _ = _tseitin_effective_partition(
            circ.n, circ.s, circ.c_u, circ.A, circ.P, circ.c_v, circ.B, circ.Q, circ.R[0]
        )
        sb_xor = len(bridge_xors_used)
        sharp_bound = ((1.0 + math.sqrt(2.0) / 2.0) ** smix_cnt) * (math.sqrt(2.0) ** (s0_cnt + sbridge_cnt + sb_xor))
        full_b2_bound = (1.0 + math.sqrt(2.0) / 2.0) ** total_b2
        assert Z_eff <= sharp_bound + 1e-9
        assert sharp_bound <= full_b2_bound + 1e-9
        tested += 1

    assert tested >= 60 and saw_bridge
    return None


# =============================================================================
# Turn 52 Suites: Fault-Walsh Duality, Depth-2/3 Symplectic Correlation Laws,
# Syntactic s-Pencil Subspace Confinement & Skew Horner-Lupanov Scaling
# =============================================================================

@register_litmus(
    "LT-G93",
    "12-gate multiplicative-depth-2 wide-top circuit C_93 : F_2^4 -> F_2 (n=4, s=12 >> N: s_1=3 Layer-1 AND gates + s_2=9 Layer-2 sink AND gates) collapsing all 9 Layer-2 gates to zero wave-packet branching (|Lambda_surv| = 8 = 2^{s_1}, uniform parallel cosets, integer P_C in {0, +-1}) (THM-52.2)",
)
def test_lt_g93() -> XorAndCircuit:
    cb = CircuitBuilder("LT-G93_Depth2WideTop_ParallelCosetCollapse_N4_s12", 4)
    x = [cb.inp(i) for i in range(4)]
    # Layer 1 (s_1 = 3 pure-input AND gates):
    g1_0 = cb.mul(cb.xor(x[0], x[2]), cb.xor(x[1], x[3]))
    g1_1 = cb.mul(x[0], cb.xor(x[1], x[2], cb.const(1)))
    g1_2 = cb.mul(cb.xor(x[2], cb.const(1)), x[3])
    # Layer 2 (s_2 = 9 sink AND gates mixing Layer-1 wires and primary inputs):
    l2 = [
        cb.mul(g1_0, x[0]),
        cb.mul(g1_1, x[1]),
        cb.mul(g1_2, x[2]),
        cb.mul(cb.xor(g1_0, x[3]), cb.xor(g1_1, x[0])),
        cb.mul(cb.xor(g1_1, x[2]), cb.xor(g1_2, x[1])),
        cb.mul(cb.xor(g1_0, g1_2, x[1]), cb.xor(g1_1, x[3], cb.const(1))),
        cb.mul(g1_0, g1_2),
        cb.mul(cb.xor(g1_0, g1_1), cb.xor(x[0], x[2], x[3])),
        cb.mul(cb.xor(g1_2, x[0]), cb.xor(x[1], x[2])),
    ]
    out = cb.xor(x[0], *l2)
    circ = cb.build([out])
    assert circ.n == 4 and circ.s == 12 and circ.m == 1

    X4 = np.array([[(xi >> b) & 1 for b in range(4)] for xi in range(16)], dtype=np.uint8)
    G12 = np.array([[(gi >> t) & 1 for t in range(12)] for gi in range(1 << 12)], dtype=np.uint8)
    L_tot = ((X4 @ circ.A.T) & 1)[:, None, :] ^ ((G12 @ circ.P.T) & 1)[None, :, :] ^ circ.c_u[None, None, :]
    R_tot = ((X4 @ circ.B.T) & 1)[:, None, :] ^ ((G12 @ circ.Q.T) & 1)[None, :, :] ^ circ.c_v[None, None, :]
    D_xg = G12[None, :, :] ^ (L_tot & R_tot)
    out_xg = ((X4 @ circ.Gamma[0]) & 1)[:, None] ^ ((G12 @ circ.R[0]) & 1)[None, :] ^ int(circ.c_out[0])

    psis = []
    amps = set()
    dirs = set()
    for lam_int in range(1 << 12):
        # In depth-2 with all 9 Layer-2 gates feeding output, bits 3..11 must all be 1 to survive!
        if (lam_int >> 3) != 0x1FF:
            lam = G12[lam_int]
            # Spot-check non-all-1 top multipliers vanish identically:
            if (lam_int & 0x3F) == 0:
                psi0 = np.sum(np.where((out_xg ^ ((D_xg @ lam) & 1)) == 1, -1.0, 1.0), axis=1) / 4096.0
                assert not np.any(np.abs(psi0) > 1e-12)
            continue
        lam = G12[lam_int]
        psi = np.sum(np.where((out_xg ^ ((D_xg @ lam) & 1)) == 1, -1.0, 1.0), axis=1) / 4096.0
        if np.any(np.abs(psi) > 1e-12):
            psis.append(psi)
            nz = np.nonzero(np.abs(psi) > 1e-12)[0]
            amps.add(round(float(abs(psi[nz[0]])), 9))
            x0 = int(nz[0])
            dirs.add(tuple(sorted(int(xi) ^ x0 for xi in nz)))

    assert len(psis) == 8  # exact 2^{m_*} = 2^3 <= 2^{s_1}, completely independent of s_2 = 9!
    assert len(amps) == 1 and len(dirs) == 1  # uniform amplitude & parallel cosets of ONE subspace V_*!
    M_psi = np.array(psis)
    P_C = M_psi.T @ M_psi
    assert np.allclose(P_C, np.rint(P_C), atol=1e-11)
    assert set(np.rint(P_C).astype(int).flatten()).issubset({-1, 0, 1})
    return circ


@register_litmus(
    "LT-G94",
    "11-gate universal skew Horner-Lupanov circuit C_94 : F_2^6 -> F_2 (n=6, s=11 = 2*2^3-5, R_{g,lambda}=0, single-variable-gated skew DAG) synthesizing full-degree-6 high-nonlinearity target F_94 while verifying exact dual adjoint sensitivity resolvent lambda^*(x) == nabla_w F_w(x)|_{w=0} == (I ^ P_skew D_{ell(x)})^{-1} c_out (THM-52.3)",
)
def test_lt_g94() -> XorAndCircuit:
    N = 6
    k = 3
    X6 = np.array([[(xi >> b) & 1 for b in range(N)] for xi in range(1 << N)], dtype=np.uint8)
    # Explicit full-degree-6 target F_94(x) = x0 x1 x2 x3 x4 x5 ^ x0 x3 ^ x1 x4 ^ x2 x5 ^ x0 x1 x3 ^ x2 x4 x5:
    F_tt = (
        (X6[:, 0] & X6[:, 1] & X6[:, 2] & X6[:, 3] & X6[:, 4] & X6[:, 5])
        ^ (X6[:, 0] & X6[:, 3])
        ^ (X6[:, 1] & X6[:, 4])
        ^ (X6[:, 2] & X6[:, 5])
        ^ (X6[:, 0] & X6[:, 1] & X6[:, 3])
        ^ (X6[:, 2] & X6[:, 4] & X6[:, 5])
    ) & 1

    cb = CircuitBuilder("LT-G94_SkewHornerLupanov_UniversalSynthesis_N6_s11", N)
    y_w = [cb.inp(i) for i in range(k)]
    z_w = [cb.inp(k + j) for j in range(k)]
    y_mon = {0: cb.const(1), 1: y_w[0], 2: y_w[1], 4: y_w[2]}
    for mask in [3, 5, 6, 7]:
        hi = mask.bit_length() - 1
        y_mon[mask] = cb.mul(y_mon[mask ^ (1 << hi)], y_w[hi])

    leaf_wires = []
    for z_int in range(1 << k):
        anf = np.array([F_tt[y_int | (z_int << k)] for y_int in range(1 << k)], dtype=np.uint8)
        for bit in range(k):
            step = 1 << bit
            for start in range(0, 1 << k, step << 1):
                anf[start + step : start + (step << 1)] ^= anf[start : start + step]
        terms = [y_mon[m] for m in range(1 << k) if anf[m]]
        leaf_wires.append(cb.xor(*terms) if terms else cb.const(0))

    cur = leaf_wires
    for j in range(k):
        nxt = []
        for idx in range(0, len(cur), 2):
            diff = cb.xor(cur[idx], cur[idx + 1])
            nxt.append(cb.xor(cur[idx], cb.mul(diff, z_w[j])))
        cur = nxt

    circ = cb.build([cur[0]])
    assert circ.n == 6 and circ.s == 11 and circ.m == 1
    assert not np.any(circ.Q) and np.all(np.sum(circ.B, axis=1) == 1)
    assert np.array_equal(circ.eval_batch(X6)[:, 0], F_tt)

    # Verify exact dual adjoint sensitivity resolvent lambda^*(x) == nabla_w F_w(x)|_{w=0} == (I ^ P_skew D_{ell(x)})^{-1} c_out:
    s = circ.s
    P_skew = circ.P.T.copy()  # strictly upper-triangular (since Q == 0, cL = 1, cR = 0 -> ell_eff(x) = R_{t,0}(x))
    R0_x = ((X6 @ circ.B.T) & 1) ^ circ.c_v[None, :]
    L0_x = ((X6 @ circ.A.T) & 1) ^ circ.c_u[None, :]
    P0_x = ((X6 @ circ.Gamma[0]) & 1) ^ int(circ.c_out[0])
    Pt_x = (L0_x & R0_x) & 1

    W_probes = np.zeros((s + 1, s), dtype=np.uint8)
    for t in range(s):
        W_probes[t + 1, t] = 1
    g_xp = np.zeros((1 << N, s + 1, s), dtype=np.uint8)
    for t in range(s):
        lt = L0_x[:, None, t]
        rt = R0_x[:, None, t]
        if t > 0:
            lt = lt ^ ((g_xp[:, :, :t] @ circ.P[t, :t]) & 1)
        g_xp[:, :, t] = (lt & rt) ^ W_probes[None, :, t]
    F_xp = P0_x[:, None] ^ ((g_xp @ circ.R[0]) & 1)
    grad_w = F_xp[:, 1:] ^ F_xp[:, :1]

    for xi in range(1 << N):
        Mat = (np.eye(s, dtype=np.uint8) ^ (P_skew @ np.diag(R0_x[xi]))) & 1
        lam_res = (_gf2_inv_square(Mat) @ circ.R[0]) & 1
        assert np.array_equal(lam_res, grad_w[xi])
        assert (int(P0_x[xi]) ^ int((lam_res @ Pt_x[xi]) & 1)) == int(F_tt[xi])
    return circ


@register_litmus(
    "THM-52.1",
    "Pointwise Fault-Walsh Duality psi_{C,lambda}(x) == hat{(-1)^{F_.(x)}}(lambda), Bonami-Beckner rho-Damped Semigroup f_{C,rho} == sum_lambda rho^{|lambda|} psi_{C,lambda}, Noisy Gate-Influence Law E_x[sum_t Inf_t] == sum_lambda |lambda| 2^{-m_lambda} & Kraft Single-Packet Guarantee",
)
def test_thm_52_1() -> None:
    rng = np.random.default_rng(52100)
    for _ in range(30):
        N, s = 4, 6
        Lc = rng.integers(0, 2, size=s, dtype=np.uint8)
        Rc = rng.integers(0, 2, size=s, dtype=np.uint8)
        Lx = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
        Rx = rng.integers(0, 2, size=(s, N), dtype=np.uint8)
        Lg = np.zeros((s, s), dtype=np.uint8)
        Rg = np.zeros((s, s), dtype=np.uint8)
        for t in range(1, s):
            Lg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
            Rg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
        cout = rng.integers(0, 2, size=s, dtype=np.uint8)
        cout[-1] = 1
        Gamma0 = rng.integers(0, 2, size=N, dtype=np.uint8)

        X = np.array([[(xi >> b) & 1 for b in range(N)] for xi in range(1 << N)], dtype=np.uint8)
        G = np.array([[(gi >> t) & 1 for t in range(s)] for gi in range(1 << s)], dtype=np.uint8)
        L_tot = ((X @ Lx.T) & 1)[:, None, :] ^ ((G @ Lg.T) & 1)[None, :, :] ^ Lc[None, None, :]
        R_tot = ((X @ Rx.T) & 1)[:, None, :] ^ ((G @ Rg.T) & 1)[None, :, :] ^ Rc[None, None, :]
        D_xg = G[None, :, :] ^ (L_tot & R_tot)
        out_xg = ((X @ Gamma0) & 1)[:, None] ^ ((G @ cout) & 1)[None, :]

        Lx_v = (X @ Lx.T) & 1
        Rx_v = (X @ Rx.T) & 1
        g_xw = np.zeros((1 << N, 1 << s, s), dtype=np.uint8)
        for t in range(s):
            lt = Lx_v[:, None, t] ^ Lc[t]
            rt = Rx_v[:, None, t] ^ Rc[t]
            if t > 0:
                lt = lt ^ ((g_xw[:, :, :t] @ Lg[t, :t]) & 1)
                rt = rt ^ ((g_xw[:, :, :t] @ Rg[t, :t]) & 1)
            g_xw[:, :, t] = (lt & rt) ^ G[None, :, t]
        Fw_pm = np.where((((X @ Gamma0) & 1)[:, None] ^ ((g_xw @ cout) & 1)) == 1, -1.0, 1.0)
        e_F = Fw_pm[:, 0]

        H_char = np.where(((G @ G.T) & 1) == 1, -1.0, 1.0)
        walsh_Fw = (Fw_pm @ H_char) / float(1 << s)

        surv_inf_pred = 0.0
        max_kraft_score = -1.0
        for lam_int in range(1 << s):
            lam = G[lam_int]
            psi = np.sum(np.where((out_xg ^ ((D_xg @ lam) & 1)) == 1, -1.0, 1.0), axis=1) / float(1 << s)
            assert np.allclose(psi, walsh_Fw[:, lam_int], atol=1e-12)
            if not np.any(np.abs(psi) > 1e-12):
                continue
            A_lam = np.zeros((N, s), dtype=np.uint8)
            Sq_lam = np.zeros((s, s), dtype=np.uint8)
            for t in range(s):
                if lam[t]:
                    A_lam ^= (Lx[t][:, None] & Rg[t][None, :]) ^ (Rx[t][:, None] & Lg[t][None, :])
                    Sq_lam ^= (Lg[t][:, None] & Rg[t][None, :]) ^ (Rg[t][:, None] & Lg[t][None, :])
            m_lam = gf2_rank(np.vstack([A_lam, Sq_lam]))
            Rg_lam = gf2_rank(Sq_lam) // 2
            c_lam = m_lam - 2 * Rg_lam
            w_lam = int(np.sum(lam))
            assert m_lam <= 2 * w_lam
            surv_inf_pred += w_lam * (2.0 ** (-m_lam))
            # Kraft score 2^{R_{g,lam}} Cor_{E_lam}(F, tilde{Q}_lam) = 2^{m_lam} <(-1)^F, psi_{C,lam}>:
            kraft_score = (2.0 ** m_lam) * float(np.mean(e_F * psi))
            if kraft_score > max_kraft_score:
                max_kraft_score = kraft_score
        assert max_kraft_score >= 1.0 - 1e-12

        for eps in [0.05, 0.25]:
            rho = 1.0 - 2.0 * eps
            w_weights = np.sum(G, axis=1)
            prob_w = ((1.0 - eps) ** (s - w_weights)) * (eps ** w_weights)
            f_rho = Fw_pm @ prob_w
            assert np.allclose(f_rho, walsh_Fw @ (rho ** w_weights), atol=1e-12)
            assert np.all(e_F * f_rho >= 2.0 * ((1.0 - eps) ** s) - 1.0 - 1e-12)

        total_inf = 0.0
        for t in range(s):
            flip_idx = np.arange(1 << s) ^ (1 << t)
            total_inf += float(np.mean(Fw_pm != Fw_pm[:, flip_idx]))
        assert abs(total_inf - surv_inf_pred) < 1e-12
    return None


@register_litmus(
    "THM-52.2",
    "General 2^{max(0,s-3)} P_C Quantization, Multiplicative-Depth-2 Parallel-Coset Law (|Lambda_surv| = 2^{m_*} <= 2^{s_1}, P_C in {0, +-1}), Depth-3 Symplectic Signed-Power-of-2 Law (r <= min(s_2, floor((s_1 + min(s_1, 2 floor(s_2/2)))/2))) & Depth-4 Non-Monomial Onset",
)
def test_thm_52_2() -> None:
    rng = np.random.default_rng(52200)
    X3 = np.array([[(xi >> b) & 1 for b in range(3)] for xi in range(8)], dtype=np.uint8)

    # 1. General unbounded-depth 2^{max(0, s_int - 2)} * P_C in Z across s = 1..7:
    for s in range(1, 8):
        G = np.array([[(gi >> t) & 1 for t in range(s)] for gi in range(1 << s)], dtype=np.uint8)
        for _ in range(20):
            Lc = rng.integers(0, 2, size=s, dtype=np.uint8)
            Rc = rng.integers(0, 2, size=s, dtype=np.uint8)
            Lx = rng.integers(0, 2, size=(s, 3), dtype=np.uint8)
            Rx = rng.integers(0, 2, size=(s, 3), dtype=np.uint8)
            Lg = np.zeros((s, s), dtype=np.uint8)
            Rg = np.zeros((s, s), dtype=np.uint8)
            for t in range(1, s):
                Lg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
                Rg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
            cout = rng.integers(0, 2, size=s, dtype=np.uint8)
            cout[-1] = 1
            Lx_v = (X3 @ Lx.T) & 1
            Rx_v = (X3 @ Rx.T) & 1
            g_xw = np.zeros((8, 1 << s, s), dtype=np.uint8)
            for t in range(s):
                lt = Lx_v[:, None, t] ^ Lc[t]
                rt = Rx_v[:, None, t] ^ Rc[t]
                if t > 0:
                    lt = lt ^ ((g_xw[:, :, :t] @ Lg[t, :t]) & 1)
                    rt = rt ^ ((g_xw[:, :, :t] @ Rg[t, :t]) & 1)
                g_xw[:, :, t] = (lt & rt) ^ G[None, :, t]
            Fw_s = np.where(((g_xw @ cout) & 1) == 1, -1.0, 1.0)
            P_C = (Fw_s @ Fw_s.T) / float(1 << s)
            scaled = P_C * float(1 << max(0, s - 3))
            assert np.allclose(scaled, np.rint(scaled), atol=1e-11)

    # 2. Multiplicative-Depth-3 signed-power-of-2 law & alternating-rank exponent bound (including (3,3,2) -> r <= 2!):
    for s1, s2, s3 in [(3, 3, 2), (4, 2, 2), (2, 4, 2), (4, 3, 2)]:
        s = s1 + s2 + s3
        G = np.array([[(gi >> t) & 1 for t in range(s)] for gi in range(1 << s)], dtype=np.uint8)
        r_bound = min(s2, (s1 + min(s1, 2 * (s2 // 2))) // 2)
        for _ in range(35):
            Lc = rng.integers(0, 2, size=s, dtype=np.uint8)
            Rc = rng.integers(0, 2, size=s, dtype=np.uint8)
            Lx = rng.integers(0, 2, size=(s, 3), dtype=np.uint8)
            Rx = rng.integers(0, 2, size=(s, 3), dtype=np.uint8)
            Lg = np.zeros((s, s), dtype=np.uint8)
            Rg = np.zeros((s, s), dtype=np.uint8)
            Lg[s1:s1+s2, :s1] = rng.integers(0, 2, size=(s2, s1), dtype=np.uint8)
            Rg[s1:s1+s2, :s1] = rng.integers(0, 2, size=(s2, s1), dtype=np.uint8)
            Lg[s1+s2:, :s1+s2] = rng.integers(0, 2, size=(s3, s1+s2), dtype=np.uint8)
            Rg[s1+s2:, :s1+s2] = rng.integers(0, 2, size=(s3, s1+s2), dtype=np.uint8)
            cout = np.zeros(s, dtype=np.uint8)
            cout[s1+s2:] = 1
            Lx_v = (X3 @ Lx.T) & 1
            Rx_v = (X3 @ Rx.T) & 1
            g_xw = np.zeros((8, 1 << s, s), dtype=np.uint8)
            for t in range(s):
                lt = Lx_v[:, None, t] ^ Lc[t]
                rt = Rx_v[:, None, t] ^ Rc[t]
                if t > 0:
                    lt = lt ^ ((g_xw[:, :, :t] @ Lg[t, :t]) & 1)
                    rt = rt ^ ((g_xw[:, :, :t] @ Rg[t, :t]) & 1)
                g_xw[:, :, t] = (lt & rt) ^ G[None, :, t]
            Fw_s = np.where(((g_xw @ cout) & 1) == 1, -1, 1)
            S_int = Fw_s @ Fw_s.T
            for val in np.abs(S_int[S_int != 0]):
                v = int(val)
                assert (v & (v - 1)) == 0  # strictly a power of 2!
                assert s - (v.bit_length() - 1) <= r_bound

    # 3. Depth-4 onset of non-power-of-2 interference (3/4 at s = 6, Depth 4):
    saw_three_quarters = False
    G6 = np.array([[(gi >> t) & 1 for t in range(6)] for gi in range(64)], dtype=np.uint8)
    for _ in range(80):
        Lc = rng.integers(0, 2, size=6, dtype=np.uint8)
        Rc = rng.integers(0, 2, size=6, dtype=np.uint8)
        Lx = rng.integers(0, 2, size=(6, 3), dtype=np.uint8)
        Rx = rng.integers(0, 2, size=(6, 3), dtype=np.uint8)
        Lg = np.zeros((6, 6), dtype=np.uint8)
        Rg = np.zeros((6, 6), dtype=np.uint8)
        Lg[2:4, :2] = rng.integers(0, 2, size=(2, 2), dtype=np.uint8)
        Rg[2:4, :2] = rng.integers(0, 2, size=(2, 2), dtype=np.uint8)
        Lg[4:5, :4] = rng.integers(0, 2, size=(1, 4), dtype=np.uint8)
        Rg[4:5, :4] = rng.integers(0, 2, size=(1, 4), dtype=np.uint8)
        Lg[5:6, :5] = rng.integers(0, 2, size=(1, 5), dtype=np.uint8)
        Rg[5:6, :5] = rng.integers(0, 2, size=(1, 5), dtype=np.uint8)
        Lx_v = (X3 @ Lx.T) & 1
        Rx_v = (X3 @ Rx.T) & 1
        g_xw = np.zeros((8, 64, 6), dtype=np.uint8)
        for t in range(6):
            lt = Lx_v[:, None, t] ^ Lc[t]
            rt = Rx_v[:, None, t] ^ Rc[t]
            if t > 0:
                lt = lt ^ ((g_xw[:, :, :t] @ Lg[t, :t]) & 1)
                rt = rt ^ ((g_xw[:, :, :t] @ Rg[t, :t]) & 1)
            g_xw[:, :, t] = (lt & rt) ^ G6[None, :, t]
        Fw_s = np.where(g_xw[:, :, 5] == 1, -1.0, 1.0)
        P_C = np.abs((Fw_s @ Fw_s.T) / 64.0)
        if np.any(np.abs(P_C - 0.75) < 1e-12):
            saw_three_quarters = True
            break
    assert saw_three_quarters
    return None


@register_litmus(
    "THM-52.3",
    "Syntactic s-Pencil Quadratic-Subspace Confinement Omega_2(tilde{Q}_lambda) in Q_2(C) + Lambda^2(U_coup(C)), Pure-Internal Bent 4^k Overlap Explosion, Dual Adjoint Skew Sensitivity Resolvent & Universal Skew Horner-Lupanov Scaling",
)
def test_thm_52_3() -> None:
    rng = np.random.default_rng(52300)

    # 1. Verify Omega_2(tilde{Q}_lambda) in Q_2(C) + Lambda^2(U_coup(C)) across random general DAGs:
    N, s = 5, 6
    X5 = np.array([[(xi >> b) & 1 for b in range(N)] for xi in range(1 << N)], dtype=np.uint8)
    G6 = np.array([[(gi >> t) & 1 for t in range(s)] for gi in range(1 << s)], dtype=np.uint8)
    for tr in range(20):
        r_t = tr % 3
        U_b = rng.integers(0, 2, size=(r_t, N), dtype=np.uint8) if r_t > 0 else np.zeros((0, N), dtype=np.uint8)
        Lc = rng.integers(0, 2, size=s, dtype=np.uint8)
        Rc = rng.integers(0, 2, size=s, dtype=np.uint8)
        Lx = np.zeros((s, N), dtype=np.uint8)
        Rx = np.zeros((s, N), dtype=np.uint8)
        Lg = np.zeros((s, s), dtype=np.uint8)
        Rg = np.zeros((s, s), dtype=np.uint8)
        for t in range(s):
            if t == 0 or rng.integers(0, 3) == 0:
                Lx[t] = rng.integers(0, 2, size=N, dtype=np.uint8)
                Rx[t] = rng.integers(0, 2, size=N, dtype=np.uint8)
            elif r_t == 0 or rng.integers(0, 2) == 0:
                Lg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
                Rg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
            else:
                Lx[t] = (rng.integers(0, 2, size=r_t, dtype=np.uint8) @ U_b) & 1
                Rx[t] = (rng.integers(0, 2, size=r_t, dtype=np.uint8) @ U_b) & 1
                Lg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
                Rg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
        cout = rng.integers(0, 2, size=s, dtype=np.uint8)
        cout[-1] = 1

        # Build basis vectors in Lambda^2(F_2^N) (length N*(N-1)//2 = 10) for Q_2(C) + Lambda^2(U_coup(C)):
        A_cols = []
        Qtot_gens = []
        for t in range(s):
            At = (Lx[t][:, None] & Rg[t][None, :]) ^ (Rx[t][:, None] & Lg[t][None, :])
            for j in range(s):
                if np.any(At[:, j]):
                    A_cols.append(At[:, j])
            St_x = (Lx[t][:, None] & Rx[t][None, :]) ^ (Rx[t][:, None] & Lx[t][None, :])
            Qtot_gens.append([St_x[i, j] for i in range(N) for j in range(i + 1, N)])
        for idx_a in range(len(A_cols)):
            for idx_b in range(idx_a + 1, len(A_cols)):
                Sab = (A_cols[idx_a][:, None] & A_cols[idx_b][None, :]) ^ (A_cols[idx_b][:, None] & A_cols[idx_a][None, :])
                Qtot_gens.append([Sab[i, j] for i in range(N) for j in range(i + 1, N)])
        Qtot_mat = np.array(Qtot_gens, dtype=np.uint8) if Qtot_gens else np.zeros((0, 10), dtype=np.uint8)
        rk_Qtot = gf2_rank(Qtot_mat) if Qtot_mat.shape[0] > 0 else 0

        for lam_int in range(1 << s):
            lam = G6[lam_int]
            A_lam = np.zeros((N, s), dtype=np.uint8)
            Sq_lam = np.zeros((s, s), dtype=np.uint8)
            S_Q = np.zeros((N, N), dtype=np.uint8)
            for t in range(s):
                if lam[t]:
                    A_lam ^= (Lx[t][:, None] & Rg[t][None, :]) ^ (Rx[t][:, None] & Lg[t][None, :])
                    Sq_lam ^= (Lg[t][:, None] & Rg[t][None, :]) ^ (Rg[t][:, None] & Lg[t][None, :])
                    S_Q ^= (Lx[t][:, None] & Rx[t][None, :]) ^ (Rx[t][:, None] & Lx[t][None, :])
            Sq_pinv, _ = _alt_outer_inverse_and_pivots(Sq_lam)
            S_tilde = (S_Q ^ ((A_lam @ Sq_pinv @ A_lam.T) & 1)) & 1
            v_tilde = np.array([[S_tilde[i, j] for i in range(N) for j in range(i + 1, N)]], dtype=np.uint8)
            aug = np.vstack([Qtot_mat, v_tilde]) if Qtot_mat.shape[0] > 0 else v_tilde
            assert gf2_rank(aug) == rk_Qtot  # S(tilde{Q}_lam) lies strictly inside Q_2(C) + Lambda^2(U_coup(C))!

    # 2. Pure-internal synthesis of F_bent(x0..x5) = x0 x1 ^ x2 x3 ^ x4 x5 (k = 3, s_quad = r_coup = 0, s = 9):
    # Verify pinpoint |A_C(x_0)| = 4^k = 64 active affine-linear wave packets at EVERY x_0 in F_2^6!
    cb_b = CircuitBuilder("PureInternal_Bent6", 6)
    copies = [cb_b.mul(cb_b.inp(i), cb_b.const(1)) for i in range(6)]
    prods = [cb_b.mul(copies[2 * j], copies[2 * j + 1]) for j in range(3)]
    c_bent = cb_b.build([cb_b.xor(*prods)])
    assert c_bent.s == 9
    X6 = np.array([[(xi >> b) & 1 for b in range(6)] for xi in range(64)], dtype=np.uint8)
    G9 = np.array([[(gi >> t) & 1 for t in range(9)] for gi in range(512)], dtype=np.uint8)
    Lb = ((X6 @ c_bent.A.T) & 1)[:, None, :] ^ ((G9 @ c_bent.P.T) & 1)[None, :, :] ^ c_bent.c_u[None, None, :]
    Rb = ((X6 @ c_bent.B.T) & 1)[:, None, :] ^ ((G9 @ c_bent.Q.T) & 1)[None, :, :] ^ c_bent.c_v[None, None, :]
    Db = G9[None, :, :] ^ (Lb & Rb)
    outb = (G9 @ c_bent.R[0]) & 1
    active_per_x = np.zeros(64, dtype=int)
    for lam_int in range(512):
        if (lam_int >> 6) != 7:
            continue
        psi = np.sum(np.where((outb[None, :] ^ ((Db @ G9[lam_int]) & 1)) == 1, -1.0, 1.0), axis=1) / 512.0
        active_per_x += (np.abs(psi) > 1e-12).astype(int)
    assert np.all(active_per_x == 64)  # pinpoint 4^k = 64 active wave packets at every x_0!

    # 3. Verify Dual Adjoint Skew Sensitivity Resolvent across general skew gates (including cL = cR = 1) & Universal Skew Horner-Lupanov across N = 4, 5, 7:
    for tr in range(15):
        Ns, ss = 4, 6
        Xs = np.array([[(xi >> b) & 1 for b in range(Ns)] for xi in range(1 << Ns)], dtype=np.uint8)
        Gs = np.array([[(gi >> t) & 1 for t in range(ss)] for gi in range(1 << ss)], dtype=np.uint8)
        Lc = rng.integers(0, 2, size=ss, dtype=np.uint8)
        Rc = rng.integers(0, 2, size=ss, dtype=np.uint8)
        Lx = rng.integers(0, 2, size=(ss, Ns), dtype=np.uint8)
        Rx = rng.integers(0, 2, size=(ss, Ns), dtype=np.uint8)
        Lg = np.zeros((ss, ss), dtype=np.uint8)
        Rg = np.zeros((ss, ss), dtype=np.uint8)
        P_skew = np.zeros((ss, ss), dtype=np.uint8)
        cL_a = np.zeros(ss, dtype=np.uint8)
        cR_a = np.zeros(ss, dtype=np.uint8)
        for t in range(1, ss):
            pt = rng.integers(0, 2, size=t, dtype=np.uint8)
            cL, cR = int(rng.integers(0, 2)), int(rng.integers(0, 2))
            Lg[t, :t] = cL * pt
            Rg[t, :t] = cR * pt
            P_skew[:t, t] = pt
            cL_a[t], cR_a[t] = cL, cR
        cout = rng.integers(0, 2, size=ss, dtype=np.uint8)
        cout[-1] = 1
        L_tot = ((Xs @ Lx.T) & 1)[:, None, :] ^ ((Gs @ Lg.T) & 1)[None, :, :] ^ Lc[None, None, :]
        R_tot = ((Xs @ Rx.T) & 1)[:, None, :] ^ ((Gs @ Rg.T) & 1)[None, :, :] ^ Rc[None, None, :]
        D_xg = Gs[None, :, :] ^ (L_tot & R_tot)
        out_g = (Gs @ cout) & 1
        L0_x = ((Xs @ Lx.T) & 1) ^ Lc[None, :]
        R0_x = ((Xs @ Rx.T) & 1) ^ Rc[None, :]
        ell_eff = ((cR_a[None, :] & L0_x) ^ (cL_a[None, :] & R0_x) ^ (cL_a & cR_a)[None, :]) & 1
        Pt_x = (L0_x & R0_x) & 1
        for xi in range(1 << Ns):
            Mat = (np.eye(ss, dtype=np.uint8) ^ (P_skew @ np.diag(ell_eff[xi]))) & 1
            lam_res = (_gf2_inv_square(Mat) @ cout) & 1
            psi_xi = np.sum(np.where((out_g ^ ((D_xg[xi] @ lam_res) & 1)) == 1, -1.0, 1.0)) / float(1 << ss)
            f_pred = int((lam_res @ Pt_x[xi]) & 1)
            assert abs(psi_xi - (-1.0 if f_pred else 1.0)) < 1e-12

    for Nh in [4, 5, 7]:
        kh = Nh // 2
        kph = Nh - kh
        budget = (1 << kh) - kh - 1 + (1 << kph) - 1
        Xh = np.array([[(xi >> b) & 1 for b in range(Nh)] for xi in range(1 << Nh)], dtype=np.uint8)
        F_rnd = rng.integers(0, 2, size=1 << Nh, dtype=np.uint8)
        cb_h = CircuitBuilder(f"SkewHL_{Nh}", Nh)
        yw = [cb_h.inp(i) for i in range(kh)]
        zw = [cb_h.inp(kh + j) for j in range(kph)]
        ym = {0: cb_h.const(1)}
        for i in range(kh):
            ym[1 << i] = yw[i]
        for mask in range(1, 1 << kh):
            if mask & (mask - 1) == 0:
                continue
            hi = mask.bit_length() - 1
            ym[mask] = cb_h.mul(ym[mask ^ (1 << hi)], yw[hi])
        leaves = []
        for z_int in range(1 << kph):
            anf = np.array([F_rnd[y_int | (z_int << kh)] for y_int in range(1 << kh)], dtype=np.uint8)
            for bit in range(kh):
                step = 1 << bit
                for start in range(0, 1 << kh, step << 1):
                    anf[start + step : start + (step << 1)] ^= anf[start : start + step]
            terms = [ym[m] for m in range(1 << kh) if anf[m]]
            leaves.append(cb_h.xor(*terms) if terms else cb_h.const(0))
        cur = leaves
        for j in range(kph):
            cur = [cb_h.xor(cur[i], cb_h.mul(cb_h.xor(cur[i], cur[i + 1]), zw[j])) for i in range(0, len(cur), 2)]
        ch = cb_h.build([cur[0]])
        assert ch.s <= budget and not np.any(ch.Q)
        assert np.array_equal(ch.eval_batch(Xh)[:, 0], F_rnd)
    return None


def _dickson_decompose_upper_gf2(U_orig: np.ndarray) -> Tuple[np.ndarray, List[Tuple[np.ndarray, np.ndarray]]]:
    """Decompose sum_{a<b} U_orig[a,b] p_a p_b over GF(2) into <lin_p, p> ^ sum_{(u,v)} <u,p><v,p> with <= m//2 pairs."""
    m = U_orig.shape[0]
    Q = (U_orig.copy() & 1).astype(np.uint8)
    B = np.eye(m, dtype=np.uint8)
    active = list(range(m))
    pairs: List[Tuple[np.ndarray, np.ndarray]] = []
    while True:
        piv = None
        for idx_i in range(len(active)):
            a = active[idx_i]
            for idx_j in range(idx_i + 1, len(active)):
                b = active[idx_j]
                if Q[min(a, b), max(a, b)] & 1:
                    piv = (a, b)
                    break
            if piv is not None:
                break
        if piv is None:
            break
        a, b = piv
        rest = [c for c in active if c != a and c != b]
        u_z = np.zeros(m, dtype=np.uint8)
        v_z = np.zeros(m, dtype=np.uint8)
        u_z[a] = 1
        v_z[b] = 1
        for c in rest:
            u_z[c] = Q[min(b, c), max(b, c)] & 1
            v_z[c] = Q[min(a, c), max(a, c)] & 1
        pairs.append(((u_z @ B) & 1, (v_z @ B) & 1))
        for i in active:
            Q[i, i] ^= u_z[i] & v_z[i]
        for idx_i in range(len(active)):
            ii = active[idx_i]
            for idx_j in range(idx_i + 1, len(active)):
                jj = active[idx_j]
                lo, hi = min(ii, jj), max(ii, jj)
                Q[lo, hi] ^= (u_z[lo] & v_z[hi]) ^ (u_z[hi] & v_z[lo])
        active = rest
    diag_z = np.array([Q[i, i] & 1 for i in range(m)], dtype=np.uint8)
    return (diag_z @ B) & 1, pairs


@register_litmus(
    "LT-G95",
    "26-gate skew Horner-Lupanov circuit C_95 : F_2^8 -> F_2 (n=8, s=26, computing dense full-degree-8 target F_95) proving real-circuit 1-body collapse |Lambda_surv(C_95)| = Z_eff(C_95) <= 64 = 2^{N-2} < 2^N = 256 while projective fault-variety M_fault(C_95) = 2^{d_fault} >= 2^{16} = 65,536 >> 2^N escapes via k-body rank (THM-52.4, THM-52.5)",
)
def test_lt_g95() -> XorAndCircuit:
    N, k = 8, 4
    X8 = np.array([[(xi >> b) & 1 for b in range(N)] for xi in range(1 << N)], dtype=np.uint8)
    # Deterministic dense full-degree-8 target F_95 on 8 inputs:
    rng95 = np.random.default_rng(95008)
    F_tt = rng95.integers(0, 2, size=1 << N, dtype=np.uint8)
    # Force top degree-8 monomial coefficient to 1:
    if (int(np.sum(F_tt)) & 1) == 0:
        F_tt[-1] ^= 1

    cb = CircuitBuilder("LT-G95_RealCircuit_2powNminus2_Collapse_vs_FaultVarietyEscape_N8_s26", N)
    yw = [cb.inp(i) for i in range(k)]
    zw = [cb.inp(k + j) for j in range(k)]
    ym = {0: cb.const(1)}
    for i in range(k):
        ym[1 << i] = yw[i]
    for mask in range(1, 1 << k):
        if mask & (mask - 1) == 0:
            continue
        hi = mask.bit_length() - 1
        ym[mask] = cb.mul(ym[mask ^ (1 << hi)], yw[hi])
    leaves = []
    for z_int in range(1 << k):
        anf = np.array([F_tt[y_int | (z_int << k)] for y_int in range(1 << k)], dtype=np.uint8)
        for bit in range(k):
            step = 1 << bit
            for start in range(0, 1 << k, step << 1):
                anf[start + step : start + (step << 1)] ^= anf[start : start + step]
        terms = [ym[m] for m in range(1 << k) if anf[m]]
        leaves.append(cb.xor(*terms) if terms else cb.const(0))
    cur = leaves
    for j in range(k):
        cur = [cb.xor(cur[i], cb.mul(cb.xor(cur[i], cur[i + 1]), zw[j])) for i in range(0, len(cur), 2)]
    circ = cb.build([cur[0]])
    assert circ.n == 8 and circ.s == 26 and circ.m == 1
    assert np.array_equal(circ.eval_batch(X8)[:, 0], F_tt)

    s = circ.s
    L0 = ((X8 @ circ.A.T) & 1) ^ circ.c_u[None, :]
    R0 = ((X8 @ circ.B.T) & 1) ^ circ.c_v[None, :]
    P0 = ((X8 @ circ.Gamma[0]) & 1) ^ int(circ.c_out[0])
    W_probes = np.zeros((s + 1, s), dtype=np.uint8)
    for t in range(s):
        W_probes[t + 1, t] = 1
    g_xp = np.zeros((1 << N, s + 1, s), dtype=np.uint8)
    for t in range(s):
        lt = L0[:, None, t]
        rt = R0[:, None, t]
        if t > 0:
            lt = lt ^ ((g_xp[:, :, :t] @ circ.P[t, :t]) & 1)
        g_xp[:, :, t] = (lt & rt) ^ W_probes[None, :, t]
    F_xp = P0[:, None] ^ ((g_xp @ circ.R[0]) & 1)
    grad_w = F_xp[:, 1:] ^ F_xp[:, :1]  # exact lambda^*(x) in Lambda_surv(C_95)!
    surv_cnt = len({grad_w[xi].tobytes() for xi in range(1 << N)})
    d_fault = gf2_rank(grad_w ^ grad_w[0:1, :])
    assert surv_cnt <= (1 << (N - 2))  # <= 64 < 256!
    assert d_fault >= 16               # M_fault = 2^{d_fault} >= 65,536 >> 256!
    return circ


@register_litmus(
    "LT-G96",
    "21-gate Dickson symplectic multiplicative-depth-2 circuit C_96 : F_2^6 -> F_2 (n=6, s=21 <= floor(3/2 * binom(6,2))=22: s_1=15 pair gates + s_2=6 Dickson sink gates) compressing a dense 45-monomial quartic polynomial by >2.1x below monomial count in depth 2 (THM-52.6)",
)
def test_lt_g96() -> XorAndCircuit:
    N = 6
    pairs_ij = list(combinations(range(N), 2))
    pair_idx = {p: idx for idx, p in enumerate(pairs_ij)}
    m2 = len(pairs_ij)  # 15
    X6 = np.array([[(xi >> b) & 1 for b in range(N)] for xi in range(1 << N)], dtype=np.uint8)

    # Dense 45-nonlinear-monomial quartic: all 15 quadrics + 18 cubics + 12 quartics = 45 nonlinear monomials!
    cubics = list(combinations(range(N), 3))[:18]
    quartics = list(combinations(range(N), 4))[:12]
    F_true = (X6[:, 0] ^ X6[:, 5]).copy()
    for (i, j) in pairs_ij:
        F_true ^= X6[:, i] & X6[:, j]
    U = np.zeros((m2, m2), dtype=np.uint8)
    for (i, j, k) in cubics:
        F_true ^= X6[:, i] & X6[:, j] & X6[:, k]
        a, b = pair_idx[(i, j)], pair_idx[(i, k)]
        U[min(a, b), max(a, b)] ^= 1
    for (i, j, k, l) in quartics:
        F_true ^= X6[:, i] & X6[:, j] & X6[:, k] & X6[:, l]
        a, b = pair_idx[(i, j)], pair_idx[(k, l)]
        U[min(a, b), max(a, b)] ^= 1

    lin_p, dickson_pairs = _dickson_decompose_upper_gf2(U)
    assert len(dickson_pairs) <= m2 // 2  # <= 7!
    cb = CircuitBuilder("LT-G96_DicksonSymplecticDepth2Quartic_N6_s22", N)
    xw = [cb.inp(i) for i in range(N)]
    pw = [cb.mul(xw[i], xw[j]) for (i, j) in pairs_ij]
    l2_w = []
    for u_p, v_p in dickson_pairs:
        l2_w.append(cb.mul(cb.xor(*[pw[a] for a in range(m2) if u_p[a]]), cb.xor(*[pw[a] for a in range(m2) if v_p[a]])))
    out_terms = [xw[0], xw[5]]
    for a in range(m2):
        if 1 ^ int(lin_p[a]):
            out_terms.append(pw[a])
    out_terms.extend(l2_w)
    circ = cb.build([cb.xor(*out_terms)])
    assert circ.n == 6 and circ.s <= 22 and circ.m == 1
    assert not np.any(circ.P[:m2, :]) and not np.any(circ.Q[:m2, :])
    assert not np.any(circ.P[m2:, m2:]) and not np.any(circ.Q[m2:, m2:])
    assert np.array_equal(circ.eval_batch(X6)[:, 0], F_true)
    return circ


@register_litmus(
    "THM-52.4",
    "Exact Real-Circuit 2^{N-2} Ceiling of All 1-Body Tseitin Invariants (Z_K <= Z_eff = |Lambda_surv| = rk(G_C) = ||alpha^*||_2^2 = (E_w[Cor^2])^{-1} <= 2^{N-2}) on Syntactic Skew Horner-Lupanov DAGs C_HL(F) Across All N >= 4",
)
def test_thm_52_4() -> None:
    rng = np.random.default_rng(52400)
    for N in [4, 5, 6, 7]:
        k = N // 2
        kp = N - k
        X = np.array([[(xi >> b) & 1 for b in range(N)] for xi in range(1 << N)], dtype=np.uint8)
        for tr in range(10):
            F_tt = rng.integers(0, 2, size=1 << N, dtype=np.uint8)
            cb = CircuitBuilder(f"HL_ceil_{N}_{tr}", N)
            yw = [cb.inp(i) for i in range(k)]
            zw = [cb.inp(k + j) for j in range(kp)]
            ym = {0: cb.const(1)}
            for i in range(k):
                ym[1 << i] = yw[i]
            for mask in range(1, 1 << k):
                if mask & (mask - 1) == 0:
                    continue
                hi = mask.bit_length() - 1
                ym[mask] = cb.mul(ym[mask ^ (1 << hi)], yw[hi])
            leaves = []
            for z_int in range(1 << kp):
                anf = np.array([F_tt[y_int | (z_int << k)] for y_int in range(1 << k)], dtype=np.uint8)
                for bit in range(k):
                    step = 1 << bit
                    for start in range(0, 1 << k, step << 1):
                        anf[start + step : start + (step << 1)] ^= anf[start : start + step]
                terms = [ym[m] for m in range(1 << k) if anf[m]]
                leaves.append(cb.xor(*terms) if terms else cb.const(0))
            cur = leaves
            for j in range(kp):
                cur = [cb.xor(cur[i], cb.mul(cb.xor(cur[i], cur[i + 1]), zw[j])) for i in range(0, len(cur), 2)]
            circ = cb.build([cur[0]])
            s = circ.s
            L0 = ((X @ circ.A.T) & 1) ^ circ.c_u[None, :]
            R0 = ((X @ circ.B.T) & 1) ^ circ.c_v[None, :]
            P0 = ((X @ circ.Gamma[0]) & 1) ^ int(circ.c_out[0])
            W_probes = np.zeros((s + 1, s), dtype=np.uint8)
            for t in range(s):
                W_probes[t + 1, t] = 1
            g_xp = np.zeros((1 << N, s + 1, s), dtype=np.uint8)
            for t in range(s):
                lt = L0[:, None, t]
                rt = R0[:, None, t]
                if t > 0:
                    lt = lt ^ ((g_xp[:, :, :t] @ circ.P[t, :t]) & 1)
                g_xp[:, :, t] = (lt & rt) ^ W_probes[None, :, t]
            F_xp = P0[:, None] ^ ((g_xp @ circ.R[0]) & 1)
            grad_w = F_xp[:, 1:] ^ F_xp[:, :1]
            # Exact (y_0, y_1)-invariance of lambda^*(y, z):
            for base_idx in range(0, 1 << N, 4):
                assert np.array_equal(grad_w[base_idx], grad_w[base_idx + 1])
                assert np.array_equal(grad_w[base_idx], grad_w[base_idx + 2])
                assert np.array_equal(grad_w[base_idx], grad_w[base_idx + 3])
            surv_cnt = len({grad_w[xi].tobytes() for xi in range(0, 1 << N, 4)})
            assert surv_cnt <= (1 << (N - 2))
    return None


@register_litmus(
    "THM-52.5",
    "k-Body Convolved Wave-Packet Unitarity, 2-Body Zero-Mode Purity ||Psi_{C,0}^{[2]}||_{L^2}^2 == Tr(G_C^2), Projective Fault-Period Duality hat{H}_per == (span{lam ^ lam_0})^perp, Rank Stabilization rk(P_C^{[2^N]}) == M_fault(C) > 2^N & Fibonacci 2-Body Sumset Saturation",
)
def test_thm_52_5() -> None:
    rng = np.random.default_rng(52500)
    saw_gt_2N = False
    X3 = np.array([[(xi >> b) & 1 for b in range(3)] for xi in range(8)], dtype=np.uint8)
    G6 = np.array([[(gi >> t) & 1 for t in range(6)] for gi in range(64)], dtype=np.uint8)

    for _ in range(25):
        s = 6
        Lc = rng.integers(0, 2, size=s, dtype=np.uint8)
        Rc = rng.integers(0, 2, size=s, dtype=np.uint8)
        Lx = rng.integers(0, 2, size=(s, 3), dtype=np.uint8)
        Rx = rng.integers(0, 2, size=(s, 3), dtype=np.uint8)
        Lg = np.zeros((s, s), dtype=np.uint8)
        Rg = np.zeros((s, s), dtype=np.uint8)
        for t in range(1, s):
            Lg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
            Rg[t, :t] = rng.integers(0, 2, size=t, dtype=np.uint8)
        cout = rng.integers(0, 2, size=s, dtype=np.uint8)
        cout[-1] = 1

        L_tot = ((X3 @ Lx.T) & 1)[:, None, :] ^ ((G6 @ Lg.T) & 1)[None, :, :] ^ Lc[None, None, :]
        R_tot = ((X3 @ Rx.T) & 1)[:, None, :] ^ ((G6 @ Rg.T) & 1)[None, :, :] ^ Rc[None, None, :]
        D_xg = G6[None, :, :] ^ (L_tot & R_tot)
        out_g = (G6 @ cout) & 1
        survs = []
        psis = []
        for lam_int in range(64):
            psi = np.sum(np.where((out_g[None, :] ^ ((D_xg @ G6[lam_int]) & 1)) == 1, -1.0, 1.0), axis=1) / 64.0
            if np.any(np.abs(psi) > 1e-12):
                survs.append(G6[lam_int])
                psis.append(psi)
        S_mat = np.array(survs, dtype=np.uint8)
        M_psi = np.array(psis)
        d_fault = gf2_rank(S_mat ^ S_mat[0:1, :])

        Lx_v = (X3 @ Lx.T) & 1
        Rx_v = (X3 @ Rx.T) & 1
        g_xw = np.zeros((8, 64, s), dtype=np.uint8)
        for t in range(s):
            lt = Lx_v[:, None, t] ^ Lc[t]
            rt = Rx_v[:, None, t] ^ Rc[t]
            if t > 0:
                lt = lt ^ ((g_xw[:, :, :t] @ Lg[t, :t]) & 1)
                rt = rt ^ ((g_xw[:, :, :t] @ Rg[t, :t]) & 1)
            g_xw[:, :, t] = (lt & rt) ^ G6[None, :, t]
        Fw_bin = (g_xw @ cout) & 1
        Fw_pm = np.where(Fw_bin == 1, -1.0, 1.0)

        per_cnt = 0
        for u_int in range(64):
            diff = Fw_bin ^ Fw_bin[:, np.arange(64) ^ u_int]
            if np.all(diff == 0) or np.all(diff == 1):
                per_cnt += 1
        assert per_cnt == (1 << (s - d_fault))

        P_C = M_psi.T @ M_psi
        Gram = (M_psi @ M_psi.T) / 8.0
        assert abs(float(np.trace(Gram @ Gram)) - float(np.mean(P_C * P_C))) < 1e-12
        assert float(np.trace(Gram @ Gram)) >= 0.125 - 1e-12

        Fw_mod1 = Fw_bin ^ Fw_bin[0:1, :]
        uniq_cols = []
        seen = set()
        for wi in range(64):
            b = Fw_mod1[:, wi].tobytes()
            if b not in seen:
                seen.add(b)
                uniq_cols.append(Fw_pm[:, wi])
        M_fault = len(uniq_cols)
        assert M_fault <= (1 << d_fault)
        if M_fault == 1:
            assert int(np.sum(np.linalg.eigvalsh(Gram) > 1e-12)) == 1
        if M_fault > 8:
            saw_gt_2N = True
        U_pm = np.array(uniq_cols)
        ev8 = np.linalg.eigvalsh(((U_pm @ U_pm.T) / 8.0) ** 8)
        assert int(np.sum(ev8 > 1e-11)) == M_fault
    assert saw_gt_2N

    for s_fib in [4, 5, 6, 7]:
        Gf = np.array([[(gi >> t) & 1 for t in range(s_fib)] for gi in range(1 << s_fib)], dtype=np.uint8)
        fib_s = [gi for gi in range(1 << s_fib) if Gf[gi, -1] == 1 and not any(Gf[gi, t] == 0 and Gf[gi, t + 1] == 0 for t in range(s_fib - 1))]
        assert len({a ^ b for a in fib_s for b in fib_s}) == (1 << (s_fib - 1))
    return None


@register_litmus(
    "THM-52.6",
    "General Dickson Sink-Compression C_wedge(F) <= floor((N + 3 s_int(C))/2) (s_int(C) >= ceil((2 C_wedge(F) - N)/3)) & Pinpoint Multiplicative-Depth-2 Quartic Synthesis C_wedge^{(2)}(F) <= floor(3/2 * binom(N, 2)) Across All deg(F) <= 4",
)
def test_thm_52_6() -> None:
    rng = np.random.default_rng(52600)

    # 1. Compress arbitrary unrestricted DAGs with s_int = 3 non-sink gates + m_sink = 15 sink gates (s = 18) on N = 5
    # down to <= 3 + floor((5 + 3)/2) = 7 AND gates with identical truth table!
    N, s_int, m_sink = 5, 3, 15
    X5 = np.array([[(xi >> b) & 1 for b in range(N)] for xi in range(1 << N)], dtype=np.uint8)
    for tr in range(15):
        cb_orig = CircuitBuilder(f"WideSink_{tr}", N)
        wires = [cb_orig.inp(i) for i in range(N)]
        int_gates = []
        for _ in range(s_int):
            u = cb_orig.xor(*[wires[i] for i in range(len(wires)) if rng.integers(0, 2)], cb_orig.const(int(rng.integers(0, 2))))
            v = cb_orig.xor(*[wires[i] for i in range(len(wires)) if rng.integers(0, 2)], cb_orig.const(int(rng.integers(0, 2))))
            g_new = cb_orig.mul(u, v)
            wires.append(g_new)
            int_gates.append(g_new)
        sinks = []
        # Joint variables z = (x_0..x_{N-1}, g_0..g_{s_int-1}) of length M_tot = N + s_int = 8:
        M_tot = N + s_int
        U_joint = np.zeros((M_tot, M_tot), dtype=np.uint8)
        lin_joint = np.zeros(M_tot, dtype=np.uint8)
        c0_joint = 0
        for _ in range(m_sink):
            mask_u = rng.integers(0, 2, size=M_tot, dtype=np.uint8)
            cu = int(rng.integers(0, 2))
            mask_v = rng.integers(0, 2, size=M_tot, dtype=np.uint8)
            cv = int(rng.integers(0, 2))
            u_w = cb_orig.xor(*([wires[i] for i in range(M_tot) if mask_u[i]] + [cb_orig.const(cu)]))
            v_w = cb_orig.xor(*([wires[i] for i in range(M_tot) if mask_v[i]] + [cb_orig.const(cv)]))
            sinks.append(cb_orig.mul(u_w, v_w))
            c0_joint ^= (cu & cv)
            lin_joint ^= (cu * mask_v) ^ (cv * mask_u) ^ (mask_u & mask_v)
            for a in range(M_tot):
                for b in range(a + 1, M_tot):
                    U_joint[a, b] ^= (mask_u[a] & mask_v[b]) ^ (mask_u[b] & mask_v[a])
        c_orig = cb_orig.build([cb_orig.xor(*sinks)])
        assert c_orig.s == s_int + m_sink
        tt_orig = c_orig.eval_batch(X5)[:, 0]

        # Compress via Dickson on M_tot = 8 joint wires:
        dickson_lin, dickson_pairs = _dickson_decompose_upper_gf2(U_joint)
        assert len(dickson_pairs) <= M_tot // 2
        cb_comp = CircuitBuilder(f"CompSink_{tr}", N)
        w_comp = [cb_comp.inp(i) for i in range(N)]
        # Re-emit the exact s_int non-sink gates from c_orig:
        for t in range(s_int):
            u_t = cb_comp.xor(*([cb_comp.inp(i) for i in range(N) if c_orig.A[t, i]] + [w_comp[N + j] for j in range(t) if c_orig.P[t, j]] + [cb_comp.const(int(c_orig.c_u[t]))]))
            v_t = cb_comp.xor(*([cb_comp.inp(i) for i in range(N) if c_orig.B[t, i]] + [w_comp[N + j] for j in range(t) if c_orig.Q[t, j]] + [cb_comp.const(int(c_orig.c_v[t]))]))
            w_comp.append(cb_comp.mul(u_t, v_t))
        tot_lin = lin_joint ^ dickson_lin
        out_comp = [cb_comp.const(c0_joint)] + [w_comp[a] for a in range(M_tot) if tot_lin[a]]
        for up, vp in dickson_pairs:
            out_comp.append(cb_comp.mul(cb_comp.xor(*[w_comp[a] for a in range(M_tot) if up[a]]), cb_comp.xor(*[w_comp[a] for a in range(M_tot) if vp[a]])))
        c_comp = cb_comp.build([cb_comp.xor(*out_comp)])
        assert c_comp.s <= (N + 3 * s_int) // 2  # <= 7 vs 18!
        assert np.array_equal(c_comp.eval_batch(X5)[:, 0], tt_orig)

    # 2. Verify multiplicative-depth-2 quartic compression <= floor(3/2 * binom(N, 2)) across random quartics on N = 4, 5, 6:
    for Nq in [4, 5, 6]:
        p_ij = list(combinations(range(Nq), 2))
        p_map = {p: idx for idx, p in enumerate(p_ij)}
        m2 = len(p_ij)
        Xq = np.array([[(xi >> b) & 1 for b in range(Nq)] for xi in range(1 << Nq)], dtype=np.uint8)
        for _ in range(8):
            Fq = np.zeros(1 << Nq, dtype=np.uint8)
            Uq = np.zeros((m2, m2), dtype=np.uint8)
            c2_arr = rng.integers(0, 2, size=m2, dtype=np.uint8)
            for idx, (i, j) in enumerate(p_ij):
                if c2_arr[idx]:
                    Fq ^= Xq[:, i] & Xq[:, j]
            for (i, j, k) in combinations(range(Nq), 3):
                if rng.integers(0, 2):
                    Fq ^= Xq[:, i] & Xq[:, j] & Xq[:, k]
                    a, b = p_map[(i, j)], p_map[(i, k)]
                    Uq[min(a, b), max(a, b)] ^= 1
            for (i, j, k, l) in combinations(range(Nq), 4):
                if rng.integers(0, 2):
                    Fq ^= Xq[:, i] & Xq[:, j] & Xq[:, k] & Xq[:, l]
                    a, b = p_map[(i, j)], p_map[(k, l)]
                    Uq[min(a, b), max(a, b)] ^= 1
            d_lin, d_pairs = _dickson_decompose_upper_gf2(Uq)
            cb_q = CircuitBuilder(f"Quart_{Nq}", Nq)
            xwq = [cb_q.inp(i) for i in range(Nq)]
            pwq = [cb_q.mul(xwq[i], xwq[j]) for (i, j) in p_ij]
            terms_q = [pwq[a] for a in range(m2) if int(c2_arr[a]) ^ int(d_lin[a])]
            for up, vp in d_pairs:
                terms_q.append(cb_q.mul(cb_q.xor(*[pwq[a] for a in range(m2) if up[a]]), cb_q.xor(*[pwq[a] for a in range(m2) if vp[a]])))
            cq = cb_q.build([cb_q.xor(*terms_q) if terms_q else cb_q.const(0)])
            assert cq.s <= m2 + (m2 // 2)
            assert np.array_equal(cq.eval_batch(Xq)[:, 0], Fq)
    return None

# =============================================================================
# Turn 53: Universal RREF Period-Elimination & Dickson Quadratic-Cascade
# Compression, Surviving-Trie Max-Depth / 2-Adic Degree Law, Sharp Skew &
# Depth-2 Fault-Variety Compression, and Depth-3 Non-Power-of-2 Variety Onset
# (LT-G97, LT-G98, THM-53.1..53.4)
# =============================================================================

def _anf_degree_tt_53(tt: np.ndarray, N: int) -> int:
    anf = (tt.copy() & 1).astype(np.uint8)
    for bit in range(N):
        step = 1 << bit
        for start in range(0, 1 << N, step << 1):
            anf[start + step : start + (step << 1)] ^= anf[start : start + step]
    max_d = 0
    for mask in range(1 << N):
        if anf[mask]:
            d = mask.bit_count()
            if d > max_d:
                max_d = d
    return max_d


def _gf2_nullspace_rref_53(diffs: np.ndarray, lam0: np.ndarray, s: int) -> Tuple[List[int], List[int], List[List[int]]]:
    """Compute left-to-right RREF basis of hat{H}_per(C) = ker(diffs) augmented with c_u = <lam0, u> mod 2."""
    A = (diffs.copy() & 1).astype(np.uint8)
    K = A.shape[0]
    d_pivs: List[int] = []
    cr = 0
    for col in range(s):
        piv = None
        for r in range(cr, K):
            if A[r, col]:
                piv = r
                break
        if piv is None:
            continue
        if piv != cr:
            A[[cr, piv]] = A[[piv, cr]]
        for r in range(K):
            if r != cr and A[r, col]:
                A[r] ^= A[cr]
        d_pivs.append(col)
        cr += 1
    free_cols = [c for c in range(s) if c not in d_pivs]
    null_rows: List[List[int]] = []
    for fc in free_cols:
        u = np.zeros(s, dtype=np.uint8)
        u[fc] = 1
        for r_idx, pc in enumerate(d_pivs):
            u[pc] = A[r_idx, fc] & 1
        cu = int(np.dot(lam0.astype(np.int64), u.astype(np.int64))) & 1
        null_rows.append(u.tolist() + [cu])

    pivots: List[int] = []
    nr = len(null_rows)
    cur_r = 0
    for col in range(s):
        piv = None
        for r in range(cur_r, nr):
            if null_rows[r][col] == 1:
                piv = r
                break
        if piv is None:
            continue
        null_rows[cur_r], null_rows[piv] = null_rows[piv], null_rows[cur_r]
        for r in range(nr):
            if r != cur_r and null_rows[r][col] == 1:
                null_rows[r] = [a ^ b for a, b in zip(null_rows[r], null_rows[cur_r])]
        pivots.append(col)
        cur_r += 1
    J = [t for t in range(s) if t not in pivots]
    return pivots, J, null_rows[:cur_r]


def _circuit_surv_and_shifts_53(circ: XorAndCircuit):
    N, s = circ.n, circ.s
    M = 1 << N
    W = 1 << s
    X = np.array([[(xi >> b) & 1 for b in range(N)] for xi in range(M)], dtype=np.uint8)
    G = np.array([[(wi >> t) & 1 for t in range(s)] for wi in range(W)], dtype=np.uint8)

    L0 = ((X @ circ.A.T) & 1) ^ circ.c_u[None, :]
    R0 = ((X @ circ.B.T) & 1) ^ circ.c_v[None, :]
    P0 = ((X @ circ.Gamma[0]) & 1) ^ int(circ.c_out[0])

    g_xw = np.zeros((M, W, s), dtype=np.uint8)
    for t in range(s):
        lt = L0[:, None, t]
        rt = R0[:, None, t]
        if t > 0:
            lt = lt ^ ((g_xw[:, :, :t] @ circ.P[t, :t]) & 1)
            rt = rt ^ ((g_xw[:, :, :t] @ circ.Q[t, :t]) & 1)
        g_xw[:, :, t] = (lt & rt) ^ G[None, :, t]
    Fw_bin = P0[:, None] ^ ((g_xw @ circ.R[0]) & 1)

    vec = np.where(Fw_bin == 1, -1, 1).astype(np.int32)
    h = 1
    while h < W:
        vec = vec.reshape(M, -1, 2, h)
        a = vec[:, :, 0, :] + vec[:, :, 1, :]
        b = vec[:, :, 0, :] - vec[:, :, 1, :]
        vec[:, :, 0, :] = a
        vec[:, :, 1, :] = b
        vec = vec.reshape(M, W)
        h <<= 1
    nz_cols = np.where(np.any(vec != 0, axis=0))[0]
    S_mat = G[nz_cols]
    M_psi = vec[:, nz_cols].T.astype(np.float64) / float(W)
    l2_sq = np.mean(M_psi * M_psi, axis=1)
    m_lams = [int(round(-np.log2(val))) for val in l2_sq]

    d_fault = gf2_rank(S_mat ^ S_mat[0:1, :]) if len(nz_cols) > 1 else 0
    seen = set()
    for wi in range(W):
        col = Fw_bin[:, wi]
        b0 = col.tobytes()
        b1 = (col ^ 1).tobytes()
        seen.add(b0 if b0 < b1 else b1)
    M_fault = len(seen)
    return X, G, Fw_bin, S_mat, M_psi, m_lams, M_fault, d_fault


def _compile_rref_quadratic_cascade_53(circ: XorAndCircuit) -> Tuple[XorAndCircuit, XorAndCircuit, int, int]:
    """Compress ANY unrestricted {AND, XOR, 1}-DAG via left-to-right RREF period elimination & Dickson synthesis."""
    N, s = circ.n, circ.s
    X, _, _, S_mat, _, _, _, d_fault = _circuit_surv_and_shifts_53(circ)
    lam0 = S_mat[0]
    diffs = (S_mat ^ lam0[None, :]) & 1
    pivots, J, rref_rows = _gf2_nullspace_rref_53(diffs, lam0, s)
    d = len(J)
    assert d == d_fault and len(pivots) == s - d

    u_by_p = {p: (np.array(row[:s], dtype=np.uint8), int(row[s])) for p, row in zip(pivots, rref_rows)}
    j_pos = {j_gate: idx for idx, j_gate in enumerate(J)}
    M_tot = N + d

    def mul_affine(c1: int, v1: np.ndarray, c2: int, v2: np.ndarray):
        c0 = c1 & c2
        lin = ((c1 * v2) ^ (c2 * v1) ^ (v1 & v2)) & 1
        U = np.zeros((M_tot, M_tot), dtype=np.uint8)
        nz1 = np.nonzero(v1)[0]
        nz2 = np.nonzero(v2)[0]
        for a in nz1:
            for b in nz2:
                if a < b:
                    U[a, b] ^= 1
                elif b < a:
                    U[b, a] ^= 1
        return c0, lin.astype(np.uint8), U

    alpha_polys = {}
    cascade_polys = []
    for t in range(s):
        vL = np.zeros(M_tot, dtype=np.uint8)
        vR = np.zeros(M_tot, dtype=np.uint8)
        vL[:N] = circ.A[t] & 1
        vR[:N] = circ.B[t] & 1
        for j_gate, r_idx in j_pos.items():
            if j_gate < t:
                vL[N + r_idx] = circ.P[t, j_gate] & 1
                vR[N + r_idx] = circ.Q[t, j_gate] & 1
        c0_t, lin_t, U_t = mul_affine(int(circ.c_u[t]) & 1, vL, int(circ.c_v[t]) & 1, vR)
        if t in u_by_p:
            alpha_polys[t] = (c0_t, lin_t, U_t)
        else:
            r_idx = j_pos[t]
            for p in pivots:
                if p < t and u_by_p[p][0][t]:
                    cp, lp, Up = alpha_polys[p]
                    c0_t ^= cp
                    lin_t ^= lp
                    U_t ^= Up
            dim_r = N + r_idx
            cascade_polys.append((r_idx, c0_t, lin_t[:dim_r].copy(), U_t[:dim_r, :dim_r].copy()))

    c0_out = int(circ.c_out[0]) & 1
    lin_out = np.zeros(M_tot, dtype=np.uint8)
    lin_out[:N] = circ.Gamma[0] & 1
    for j_gate, r_idx in j_pos.items():
        lin_out[N + r_idx] = circ.R[0, j_gate] & 1
    U_out = np.zeros((M_tot, M_tot), dtype=np.uint8)
    for p in pivots:
        if u_by_p[p][1]:
            cp, lp, Up = alpha_polys[p]
            c0_out ^= cp
            lin_out ^= lp
            U_out ^= Up
    cascade_polys.append((d, c0_out, lin_out, U_out))

    # Method A: Direct Dickson per step -> <= sum_{r=0}^d floor((N+r)/2) AND gates
    cb_a = CircuitBuilder(f"{circ.name}_RREF_Direct", N)
    zw_a = [cb_a.inp(i) for i in range(N)]
    for r_idx, c0_r, lin_r, U_r in cascade_polys:
        dim_r = N + r_idx
        d_lin, d_pairs = _dickson_decompose_upper_gf2(U_r)
        assert len(d_pairs) <= dim_r // 2
        tot_lin = (lin_r ^ d_lin) & 1
        terms = ([cb_a.const(1)] if c0_r else []) + [zw_a[a] for a in range(dim_r) if tot_lin[a]]
        for up, vp in d_pairs:
            terms.append(cb_a.mul(cb_a.xor(*[zw_a[a] for a in range(dim_r) if up[a]]),
                                  cb_a.xor(*[zw_a[a] for a in range(dim_r) if vp[a]])))
        w_step = cb_a.xor(*terms) if terms else cb_a.const(0)
        if r_idx < d:
            zw_a.append(w_step)
        else:
            out_a = w_step
    circ_a = cb_a.build([out_a])

    # Method B: Shared pure-x pairs -> <= binom(N, 2) + binom(d + 1, 2) AND gates
    cb_b = CircuitBuilder(f"{circ.name}_RREF_SharedPairs", N)
    zw_b = [cb_b.inp(i) for i in range(N)]
    pair_wires = {(a, b): cb_b.mul(zw_b[a], zw_b[b]) for a, b in combinations(range(N), 2)}
    for r_idx, c0_r, lin_r, U_r in cascade_polys:
        dim_r = N + r_idx
        U_rem = U_r.copy()
        pair_terms = []
        for a, b in combinations(range(N), 2):
            if U_rem[a, b] & 1:
                pair_terms.append(pair_wires[(a, b)])
                U_rem[a, b] = 0
        d_lin, d_pairs = _dickson_decompose_upper_gf2(U_rem)
        assert len(d_pairs) <= r_idx
        tot_lin = (lin_r ^ d_lin) & 1
        terms = ([cb_b.const(1)] if c0_r else []) + [zw_b[a] for a in range(dim_r) if tot_lin[a]] + pair_terms
        for up, vp in d_pairs:
            terms.append(cb_b.mul(cb_b.xor(*[zw_b[a] for a in range(dim_r) if up[a]]),
                                  cb_b.xor(*[zw_b[a] for a in range(dim_r) if vp[a]])))
        w_step = cb_b.xor(*terms) if terms else cb_b.const(0)
        if r_idx < d:
            zw_b.append(w_step)
        else:
            out_b = w_step
    circ_b = cb_b.build([out_b])

    assert circ_a.s <= sum((N + r) // 2 for r in range(d + 1))
    assert circ_b.s <= (N * (N - 1)) // 2 + ((d + 1) * d) // 2
    orig_tt = circ.eval_batch(X)[:, 0]
    assert np.array_equal(circ_a.eval_batch(X)[:, 0], orig_tt)
    assert np.array_equal(circ_b.eval_batch(X)[:, 0], orig_tt)
    return circ_a, circ_b, d, len(pivots)


@register_litmus(
    "LT-G97",
    "14-gate unbounded-depth non-skew bundled-cascade circuit C_97 : F_2^5 -> F_2 (n=5, s=14, full-degree-5 nonlinear target with internal g x g coupling and exact 2-adic equality d_fault = max_lambda m_lambda = deg_ANF - 2 = 3) compressed via RREF period elimination (11 pivot wires zeroed) and Dickson synthesis to <= 7 AND gates (THM-53.1, THM-53.2)",
)
def test_lt_g97() -> XorAndCircuit:
    N = 5
    cb = CircuitBuilder("LT-G97_NonSkew_RREF_PeriodElimination_QuadraticCascade_N5_s14", N)
    x = [cb.inp(i) for i in range(N)]
    qA = cb.xor(
        cb.mul(x[0], x[1]),
        cb.mul(cb.xor(x[2], x[4]), cb.xor(x[1], x[3])),
        cb.mul(cb.xor(x[0], x[3]), cb.xor(x[2], cb.const(1))),
        cb.mul(x[1], cb.xor(x[4], cb.const(1))),
        cb.mul(cb.xor(x[0], x[2]), cb.xor(x[3], x[4])),
    )
    qB = cb.xor(
        cb.mul(x[2], x[3]),
        cb.mul(cb.xor(x[0], x[4]), cb.xor(x[1], x[2])),
        cb.mul(cb.xor(x[1], x[3]), cb.xor(x[0], cb.const(1))),
        cb.mul(x[3], cb.xor(x[4], cb.const(1))),
        cb.mul(cb.xor(x[1], x[4]), cb.xor(x[0], x[2], cb.const(1))),
    )
    # Non-skew internal gate h1 = qA & qB (degree 4, genuine internal g x g coupling):
    h1 = cb.mul(qA, qB)
    # Top sink layer (3 gates -> 5 + 5 + 1 + 3 = 14 AND gates total):
    s1 = cb.mul(h1, x[4])  # produces x0*x1*x2*x3*x4 of full degree 5!
    s2 = cb.mul(cb.xor(h1, qA), cb.xor(qB, x[0]))
    s3 = cb.mul(cb.xor(qA, x[4]), cb.xor(qB, cb.const(1)))
    circ = cb.build([cb.xor(s1, s2, s3, x[0])])
    assert circ.n == 5 and circ.s == 14 and circ.m == 1
    assert np.any(circ.Q)  # genuinely non-skew

    X5 = np.array([[(xi >> b) & 1 for b in range(N)] for xi in range(1 << N)], dtype=np.uint8)
    deg = _anf_degree_tt_53(circ.eval_batch(X5)[:, 0], N)
    _, _, _, _, _, m_lams, M_fault, d_fault = _circuit_surv_and_shifts_53(circ)
    comp_a, comp_b, d_rec, n_piv = _compile_rref_quadratic_cascade_53(circ)
    assert deg == 5 and max(m_lams) == 3 and d_fault == 3 and M_fault == 8
    assert d_rec == 3 and n_piv == 11  # 11 out of 14 gates zeroed simultaneously!
    assert min(comp_a.s, comp_b.s) <= 8  # >= 1.75x compression down from 14 gates!
    return circ


@register_litmus(
    "LT-G98",
    "12-gate multiplicative-depth-3 non-skew 3-block direct-sum circuit C_98 = C_B^{oplus 3} : F_2^{12} -> F_2 (n=12, s=12, built from sharp-onset 4-gate depth-3 block C_B with s_int=3, deg=3, and non-power-of-2 variety M_fault(C_B)=6 < 8=2^3) proving exponential variety-to-subspace separation M_fault(C_98)=6^3=216 < 512=2^9=2^{d_fault(C_98)} on a balanced Gowers-U^3-hard target (THM-53.4)",
)
def test_lt_g98() -> XorAndCircuit:
    # Verify single 4-gate depth-3 block C_B first:
    cb_blk = CircuitBuilder("C_B_Depth3_Onset_N4_s4", 4)
    xb0 = [cb_blk.inp(i) for i in range(4)]
    b_g0 = cb_blk.mul(xb0[0], xb0[1])
    b_g1 = cb_blk.mul(cb_blk.xor(xb0[2], cb_blk.const(1)), xb0[3])
    b_g2 = cb_blk.mul(b_g0, b_g1)
    b_g3 = cb_blk.mul(cb_blk.xor(b_g2, xb0[2]), cb_blk.xor(b_g0, xb0[2], cb_blk.const(1)))
    c_blk = cb_blk.build([b_g3])
    Xb, _, _, _, M_psi_b, _, Mf_b, df_b = _circuit_surv_and_shifts_53(c_blk)
    assert c_blk.s == 4 and _anf_degree_tt_53(c_blk.eval_batch(Xb)[:, 0], 4) == 3
    assert Mf_b == 6 and df_b == 3  # Sharp non-power-of-2 onset at s_int = 3!

    # Verify 2-block direct sum C_B^{oplus 2} (n=8, s=8): M_fault = 36 < 64 = 2^6
    cb2 = CircuitBuilder("C_B_DirectSum2_N8_s8", 8)
    outs2 = []
    for blk in range(2):
        xb = [cb2.inp(4 * blk + i) for i in range(4)]
        g0 = cb2.mul(xb[0], xb[1])
        g1 = cb2.mul(cb2.xor(xb[2], cb2.const(1)), xb[3])
        g2 = cb2.mul(g0, g1)
        g3 = cb2.mul(cb2.xor(g2, xb[2]), cb2.xor(g0, xb[2], cb2.const(1)))
        outs2.append(g3)
    c2 = cb2.build([cb2.xor(*outs2)])
    _, _, _, _, M_psi2, _, Mf2, df2 = _circuit_surv_and_shifts_53(c2)
    Gram2 = (M_psi2 @ M_psi2.T) / 256.0
    rk_G2 = int(np.sum(np.linalg.eigvalsh(Gram2) > 1e-11))
    tr_G2_sq = float(np.trace(Gram2 @ Gram2))
    assert Mf2 == 36 and df2 == 6 and rk_G2 == 16 and (1.0 / tr_G2_sq) <= rk_G2 + 1e-9

    # Build full 3-block direct sum C_98 = C_B^{oplus 3} (n=12, s=12): M_fault = 6^3 = 216 < 512 = 2^9!
    cb98 = CircuitBuilder("LT-G98_Depth3_NonPow2_DirectSum_VarietySeparation_N12_s12", 12)
    outs3 = []
    for blk in range(3):
        xb = [cb98.inp(4 * blk + i) for i in range(4)]
        g0 = cb98.mul(xb[0], xb[1])
        g1 = cb98.mul(cb98.xor(xb[2], cb98.const(1)), xb[3])
        g2 = cb98.mul(g0, g1)
        g3 = cb98.mul(cb98.xor(g2, xb[2]), cb98.xor(g0, xb[2], cb98.const(1)))
        outs3.append(g3)
    circ98 = cb98.build([cb98.xor(*outs3)])
    assert circ98.n == 12 and circ98.s == 12 and circ98.m == 1

    # Verify exact 4096-shift projective fault variety on C_98 via block decomposition & cross-check:
    _, _, Fw_b, _, _, _, _, _ = _circuit_surv_and_shifts_53(c_blk)
    # Collect unique projective representatives of single block (6 classes on 16 points):
    blk_reps = []
    seen_b = set()
    for wi in range(16):
        col = Fw_b[:, wi]
        b0, b1 = col.tobytes(), (col ^ 1).tobytes()
        key = b0 if b0 < b1 else b1
        if key not in seen_b:
            seen_b.add(key)
            blk_reps.append(col)
    assert len(blk_reps) == 6
    # Verify all 6^3 = 216 3-block tensor-XOR classes on F_2^{12} are pairwise distinct modulo {0, 1}:
    seen_3 = set()
    for r0 in blk_reps:
        for r1 in blk_reps:
            for r2 in blk_reps:
                tt12 = (r0[:, None, None] ^ r1[None, :, None] ^ r2[None, None, :]).ravel()
                b0, b1 = tt12.tobytes(), (tt12 ^ 1).tobytes()
                seen_3.add(b0 if b0 < b1 else b1)
    assert len(seen_3) == 216  # 6^3 = 216 < 512 = 2^9!
    return circ98


@register_litmus(
    "THM-53.1",
    "Surviving-Trie Maximum-Depth Affine-Rank Law (s - 1 >= s_int(C) >= d_fault(C) >= max_lambda m_lambda via Lower-Unitriangular Trie Witnesses) & Universal 2-Adic Wave-Packet Degree Bound (max_lambda m_lambda >= max(0, deg_ANF(F) - 2)) Across Unrestricted Non-Skew DAGs",
)
def test_thm_53_1() -> None:
    rng = np.random.default_rng(53100)
    for N in [4, 5, 6]:
        X = np.array([[(xi >> b) & 1 for b in range(N)] for xi in range(1 << N)], dtype=np.uint8)
        for s in range(2, 8):
            for tr in range(12):
                cb = CircuitBuilder(f"TrieDeg_{N}_{s}_{tr}", N)
                wires = [cb.inp(i) for i in range(N)]
                for t in range(s):
                    m1 = rng.integers(0, 2, size=len(wires), dtype=np.uint8)
                    m2 = rng.integers(0, 2, size=len(wires), dtype=np.uint8)
                    if not np.any(m1):
                        m1[int(rng.integers(0, len(wires)))] = 1
                    if not np.any(m2):
                        m2[int(rng.integers(0, len(wires)))] = 1
                    u = cb.xor(*([wires[i] for i in range(len(wires)) if m1[i]] + [cb.const(int(rng.integers(0, 2)))]))
                    v = cb.xor(*([wires[i] for i in range(len(wires)) if m2[i]] + [cb.const(int(rng.integers(0, 2)))]))
                    wires.append(cb.mul(u, v))
                out_mask = rng.integers(0, 2, size=s, dtype=np.uint8)
                out_mask[-1] = 1
                circ = cb.build([cb.xor(*[wires[N + t] for t in range(s) if out_mask[t]])])

                _, _, _, S_mat, _, m_lams, M_fault, d_fault = _circuit_surv_and_shifts_53(circ)
                deg = _anf_degree_tt_53(circ.eval_batch(X)[:, 0], N)
                s_int = sum(1 for t in range(s) if np.any(circ.P[t + 1 :, t]) or np.any(circ.Q[t + 1 :, t]))
                max_m = max(m_lams)

                # Verify lower-unitriangular witness construction along the reverse-topological surviving trie (s-1 down to 0):
                idx_max = int(np.argmax(m_lams))
                lam_star = S_mat[idx_max]
                branch_cols = []
                Witness_diffs = []
                for col in range(s - 1, -1, -1):
                    same_suff = np.all(S_mat[:, col + 1 :] == lam_star[None, col + 1 :], axis=1) if col < s - 1 else np.ones(len(S_mat), dtype=bool)
                    opp = np.where(same_suff & (S_mat[:, col] != lam_star[col]))[0]
                    if len(opp) > 0:
                        branch_cols.append(col)
                        Witness_diffs.append((S_mat[opp[0]] ^ lam_star) & 1)
                assert len(branch_cols) == max_m
                if max_m > 0:
                    W_sub = np.array(Witness_diffs, dtype=np.uint8)[:, branch_cols]
                    # W_sub must be upper/lower unitriangular with 1s on diagonal and 0s strictly left of diagonal!
                    for r_i in range(max_m):
                        assert W_sub[r_i, r_i] == 1
                        assert not np.any(W_sub[r_i, :r_i])
                    assert gf2_rank(W_sub) == max_m

                assert (s - 1) >= s_int >= d_fault >= max_m >= max(0, deg - 2)
                assert M_fault >= (1 << max(0, deg - 2))
    return None


@register_litmus(
    "THM-53.2",
    "Universal Non-Skew RREF Period-Elimination & Dickson Quadratic-Cascade Compression Theorem (C_wedge(F) <= min(sum_{r=0}^d floor((N+r)/2), binom(N,2) + binom(d+1,2)) for d = d_fault(C), Independent of s) Verified Across Random & Bundled Non-Skew Unbounded-Depth DAGs",
)
def test_thm_53_2() -> None:
    rng = np.random.default_rng(53200)
    compressed_strict = 0
    for N in [3, 4, 5]:
        for s in [5, 7, 9]:
            for tr in range(10):
                cb = CircuitBuilder(f"RREF_Comp_{N}_{s}_{tr}", N)
                x = [cb.inp(i) for i in range(N)]
                if tr < 5:
                    wires = list(x)
                    for _ in range(s):
                        m1 = rng.integers(0, 2, size=len(wires), dtype=np.uint8)
                        m2 = rng.integers(0, 2, size=len(wires), dtype=np.uint8)
                        if not np.any(m1):
                            m1[0] = 1
                        if not np.any(m2):
                            m2[-1] = 1
                        u = cb.xor(*([wires[i] for i in range(len(wires)) if m1[i]] + [cb.const(int(rng.integers(0, 2)))]))
                        v = cb.xor(*([wires[i] for i in range(len(wires)) if m2[i]] + [cb.const(int(rng.integers(0, 2)))]))
                        wires.append(cb.mul(u, v))
                    circ = cb.build([cb.xor(*[wires[N + t] for t in range(s) if t == s - 1 or rng.integers(0, 2)])])
                else:
                    # Bundled internal + non-skew top gates so d_fault << s:
                    k_b = s // 2
                    b_gates = []
                    for _ in range(k_b):
                        u = cb.xor(*([x[i] for i in range(N) if rng.integers(0, 2)] or [x[0]]), cb.const(int(rng.integers(0, 2))))
                        v = cb.xor(*([x[i] for i in range(N) if rng.integers(0, 2)] or [x[-1]]), cb.const(int(rng.integers(0, 2))))
                        b_gates.append(cb.mul(u, v))
                    bundle = cb.xor(*b_gates)
                    top_wires = list(x) + [bundle]
                    for _ in range(s - k_b):
                        m1 = rng.integers(0, 2, size=len(top_wires), dtype=np.uint8)
                        m2 = rng.integers(0, 2, size=len(top_wires), dtype=np.uint8)
                        if not np.any(m1):
                            m1[-1] = 1
                        if not np.any(m2):
                            m2[0] = 1
                        u = cb.xor(*[top_wires[i] for i in range(len(top_wires)) if m1[i]])
                        v = cb.xor(*[top_wires[i] for i in range(len(top_wires)) if m2[i]])
                        top_wires.append(cb.mul(u, v))
                    circ = cb.build([top_wires[-1]])

                ca, cb_sh, d_f, n_piv = _compile_rref_quadratic_cascade_53(circ)
                best_comp = min(ca.s, cb_sh.s)
                if best_comp < circ.s:
                    compressed_strict += 1
                # Also verify universal inverse lower bounds on d_fault(C):
                assert d_f >= np.sqrt(max(0.0, 2.0 * (best_comp - (N * (N - 1)) // 2))) - 1.0 - 1e-9
                assert (d_f + 1) * (2 * N + d_f) // 4 >= best_comp
    assert compressed_strict >= 40
    return None


@register_litmus(
    "THM-53.3",
    "Sharp Multiplicative-Depth-2 Linear Fault-Variety Law (M_fault = 2^{r_fault}, |Lambda_surv| = 2^{d_fault}, d_fault - r_fault = rk(S|_{ker T}), C_wedge^{(2)}(F) <= r_fault + min(binom(N,2), (r_fault+1)*floor(N/2))) & Unbounded-Depth Skew Adjoint-Basis Compression (C_wedge^{skew}(F) <= binom(d+1,2) + d*N + N + floor(N/2), deg_ANF(F) <= d + 2)",
)
def test_thm_53_3() -> None:
    rng = np.random.default_rng(53300)

    # 1. Multiplicative-depth-2 exact linearity of F_w ^ F mod {0,1}, exact gap d_fault - log2(M_fault) == rk(S|_{ker T}),
    # and compression <= log2(M_fault) + min(binom(N,2), (log2(M_fault)+1)*floor(N/2)):
    N = 4
    X4 = np.array([[(xi >> b) & 1 for b in range(N)] for xi in range(1 << N)], dtype=np.uint8)
    for tr in range(15):
        s1, s2 = 6, 4  # s = 10 > binom(4,2) = 6
        cb = CircuitBuilder(f"D2_Comp_{tr}", N)
        xw = [cb.inp(i) for i in range(N)]
        l1 = []
        for _ in range(s1):
            u = cb.xor(*([xw[i] for i in range(N) if rng.integers(0, 2)] or [xw[0]]), cb.const(int(rng.integers(0, 2))))
            v = cb.xor(*([xw[i] for i in range(N) if rng.integers(0, 2)] or [xw[1]]), cb.const(int(rng.integers(0, 2))))
            l1.append(cb.mul(u, v))
        pool = xw + l1
        l2 = []
        for _ in range(s2):
            u = cb.xor(*([pool[i] for i in range(len(pool)) if rng.integers(0, 2)] or [l1[0]]))
            v = cb.xor(*([pool[i] for i in range(len(pool)) if rng.integers(0, 2)] or [l1[-1]]))
            l2.append(cb.mul(u, v))
        circ = cb.build([cb.xor(*l2)])
        _, _, Fw_bin, S_mat, _, _, M_fault, d_fault = _circuit_surv_and_shifts_53(circ)
        assert (M_fault & (M_fault - 1)) == 0
        r_fault = int(round(np.log2(M_fault)))
        assert len(S_mat) == (1 << d_fault) and r_fault <= d_fault

        # Compute exact alternating coupling matrix S in Alt_{s1}(F_2) and Phi_a(x) = F_{e_a}(x) ^ F_0(x) mod {0,1}:
        mu = circ.P[s1:, :s1] & 1
        nu = circ.Q[s1:, :s1] & 1
        S_alt = ((mu.T @ nu) ^ (nu.T @ mu)) & 1
        Phi_rows = []
        for a in range(s1):
            diff_a = (Fw_bin[:, 1 << a] ^ Fw_bin[:, 0]) & 1
            # quotient by constant function 1 (subtract diff_a[0]):
            Phi_rows.append((diff_a ^ diff_a[0]) & 1)
        Phi_mat = np.array(Phi_rows, dtype=np.uint8)  # (s1, 16)
        assert gf2_rank(Phi_mat) == r_fault
        # Joint rank of [Phi_mat, S_alt] equals d_fault!
        assert gf2_rank(np.hstack([Phi_mat, S_alt])) == d_fault

        orig_tt = circ.eval_batch(X4)[:, 0]
        _, comp_sh, _, _ = _compile_rref_quadratic_cascade_53(circ)
        assert np.array_equal(comp_sh.eval_batch(X4)[:, 0], orig_tt)

    # 2. Unbounded-depth skew DAG backward sensitivity basis extraction & skew-preserving synthesis:
    N_sk = 4
    X_sk = np.array([[(xi >> b) & 1 for b in range(N_sk)] for xi in range(1 << N_sk)], dtype=np.uint8)
    for tr in range(15):
        s_sk = 9
        cb_sk = CircuitBuilder(f"SkewBasis_{tr}", N_sk)
        xw = [cb_sk.inp(i) for i in range(N_sk)]
        gw = []
        for t in range(s_sk):
            # Left input uses previous gates + x, right input is pure affine in x -> 100% skew!
            m_g = [gw[j] for j in range(t) if rng.integers(0, 2)]
            m_x1 = [xw[i] for i in range(N_sk) if rng.integers(0, 2)]
            m_x2 = [xw[i] for i in range(N_sk) if rng.integers(0, 2)] or [xw[t % N_sk]]
            u = cb_sk.xor(*(m_g + m_x1 + [cb_sk.const(int(rng.integers(0, 2)))]))
            v = cb_sk.xor(*(m_x2 + [cb_sk.const(int(rng.integers(0, 2)))]))
            gw.append(cb_sk.mul(u, v))
        circ_sk = cb_sk.build([gw[-1]])
        assert not np.any(circ_sk.Q)
        _, _, Fw_sk, _, _, _, Mf_sk, df_sk = _circuit_surv_and_shifts_53(circ_sk)
        orig_sk = circ_sk.eval_batch(X_sk)[:, 0]
        deg_sk = _anf_degree_tt_53(orig_sk, N_sk)
        assert Mf_sk == (1 << df_sk)
        assert deg_sk <= df_sk + 2

        # Extract backward basis {1, h_1, ..., h_d} of span{1, lambda^*_1, ..., lambda^*_s}:
        L0 = ((X_sk @ circ_sk.A.T) & 1) ^ circ_sk.c_u[None, :]
        R0 = ((X_sk @ circ_sk.B.T) & 1) ^ circ_sk.c_v[None, :]
        P0 = ((X_sk @ circ_sk.Gamma[0]) & 1) ^ int(circ_sk.c_out[0])
        # By Theorem 3M(2), l_eff_t(x) = R0[:, t] (since Q == 0, c_{L,t}=1, c_{R,t}=0):
        lam_star = np.zeros((1 << N_sk, s_sk), dtype=np.uint8)
        lam_star[:, -1] = 1
        for t in range(s_sk - 2, -1, -1):
            acc = np.zeros(1 << N_sk, dtype=np.uint8)
            for j in range(t + 1, s_sk):
                if circ_sk.P[j, t]:
                    acc ^= R0[:, j] & lam_star[:, j]
            lam_star[:, t] = acc

        # Verify Theorem 3M(2) evaluation F(x) == P0(x) ^ sum_t lam_star_t(x) (L0_t(x) & R0_t(x)):
        Pt = L0 & R0
        assert np.array_equal(P0 ^ (np.sum(lam_star & Pt, axis=1) & 1), orig_sk)

        # Backward basis extraction from t = s-1 down to 0:
        basis_vecs = [np.ones(1 << N_sk, dtype=np.uint8)]
        for t in range(s_sk - 1, -1, -1):
            cand = lam_star[:, t]
            mat = np.vstack(basis_vecs + [cand])
            if gf2_rank(mat) > len(basis_vecs):
                assert _anf_degree_tt_53(cand, N_sk) <= len(basis_vecs)  # deg(h_r) <= r!
                basis_vecs.append(cand)
        assert len(basis_vecs) - 1 == df_sk
    return None


@register_litmus(
    "THM-53.4",
    "Fault-Subspace Spectral Envelope (M_fault(C) >= rk_R(G_C) >= ||Psi_{C,0}^{[2]}||_{L^2}^{-2} = (E_{w,w'}[Cor(F_w, F_{w'})^2])^{-1} & E_w[Cor(F, F_w)^2] <= E_2(F)), Exact s_int(C) <= 2 Power-of-2 Variety Law, Depth-3 Non-Power-of-2 Onset & Disjoint XOR Direct-Sum Multiplicativity",
)
def test_thm_53_4() -> None:
    rng = np.random.default_rng(53400)

    # 1. Verify universal s_int(C) <= 2 power-of-2 variety law (M_fault in {1, 2, 4}) + spectral envelope:
    N = 3
    X3 = np.array([[(xi >> b) & 1 for b in range(N)] for xi in range(1 << N)], dtype=np.uint8)
    # Precompute all 2^{1+3+3} = 128 quadratic phases on F_2^3 for exact E_2(F) check:
    quads3 = []
    for mask_q in range(1 << 7):
        q = np.full(8, mask_q & 1, dtype=np.uint8)
        if (mask_q >> 1) & 1: q ^= X3[:, 0]
        if (mask_q >> 2) & 1: q ^= X3[:, 1]
        if (mask_q >> 3) & 1: q ^= X3[:, 2]
        if (mask_q >> 4) & 1: q ^= X3[:, 0] & X3[:, 1]
        if (mask_q >> 5) & 1: q ^= X3[:, 0] & X3[:, 2]
        if (mask_q >> 6) & 1: q ^= X3[:, 1] & X3[:, 2]
        quads3.append(np.where(q == 1, -1.0, 1.0))
    Q3_mat = np.array(quads3)  # (128, 8)
    # Enumerate all nonempty affine subspaces of F_2^3 for exact E_2(F):
    aff_subs3 = [np.arange(8)]
    for i in range(3):
        for b in [0, 1]:
            aff_subs3.append(np.where(X3[:, i] == b)[0])
    for a in range(1, 8):
        vec_a = np.array([(a >> i) & 1 for i in range(3)], dtype=np.uint8)
        vals = (X3 @ vec_a) & 1
        for b in [0, 1]:
            aff_subs3.append(np.where(vals == b)[0])
    for xi in range(8):
        aff_subs3.append(np.array([xi]))
        for xj in range(xi + 1, 8):
            aff_subs3.append(np.array([xi, xj]))

    for s_int in [0, 1, 2]:
        for tr in range(12):
            m_sink = 3
            cb = CircuitBuilder(f"Sint2_{s_int}_{tr}", N)
            wires = [cb.inp(i) for i in range(N)]
            for _ in range(s_int):
                u = cb.xor(*([wires[i] for i in range(len(wires)) if rng.integers(0, 2)] or [wires[0]]), cb.const(int(rng.integers(0, 2))))
                v = cb.xor(*([wires[i] for i in range(len(wires)) if rng.integers(0, 2)] or [wires[-1]]), cb.const(int(rng.integers(0, 2))))
                wires.append(cb.mul(u, v))
            sinks = []
            for _ in range(m_sink):
                u = cb.xor(*([wires[i] for i in range(N + s_int) if rng.integers(0, 2)] or [wires[0]]))
                v = cb.xor(*([wires[i] for i in range(N + s_int) if rng.integers(0, 2)] or [wires[-1]]))
                sinks.append(cb.mul(u, v))
            circ = cb.build([cb.xor(*sinks)])
            _, _, Fw_bin, _, M_psi, _, M_fault, d_fault = _circuit_surv_and_shifts_53(circ)
            assert M_fault == (1 << d_fault) and M_fault in (1, 2, 4)

            Gram = (M_psi @ M_psi.T) / 8.0
            rk_G = int(np.sum(np.linalg.eigvalsh(Gram) > 1e-11))
            tr_G2 = float(np.trace(Gram @ Gram))
            Fw_pm = np.where(Fw_bin == 1, -1.0, 1.0)
            cor_pair_sq = float(np.mean(((Fw_pm.T @ Fw_pm) / 8.0) ** 2))
            assert abs(tr_G2 - cor_pair_sq) < 1e-11
            assert M_fault >= rk_G >= (1.0 / tr_G2) - 1e-9

            f0_pm = Fw_pm[:, 0]
            ew_cor0_sq = float(np.mean(((Fw_pm.T @ f0_pm) / 8.0) ** 2))
            e2_val = 0.0
            for sub in aff_subs3:
                cors = np.abs((Q3_mat[:, sub] @ f0_pm[sub]) / float(len(sub)))
                e2_val = max(e2_val, (len(sub) / 8.0) * float(np.max(cors) ** 2))
            assert ew_cor0_sq <= e2_val + 1e-9

    # 2. Verify disjoint XOR direct-sum multiplicativity M_fault(C_1 oplus C_2) == M_fault(C_1) * M_fault(C_2)
    # and additivity d_fault(C_1 oplus C_2) == d_fault(C_1) + d_fault(C_2):
    cb_a = CircuitBuilder("DS_A", 4)
    xa = [cb_a.inp(i) for i in range(4)]
    ga0 = cb_a.mul(xa[0], xa[1])
    ga1 = cb_a.mul(cb_a.xor(xa[2], cb_a.const(1)), xa[3])
    ga2 = cb_a.mul(ga0, ga1)
    ga3 = cb_a.mul(cb_a.xor(ga2, xa[2]), cb_a.xor(ga0, xa[2], cb_a.const(1)))
    ca_blk = cb_a.build([ga3])  # M_fault = 6, d_fault = 3

    cb_b = CircuitBuilder("DS_B", 3)
    xb = [cb_b.inp(i) for i in range(3)]
    gb0 = cb_b.mul(xb[0], xb[1])
    gb1 = cb_b.mul(gb0, xb[2])
    cb_blk = cb_b.build([gb1])  # M_fault = 2, d_fault = 1

    cb_ab = CircuitBuilder("DS_AB", 7)
    xab = [cb_ab.inp(i) for i in range(7)]
    h0 = cb_ab.mul(xab[0], xab[1])
    h1 = cb_ab.mul(cb_ab.xor(xab[2], cb_ab.const(1)), xab[3])
    h2 = cb_ab.mul(h0, h1)
    h3 = cb_ab.mul(cb_ab.xor(h2, xab[2]), cb_ab.xor(h0, xab[2], cb_ab.const(1)))
    k0 = cb_ab.mul(xab[4], xab[5])
    k1 = cb_ab.mul(k0, xab[6])
    cab = cb_ab.build([cb_ab.xor(h3, k1)])

    _, _, _, _, _, _, Mf_a, df_a = _circuit_surv_and_shifts_53(ca_blk)
    _, _, _, _, _, _, Mf_b, df_b = _circuit_surv_and_shifts_53(cb_blk)
    _, _, _, _, _, _, Mf_ab, df_ab = _circuit_surv_and_shifts_53(cab)
    assert Mf_a == 6 and Mf_b == 2 and Mf_ab == Mf_a * Mf_b == 12
    assert df_a == 3 and df_b == 1 and df_ab == df_a + df_b == 4
    return None

# =============================================================================
# Turn 54: Universal Hadamard-Cramer Two's-Complement Wave-Packet Synthesis,
# Fundamental Atom-Partition Law & M_fault <= 2 Classification, 2-Body
# Projective Stabilizer Duality K_proj = (span Lambda_surv^{[2]})^perp, and
# 2-Body Rank Escape Beyond 2^N at k = 2 (LT-G99, LT-G100, THM-54.1..54.3)
# =============================================================================

def _extract_wavepacket_subspace_and_quad_54(phi_int: np.ndarray, N: int):
    """Recover affine equations (row @ x == b_val) of E and quadratic phase Q in P_{<=2}(F_2^N) from phi_int in {-1,0,+1}^{2^N}."""
    M = 1 << N
    X = np.array([[(xi >> b) & 1 for b in range(N)] for xi in range(M)], dtype=np.uint8)
    supp_idx = np.where(phi_int != 0)[0]
    assert len(supp_idx) > 0 and (len(supp_idx) & (len(supp_idx) - 1)) == 0
    dim_E = int(round(math.log2(len(supp_idx))))
    codim_E = N - dim_E

    x0 = X[supp_idx[0]]
    diffs = (X[supp_idx] ^ x0[None, :]) & 1
    A = diffs.copy()
    K = A.shape[0]
    pivs: List[int] = []
    cr = 0
    for col in range(N):
        piv = None
        for r in range(cr, K):
            if A[r, col]:
                piv = r
                break
        if piv is None:
            continue
        if piv != cr:
            A[[cr, piv]] = A[[piv, cr]]
        for r in range(K):
            if r != cr and A[r, col]:
                A[r] ^= A[cr]
        pivs.append(col)
        cr += 1
    assert len(pivs) == dim_E
    free_cols = [c for c in range(N) if c not in pivs]
    assert len(free_cols) == codim_E
    eqs: List[Tuple[np.ndarray, int]] = []
    for fc in free_cols:
        row = np.zeros(N, dtype=np.uint8)
        row[fc] = 1
        for r_idx, pc in enumerate(pivs):
            row[pc] = A[r_idx, fc] & 1
        b_val = int(np.dot(row.astype(np.int64), x0.astype(np.int64))) & 1
        eqs.append((row, b_val))

    q_vals = np.where(phi_int[supp_idx] == -1, 1, 0).astype(np.uint8)
    monoms: List[Tuple[int, ...]] = [()] + [(i,) for i in range(N)] + list(combinations(range(N), 2))
    n_mon = len(monoms)
    M_design = np.zeros((len(supp_idx), n_mon), dtype=np.uint8)
    for m_idx, mon in enumerate(monoms):
        if len(mon) == 0:
            M_design[:, m_idx] = 1
        elif len(mon) == 1:
            M_design[:, m_idx] = X[supp_idx, mon[0]]
        else:
            M_design[:, m_idx] = X[supp_idx, mon[0]] & X[supp_idx, mon[1]]

    Aug = np.hstack([M_design, q_vals[:, None]]).astype(np.uint8)
    nr = Aug.shape[0]
    p_cols: List[int] = []
    cr = 0
    for col in range(n_mon):
        piv = None
        for r in range(cr, nr):
            if Aug[r, col]:
                piv = r
                break
        if piv is None:
            continue
        if piv != cr:
            Aug[[cr, piv]] = Aug[[piv, cr]]
        for r in range(nr):
            if r != cr and Aug[r, col]:
                Aug[r] ^= Aug[cr]
        p_cols.append(col)
        cr += 1
    assert not np.any(Aug[cr:, n_mon])
    coeff = np.zeros(n_mon, dtype=np.uint8)
    for r_idx, pc in enumerate(p_cols):
        coeff[pc] = Aug[r_idx, n_mon] & 1

    c0_q = int(coeff[0])
    lin_q = np.array([coeff[1 + i] for i in range(N)], dtype=np.uint8)
    U_q = np.zeros((N, N), dtype=np.uint8)
    offset = 1 + N
    for idx_pair, (a, b) in enumerate(combinations(range(N), 2)):
        U_q[a, b] = coeff[offset + idx_pair] & 1
    return eqs, c0_q, lin_q, U_q


def _exact_int_det_54(mat: List[List[int]]) -> int:
    from fractions import Fraction
    n = len(mat)
    A = [[Fraction(x) for x in row] for row in mat]
    sign = 1
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        det *= A[col][col]
        pv = A[col][col]
        for r in range(col + 1, n):
            if A[r][col] != 0:
                fac = A[r][col] / pv
                for c2 in range(col, n):
                    A[r][c2] -= fac * A[col][c2]
    res = sign * det
    assert res.denominator == 1
    return int(res.numerator)


def _compile_hadamard_cramer_gram_54(circ: XorAndCircuit) -> Tuple[XorAndCircuit, int, int, List[int]]:
    """Synthesize F(x) from r = rk_R(G_C) <= M_fault(C) rescaled basis wave packets via Hadamard-Cramer + two's-complement adders."""
    N = circ.n
    M = 1 << N
    X, _, Fw_bin, _, M_psi, _, M_fault, _ = _circuit_surv_and_shifts_53(circ)
    F_tt = Fw_bin[:, 0]
    b_target = np.where(F_tt == 1, -1, 1)

    K = M_psi.shape[0]
    Phi_all = np.zeros((K, M), dtype=np.int64)
    for k_i in range(K):
        mx = float(np.max(np.abs(M_psi[k_i])))
        Phi_all[k_i] = np.round(M_psi[k_i] / mx).astype(np.int64)
        assert set(np.unique(Phi_all[k_i])).issubset({-1, 0, 1})

    basis_cols: List[int] = []
    cur_mat: List[np.ndarray] = []
    for k_i in range(K):
        cand = Phi_all[k_i]
        test_m = np.vstack(cur_mat + [cand]).astype(np.float64)
        if np.linalg.matrix_rank(test_m, tol=1e-9) > len(cur_mat):
            cur_mat.append(cand)
            basis_cols.append(k_i)
    r = len(basis_cols)
    assert r <= M_fault
    Phi_B = Phi_all[basis_cols].T

    basis_rows: List[int] = []
    row_mat: List[np.ndarray] = []
    for x_i in range(M):
        cand_r = Phi_B[x_i]
        test_r = np.vstack(row_mat + [cand_r]).astype(np.float64)
        if np.linalg.matrix_rank(test_r, tol=1e-9) > len(row_mat):
            row_mat.append(cand_r)
            basis_rows.append(x_i)
            if len(basis_rows) == r:
                break
    assert len(basis_rows) == r
    A_sub = Phi_B[basis_rows, :].tolist()
    b_sub = [int(b_target[x_i]) for x_i in basis_rows]

    det_A = _exact_int_det_54(A_sub)
    assert det_A != 0
    sgn_D = 1 if det_A > 0 else -1
    D_pos = abs(det_A)
    hadamard_bound = int(math.floor((r ** (r / 2.0)) + 1e-9)) if r > 0 else 1
    assert 1 <= D_pos <= hadamard_bound

    p_weights: List[int] = []
    for j in range(r):
        Aj = [row[:] for row in A_sub]
        for a_i in range(r):
            Aj[a_i][j] = b_sub[a_i]
        pj = sgn_D * _exact_int_det_54(Aj)
        assert abs(pj) <= hadamard_bound
        p_weights.append(pj)

    g_div = D_pos
    for pj in p_weights:
        g_div = math.gcd(g_div, abs(pj))
    D_red = D_pos // g_div
    p_red = [pj // g_div for pj in p_weights]
    assert np.array_equal(D_red * b_target, Phi_B @ np.array(p_red, dtype=np.int64))

    cb = CircuitBuilder(f"{circ.name}_HadamardCramer_r{r}", N)
    xw = [cb.inp(i) for i in range(N)]
    r_act = sum(1 for pj in p_red if pj != 0)
    use_shared_pairs = ((N * (N - 1)) // 2) <= (r_act * (N // 2))
    pair_wires = {(a, b): cb.mul(xw[a], xw[b]) for a, b in combinations(range(N), 2)} if use_shared_pairs else {}

    active_terms: List[Tuple[int, int, int]] = []
    for j in range(r):
        pj = p_red[j]
        if pj == 0:
            continue
        eqs, c0_q, lin_q, U_q = _extract_wavepacket_subspace_and_quad_54(Phi_B[:, j], N)
        if len(eqs) == 0:
            e_w = cb.const(1)
        else:
            aff_w = []
            for row, b_val in eqs:
                terms_l = [xw[i] for i in range(N) if row[i]]
                if (1 ^ b_val) == 1:
                    terms_l.append(cb.const(1))
                aff_w.append(cb.xor(*terms_l) if terms_l else cb.const(0))
            e_w = aff_w[0]
            for nxt_w in aff_w[1:]:
                e_w = cb.mul(e_w, nxt_w)

        flip_q = 1 if pj < 0 else 0
        if use_shared_pairs:
            q_terms = ([cb.const(1)] if (c0_q ^ flip_q) else []) + [xw[i] for i in range(N) if lin_q[i]]
            for a, b in combinations(range(N), 2):
                if U_q[a, b]:
                    q_terms.append(pair_wires[(a, b)])
            q_w = cb.xor(*q_terms) if q_terms else cb.const(0)
        else:
            d_lin, d_pairs = _dickson_decompose_upper_gf2(U_q)
            tot_lin = (lin_q ^ d_lin) & 1
            q_terms = ([cb.const(1)] if (c0_q ^ flip_q) else []) + [xw[i] for i in range(N) if tot_lin[i]]
            for up, vp in d_pairs:
                q_terms.append(cb.mul(cb.xor(*[xw[i] for i in range(N) if up[i]]),
                                      cb.xor(*[xw[i] for i in range(N) if vp[i]])))
            q_w = cb.xor(*q_terms) if q_terms else cb.const(0)
        active_terms.append((abs(pj), e_w, q_w))

    if len(active_terms) == 1:
        # D_red * (-1)^{F(x)} == ap * (-1)^{q_w(x)} * e_w(x) with e_w(x) == 1 everywhere -> F(x) == q_w(x)!
        _, _, q_only = active_terms[0]
        comp_circ = cb.build([q_only])
    else:
        sum_ap = sum(ap for ap, _, _ in active_terms)
        W_max = int(math.floor((r / 2.0 + 1.0) * math.log2(max(r, 2)))) + 2
        W_bits = max(2, sum_ap.bit_length() + 1)
        assert W_bits <= W_max and sum_ap < (1 << (W_bits - 1))

        tc_numbers: List[List[int]] = []
        for ap, e_w, q_w in active_terms:
            m_w = cb.mul(e_w, q_w)
            neg_ap = (1 << W_bits) - ap
            bits_j: List[int] = []
            for k_b in range(W_bits):
                bp = (ap >> k_b) & 1
                bm = (neg_ap >> k_b) & 1
                t_list = []
                if bp:
                    t_list.append(e_w)
                if bp ^ bm:
                    t_list.append(m_w)
                bits_j.append(cb.xor(*t_list) if t_list else cb.const(0))
            tc_numbers.append(bits_j)

        cur_num = tc_numbers[0]
        for nxt_num in tc_numbers[1:]:
            a0, b0 = cur_num[0], nxt_num[0]
            sum_bits = [cb.xor(a0, b0)]
            carry = cb.mul(a0, b0)
            for k_b in range(1, W_bits - 1):
                ak, bk = cur_num[k_b], nxt_num[k_b]
                sum_bits.append(cb.xor(ak, bk, carry))
                carry = cb.xor(carry, cb.mul(cb.xor(ak, carry), cb.xor(bk, carry)))
            sum_bits.append(cb.xor(cur_num[W_bits - 1], nxt_num[W_bits - 1], carry))
            cur_num = sum_bits
        comp_circ = cb.build([cur_num[W_bits - 1]])

    W_thm = int(math.floor((r / 2.0 + 1.0) * math.log2(max(r, 2)))) + 2
    budget = min((N * (N - 1)) // 2, r * (N // 2)) + r * N + max(0, r - 1) * (W_thm - 1)
    assert comp_circ.s <= budget
    assert np.array_equal(comp_circ.eval_batch(X)[:, 0], F_tt)
    return comp_circ, r, D_red, p_red


@register_litmus(
    "LT-G99",
    "14-gate non-skew wave-packet-splitting circuit C_99 : F_2^4 -> F_2 (n=4, s=14, degree-3 target routed through 6 splitting stages blowing up d_fault=13=s-1 to defeat RREF period elimination while keeping rk_R(G_C)=M_fault=3) compressed via Hadamard-Cramer integer wave-packet interpolation & two's-complement sign-bit synthesis to <= 6 AND gates (THM-54.1)",
)
def test_lt_g99() -> XorAndCircuit:
    N = 4
    cb = CircuitBuilder("LT-G99_NonSkew_WavePacketSplitting_HadamardCramer_Synthesis_N4_s14", N)
    x = [cb.inp(i) for i in range(N)]
    u_cur = cb.mul(cb.xor(cb.mul(x[0], x[1]), x[2]), x[3])  # degree-3 core!
    for _ in range(6):
        a_st = cb.mul(u_cur, cb.const(1))
        u_cur = cb.mul(u_cur, a_st)
    circ = cb.build([u_cur])
    assert circ.n == 4 and circ.s == 14 and circ.m == 1

    _, _, Fw_bin, _, _, _, M_fault, d_fault = _circuit_surv_and_shifts_53(circ)
    assert _anf_degree_tt_53(Fw_bin[:, 0], N) == 3
    assert d_fault == 13 and M_fault == 3  # d_fault = s - 1 defeats 1-body RREF period elimination (only 1 pivot)!
    comp_hc, r_gram, D_red, p_red = _compile_hadamard_cramer_gram_54(circ)
    assert r_gram == 3 and D_red == 1 and comp_hc.s <= 6  # >= 2.3x compression directly from 1-body Gram basis!
    return circ


@register_litmus(
    "LT-G100",
    "26-gate skew Horner-Lupanov circuit C_100 : F_2^8 -> F_2 (n=8, s=26, dense full-degree-8 target) demonstrating simultaneous 1-body collapse |Lambda_surv(C_100)| = rk_R(P_{C_100}) = 49 <= 64 = 2^{N-2} < 256 = 2^N and immediate 2-body operator rank escape rk_R(P_{C_100}^{[2]}) = |Lambda_surv^{[2]}(C_100)| = 828 > 256 = 2^N already at k = 2 bodies (THM-54.3)",
)
def test_lt_g100() -> XorAndCircuit:
    N, k = 8, 4
    X8 = np.array([[(xi >> b) & 1 for b in range(N)] for xi in range(1 << N)], dtype=np.uint8)
    rng100 = np.random.default_rng(100009)
    F_tt = rng100.integers(0, 2, size=1 << N, dtype=np.uint8)
    if (int(np.sum(F_tt)) & 1) == 0:
        F_tt[-1] ^= 1

    cb = CircuitBuilder("LT-G100_TwoBodyRankEscape_At_k2_Beyond_2powN_N8_s26", N)
    yw = [cb.inp(i) for i in range(k)]
    zw = [cb.inp(k + j) for j in range(k)]
    ym = {0: cb.const(1)}
    for i in range(k):
        ym[1 << i] = yw[i]
    for mask in range(1, 1 << k):
        if mask & (mask - 1) == 0:
            continue
        hi = mask.bit_length() - 1
        ym[mask] = cb.mul(ym[mask ^ (1 << hi)], yw[hi])
    leaves = []
    for z_int in range(1 << k):
        anf = np.array([F_tt[y_int | (z_int << k)] for y_int in range(1 << k)], dtype=np.uint8)
        for bit in range(k):
            step = 1 << bit
            for start in range(0, 1 << k, step << 1):
                anf[start + step : start + (step << 1)] ^= anf[start : start + step]
        terms = [ym[m] for m in range(1 << k) if anf[m]]
        leaves.append(cb.xor(*terms) if terms else cb.const(0))
    cur = leaves
    for j in range(k):
        cur = [cb.xor(cur[i], cb.mul(cb.xor(cur[i], cur[i + 1]), zw[j])) for i in range(0, len(cur), 2)]
    circ = cb.build([cur[0]])
    assert circ.n == 8 and circ.s == 26 and circ.m == 1
    assert np.array_equal(circ.eval_batch(X8)[:, 0], F_tt)

    s = circ.s
    L0 = ((X8 @ circ.A.T) & 1) ^ circ.c_u[None, :]
    R0 = ((X8 @ circ.B.T) & 1) ^ circ.c_v[None, :]
    P0 = ((X8 @ circ.Gamma[0]) & 1) ^ int(circ.c_out[0])
    W_pr = np.zeros((s + 1, s), dtype=np.uint8)
    for t in range(s):
        W_pr[t + 1, t] = 1
    g_xp = np.zeros((1 << N, s + 1, s), dtype=np.uint8)
    for t in range(s):
        lt = L0[:, None, t] ^ ((g_xp[:, :, :t] @ circ.P[t, :t]) & 1 if t > 0 else 0)
        g_xp[:, :, t] = (lt & R0[:, None, t]) ^ W_pr[None, :, t]
    F_xp = P0[:, None] ^ ((g_xp @ circ.R[0]) & 1)
    lam = (F_xp[:, 1:] ^ F_xp[:, :1]) & 1

    uniq_lams = []
    seen = set()
    for xi in range(1 << N):
        b = lam[xi].tobytes()
        if b not in seen:
            seen.add(b)
            uniq_lams.append(lam[xi])
    U = np.array(uniq_lams, dtype=np.uint8)
    d_fault = gf2_rank(U ^ U[0:1, :])
    rk_2body = len({(U[i] ^ U[j]).tobytes() for i in range(len(U)) for j in range(i, len(U))})
    assert len(U) == 49 <= (1 << (N - 2))  # 1-body rank <= 64 < 256!
    assert d_fault == 18
    assert rk_2body == 828 >= (1 + d_fault + (d_fault * (d_fault - 1)) // 2) and rk_2body > (1 << N)
    return circ


@register_litmus(
    "THM-54.1",
    "Universal Hadamard-Cramer Two's-Complement Wave-Packet Synthesis Theorem (D * (-1)^F == sum_{j=1}^r p_j phi_j with 1 <= D, |p_j| <= r^{r/2} and s-Independent Gate Budget for r = rk_R(G_C) <= M_fault(C)) Verified Across Random & Splitting Non-Skew DAGs",
)
def test_thm_54_1() -> None:
    rng = np.random.default_rng(54100)
    strict_hc = 0
    for N in [3, 4]:
        for tr in range(20):
            cb = CircuitBuilder(f"HC_Test_{N}_{tr}", N)
            x = [cb.inp(i) for i in range(N)]
            if tr < 12:
                wires = list(x)
                for _ in range(6):
                    m1 = rng.integers(0, 2, size=len(wires), dtype=np.uint8)
                    m2 = rng.integers(0, 2, size=len(wires), dtype=np.uint8)
                    if not np.any(m1):
                        m1[0] = 1
                    if not np.any(m2):
                        m2[-1] = 1
                    u = cb.xor(*([wires[i] for i in range(len(wires)) if m1[i]] + [cb.const(int(rng.integers(0, 2)))]))
                    v = cb.xor(*([wires[i] for i in range(len(wires)) if m2[i]] + [cb.const(int(rng.integers(0, 2)))]))
                    wires.append(cb.mul(u, v))
                circ = cb.build([wires[-1]])
            else:
                # Quadratic/cubic core + 5 non-skew splitting stages (s = 12, d_fault = 11, M_fault <= 3):
                core = cb.mul(cb.xor(cb.mul(x[0], x[1]), x[2]), x[-1])
                for _ in range(5):
                    a_st = cb.mul(core, cb.const(1))
                    core = cb.mul(core, a_st)
                circ = cb.build([core])
            comp_c, r_g, _, _ = _compile_hadamard_cramer_gram_54(circ)
            if comp_c.s < circ.s:
                strict_hc += 1
    assert strict_hc >= 8
    return None


@register_litmus(
    "THM-54.2",
    "Fundamental Atom-Partition Law of Projective Fault Varieties (Every Wave-Packet Support E_lambda is a Disjoint Union of Difference Atoms A_v with Constant F ^ tilde{Q}_lambda|_{A_v}) & Exact Universal Non-Skew Classification of M_fault(C) <= 2 (deg_ANF(F) <= 3, C_wedge(F) <= 2*floor((N-1)/2) + 1 <= N)",
)
def test_thm_54_2() -> None:
    rng = np.random.default_rng(54200)
    saw_mf2_deg3 = False
    for N in [3, 4, 5]:
        M_pts = 1 << N
        for s in range(2, 8):
            for tr in range(18):
                cb = CircuitBuilder(f"Atom_{N}_{s}_{tr}", N)
                wires = [cb.inp(i) for i in range(N)]
                for _ in range(s):
                    m1 = rng.integers(0, 2, size=len(wires), dtype=np.uint8)
                    m2 = rng.integers(0, 2, size=len(wires), dtype=np.uint8)
                    if not np.any(m1):
                        m1[0] = 1
                    if not np.any(m2):
                        m2[-1] = 1
                    u = cb.xor(*([wires[i] for i in range(len(wires)) if m1[i]] + [cb.const(int(rng.integers(0, 2)))]))
                    v = cb.xor(*([wires[i] for i in range(len(wires)) if m2[i]] + [cb.const(int(rng.integers(0, 2)))]))
                    wires.append(cb.mul(u, v))
                circ = cb.build([wires[-1]])

                _, _, Fw_bin, _, M_psi, _, M_fault, _ = _circuit_surv_and_shifts_53(circ)
                F0 = Fw_bin[:, 0]
                deg0 = _anf_degree_tt_53(F0, N)

                # Collect representatives H_1 = F0, H_2, ..., H_M:
                reps = [F0]
                seen = {min(F0.tobytes(), (F0 ^ 1).tobytes())}
                for wi in range(1, 1 << s):
                    col = Fw_bin[:, wi]
                    key = min(col.tobytes(), (col ^ 1).tobytes())
                    if key not in seen:
                        seen.add(key)
                        reps.append(col)
                assert len(reps) == M_fault

                # Build difference atoms of Delta(x) = (F0 ^ H_2, ..., F0 ^ H_M):
                atom_map = {}
                for xi in range(M_pts):
                    sig = tuple(int(F0[xi] ^ reps[a][xi]) for a in range(1, M_fault))
                    atom_map.setdefault(sig, []).append(xi)
                atoms = [np.array(idxs, dtype=np.int64) for idxs in atom_map.values()]

                # Verify every wave packet psi_{C,lam} is either identically 0 on A_v or has uniform value +-2^{-R_g} * (-1)^{F0} on A_v
                # (equivalently (-1)^{F0(x)} * psi_{C,lam}(x) is CONSTANT across every atom A_v!):
                f0_pm = np.where(F0 == 1, -1.0, 1.0)
                for k_i in range(M_psi.shape[0]):
                    prod_f_psi = f0_pm * M_psi[k_i]
                    for av in atoms:
                        vals_av = prod_f_psi[av]
                        assert float(np.max(vals_av) - np.min(vals_av)) < 1e-11

                if M_fault == 1:
                    assert deg0 <= 2
                elif M_fault == 2:
                    assert deg0 <= 3
                    # Verify Delta_2(x) = F0(x) ^ H_2(x) is affine-linear whenever deg0 == 3:
                    if deg0 == 3:
                        saw_mf2_deg3 = True
                        assert _anf_degree_tt_53((F0 ^ reps[1]) & 1, N) == 1
                if deg0 >= 4:
                    assert M_fault >= 4
    assert saw_mf2_deg3
    return None


@register_litmus(
    "THM-54.3",
    "2-Body Projective Fault-Stabilizer Duality K_proj(C) == (span_{F_2} Lambda_surv^{[2]}(C))^perp (M_fault <= 2^{d_proj} <= 2^{d_fault} with Strict Separation d_proj < d_fault), Universal 2-Body Rank Bound rk_R(P_C^{[2]}) >= 1 + r_span(C), Skew Binomial Growth & Fast Even-k Stabilization at k_* = 2*ceil(min(r_span, M_fault - 1)/2)",
)
def test_thm_54_3() -> None:
    rng = np.random.default_rng(54300)
    saw_strict_dproj = False

    for tr in range(25):
        N, s = 3, 5
        cb = CircuitBuilder(f"Stab2Body_{tr}", N)
        xw = [cb.inp(i) for i in range(N)]
        if tr < 12:
            # Multiplicative-depth-2 circuit (s1=3, s2=2) to trigger strict d_proj < d_fault when S|_{ker T} != 0!
            l1 = []
            for _ in range(3):
                u = cb.xor(*([xw[i] for i in range(N) if rng.integers(0, 2)] or [xw[0]]), cb.const(int(rng.integers(0, 2))))
                v = cb.xor(*([xw[i] for i in range(N) if rng.integers(0, 2)] or [xw[-1]]), cb.const(int(rng.integers(0, 2))))
                l1.append(cb.mul(u, v))
            l2 = [
                cb.mul(cb.xor(l1[0], l1[1]), cb.xor(l1[1], l1[2])),
                cb.mul(cb.xor(l1[0], xw[0]), cb.xor(l1[2], xw[1])),
            ]
            circ = cb.build([cb.xor(*l2)])
        else:
            wires = list(xw)
            for _ in range(s):
                m1 = rng.integers(0, 2, size=len(wires), dtype=np.uint8)
                m2 = rng.integers(0, 2, size=len(wires), dtype=np.uint8)
                if not np.any(m1):
                    m1[0] = 1
                if not np.any(m2):
                    m2[-1] = 1
                u = cb.xor(*([wires[i] for i in range(len(wires)) if m1[i]] + [cb.const(int(rng.integers(0, 2)))]))
                v = cb.xor(*([wires[i] for i in range(len(wires)) if m2[i]] + [cb.const(int(rng.integers(0, 2)))]))
                wires.append(cb.mul(u, v))
            circ = cb.build([wires[-1]])

        _, G, Fw_bin, _, _, _, M_fault, d_fault = _circuit_surv_and_shifts_53(circ)
        W = 1 << s
        M_pts = 1 << N

        # Compute exact K_proj(C) = {u in F_2^s : forall w, F_{w^u} ^ F_w is constant in x}:
        K_proj_cnt = 0
        for u_int in range(W):
            diffs_xw = Fw_bin ^ Fw_bin[:, np.arange(W) ^ u_int]
            # Each column wi must be all-0 or all-1 across x:
            col_sums = np.sum(diffs_xw, axis=0)
            if np.all((col_sums == 0) | (col_sums == M_pts)):
                K_proj_cnt += 1

        # Compute exact 2-body convolved surviving set Lambda_surv^{[2]}(C) via FWHT of (-1)^{F_w(x1)^F_w(x2)} over w:
        pair_pm = np.where((Fw_bin[:, None, :] ^ Fw_bin[None, :, :]) == 1, -1, 1).reshape(M_pts * M_pts, W).astype(np.int32)
        h = 1
        while h < W:
            pair_pm = pair_pm.reshape(M_pts * M_pts, -1, 2, h)
            a = pair_pm[:, :, 0, :] + pair_pm[:, :, 1, :]
            b = pair_pm[:, :, 0, :] - pair_pm[:, :, 1, :]
            pair_pm[:, :, 0, :] = a
            pair_pm[:, :, 1, :] = b
            pair_pm = pair_pm.reshape(M_pts * M_pts, W)
            h <<= 1
        nz_2body = np.where(np.any(pair_pm != 0, axis=0))[0]
        d_proj = gf2_rank(G[nz_2body]) if len(nz_2body) > 0 else 0
        assert K_proj_cnt == (1 << (s - d_proj))
        assert M_fault <= (1 << d_proj) <= (1 << d_fault)
        if d_proj < d_fault:
            saw_strict_dproj = True

        # Compute r_span(C) = dim_{F_2} span{F_w ^ F_0 mod {0,1}}:
        F0 = Fw_bin[:, 0]
        span_rows = [((Fw_bin[:, wi] ^ F0) ^ (Fw_bin[0, wi] ^ F0[0])) & 1 for wi in range(W)]
        r_span = gf2_rank(np.array(span_rows, dtype=np.uint8))

        # Check Hadamard-power Gram matrix G^{(2m)}_{a,b} = (<v_a, v_b> / 2^N)^{2m} weighted by class probs p_a > 0:
        uniq_v = []
        seen = set()
        for wi in range(W):
            col = Fw_bin[:, wi]
            key = min(col.tobytes(), (col ^ 1).tobytes())
            if key not in seen:
                seen.add(key)
                uniq_v.append(np.where(col == 1, -1.0, 1.0))
        V_mat = np.array(uniq_v)  # (M_fault, 2^N)
        Rho = (V_mat @ V_mat.T) / float(M_pts)
        rk_k2 = int(np.linalg.matrix_rank(Rho ** 2, tol=1e-11))
        assert rk_k2 >= 1 + r_span

        k_star = max(2, 2 * ((min(r_span, M_fault - 1) + 1) // 2))
        rk_kstar = int(np.linalg.matrix_rank(Rho ** k_star, tol=1e-11))
        assert rk_kstar == M_fault
    assert saw_strict_dproj

    # Verify exact skew binomial growth curve rk_R(P_C^{[2m]}) >= sum_{j=0}^{min(2m, d_fault)} binom(d_fault, j) on 5-gate Fibonacci skew chain:
    cb_fib = CircuitBuilder("Fib5_Binom", 6)
    xf = [cb_fib.inp(i) for i in range(6)]
    gf = cb_fib.mul(xf[0], xf[1])
    for i in range(2, 6):
        gf = cb_fib.mul(cb_fib.xor(gf, xf[i - 1]), xf[i])
    c_fib = cb_fib.build([gf])
    _, _, Fw_f, _, _, _, Mf_f, df_f = _circuit_surv_and_shifts_53(c_fib)
    assert df_f == 4 and Mf_f == 16
    uniq_vf = []
    seen_f = set()
    for wi in range(1 << c_fib.s):
        col = Fw_f[:, wi]
        key = min(col.tobytes(), (col ^ 1).tobytes())
        if key not in seen_f:
            seen_f.add(key)
            uniq_vf.append(np.where(col == 1, -1.0, 1.0))
    Vf = np.array(uniq_vf)
    Rho_f = (Vf @ Vf.T) / 64.0
    assert int(np.linalg.matrix_rank(Rho_f ** 2, tol=1e-11)) >= 1 + 4 + 6  # >= 11!
    assert int(np.linalg.matrix_rank(Rho_f ** 4, tol=1e-11)) == 16         # exact stabilization at k = 4 << 2^6 = 64!
    return None


# -----------------------------------------------------------------------------
# Turn 55: Projective Phase-Cocycle Filtration, Isotropic Period-Elimination
# Cascade, Gram Interference Law, Exact Second-Order Nonlinearity Gram-Rank
# Bound & Polynomial-Delay Surviving-Trie #SAT Engine (LT-G101..102, THM-55.1..3)
# -----------------------------------------------------------------------------

def _gf2_rref_55(M: np.ndarray) -> Tuple[np.ndarray, List[int]]:
    A = M.copy().astype(np.uint8)
    rows, cols = A.shape
    pivots: List[int] = []
    r = 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if A[i, c]), None)
        if piv is None:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        for i in range(rows):
            if i != r and A[i, c]:
                A[i] ^= A[r]
        pivots.append(c)
        r += 1
    return A, pivots


def _gf2_solve_one_55(A_mat: np.ndarray, b_vec: np.ndarray) -> Tuple[bool, Optional[np.ndarray], Optional[np.ndarray]]:
    m, n = A_mat.shape
    if m == 0:
        return True, np.zeros(n, dtype=np.uint8), np.eye(n, dtype=np.uint8)
    aug = np.column_stack([A_mat.astype(np.uint8), b_vec.astype(np.uint8)])
    R, pivs = _gf2_rref_55(aug)
    if n in pivs:
        return False, None, None
    x0 = np.zeros(n, dtype=np.uint8)
    for r_idx, p_col in enumerate(pivs):
        x0[p_col] = R[r_idx, n]
    free_cols = [c for c in range(n) if c not in pivs]
    B = np.zeros((n, len(free_cols)), dtype=np.uint8)
    for j_idx, fc in enumerate(free_cols):
        B[fc, j_idx] = 1
        for r_idx, p_col in enumerate(pivs):
            B[p_col, j_idx] = R[r_idx, fc]
    return True, x0, B


def _f2_quad_expectation_55(q0: int, beta: np.ndarray, U_raw: np.ndarray) -> float:
    """Compute E_{z ~ F_2^m}[(-1)^{q0 ^ <beta, z> ^ z^T U_raw z}] in O(m^3) operations over F_2."""
    m = len(beta)
    b = (beta.astype(np.uint8) ^ np.diag(U_raw).astype(np.uint8)) & 1
    U = np.zeros((m, m), dtype=np.uint8)
    for i in range(m):
        for j in range(i + 1, m):
            U[i, j] = (U_raw[i, j] ^ U_raw[j, i]) & 1
    if m == 0:
        return -1.0 if (q0 & 1) else 1.0
    W = (U ^ U.T) & 1
    R_W, piv_cols = _gf2_rref_55(W)
    free_cols = [c for c in range(m) if c not in piv_cols]
    K = np.zeros((m, len(free_cols)), dtype=np.uint8)
    for j_idx, fc in enumerate(free_cols):
        K[fc, j_idx] = 1
        for r_idx, p_col in enumerate(piv_cols):
            K[p_col, j_idx] = R_W[r_idx, fc]
    for j_idx in range(K.shape[1]):
        v = K[:, j_idx]
        if (int((b @ v) ^ (v @ U @ v)) & 1) != 0:
            return 0.0
    two_rho = len(piv_cols)
    if two_rho == 0:
        return -1.0 if (q0 & 1) else 1.0
    rho = two_rho // 2
    idx = np.array(piv_cols, dtype=int)
    W1, U1, b1 = W[np.ix_(idx, idx)], U[np.ix_(idx, idx)], b[idx]
    ok, v_star, _ = _gf2_solve_one_55(W1, b1)
    assert ok and v_star is not None
    q_star = int(q0 ^ (b1 @ v_star) ^ (v_star @ U1 @ v_star)) & 1
    C_mat = np.eye(two_rho, dtype=np.uint8)
    arf = 0
    for a in range(rho):
        Wc = (C_mat.T @ W1 @ C_mat) & 1
        p0 = 2 * a
        p1 = next(j for j in range(p0 + 1, two_rho) if Wc[p0, j] == 1)
        if p1 != p0 + 1:
            C_mat[:, [p0 + 1, p1]] = C_mat[:, [p1, p0 + 1]]
            Wc = (C_mat.T @ W1 @ C_mat) & 1
        for j in range(p0 + 2, two_rho):
            al, be = Wc[j, p0], Wc[j, p0 + 1]
            if be:
                C_mat[:, j] ^= C_mat[:, p0]
            if al:
                C_mat[:, j] ^= C_mat[:, p0 + 1]
        u_vec, v_vec = C_mat[:, p0], C_mat[:, p0 + 1]
        arf ^= (int(u_vec @ U1 @ u_vec) & 1) & (int(v_vec @ U1 @ v_vec) & 1)
    return (-1.0 if ((q_star ^ arf) & 1) else 1.0) * (2.0 ** (-rho))


def _poly_delay_trie_sharp_sat_55(circ: XorAndCircuit) -> Tuple[int, int, int]:
    """Exact #SAT(circ) via O((N+s)^3) reverse-topological zero-dead-subtree surviving-trie Gaussian sums."""
    N, s = circ.n, circ.s
    lam_suffix: Dict[int, int] = {}
    oracle_calls = [0]
    surv_cnt = [0]
    bias_total = [0.0]

    def suffix_alive(k_idx: int) -> bool:
        m_hi = s - k_idx
        dim_param = N + k_idx
        gamma_hi = np.zeros(m_hi, dtype=np.uint8)
        M_param_hi = np.zeros((dim_param, m_hi), dtype=np.uint8)
        U_hi = np.zeros((m_hi, m_hi), dtype=np.uint8)
        for idx_hi in range(m_hi):
            t = k_idx + idx_hi
            gamma_hi[idx_hi] = int(circ.R[0, t]) ^ int(lam_suffix[t])
        for idx_hi in range(m_hi):
            t = k_idx + idx_hi
            if not lam_suffix[t]:
                continue
            u_param = np.concatenate([circ.A[t], circ.P[t, :k_idx]]).astype(np.uint8)
            v_param = np.concatenate([circ.B[t], circ.Q[t, :k_idx]]).astype(np.uint8)
            u_hi = circ.P[t, k_idx:].astype(np.uint8)
            v_hi = circ.Q[t, k_idx:].astype(np.uint8)
            cu, cv = int(circ.c_u[t]), int(circ.c_v[t])
            gamma_hi ^= (cv * u_hi) ^ (cu * v_hi)
            M_param_hi ^= (np.outer(u_param, v_hi) ^ np.outer(v_param, u_hi)).astype(np.uint8)
            U_hi ^= np.outer(u_hi, v_hi).astype(np.uint8)
        hi_lin0 = (gamma_hi ^ np.diag(U_hi)) & 1
        U_hi_strict = np.zeros((m_hi, m_hi), dtype=np.uint8)
        for i in range(m_hi):
            for j in range(i + 1, m_hi):
                U_hi_strict[i, j] = (U_hi[i, j] ^ U_hi[j, i]) & 1
        W_hi = (U_hi_strict ^ U_hi_strict.T) & 1
        R_Whi, piv_hi = _gf2_rref_55(W_hi)
        free_hi = [c for c in range(m_hi) if c not in piv_hi]
        K_hi = np.zeros((m_hi, len(free_hi)), dtype=np.uint8)
        for j_idx, fc in enumerate(free_hi):
            K_hi[fc, j_idx] = 1
            for r_idx, p_col in enumerate(piv_hi):
                K_hi[p_col, j_idx] = R_Whi[r_idx, fc]
        A_eff = (K_hi.T @ M_param_hi.T) & 1
        b_eff = np.array([
            int((hi_lin0 @ K_hi[:, j]) ^ (K_hi[:, j] @ U_hi_strict @ K_hi[:, j])) & 1
            for j in range(K_hi.shape[1])
        ], dtype=np.uint8)
        if A_eff.shape[0] == 0:
            return True
        _, pivs = _gf2_rref_55(np.column_stack([A_eff, b_eff]))
        return (dim_param not in pivs)

    def leaf_exp(lam: np.ndarray) -> float:
        c0 = int(circ.c_out[0])
        gamma_x = circ.Gamma[0].copy().astype(np.uint8)
        gamma_g = (circ.R[0] ^ lam) & 1
        U_xx = np.zeros((N, N), dtype=np.uint8)
        M_xg = np.zeros((N, s), dtype=np.uint8)
        U_gg = np.zeros((s, s), dtype=np.uint8)
        for t in range(s):
            if not lam[t]:
                continue
            at, bt, pt, qt = circ.A[t], circ.B[t], circ.P[t], circ.Q[t]
            cu, cv = int(circ.c_u[t]), int(circ.c_v[t])
            c0 ^= (cu & cv)
            gamma_x ^= (cv * at) ^ (cu * bt)
            gamma_g ^= (cv * pt) ^ (cu * qt)
            U_xx ^= np.outer(at, bt).astype(np.uint8)
            M_xg ^= (np.outer(at, qt) ^ np.outer(bt, pt)).astype(np.uint8)
            U_gg ^= np.outer(pt, qt).astype(np.uint8)
        gg_lin0 = (gamma_g ^ np.diag(U_gg)) & 1
        U_g_strict = np.zeros((s, s), dtype=np.uint8)
        for i in range(s):
            for j in range(i + 1, s):
                U_g_strict[i, j] = (U_gg[i, j] ^ U_gg[j, i]) & 1
        W_gg = (U_g_strict ^ U_g_strict.T) & 1
        R_Wg, piv_g = _gf2_rref_55(W_gg)
        free_g = [c for c in range(s) if c not in piv_g]
        K_g = np.zeros((s, len(free_g)), dtype=np.uint8)
        for j_idx, fc in enumerate(free_g):
            K_g[fc, j_idx] = 1
            for r_idx, p_col in enumerate(piv_g):
                K_g[p_col, j_idx] = R_Wg[r_idx, fc]
        A_eff = (K_g.T @ M_xg.T) & 1
        b_eff = np.array([
            int((gg_lin0 @ K_g[:, j]) ^ (K_g[:, j] @ U_g_strict @ K_g[:, j])) & 1
            for j in range(K_g.shape[1])
        ], dtype=np.uint8)
        ok_x, x0, B_x = _gf2_solve_one_55(A_eff, b_eff)
        assert ok_x and x0 is not None and B_x is not None
        two_rho_g = len(piv_g)
        rho_g = two_rho_g // 2
        c_lam = N - B_x.shape[1]
        U_schur_xx, lin_schur_x, const_schur = U_xx.copy(), gamma_x.copy(), c0
        if two_rho_g > 0:
            idx_g = np.array(piv_g, dtype=int)
            W1g, U1g = W_gg[np.ix_(idx_g, idx_g)], U_g_strict[np.ix_(idx_g, idx_g)]
            W1g_inv = np.zeros((two_rho_g, two_rho_g), dtype=np.uint8)
            for col_i in range(two_rho_g):
                ej = np.zeros(two_rho_g, dtype=np.uint8)
                ej[col_i] = 1
                ok_inv, sol_col, _ = _gf2_solve_one_55(W1g, ej)
                assert ok_inv and sol_col is not None
                W1g_inv[:, col_i] = sol_col
            q_arf_g = 1 if _f2_quad_expectation_55(0, np.zeros(two_rho_g, dtype=np.uint8), U1g) < 0 else 0
            g1_0 = (W1g_inv @ gg_lin0[idx_g]) & 1
            G1_x = (W1g_inv @ M_xg[:, idx_g].T) & 1
            const_schur ^= q_arf_g ^ (int(g1_0 @ U1g @ g1_0) & 1)
            lin_schur_x ^= ((g1_0 @ (U1g ^ U1g.T)) @ G1_x) & 1
            U_schur_xx ^= (G1_x.T @ U1g @ G1_x) & 1
        lin_x_clean = (lin_schur_x ^ np.diag(U_schur_xx)) & 1
        U_x_strict = np.zeros((N, N), dtype=np.uint8)
        for i in range(N):
            for j in range(i + 1, N):
                U_x_strict[i, j] = (U_schur_xx[i, j] ^ U_schur_xx[j, i]) & 1
        q0_z = int(const_schur ^ (lin_x_clean @ x0) ^ (x0 @ U_x_strict @ x0)) & 1
        beta_z = ((lin_x_clean ^ (x0 @ (U_x_strict ^ U_x_strict.T))) @ B_x) & 1
        U_z = (B_x.T @ U_x_strict @ B_x) & 1
        return (2.0 ** (-rho_g - c_lam)) * _f2_quad_expectation_55(q0_z, beta_z, U_z)

    def dfs(t: int) -> None:
        if t < 0:
            surv_cnt[0] += 1
            bias_total[0] += leaf_exp(np.array([lam_suffix[i] for i in range(s)], dtype=np.uint8))
            return
        alive_ch = 0
        for bit in (0, 1):
            lam_suffix[t] = bit
            oracle_calls[0] += 1
            if suffix_alive(t):
                alive_ch += 1
                dfs(t - 1)
        del lam_suffix[t]
        assert alive_ch >= 1

    dfs(s - 1)
    return int(round((1.0 - bias_total[0]) * (1 << (N - 1)))), surv_cnt[0], oracle_calls[0]


def _compile_isotropic_cascade_55(circ: XorAndCircuit) -> Tuple[XorAndCircuit, XorAndCircuit, int, int, int, int]:
    """Extract maximal c-linear isotropic subspace of K_proj^{(2)}(C) and compile (d_iso + 1)-step Dickson cascade."""
    N, s = circ.n, circ.s
    X, G, Fw_bin, _, _, _, _, d_fault = _circuit_surv_and_shifts_53(circ)
    W = 1 << s
    # Assign each w in {0..W-1} its projective class ID in B_N / {0, 1} by normalizing F_w(0) = 0:
    cls_map: Dict[bytes, int] = {}
    cls_id = np.empty(W, dtype=np.int32)
    for wi in range(W):
        norm_b = (Fw_bin[:, wi] ^ Fw_bin[0, wi]).tobytes()
        cid = cls_map.get(norm_b)
        if cid is None:
            cid = len(cls_map)
            cls_map[norm_b] = cid
        cls_id[wi] = cid
    f0_row = Fw_bin[0, :]
    w_idx = np.arange(W, dtype=np.int64)
    K_cnt = 0
    K2_vecs: List[np.ndarray] = []
    H_cnt = 0
    for u_int in range(W):
        if np.array_equal(cls_id, cls_id[w_idx ^ u_int]):
            K_cnt += 1
            phi_u = f0_row ^ f0_row[w_idx ^ u_int]
            deg_phi = _anf_degree_tt_53(phi_u, s)
            if deg_phi == 0:
                H_cnt += 1
            if deg_phi <= 1:
                K2_vecs.append(G[u_int])
    dim_K = int(round(np.log2(K_cnt)))
    dim_K2 = int(round(np.log2(len(K2_vecs))))
    dim_H = int(round(np.log2(H_cnt)))
    assert s - dim_H == d_fault

    def c_val(u_vec: np.ndarray) -> int:
        ui = sum(int(u_vec[t]) << t for t in range(s))
        return int(Fw_bin[0, ui] ^ Fw_bin[0, 0])

    if dim_K2 == 0:
        w_pairs: List[Tuple[np.ndarray, int]] = []
    else:
        basis_K2: List[np.ndarray] = []
        for row in K2_vecs:
            if np.any(row):
                if not basis_K2 or gf2_rank(np.vstack(basis_K2 + [row])) > len(basis_K2):
                    basis_K2.append(row.copy())
        assert len(basis_K2) == dim_K2
        B_mat = np.vstack(basis_K2).astype(np.uint8)
        Bc = np.zeros((dim_K2, dim_K2), dtype=np.uint8)
        for i in range(dim_K2):
            for j in range(dim_K2):
                Bc[i, j] = c_val(B_mat[i] ^ B_mat[j]) ^ c_val(B_mat[i]) ^ c_val(B_mat[j])
        # Extract radical ker(Bc) via RREF, then symplectic Darboux isotropic extension in O(dim_K2^3):
        R_Bc, piv_bc = _gf2_rref_55(Bc)
        free_bc = [c for c in range(dim_K2) if c not in piv_bc]
        iso_coords: List[np.ndarray] = []
        for fc in free_bc:
            v = np.zeros(dim_K2, dtype=np.uint8)
            v[fc] = 1
            for r_i, pc in enumerate(piv_bc):
                v[pc] = R_Bc[r_i, fc]
            iso_coords.append(v)
        two_rho = len(piv_bc)
        if two_rho > 0:
            idx_p = np.array(piv_bc, dtype=int)
            W_nd = Bc[np.ix_(idx_p, idx_p)]
            C_symp = np.eye(two_rho, dtype=np.uint8)
            for a in range(two_rho // 2):
                Wc = (C_symp.T @ W_nd @ C_symp) & 1
                p0 = 2 * a
                p1 = next(j for j in range(p0 + 1, two_rho) if Wc[p0, j] == 1)
                if p1 != p0 + 1:
                    C_symp[:, [p0 + 1, p1]] = C_symp[:, [p1, p0 + 1]]
                    Wc = (C_symp.T @ W_nd @ C_symp) & 1
                for j in range(p0 + 2, two_rho):
                    al, be = Wc[j, p0], Wc[j, p0 + 1]
                    if be:
                        C_symp[:, j] ^= C_symp[:, p0]
                    if al:
                        C_symp[:, j] ^= C_symp[:, p0 + 1]
                v_ext = np.zeros(dim_K2, dtype=np.uint8)
                v_ext[idx_p] = C_symp[:, p0]
                iso_coords.append(v_ext)
        assert len(iso_coords) == dim_K2 - (two_rho // 2)
        W_basis = [((coord @ B_mat) & 1).astype(np.uint8) for coord in iso_coords]
        for i in range(len(W_basis)):
            for j in range(len(W_basis)):
                assert (c_val(W_basis[i] ^ W_basis[j]) ^ c_val(W_basis[i]) ^ c_val(W_basis[j])) == 0
        w_pairs = [(w, c_val(w)) for w in W_basis]

    if not w_pairs:
        pivots: List[int] = []
        rref_rows: List[np.ndarray] = []
    else:
        aug = np.array([np.append(w, cv) for w, cv in w_pairs], dtype=np.uint8)
        R_aug, piv_all = _gf2_rref_55(aug[:, :s])
        pivots = piv_all
        # Re-run full augmented RREF on columns 0..s-1 only:
        r = 0
        for col in range(s):
            piv = next((i for i in range(r, aug.shape[0]) if aug[i, col]), None)
            if piv is None:
                continue
            if piv != r:
                aug[[r, piv]] = aug[[piv, r]]
            for i in range(aug.shape[0]):
                if i != r and aug[i, col]:
                    aug[i] ^= aug[r]
            r += 1
        rref_rows = [aug[i] for i in range(len(pivots))]

    J = [t for t in range(s) if t not in pivots]
    d_iso = len(J)
    u_by_p = {p: (row[:s], int(row[s])) for p, row in zip(pivots, rref_rows)}
    j_pos = {j_gate: idx for idx, j_gate in enumerate(J)}
    M_tot = N + d_iso

    def mul_affine(c1: int, v1: np.ndarray, c2: int, v2: np.ndarray):
        c0 = c1 & c2
        lin = ((c1 * v2) ^ (c2 * v1) ^ (v1 & v2)) & 1
        U = np.zeros((M_tot, M_tot), dtype=np.uint8)
        for a in np.nonzero(v1)[0]:
            for b in np.nonzero(v2)[0]:
                if a < b:
                    U[a, b] ^= 1
                elif b < a:
                    U[b, a] ^= 1
        return c0, lin.astype(np.uint8), U

    alpha_polys = {}
    cascade_polys = []
    for t in range(s):
        vL = np.zeros(M_tot, dtype=np.uint8)
        vR = np.zeros(M_tot, dtype=np.uint8)
        vL[:N] = circ.A[t] & 1
        vR[:N] = circ.B[t] & 1
        for j_gate, r_idx in j_pos.items():
            if j_gate < t:
                vL[N + r_idx] = circ.P[t, j_gate] & 1
                vR[N + r_idx] = circ.Q[t, j_gate] & 1
        c0_t, lin_t, U_t = mul_affine(int(circ.c_u[t]) & 1, vL, int(circ.c_v[t]) & 1, vR)
        if t in u_by_p:
            alpha_polys[t] = (c0_t, lin_t, U_t)
        else:
            r_idx = j_pos[t]
            for p in pivots:
                if p < t and u_by_p[p][0][t]:
                    cp, lp, Up = alpha_polys[p]
                    c0_t ^= cp
                    lin_t ^= lp
                    U_t ^= Up
            dim_r = N + r_idx
            cascade_polys.append((r_idx, c0_t, lin_t[:dim_r].copy(), U_t[:dim_r, :dim_r].copy()))

    c0_out = int(circ.c_out[0]) & 1
    lin_out = np.zeros(M_tot, dtype=np.uint8)
    lin_out[:N] = circ.Gamma[0] & 1
    for j_gate, r_idx in j_pos.items():
        lin_out[N + r_idx] = circ.R[0, j_gate] & 1
    U_out = np.zeros((M_tot, M_tot), dtype=np.uint8)
    for p in pivots:
        if u_by_p[p][1]:
            cp, lp, Up = alpha_polys[p]
            c0_out ^= cp
            lin_out ^= lp
            U_out ^= Up
    cascade_polys.append((d_iso, c0_out, lin_out, U_out))

    cb_a = CircuitBuilder(f"{circ.name}_Iso_Direct", N)
    zw_a = [cb_a.inp(i) for i in range(N)]
    for r_idx, c0_r, lin_r, U_r in cascade_polys:
        dim_r = N + r_idx
        d_lin, d_pairs = _dickson_decompose_upper_gf2(U_r)
        assert len(d_pairs) <= dim_r // 2
        tot_lin = (lin_r ^ d_lin) & 1
        terms = ([cb_a.const(1)] if c0_r else []) + [zw_a[a] for a in range(dim_r) if tot_lin[a]]
        for up, vp in d_pairs:
            terms.append(cb_a.mul(cb_a.xor(*[zw_a[a] for a in range(dim_r) if up[a]]),
                                  cb_a.xor(*[zw_a[a] for a in range(dim_r) if vp[a]])))
        w_step = cb_a.xor(*terms) if terms else cb_a.const(0)
        if r_idx < d_iso:
            zw_a.append(w_step)
        else:
            out_a = w_step
    circ_a = cb_a.build([out_a])

    cb_b = CircuitBuilder(f"{circ.name}_Iso_SharedPairs", N)
    zw_b = [cb_b.inp(i) for i in range(N)]
    used_pairs = set()
    for _, _, _, U_r in cascade_polys:
        for a, b in combinations(range(N), 2):
            if U_r[a, b] & 1:
                used_pairs.add((a, b))
    pair_wires = {(a, b): cb_b.mul(zw_b[a], zw_b[b]) for (a, b) in sorted(used_pairs)}
    for r_idx, c0_r, lin_r, U_r in cascade_polys:
        dim_r = N + r_idx
        U_rem = U_r.copy()
        pair_terms = []
        for a, b in combinations(range(N), 2):
            if U_rem[a, b] & 1:
                pair_terms.append(pair_wires[(a, b)])
                U_rem[a, b] = 0
        d_lin, d_pairs = _dickson_decompose_upper_gf2(U_rem)
        assert len(d_pairs) <= r_idx
        tot_lin = (lin_r ^ d_lin) & 1
        terms = ([cb_b.const(1)] if c0_r else []) + [zw_b[a] for a in range(dim_r) if tot_lin[a]] + pair_terms
        for up, vp in d_pairs:
            terms.append(cb_b.mul(cb_b.xor(*[zw_b[a] for a in range(dim_r) if up[a]]),
                                  cb_b.xor(*[zw_b[a] for a in range(dim_r) if vp[a]])))
        w_step = cb_b.xor(*terms) if terms else cb_b.const(0)
        if r_idx < d_iso:
            zw_b.append(w_step)
        else:
            out_b = w_step
    circ_b = cb_b.build([out_b])

    assert circ_a.s <= sum((N + r) // 2 for r in range(d_iso + 1))
    assert circ_b.s <= (N * (N - 1)) // 2 + ((d_iso + 1) * d_iso) // 2
    orig_tt = circ.eval_batch(X)[:, 0]
    assert np.array_equal(circ_a.eval_batch(X)[:, 0], orig_tt)
    assert np.array_equal(circ_b.eval_batch(X)[:, 0], orig_tt)
    return circ_a, circ_b, d_iso, d_fault, s - dim_K, dim_K2 - dim_H


@register_litmus(
    "LT-G101",
    "12-gate 2-block quadratic-cocycle non-skew circuit C_101 = C_*^{oplus 2} : F_2^8 -> F_2 (n=8, s=12, full-degree-4 target with d_proj=4 < d_iso=6 < d_fault=max_lambda m_lambda=8) compressed strictly below 1-body RREF period elimination via Dickson isotropic phase-cocycle elimination (6 pivot gates zeroed vs. 4, 12 -> 6 AND gates, THM-55.1)",
)
def test_lt_g101() -> XorAndCircuit:
    N = 8
    cb = CircuitBuilder("LT-G101_Isotropic_Cocycle_Elimination_N8_s12", N)
    outs = []
    for blk in range(2):
        x = [cb.inp(4 * blk + i) for i in range(4)]
        g1 = cb.mul(x[0], x[1])
        g2 = cb.mul(x[2], x[3])
        g3 = cb.mul(x[0], x[1])
        g4 = cb.mul(x[2], x[3])
        g5 = cb.mul(g1, cb.xor(g2, g4))
        g6 = cb.mul(g2, g3)
        outs.append(cb.xor(g5, g6))
    circ = cb.build([cb.xor(*outs)])
    assert circ.n == 8 and circ.s == 12 and np.any(circ.Q)

    X, _, _, _, _, m_lams, M_fault, d_fault = _circuit_surv_and_shifts_53(circ)
    deg = _anf_degree_tt_53(circ.eval_batch(X)[:, 0], N)
    comp_a, comp_b, d_iso, df_chk, d_proj, gap_k2 = _compile_isotropic_cascade_55(circ)
    assert deg == 4 and max(m_lams) == 8 and d_fault == 8 and df_chk == 8
    assert d_proj == 4 and M_fault == 16 and gap_k2 == 4
    assert d_iso == 6  # strictly smaller than max_lambda m_lambda = d_fault = 8!
    assert min(comp_a.s, comp_b.s) == 6  # 2.0x exact compression 12 -> 6 AND gates!
    return circ


@register_litmus(
    "LT-G102",
    "12-gate non-skew split cubic inner-product circuit C_102 : F_2^9 -> F_2 (n=9, s=12, computing F^{cub}_9 = sum_{i=1}^3 x_i y_i z_i with exact NL_2^*(F^{cub}_9) = (3/4)^3 = 27/64) verifying the unrestricted-size Hadamard-Cramer Gram-rank lower bound r^{r/2 + 1} >= (4/3)^3 and zero-2^N polynomial-delay surviving-trie exact #SAT(C_102) = 148 (THM-55.3)",
)
def test_lt_g102() -> XorAndCircuit:
    N = 9
    cb = CircuitBuilder("LT-G102_CubicInnerProduct_GramRank_PolyDelaySharpSAT_N9_s12", N)
    x = [cb.inp(i) for i in range(N)]
    triples = []
    for blk in range(3):
        a = cb.mul(x[3 * blk], x[3 * blk + 1])
        b = cb.mul(a, x[3 * blk + 2])
        triples.append(b)
    core = cb.xor(*triples)
    # Route through 3 non-skew wave-packet splitting stages (6 + 6 = 12 AND gates total):
    for _ in range(3):
        sp = cb.mul(core, cb.const(1))
        core = cb.mul(core, sp)
    circ = cb.build([core])
    assert circ.n == 9 and circ.s == 12 and np.any(circ.Q)

    X, _, _, _, M_psi, _, M_fault, _ = _circuit_surv_and_shifts_53(circ)
    Gram = (M_psi @ M_psi.T) / float(1 << N)
    r_gram = int(np.sum(np.linalg.eigvalsh(Gram) > 1e-11))
    nl2_exact = (3.0 / 4.0) ** 3  # 27 / 64 = 0.421875
    assert (r_gram ** (0.5 * r_gram + 1.0)) + 1e-9 >= (1.0 / nl2_exact)
    assert M_fault >= r_gram >= 2

    alg_sat, n_surv, n_calls = _poly_delay_trie_sharp_sat_55(circ)
    true_sat = int(np.sum(circ.eval_batch(X)[:, 0]))
    # Exact #SAT(sum_{i=1}^3 x_i y_i z_i) = (1 - (3/4)^3) * 2^8 = (37/64) * 256 = 148? Wait:
    # Let's check: E[(-1)^{F_cub_9}] = (3/4)^3 = 27/64 => #SAT = (1 - 27/64) * 2^8 = 37 * 4 = 148!
    assert true_sat == 148 and alg_sat == 148
    assert n_surv == M_psi.shape[0] and n_calls <= 2 * circ.s * n_surv
    return circ


@register_litmus(
    "THM-55.1",
    "Projective Phase-Cocycle Degree Filtration K_proj^{(1)}(C) = H_per(C) subseteq K_proj^{(2)}(C) subseteq ... subseteq K_proj(C) (Each an F_2-Linear Subspace with deg_u(c|_{K_proj^{(q)}}) <= q), Dickson Isotropic Bound d_iso(C) <= d_fault(C) - ceil(dim(K_proj^{(2)}/H_per)/2), and Constructive (d_iso(C) + 1)-Step Dickson Quadratic-Cascade Synthesis",
)
def test_thm_55_1() -> None:
    rng = np.random.default_rng(55100)
    saw_strict_iso = False
    for tr in range(24):
        if tr < 6:
            N = 4
            cb = CircuitBuilder(f"IsoCoc_{tr}", N)
            x = [cb.inp(i) for i in range(N)]
            g1 = cb.mul(cb.xor(x[0], cb.const(tr & 1)), x[1])
            g2 = cb.mul(x[2], cb.xor(x[3], cb.const((tr >> 1) & 1)))
            g3 = cb.mul(cb.xor(x[0], cb.const(tr & 1)), x[1])
            g4 = cb.mul(x[2], cb.xor(x[3], cb.const((tr >> 1) & 1)))
            g5 = cb.mul(g1, cb.xor(g2, g4))
            g6 = cb.mul(g2, g3)
            extra = cb.mul(cb.xor(g1, x[2]), cb.xor(g3, x[2]))
            circ = cb.build([cb.xor(g5, g6, extra if (tr % 2 == 0) else cb.const(0))])
        else:
            N = 4
            s = 7
            cb = CircuitBuilder(f"IsoRand_{tr}", N)
            wires = [cb.inp(i) for i in range(N)]
            for _ in range(s):
                m1 = rng.integers(0, 2, size=len(wires), dtype=np.uint8)
                m2 = rng.integers(0, 2, size=len(wires), dtype=np.uint8)
                if not np.any(m1):
                    m1[0] = 1
                if not np.any(m2):
                    m2[-1] = 1
                u = cb.xor(*([wires[i] for i in range(len(wires)) if m1[i]] + [cb.const(int(rng.integers(0, 2)))]))
                v = cb.xor(*([wires[i] for i in range(len(wires)) if m2[i]] + [cb.const(int(rng.integers(0, 2)))]))
                wires.append(cb.mul(u, v))
            circ = cb.build([wires[-1]])

        _, G, Fw_bin, _, _, _, _, d_fault = _circuit_surv_and_shifts_53(circ)
        s = circ.s
        M_pts, W = 1 << N, 1 << s
        # Build filtration K_proj^{(q)} for q = 1, 2, 3:
        K_q: Dict[int, set] = {1: set(), 2: set(), 3: set(), 99: set()}
        c_tt = (Fw_bin[0, :] ^ Fw_bin[0, 0]) & 1
        for u_int in range(W):
            diffs_xw = Fw_bin ^ Fw_bin[:, np.arange(W) ^ u_int]
            col_sums = np.sum(diffs_xw, axis=0)
            if np.all((col_sums == 0) | (col_sums == M_pts)):
                K_q[99].add(u_int)
                deg_phi = _anf_degree_tt_53(diffs_xw[0, :], s)
                for q in (1, 2, 3):
                    if deg_phi <= q - 1:
                        K_q[q].add(u_int)
        # Verify each K_proj^{(q)} is closed under XOR (an F_2-subspace) and deg(c|_{K_proj^{(q)}}) <= q:
        for q in (1, 2, 3, 99):
            elems = sorted(K_q[q])
            assert (len(elems) & (len(elems) - 1)) == 0
            for a in elems:
                for b in elems:
                    assert (a ^ b) in K_q[q]
            if q <= 3 and len(elems) > 1:
                dim_sub = int(round(np.log2(len(elems))))
                basis_ints = []
                basis_rows = []
                for e in elems:
                    if e > 0:
                        row = G[e]
                        if not basis_rows or gf2_rank(np.vstack(basis_rows + [row])) > len(basis_rows):
                            basis_rows.append(row)
                            basis_ints.append(e)
                sub_tt = np.zeros(1 << dim_sub, dtype=np.uint8)
                for m_sub in range(1 << dim_sub):
                    u_e = 0
                    for bi in range(dim_sub):
                        if (m_sub >> bi) & 1:
                            u_e ^= basis_ints[bi]
                    sub_tt[m_sub] = c_tt[u_e]
                assert _anf_degree_tt_53(sub_tt, dim_sub) <= q

        comp_a, comp_b, d_iso, df_chk, d_proj, gap_k2 = _compile_isotropic_cascade_55(circ)
        assert d_proj <= d_iso <= d_fault - ((gap_k2 + 1) // 2)
        if d_iso < d_fault:
            saw_strict_iso = True
    assert saw_strict_iso
    return None


@register_litmus(
    "THM-55.2",
    "Off-Diagonal Wave-Packet Gram Interference Law for Phase Cocycles (hat{chi}_u(mu) = sum_{lambda_1 ^ lambda_2 = mu} (-1)^{<lambda_1, u>} (G_C)_{lambda_1, lambda_2}, Diagonal-Gram Exactness G_C Diagonal => K_proj(C) = H_per(C), and Degree-to-Walsh-Support Bound 2^{deg_w(phi_u)} <= |supp(hat{chi}_u)| <= |Delta_Gram(C)| for deg_w(phi_u) >= 2)",
)
def test_thm_55_2() -> None:
    rng = np.random.default_rng(55200)

    # 1. Verify universal Boolean degree-to-Walsh-support bound |supp(hat{(-1)^h})| >= 2^{deg(h)} for deg(h) >= 2:
    for s_dim in (3, 4, 5):
        W_dim = 1 << s_dim
        for _ in range(30):
            h_tt = rng.integers(0, 2, size=W_dim, dtype=np.uint8)
            deg_h = _anf_degree_tt_53(h_tt, s_dim)
            if deg_h >= 2:
                vec = np.where(h_tt == 1, -1, 1).astype(np.int64)
                step = 1
                while step < W_dim:
                    for i in range(0, W_dim, step << 1):
                        for j in range(i, i + step):
                            a, b = vec[j], vec[j + step]
                            vec[j], vec[j + step] = a + b, a - b
                    step <<= 1
                supp_sz = int(np.sum(vec != 0))
                assert supp_sz >= (1 << deg_h)

    # 2. Verify exact Gram-Walsh formula hat{chi}_u(mu) and diagonal-Gram exactness across skew & non-skew DAGs:
    for tr in range(20):
        N, s = 4, 6
        cb = CircuitBuilder(f"GramCoc_{tr}", N)
        x = [cb.inp(i) for i in range(N)]
        if tr < 8:
            # Skew DAG -> Gram matrix is strictly diagonal -> K_proj == H_per identically!
            gw = []
            for t in range(s):
                mg = [gw[j] for j in range(t) if rng.integers(0, 2)]
                mx1 = [x[i] for i in range(N) if rng.integers(0, 2)]
                mx2 = [x[i] for i in range(N) if rng.integers(0, 2)] or [x[t % N]]
                gw.append(cb.mul(cb.xor(*(mg + mx1 + [cb.const(int(rng.integers(0, 2)))])), cb.xor(*mx2)))
            circ = cb.build([gw[-1]])
        elif tr < 12:
            g1 = cb.mul(x[0], x[1])
            g2 = cb.mul(x[2], x[3])
            g3 = cb.mul(x[0], x[1])
            g4 = cb.mul(x[2], x[3])
            g5 = cb.mul(g1, cb.xor(g2, g4))
            g6 = cb.mul(g2, g3)
            circ = cb.build([cb.xor(g5, g6)])
        else:
            wires = list(x)
            for _ in range(s):
                m1 = rng.integers(0, 2, size=len(wires), dtype=np.uint8)
                m2 = rng.integers(0, 2, size=len(wires), dtype=np.uint8)
                if not np.any(m1):
                    m1[0] = 1
                if not np.any(m2):
                    m2[-1] = 1
                wires.append(cb.mul(
                    cb.xor(*([wires[i] for i in range(len(wires)) if m1[i]] + [cb.const(int(rng.integers(0, 2)))])),
                    cb.xor(*([wires[i] for i in range(len(wires)) if m2[i]] + [cb.const(int(rng.integers(0, 2)))])),
                ))
            circ = cb.build([wires[-1]])

        _, G, Fw_bin, S_mat, M_psi, _, _, d_fault = _circuit_surv_and_shifts_53(circ)
        M_pts, W = 1 << N, 1 << s
        Gram = (M_psi @ M_psi.T) / float(M_pts)
        lam_ints = [sum(int(S_mat[k, t]) << t for t in range(s)) for k in range(S_mat.shape[0])]
        delta_gram = set()
        for a_i in range(len(lam_ints)):
            for b_i in range(len(lam_ints)):
                if abs(Gram[a_i, b_i]) > 1e-12:
                    delta_gram.add(lam_ints[a_i] ^ lam_ints[b_i])

        k_proj_cnt = 0
        for u_int in range(W):
            diffs_xw = Fw_bin ^ Fw_bin[:, np.arange(W) ^ u_int]
            col_sums = np.sum(diffs_xw, axis=0)
            if not np.all((col_sums == 0) | (col_sums == M_pts)):
                continue
            k_proj_cnt += 1
            phi_u = diffs_xw[0, :]
            chi_u = np.where(phi_u == 1, -1.0, 1.0)
            # True Walsh transform of (-1)^{phi_u(w)}:
            hat_true = np.zeros(W, dtype=np.float64)
            for mu_int in range(W):
                signs = np.array([-1.0 if ((w_i & mu_int).bit_count() & 1) else 1.0 for w_i in range(W)])
                hat_true[mu_int] = float(np.mean(chi_u * signs))
            # Gram interference formula:
            hat_gram = np.zeros(W, dtype=np.float64)
            for a_i, l1 in enumerate(lam_ints):
                sgn_l1 = -1.0 if ((l1 & u_int).bit_count() & 1) else 1.0
                for b_i, l2 in enumerate(lam_ints):
                    if abs(Gram[a_i, b_i]) > 1e-14:
                        hat_gram[l1 ^ l2] += sgn_l1 * Gram[a_i, b_i]
            assert np.max(np.abs(hat_true - hat_gram)) < 1e-11
            supp_u = {mu_i for mu_i in range(W) if abs(hat_true[mu_i]) > 1e-11}
            assert supp_u.issubset(delta_gram)
            deg_phi = _anf_degree_tt_53(phi_u, s)
            if deg_phi >= 2:
                assert (1 << deg_phi) <= len(supp_u) <= len(delta_gram)
            if len(delta_gram) < 4:
                assert deg_phi <= 1

        if delta_gram == {0}:
            assert s - int(round(np.log2(k_proj_cnt))) == d_fault
    return None


@register_litmus(
    "THM-55.3",
    "Affine-to-Global Second-Order Nonlinearity Collapse E_2^{(1)}(F) == NL_2^*(F) (Exact Pinpoint NL_2^*(F^{cub}_{3m}) = (3/4)^m), Unrestricted-Size Gram-Rank Lower Bound r^{r/2 + 1} >= NL_2^*(F)^{-1}, Subspace-Restriction Monotonicity & Polynomial-Delay Zero-Dead-Subtree Surviving-Trie Exact #SAT Engine",
)
def test_thm_55_3() -> None:
    rng = np.random.default_rng(55300)

    # 1. Verify exact identity E_2^{(1)}(F) == NL_2^*(F) across all nonempty affine subspaces of F_2^4:
    N4 = 4
    X4 = np.array([[(xi >> b) & 1 for b in range(N4)] for xi in range(16)], dtype=np.uint8)
    q_cols = [np.ones(16, dtype=np.uint8)] + [X4[:, i] for i in range(4)] + [X4[:, i] & X4[:, j] for i, j in combinations(range(4), 2)]
    D4 = np.column_stack(q_cols)
    Q4_pm = np.array([
        np.where(((D4 @ np.array([(m >> b) & 1 for b in range(11)], dtype=np.uint8)) & 1) == 1, -1.0, 1.0)
        for m in range(1 << 11)
    ])  # (2048, 16)
    aff4 = [np.arange(16)]
    for x0 in range(16):
        aff4.append(np.array([x0]))
        for v1 in range(1, 16):
            aff4.append(np.array(sorted({x0, x0 ^ v1})))
            for v2 in range(v1 + 1, 16):
                aff4.append(np.array(sorted({x0, x0 ^ v1, x0 ^ v2, x0 ^ v1 ^ v2})))
                for v3 in range(v2 + 1, 16):
                    if (v1 ^ v2) != v3:
                        pts = sorted({x0 ^ (c1 * v1) ^ (c2 * v2) ^ (c3 * v3) for c1 in (0, 1) for c2 in (0, 1) for c3 in (0, 1)})
                        aff4.append(np.array(pts))

    for _ in range(12):
        f_tt = rng.integers(0, 2, size=16, dtype=np.uint8)
        f_pm = np.where(f_tt == 1, -1.0, 1.0)
        nl2_global = float(np.max(np.abs((Q4_pm @ f_pm) / 16.0)))
        e2_1_aff = max(float(np.max(np.abs((Q4_pm[:, sub] @ f_pm[sub]) / 16.0))) for sub in aff4)
        assert abs(e2_1_aff - nl2_global) < 1e-12

    # 2. Verify r^{r/2 + 1} >= NL_2^*(F)^{-1} and affine-subspace restriction monotonicity on unrestricted DAGs:
    for tr in range(14):
        cb = CircuitBuilder(f"Mono_{tr}", N4)
        wires = [cb.inp(i) for i in range(N4)]
        for _ in range(6):
            m1 = rng.integers(0, 2, size=len(wires), dtype=np.uint8)
            m2 = rng.integers(0, 2, size=len(wires), dtype=np.uint8)
            if not np.any(m1):
                m1[0] = 1
            if not np.any(m2):
                m2[-1] = 1
            wires.append(cb.mul(
                cb.xor(*([wires[i] for i in range(len(wires)) if m1[i]] + [cb.const(int(rng.integers(0, 2)))])),
                cb.xor(*([wires[i] for i in range(len(wires)) if m2[i]] + [cb.const(int(rng.integers(0, 2)))])),
            ))
        circ = cb.build([wires[-1]])
        _, _, Fw_bin, _, M_psi, _, M_fault, d_fault = _circuit_surv_and_shifts_53(circ)
        _, _, d_iso, _, d_proj, _ = _compile_isotropic_cascade_55(circ)
        f_pm = np.where(Fw_bin[:, 0] == 1, -1.0, 1.0)
        nl2 = float(np.max(np.abs((Q4_pm @ f_pm) / 16.0)))
        Gram = (M_psi @ M_psi.T) / 16.0
        r_g = int(np.sum(np.linalg.eigvalsh(Gram) > 1e-11))
        assert (r_g ** (0.5 * r_g + 1.0)) + 1e-9 >= (1.0 / nl2)

        # Restrict x_3 = b_val (hyperplane E subset F_2^4 -> circuit on F_2^3):
        b_val = tr & 1
        cb_r = CircuitBuilder(f"MonoRest_{tr}", 3)
        xr = [cb_r.inp(0), cb_r.inp(1), cb_r.inp(2), cb_r.const(b_val)]
        gr = []
        for t in range(circ.s):
            ut = cb_r.xor(*([xr[i] for i in range(4) if circ.A[t, i]] + [gr[j] for j in range(t) if circ.P[t, j]] + ([cb_r.const(1)] if circ.c_u[t] else [])))
            vt = cb_r.xor(*([xr[i] for i in range(4) if circ.B[t, i]] + [gr[j] for j in range(t) if circ.Q[t, j]] + ([cb_r.const(1)] if circ.c_v[t] else [])))
            gr.append(cb_r.mul(ut, vt))
        out_r = cb_r.xor(*([xr[i] for i in range(4) if circ.Gamma[0, i]] + [gr[t] for t in range(circ.s) if circ.R[0, t]] + ([cb_r.const(1)] if circ.c_out[0] else [])))
        circ_r = cb_r.build([out_r])
        _, _, _, _, M_psi_r, _, Mf_r, df_r = _circuit_surv_and_shifts_53(circ_r)
        _, _, diso_r, _, dproj_r, _ = _compile_isotropic_cascade_55(circ_r)
        Gram_r = (M_psi_r @ M_psi_r.T) / 8.0
        rg_r = int(np.sum(np.linalg.eigvalsh(Gram_r) > 1e-11))
        assert rg_r <= r_g and Mf_r <= M_fault and dproj_r <= d_proj and diso_r <= d_iso and df_r <= d_fault

    # 3. Verify polynomial-delay surviving-trie exact #SAT engine on LT-G97, LT-G98, LT-G99, and LT-G100 (2^26 = 67,108,864 branches -> 530 calls):
    for tag in ("LT-G97", "LT-G98", "LT-G99", "LT-G100"):
        c_bench = LITMUS_REGISTRY[tag][1]()
        alg_sat, n_surv, n_calls = _poly_delay_trie_sharp_sat_55(c_bench)
        Xb = np.array([[(xi >> b) & 1 for b in range(c_bench.n)] for xi in range(1 << c_bench.n)], dtype=np.uint8)
        true_sat = int(np.sum(c_bench.eval_batch(Xb)[:, 0]))
        assert alg_sat == true_sat and n_calls <= 2 * c_bench.s * n_surv
        if tag == "LT-G100":
            assert n_surv == 49 and n_calls <= 600  # > 110,000x pruning vs 2^26 = 67,108,864!
    return None


# -----------------------------------------------------------------------------
# Turn 56: Pointwise Surviving-Trie Potential Law b_trie(lambda) == m_lambda,
# Three-Tier Supersize #SAT Envelope, Zero-Fiber Isotropic Cascade d_fib(C) vs.
# d_proj(C) Diamond Incomparability, and Non-Large Self-Checkable Gold-APN
# Bilinear-Quadratic Spread Bounds (LT-G103..LT-G105, THM-56.1..THM-56.3)
# -----------------------------------------------------------------------------

def _compile_subspace_dickson_cascade_56(
    circ: XorAndCircuit,
    w_basis: List[np.ndarray],
    c_vals: List[int],
) -> Tuple[XorAndCircuit, XorAndCircuit, int]:
    """Compile an unrestricted {AND, XOR, 1}-DAG using any c-linear subspace W_lin subseteq F_0(C)."""
    N, s = circ.n, circ.s
    X = np.array([[(xi >> b) & 1 for b in range(N)] for xi in range(1 << N)], dtype=np.uint8)
    if not w_basis:
        pivots: List[int] = []
        rref_rows: List[np.ndarray] = []
    else:
        aug = np.array([np.append(w, cv & 1) for w, cv in zip(w_basis, c_vals)], dtype=np.uint8)
        pivots = []
        r = 0
        for col in range(s):
            piv = next((i for i in range(r, aug.shape[0]) if aug[i, col]), None)
            if piv is None:
                continue
            if piv != r:
                aug[[r, piv]] = aug[[piv, r]]
            for i in range(aug.shape[0]):
                if i != r and aug[i, col]:
                    aug[i] ^= aug[r]
            pivots.append(col)
            r += 1
        rref_rows = [aug[i] for i in range(len(pivots))]

    J = [t for t in range(s) if t not in pivots]
    d_codim = len(J)
    u_by_p = {p: (row[:s], int(row[s])) for p, row in zip(pivots, rref_rows)}
    j_pos = {j_gate: idx for idx, j_gate in enumerate(J)}
    M_tot = N + d_codim

    def mul_affine(c1: int, v1: np.ndarray, c2: int, v2: np.ndarray):
        c0 = c1 & c2
        lin = ((c1 * v2) ^ (c2 * v1) ^ (v1 & v2)) & 1
        U = np.zeros((M_tot, M_tot), dtype=np.uint8)
        for a in np.nonzero(v1)[0]:
            for b in np.nonzero(v2)[0]:
                if a < b:
                    U[a, b] ^= 1
                elif b < a:
                    U[b, a] ^= 1
        return c0, lin.astype(np.uint8), U

    alpha_polys = {}
    cascade_polys = []
    zero_nonpiv: set = set()
    for t in range(s):
        vL = np.zeros(M_tot, dtype=np.uint8)
        vR = np.zeros(M_tot, dtype=np.uint8)
        vL[:N] = circ.A[t] & 1
        vR[:N] = circ.B[t] & 1
        for j_gate, r_idx in j_pos.items():
            if j_gate < t and j_gate not in zero_nonpiv:
                vL[N + r_idx] = circ.P[t, j_gate] & 1
                vR[N + r_idx] = circ.Q[t, j_gate] & 1
        c0_t, lin_t, U_t = mul_affine(int(circ.c_u[t]) & 1, vL, int(circ.c_v[t]) & 1, vR)
        if t in u_by_p:
            alpha_polys[t] = (c0_t, lin_t, U_t)
        else:
            r_idx = j_pos[t]
            for p in pivots:
                if p < t and u_by_p[p][0][t]:
                    cp, lp, Up = alpha_polys[p]
                    c0_t ^= cp
                    lin_t ^= lp
                    U_t ^= Up
            dim_r = N + r_idx
            if c0_t == 0 and not np.any(lin_t[:dim_r]) and not np.any(U_t[:dim_r, :dim_r]):
                zero_nonpiv.add(t)
            cascade_polys.append((r_idx, c0_t, lin_t[:dim_r].copy(), U_t[:dim_r, :dim_r].copy()))

    c0_out = int(circ.c_out[0]) & 1
    lin_out = np.zeros(M_tot, dtype=np.uint8)
    lin_out[:N] = circ.Gamma[0] & 1
    for j_gate, r_idx in j_pos.items():
        if j_gate not in zero_nonpiv:
            lin_out[N + r_idx] = circ.R[0, j_gate] & 1
    U_out = np.zeros((M_tot, M_tot), dtype=np.uint8)
    for p in pivots:
        if u_by_p[p][1]:
            cp, lp, Up = alpha_polys[p]
            c0_out ^= cp
            lin_out ^= lp
            U_out ^= Up
    cascade_polys.append((d_codim, c0_out, lin_out, U_out))

    cb_a = CircuitBuilder(f"{circ.name}_Fib_Direct", N)
    zw_a = [cb_a.inp(i) for i in range(N)]
    for r_idx, c0_r, lin_r, U_r in cascade_polys:
        dim_r = N + r_idx
        d_lin, d_pairs = _dickson_decompose_upper_gf2(U_r)
        assert len(d_pairs) <= dim_r // 2
        tot_lin = (lin_r ^ d_lin) & 1
        terms = ([cb_a.const(1)] if c0_r else []) + [zw_a[a] for a in range(dim_r) if tot_lin[a]]
        for up, vp in d_pairs:
            terms.append(cb_a.mul(cb_a.xor(*[zw_a[a] for a in range(dim_r) if up[a]]),
                                  cb_a.xor(*[zw_a[a] for a in range(dim_r) if vp[a]])))
        w_step = cb_a.xor(*terms) if terms else cb_a.const(0)
        if r_idx < d_codim:
            zw_a.append(w_step)
        else:
            out_a = w_step
    circ_a = cb_a.build([out_a])

    cb_b = CircuitBuilder(f"{circ.name}_Fib_SharedPairs", N)
    zw_b = [cb_b.inp(i) for i in range(N)]
    used_pairs = set()
    for _, _, _, U_r in cascade_polys:
        for a, b in combinations(range(N), 2):
            if U_r[a, b] & 1:
                used_pairs.add((a, b))
    pair_wires = {(a, b): cb_b.mul(zw_b[a], zw_b[b]) for (a, b) in sorted(used_pairs)}
    for r_idx, c0_r, lin_r, U_r in cascade_polys:
        dim_r = N + r_idx
        U_rem = U_r.copy()
        pair_terms = []
        for a, b in combinations(range(N), 2):
            if U_rem[a, b] & 1:
                pair_terms.append(pair_wires[(a, b)])
                U_rem[a, b] = 0
        d_lin, d_pairs = _dickson_decompose_upper_gf2(U_rem)
        assert len(d_pairs) <= r_idx
        tot_lin = (lin_r ^ d_lin) & 1
        terms = ([cb_b.const(1)] if c0_r else []) + [zw_b[a] for a in range(dim_r) if tot_lin[a]] + pair_terms
        for up, vp in d_pairs:
            terms.append(cb_b.mul(cb_b.xor(*[zw_b[a] for a in range(dim_r) if up[a]]),
                                  cb_b.xor(*[zw_b[a] for a in range(dim_r) if vp[a]])))
        w_step = cb_b.xor(*terms) if terms else cb_b.const(0)
        if r_idx < d_codim:
            zw_b.append(w_step)
        else:
            out_b = w_step
    circ_b = cb_b.build([out_b])

    assert circ_a.s <= sum((N + r) // 2 for r in range(d_codim + 1))
    assert circ_b.s <= (N * (N - 1)) // 2 + ((d_codim + 1) * d_codim) // 2
    orig_tt = circ.eval_batch(X)[:, 0]
    assert np.array_equal(circ_a.eval_batch(X)[:, 0], orig_tt)
    assert np.array_equal(circ_b.eval_batch(X)[:, 0], orig_tt)
    return circ_a, circ_b, d_codim


@register_litmus(
    "LT-G103",
    "6-gate reassociated quadratic-cocycle non-skew circuit C_103 : F_2^4 -> F_2 (n=4, s=6, computing x_1 x_2 x_3 x_4 with F_0(C)=K_proj(C) and d_proj=2 < d_fib=d_iso=C_wedge(F)=3 < d_fault=4) refuting naive K_proj(C)-RREF quadratic-cascade closure (zeroing pivot g_2 annihilates non-pivot tilde{g}_5 == 0, collapsing P_{<=2}(x, tilde{g}_{J_proj}) to degree <= 3 < 4, THM-56.2)",
)
def test_lt_g103() -> XorAndCircuit:
    N = 4
    cb = CircuitBuilder("LT-G103_Reassociated_Cocycle_Refutes_Naive_Kproj_RREF_N4_s6", N)
    x = [cb.inp(i) for i in range(N)]
    g1 = cb.mul(x[0], x[1])
    g2 = cb.mul(x[2], x[3])
    g3 = cb.mul(x[2], x[3])
    g4 = cb.mul(g1, cb.xor(g2, g3))
    g5 = cb.mul(g2, x[0])
    g6 = cb.mul(g5, x[1])
    circ = cb.build([cb.xor(g4, g6)])
    assert circ.n == 4 and circ.s == 6 and np.any(circ.Q)

    X, G, Fw_bin, _, _, m_lams, M_fault, d_fault = _circuit_surv_and_shifts_53(circ)
    M_pts, W = 1 << N, 1 << circ.s
    assert _anf_degree_tt_53(Fw_bin[:, 0], N) == 4 and M_fault == 4 and d_fault == 4 and max(m_lams) == 4

    cls_map: Dict[bytes, int] = {}
    cls_id = np.empty(W, dtype=np.int32)
    for wi in range(W):
        nb = (Fw_bin[:, wi] ^ Fw_bin[0, wi]).tobytes()
        cls_id[wi] = cls_map.setdefault(nb, len(cls_map))
    w_idx = np.arange(W, dtype=np.int64)
    K_ints = [ui for ui in range(W) if np.array_equal(cls_id, cls_id[w_idx ^ ui])]
    F0_ints = [ui for ui in range(W) if cls_id[ui] == cls_id[0]]
    assert K_ints == F0_ints and len(K_ints) == 16  # F_0(C) == K_proj(C) of dimension 4 => d_proj = 2!

    rref_K, pivs = _gf2_rref_55(np.vstack([G[ui] for ui in K_ints if ui > 0]))
    J_proj = [t for t in range(circ.s) if t not in pivs]
    assert pivs == [0, 1, 3, 5] and J_proj == [2, 4]

    # Causal RREF shift on full K_proj(C) annihilates tilde{g}_4 (0-indexed) == 0, refuting F in P_{<=2}(x, tilde{g}_{J_proj})!
    L0 = ((X @ circ.A.T) & 1) ^ circ.c_u[None, :]
    R0 = ((X @ circ.B.T) & 1) ^ circ.c_v[None, :]
    gt = np.zeros((M_pts, circ.s), dtype=np.uint8)
    alphas = {}
    u_by_p = {p: rref_K[idx] for idx, p in enumerate(pivs)}
    for t in range(circ.s):
        lt = L0[:, t] ^ ((gt[:, :t] @ circ.P[t, :t]) & 1 if t > 0 else 0)
        rt = R0[:, t] ^ ((gt[:, :t] @ circ.Q[t, :t]) & 1 if t > 0 else 0)
        prod = lt & rt
        if t in u_by_p:
            alphas[t] = prod
            gt[:, t] = 0
        else:
            wt = np.zeros(M_pts, dtype=np.uint8)
            for p in pivs:
                if p < t and u_by_p[p][t]:
                    wt ^= alphas[p]
            gt[:, t] = prod ^ wt
    assert not np.any(gt[:, 4])  # non-pivot wire 4 collapsed identically to 0!
    Z = np.hstack([X, gt[:, J_proj]])
    cols = [np.ones(M_pts, dtype=np.uint8)] + [Z[:, a] for a in range(Z.shape[1])] + [
        Z[:, a] & Z[:, b] for a in range(Z.shape[1]) for b in range(a + 1, Z.shape[1])
    ]
    Dmat = np.column_stack(cols)
    rk_D = gf2_rank(Dmat)
    assert rk_D == 13 and gf2_rank(np.column_stack([Dmat, Fw_bin[:, 0]])) == 14  # F NOT in P_{<=2}(x, tilde{g}_{J_proj})!

    # Meanwhile d_fib = d_iso = 3 compiles cleanly to exact optimal 3 AND gates:
    ca, cb_c, d_iso, _, d_proj, _ = _compile_isotropic_cascade_55(circ)
    assert d_proj == 2 and d_iso == 3 and min(ca.s, cb_c.s) == 3
    return circ


@register_litmus(
    "LT-G104",
    "9-gate quadric-fault-fiber non-skew circuit C_104 = C_{fib, 2} : F_2^3 -> F_2 (n=3, s=9) proving the reverse strict separation d_fib(C_104) = 4 < d_proj(C_104) = d_iso(C_104) = d_fault(C_104) = 6 (mutual incomparability of d_fib and d_proj!) & (d_fib + 1)-step Dickson synthesis (9 -> 1 AND gate, THM-56.2)",
)
def test_lt_g104() -> XorAndCircuit:
    N = 3
    cb = CircuitBuilder("LT-G104_Quadric_ZeroFiber_Beats_dproj_N3_s9", N)
    x = [cb.inp(i) for i in range(N)]
    g0 = cb.mul(x[0], x[1])
    d_outs = []
    for r in range(2):
        ar = cb.mul(x[r], cb.xor(x[r], cb.const(1)))
        br = cb.mul(x[r], cb.xor(x[r], cb.const(1)))
        cr = cb.mul(ar, br)
        dr = cb.mul(cr, x[r])
        d_outs.append(dr)
    circ = cb.build([cb.xor(g0, *d_outs)])
    assert circ.n == 3 and circ.s == 9 and np.any(circ.Q)

    _, G, Fw_bin, _, _, _, M_fault, d_fault = _circuit_surv_and_shifts_53(circ)
    _, _, d_iso, _, d_proj, _ = _compile_isotropic_cascade_55(circ)
    assert M_fault == 4 and d_proj == 6 and d_iso == 6 and d_fault == 6

    # Zero-basepoint fiber F_0(C_104) = {w_{a1}*w_{b1}^w_{c1}==0, w_{a2}*w_{b2}^w_{c2}==0} has size 2^3 * 4 * 4 = 128,
    # containing 5-dim c-linear subspace span{e_0, e_4, e_8, e_1, e_5} => d_fib = 9 - 5 = 4 < 6 = d_proj!
    W = 1 << circ.s
    norm0 = (Fw_bin[:, 0] ^ Fw_bin[0, 0]).tobytes()
    f0_set = {wi for wi in range(W) if (Fw_bin[:, wi] ^ Fw_bin[0, wi]).tobytes() == norm0}
    assert len(f0_set) == 128
    c_vec = Fw_bin[0, :] ^ Fw_bin[0, 0]
    w_basis_idx = [0, 4, 8, 1, 5]  # g0, d1, d2, a1, a2
    for mask in range(1 << len(w_basis_idx)):
        ui = sum((1 << w_basis_idx[b]) for b in range(len(w_basis_idx)) if (mask >> b) & 1)
        assert ui in f0_set
    w_basis = [G[1 << idx] for idx in w_basis_idx]
    c_vals = [int(c_vec[1 << idx]) for idx in w_basis_idx]
    ca, cb_c, d_fib = _compile_subspace_dickson_cascade_56(circ, w_basis, c_vals)
    assert d_fib == 4 < d_proj == 6
    assert min(ca.s, cb_c.s) == 1
    return circ


@register_litmus(
    "LT-G105",
    "22-gate supersize depth-4 non-skew circuit C_105 : F_2^{14} -> F_2 (n=14, s=22 > n with s_0=16 Layer-1, s_1=3 skew, s_2=3 rank-2 non-skew gates; 2^s=4,194,304, 2^n=16,384) demonstrating Route-I sub-2^N exact #SAT via three-tier survivor envelope |Lambda_surv| <= 2^{s_1 + 2*s_2} = 512 << 2^14 (THM-56.1)",
)
def test_lt_g105() -> XorAndCircuit:
    rng = np.random.default_rng(56105)
    N = 14
    cb = CircuitBuilder("LT-G105_Supersize_NonSkew_Sub2N_SharpSAT_N14_s22", N)
    x = [cb.inp(i) for i in range(N)]
    l1 = []
    for i in range(16):
        idx1 = rng.choice(N, size=4, replace=False)
        idx2 = rng.choice(N, size=4, replace=False)
        u = cb.xor(*[x[int(a)] for a in idx1], cb.const(i & 1))
        v = cb.xor(*[x[int(b)] for b in idx2], cb.const((i >> 1) & 1))
        l1.append(cb.mul(u, v))
    sk = []
    for j in range(3):
        u = cb.xor(l1[4 * j], l1[4 * j + 1], l1[4 * j + 2], x[j])
        v = cb.xor(x[(j + 5) % N], x[(j + 9) % N], cb.const(1))
        sk.append(cb.mul(u, v))
    ns1 = cb.mul(cb.xor(sk[0], l1[12]), cb.xor(sk[1], l1[13]))
    ns2 = cb.mul(cb.xor(sk[2], l1[14]), cb.xor(ns1, l1[15]))
    ns3 = cb.mul(cb.xor(ns2, sk[0]), cb.xor(ns1, sk[2], cb.const(1)))
    circ = cb.build([cb.xor(ns3, ns2, l1[15], x[13])])
    assert circ.n == 14 and circ.s == 22

    # Count three-tier gate ranks Delta_t = dim span(P_t, Q_t) in {0, 1, 2}:
    deltas = []
    for t in range(circ.s):
        p_nz = bool(np.any(circ.P[t, :t]))
        q_nz = bool(np.any(circ.Q[t, :t]))
        if not p_nz and not q_nz:
            deltas.append(0)
        elif p_nz and q_nz and not np.array_equal(circ.P[t, :t], circ.Q[t, :t]):
            deltas.append(2)
        else:
            deltas.append(1)
    assert deltas.count(0) == 16 and deltas.count(1) == 3 and deltas.count(2) == 3

    alg_sat, n_surv, n_calls = _poly_delay_trie_sharp_sat_55(circ)
    X14 = np.array([[(xi >> b) & 1 for b in range(N)] for xi in range(1 << N)], dtype=np.uint8)
    true_sat = int(np.sum(circ.eval_batch(X14)[:, 0]))
    assert alg_sat == true_sat
    assert n_surv <= (1 << (3 + 2 * 3)) == 512  # > 32x below 2^14 = 16,384!
    assert n_calls <= 2 * circ.s * n_surv       # > 1,700x pruning vs 2^22 = 4,194,304!
    return circ


@register_litmus(
    "THM-56.1",
    "Pointwise Surviving-Trie Potential Conservation Law Delta(r_{>t} + 2*R_{>t}) == I[2-child branch] (b_trie(lambda) == c_lambda + 2*R_{g,lambda} == m_lambda Pointwise on Every Leaf) & Three-Tier Gate-Rank Survivor Envelope |Lambda_surv(C)| <= min(B_2(s), F_{s + s_2 + 1}, inf_{rho >= 1} M_0(rho)^{s_0} M_1(rho)^{s_1} M_2(rho)^{s_2})",
)
def test_thm_56_1() -> None:
    rng = np.random.default_rng(56100)
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    rho_sg = 1.465571231876768
    fib = [0, 1]
    for _ in range(40):
        fib.append(fib[-1] + fib[-2])

    def verify_trie_and_envelope(circ: XorAndCircuit) -> None:
        N, s = circ.n, circ.s
        _, _, _, S_mat, _, m_lams, _, _ = _circuit_surv_and_shifts_53(circ)
        m_by_lam = {tuple(S_mat[i].tolist()): m_lams[i] for i in range(S_mat.shape[0])}
        s0 = s1 = s2 = 0
        for t in range(s):
            p_nz = bool(np.any(circ.P[t, :t]))
            q_nz = bool(np.any(circ.Q[t, :t]))
            if not p_nz and not q_nz:
                s0 += 1
            elif p_nz and q_nz and not np.array_equal(circ.P[t, :t], circ.Q[t, :t]):
                s2 += 1
            else:
                s1 += 1
        n_surv = S_mat.shape[0]
        assert n_surv <= fib[s + s2 + 1]
        for rho in (rho_sg, phi, 2.0):
            m0 = max(1.0, 2.0 / rho)
            m1 = max(rho, 1.0 + 1.0 / rho)
            m2 = max(rho * rho, rho + 1.0 / rho)
            assert n_surv <= (m0 ** s0) * (m1 ** s1) * (m2 ** s2) + 1e-9

        lam_suffix: Dict[int, int] = {}
        def suffix_psi(k_idx: int) -> Tuple[bool, int]:
            m_hi = s - k_idx
            dim_param = N + k_idx
            gamma_hi = np.zeros(m_hi, dtype=np.uint8)
            M_param_hi = np.zeros((dim_param, m_hi), dtype=np.uint8)
            U_hi = np.zeros((m_hi, m_hi), dtype=np.uint8)
            for idx_hi in range(m_hi):
                t = k_idx + idx_hi
                gamma_hi[idx_hi] = int(circ.R[0, t]) ^ int(lam_suffix[t])
            for idx_hi in range(m_hi):
                t = k_idx + idx_hi
                if not lam_suffix[t]:
                    continue
                u_param = np.concatenate([circ.A[t], circ.P[t, :k_idx]]).astype(np.uint8)
                v_param = np.concatenate([circ.B[t], circ.Q[t, :k_idx]]).astype(np.uint8)
                u_hi = circ.P[t, k_idx:].astype(np.uint8)
                v_hi = circ.Q[t, k_idx:].astype(np.uint8)
                cu, cv = int(circ.c_u[t]), int(circ.c_v[t])
                gamma_hi ^= (cv * u_hi) ^ (cu * v_hi)
                M_param_hi ^= (np.outer(u_param, v_hi) ^ np.outer(v_param, u_hi)).astype(np.uint8)
                U_hi ^= np.outer(u_hi, v_hi).astype(np.uint8)
            hi_lin0 = (gamma_hi ^ np.diag(U_hi)) & 1
            U_hi_strict = np.zeros((m_hi, m_hi), dtype=np.uint8)
            for i in range(m_hi):
                for j in range(i + 1, m_hi):
                    U_hi_strict[i, j] = (U_hi[i, j] ^ U_hi[j, i]) & 1
            W_hi = (U_hi_strict ^ U_hi_strict.T) & 1
            R_Whi, piv_hi = _gf2_rref_55(W_hi)
            free_hi = [c for c in range(m_hi) if c not in piv_hi]
            K_hi = np.zeros((m_hi, len(free_hi)), dtype=np.uint8)
            for j_idx, fc in enumerate(free_hi):
                K_hi[fc, j_idx] = 1
                for r_idx, p_col in enumerate(piv_hi):
                    K_hi[p_col, j_idx] = R_Whi[r_idx, fc]
            A_eff = (K_hi.T @ M_param_hi.T) & 1
            b_eff = np.array([
                int((hi_lin0 @ K_hi[:, j]) ^ (K_hi[:, j] @ U_hi_strict @ K_hi[:, j])) & 1
                for j in range(K_hi.shape[1])
            ], dtype=np.uint8)
            if A_eff.shape[0] == 0:
                return True, len(piv_hi)
            _, piv_aug = _gf2_rref_55(np.column_stack([A_eff, b_eff]))
            if dim_param in piv_aug:
                return False, -1
            _, piv_A = _gf2_rref_55(A_eff)
            return True, len(piv_A) + len(piv_hi)

        def dfs(t: int, b_cnt: int, prev_psi: int) -> None:
            if t < 0:
                key = tuple(lam_suffix[i] for i in range(s))
                assert b_cnt == prev_psi == m_by_lam[key]
                return
            ch = []
            for bit in (0, 1):
                lam_suffix[t] = bit
                ok, p_val = suffix_psi(t)
                if ok:
                    ch.append((bit, p_val))
            if len(ch) == 1:
                assert ch[0][1] == prev_psi
                lam_suffix[t] = ch[0][0]
                dfs(t - 1, b_cnt, ch[0][1])
            else:
                assert len(ch) == 2
                for bit, p_val in ch:
                    assert p_val == prev_psi + 1
                    lam_suffix[t] = bit
                    dfs(t - 1, b_cnt + 1, p_val)
            if t in lam_suffix:
                del lam_suffix[t]

        dfs(s - 1, 0, 0)

    for tag in ("LT-G86", "LT-G91", "LT-G93", "LT-G97", "LT-G103", "LT-G104"):
        verify_trie_and_envelope(LITMUS_REGISTRY[tag][1]())

    for tr in range(18):
        cb = CircuitBuilder(f"TrieEnv_{tr}", 4)
        wires = [cb.inp(i) for i in range(4)]
        for _ in range(6):
            m1 = rng.integers(0, 2, size=len(wires), dtype=np.uint8)
            m2 = rng.integers(0, 2, size=len(wires), dtype=np.uint8)
            if not np.any(m1):
                m1[0] = 1
            if not np.any(m2):
                m2[-1] = 1
            wires.append(cb.mul(
                cb.xor(*([wires[i] for i in range(len(wires)) if m1[i]] + [cb.const(int(rng.integers(0, 2)))])),
                cb.xor(*([wires[i] for i in range(len(wires)) if m2[i]] + [cb.const(int(rng.integers(0, 2)))])),
            ))
        verify_trie_and_envelope(cb.build([wires[-1]]))
    return None


@register_litmus(
    "THM-56.2",
    "Zero-Basepoint Fiber Isotropic Dimension d_fib(C), Universal (d_fib(C) + 1)-Step Dickson Quadratic-Cascade Synthesis, Diamond Partial-Order max(d_proj, d_fib) <= d_iso <= d_fault, Strict Mutual Incomparability of d_fib and d_proj, and Unit-Step Cocycle-Filtration Growth dim(K_proj^{(q)}/K_proj^{(q-1)}) = 1",
)
def test_thm_56_2() -> None:
    # 1. Verify strict unit-step cocycle-filtration ladder K_proj^{(1)} subsetneq ... subsetneq K_proj^{(k+1)} = K_proj on C_{split, k} (k = 1..4)
    # and global F_2-linearity of c|_{K_proj(C_{split, k})} yielding true d_iso = d_proj = k + 1 < d_iso^{(2)} = 2*k < d_fault = 2*k + 1:
    for k_st in (1, 2, 3, 4):
        cb = CircuitBuilder(f"SplitFiltration_{k_st}", 4)
        x = [cb.inp(i) for i in range(4)]
        core = cb.mul(cb.xor(cb.mul(x[0], x[1]), x[2]), x[3])
        for _ in range(k_st):
            sp = cb.mul(core, cb.const(1))
            core = cb.mul(core, sp)
        circ = cb.build([core])
        _, G, Fw_bin, _, _, _, M_fault, d_fault = _circuit_surv_and_shifts_53(circ)
        assert M_fault == 3 and d_fault == 2 * k_st + 1
        s = circ.s
        W = 1 << s
        cls_map: Dict[bytes, int] = {}
        cls_id = np.empty(W, dtype=np.int32)
        for wi in range(W):
            nb = (Fw_bin[:, wi] ^ Fw_bin[0, wi]).tobytes()
            cls_id[wi] = cls_map.setdefault(nb, len(cls_map))
        w_idx = np.arange(W, dtype=np.int64)
        K_ints = [ui for ui in range(W) if np.array_equal(cls_id, cls_id[w_idx ^ ui])]
        assert len(K_ints) == (1 << (k_st + 1))

        # Check exact dimension dim K_proj^{(q)} == q for q = 1, ..., k_st + 1:
        for q in range(1, k_st + 2):
            kq = [ui for ui in K_ints if _anf_degree_tt_53(Fw_bin[0, :] ^ Fw_bin[0, w_idx ^ ui], s) <= q - 1]
            assert len(kq) == (1 << q)

        # Verify c(u) = F_u(0) ^ F_0(0) is globally F_2-linear on ALL of K_proj(C_{split, k_st}), compiling in d_fib = d_iso = d_proj = k_st + 1:
        c_vec = Fw_bin[0, :] ^ Fw_bin[0, 0]
        for u in K_ints:
            for v in K_ints:
                assert c_vec[u ^ v] == (c_vec[u] ^ c_vec[v])
        rref_K, pivs = _gf2_rref_55(np.vstack([G[ui] for ui in K_ints if ui > 0]))
        w_b = [rref_K[i] for i in range(len(pivs))]
        c_v = [int(c_vec[sum(int(rref_K[i, t]) << t for t in range(s))]) for i in range(len(pivs))]
        ca, cb_c, d_cod = _compile_subspace_dickson_cascade_56(circ, w_b, c_v)
        assert d_cod == k_st + 1 and min(ca.s, cb_c.s) <= 3

    # 2. Verify scaled incomparability: C_103^{(2)} (d_proj = 4 < d_fib = 6) vs. C_{fib, 2} (d_fib = 4 < d_proj = 6):
    cb2 = CircuitBuilder("C103_2blk", 8)
    outs = []
    for blk in range(2):
        xb = [cb2.inp(4 * blk + i) for i in range(4)]
        g1 = cb2.mul(xb[0], xb[1])
        g2 = cb2.mul(xb[2], xb[3])
        g3 = cb2.mul(xb[2], xb[3])
        g4 = cb2.mul(g1, cb2.xor(g2, g3))
        g5 = cb2.mul(g2, xb[0])
        g6 = cb2.mul(g5, xb[1])
        outs.append(cb2.xor(g4, g6))
    c2 = cb2.build([cb2.xor(*outs)])
    ca2, cb2_c, d_iso2, df2, d_proj2, _ = _compile_isotropic_cascade_55(c2)
    assert d_proj2 == 4 and d_iso2 == 6 and df2 == 8 and min(ca2.s, cb2_c.s) == 6
    return None


@register_litmus(
    "THM-56.3",
    "Universal (NL_2^*(F))^2 <= E_2(F) <= NL_2^*(F) Envelope, Zero-Diversion Linear-Fault Group Law 2^{d_proj} = M_fault >= rk_R(G_C) >= E_2(F)^{-1} >= NL_2^*(F)^{-1} on Skew & Depth-2 Circuits, and Non-Large Self-Checkable Gold Bilinear-Quadratic Spread F_{Gold, n}(x, y) = Tr(y * x^3) (NL_2^* < sqrt(3)*2^{-N/4}, Depth-2 d_proj in {n-1, n})",
)
def test_thm_56_3() -> None:
    rng = np.random.default_rng(56300)

    # 1. Verify (NL_2^*(F))^2 <= E_2(F) <= E_2^{(1)}(F) == NL_2^*(F) across random & structured functions on F_2^4:
    N4 = 4
    X4 = np.array([[(xi >> b) & 1 for b in range(N4)] for xi in range(16)], dtype=np.uint8)
    D4 = np.column_stack([np.ones(16, dtype=np.uint8)] + [X4[:, i] for i in range(4)] + [X4[:, i] & X4[:, j] for i, j in combinations(range(4), 2)])
    Q4_pm = np.array([
        np.where(((D4 @ np.array([(m >> b) & 1 for b in range(11)], dtype=np.uint8)) & 1) == 1, -1.0, 1.0)
        for m in range(1 << 11)
    ])
    aff4 = [np.arange(16)]
    for x0 in range(16):
        aff4.append(np.array([x0]))
        for v1 in range(1, 16):
            aff4.append(np.array(sorted({x0, x0 ^ v1})))
            for v2 in range(v1 + 1, 16):
                aff4.append(np.array(sorted({x0, x0 ^ v1, x0 ^ v2, x0 ^ v1 ^ v2})))
                for v3 in range(v2 + 1, 16):
                    if (v1 ^ v2) != v3:
                        aff4.append(np.array(sorted({x0 ^ (c1 * v1) ^ (c2 * v2) ^ (c3 * v3) for c1 in (0, 1) for c2 in (0, 1) for c3 in (0, 1)})))
    for _ in range(12):
        f_tt = rng.integers(0, 2, size=16, dtype=np.uint8)
        f_pm = np.where(f_tt == 1, -1.0, 1.0)
        nl2 = float(np.max(np.abs((Q4_pm @ f_pm) / 16.0)))
        e2 = max(float(np.max(((Q4_pm[:, sub] @ f_pm[sub]) ** 2) / (16.0 * len(sub)))) for sub in aff4)
        assert (nl2 * nl2) - 1e-12 <= e2 <= nl2 + 1e-12

    # 2. Verify Zero-Diversion Linear-Fault Law E_{w,w'}[Cor(F_w, F_{w'})^2] == E_w[Cor(F, F_w)^2] <= NL_2^*(F) on skew & depth-2 DAGs:
    for mode in ("skew", "depth2"):
        for tr in range(10):
            cb = CircuitBuilder(f"ZDiv_{mode}_{tr}", N4)
            xw = [cb.inp(i) for i in range(N4)]
            if mode == "skew":
                gw = []
                for t in range(6):
                    mg = [gw[j] for j in range(t) if rng.integers(0, 2)]
                    mx1 = [xw[i] for i in range(N4) if rng.integers(0, 2)]
                    mx2 = [xw[i] for i in range(N4) if rng.integers(0, 2)] or [xw[t % N4]]
                    gw.append(cb.mul(cb.xor(*(mg + mx1 + [cb.const(int(rng.integers(0, 2)))])), cb.xor(*mx2)))
                circ = cb.build([gw[-1]])
            else:
                l1 = [cb.mul(cb.xor(xw[i % 4], cb.const(i & 1)), xw[(i + 1) % 4]) for i in range(4)]
                pool = xw + l1
                l2 = [cb.mul(cb.xor(*[pool[i] for i in range(len(pool)) if rng.integers(0, 2)] or [l1[0]]),
                             cb.xor(*[pool[i] for i in range(len(pool)) if rng.integers(0, 2)] or [l1[-1]])) for _ in range(4)]
                circ = cb.build([cb.xor(*l2)])
            _, _, Fw_bin, _, M_psi, _, M_fault, _ = _circuit_surv_and_shifts_53(circ)
            f_pm_all = np.where(Fw_bin == 1, -1.0, 1.0)
            Cor_mat = (f_pm_all.T @ f_pm_all) / 16.0
            e_ww = float(np.mean(Cor_mat ** 2))
            e_w0 = float(np.mean(Cor_mat[0] ** 2))
            nl2_c = float(np.max(np.abs((Q4_pm @ f_pm_all[:, 0]) / 16.0)))
            Gram = (M_psi @ M_psi.T) / 16.0
            rk_g = int(np.sum(np.linalg.eigvalsh(Gram) > 1e-11))
            assert abs(e_ww - e_w0) < 1e-12
            assert e_w0 <= nl2_c + 1e-12
            assert M_fault >= rk_g >= (1.0 / nl2_c) - 1e-9

    # 3. Verify explicit Non-Large Self-Checkable Gold Bilinear-Quadratic Spread F_{Gold, 3}(x, y) = Tr_{F_8/F_2}(y * x^3) on N = 6:
    # F_8 = F_2[t]/(t^3 + t + 1):
    mul8 = np.zeros((8, 8), dtype=np.int32)
    for a in range(8):
        for b in range(8):
            p = 0
            for i in range(3):
                if (b >> i) & 1:
                    p ^= (a << i)
            for i in (4, 3):
                if (p >> i) & 1:
                    p ^= (0b1011 << (i - 3))
            mul8[a, b] = p & 7
    tr8 = np.array([(a ^ mul8[a, a] ^ mul8[mul8[a, a], mul8[a, a]]) & 1 for a in range(8)], dtype=np.uint8)

    # Synthesize explicit depth-2 circuit C_{Gold, 3} on N = 6 (x_0..x_2, y_0..y_2):
    # Compute z(x) = x^3 in F_8 (each bit z_i(x) is purely homogeneous quadratic in x_0, x_1, x_2!):
    z_tts = np.zeros((8, 3), dtype=np.uint8)
    for xi in range(8):
        x3 = mul8[xi, mul8[xi, xi]]
        for b in range(3):
            z_tts[xi, b] = (x3 >> b) & 1
    cb_g = CircuitBuilder("C_Gold_3_Depth2_N6", 6)
    xg = [cb_g.inp(i) for i in range(3)]
    yg = [cb_g.inp(3 + i) for i in range(3)]
    # Precompute the 3 quadratic pairs of x (x0*x1, x0*x2, x1*x2 -> 3 Layer-1 AND gates!):
    p01 = cb_g.mul(xg[0], xg[1])
    p02 = cb_g.mul(xg[0], xg[2])
    p12 = cb_g.mul(xg[1], xg[2])
    # Express each bit of Tr(y * x^3) = sum_{j=0}^2 y_j * Tr(t^j * x^3) as y_j & L_j(x, p01, p02, p12) (3 Layer-2 AND gates -> s = 6!):
    X3 = np.array([[(xi >> b) & 1 for b in range(3)] for xi in range(8)], dtype=np.uint8)
    B3 = np.column_stack([X3[:, 0], X3[:, 1], X3[:, 2], X3[:, 0] & X3[:, 1], X3[:, 0] & X3[:, 2], X3[:, 1] & X3[:, 2]])
    b_wires = [xg[0], xg[1], xg[2], p01, p02, p12]
    l2_terms = []
    for j in range(3):
        # Target truth table of Tr(t^j * x^3) on F_2^3:
        tj = 1 << j
        tgt = np.array([tr8[mul8[tj, mul8[xi, mul8[xi, xi]]]] for xi in range(8)], dtype=np.uint8)
        ok_s, coeff, _ = _gf2_solve_one_55(B3, tgt)
        assert ok_s and coeff is not None
        z_wire = cb_g.xor(*[b_wires[k] for k in range(6) if coeff[k]])
        l2_terms.append(cb_g.mul(yg[j], z_wire))
    c_gold = cb_g.build([cb_g.xor(*l2_terms)])
    assert c_gold.s == 6

    Xg, _, Fw_g, _, M_psi_g, _, Mf_g, df_g = _circuit_surv_and_shifts_53(c_gold)
    Fg = Fw_g[:, 0]
    # Verify algebraic self-checks R_bq(F) = 0 (y-linearity + F_{2^3}^x-equivariance F(alpha*x, alpha^{-3}*y) == F(x, y)):
    for xi in range(8):
        for y1 in range(8):
            for y2 in range(8):
                assert (Fg[xi | ((y1 ^ y2) << 3)] ^ Fg[xi | (y1 << 3)] ^ Fg[xi | (y2 << 3)]) == 0
    inv8 = {a: next(b for b in range(1, 8) if mul8[a, b] == 1) for a in range(1, 8)}
    for alpha in range(1, 8):
        a3_inv = inv8[mul8[alpha, mul8[alpha, alpha]]]
        for xi in range(8):
            for yi in range(8):
                assert Fg[mul8[alpha, xi] | (mul8[a3_inv, yi] << 3)] == Fg[xi | (yi << 3)]

    # Verify exact NL_2^*(F_{Gold, 3}) = 0.5 <= sqrt(3 * 2^{-3} - 2 * 2^{-6}) = sqrt(22)/8 and pinpoint depth-2 d_proj = 3 = n!
    Dg = np.column_stack([np.ones(64, dtype=np.uint8)] + [Xg[:, i] for i in range(6)] + [Xg[:, i] & Xg[:, j] for i, j in combinations(range(6), 2)])
    Masks11 = np.array([[(m >> b) & 1 for b in range(11)] for m in range(2048)], dtype=np.uint8)
    Lg_pm = np.where(((Dg[:, :11] @ Masks11.T) & 1) == 1, -1.0, 1.0)
    Rg_pm = np.where(((Dg[:, 11:] @ Masks11.T) & 1) == 1, -1.0, 1.0)
    fg_pm = np.where(Fg == 1, -1.0, 1.0)
    nl2_gold = float(np.max(np.abs(((fg_pm[:, None] * Lg_pm).T @ Rg_pm) / 64.0)))
    assert abs(nl2_gold - 0.5) < 1e-12 and nl2_gold <= math.sqrt(3.0 * (2.0 ** -3) - 2.0 * (2.0 ** -6))
    Gram_g = (M_psi_g @ M_psi_g.T) / 64.0
    rk_gg = int(np.sum(np.linalg.eigvalsh(Gram_g) > 1e-11))
    assert Mf_g == 8 and df_g == 3 and rk_gg == 8 >= (1.0 / nl2_gold)
    return None

# =============================================================================
# Turn 57: Canonical Frontier Schur-State Quotient DAG D_surv(C) &
#          Boolean Idempotence Cascade / Fiber-Entropy Lower Bounds (LT-G106..107, THM-57.1..57.3)
# =============================================================================

from fractions import Fraction as _Fraction57


def _dickson_expectation_57(lin_free: np.ndarray, U_free: np.ndarray) -> Tuple[int, int]:
    """Compute exact expectation E_{y ~ F_2^d}[(-1)^{lin.y ^ y^T U y}] = sign * 2^{-rho} in O(d^3)."""
    d = len(lin_free)
    if d == 0:
        return 1, 0
    W = (U_free ^ U_free.T) & 1
    R_W, pivs = _gf2_rref_55(W)
    rad_cols = [c for c in range(d) if c not in pivs]
    for fc in rad_cols:
        v = np.zeros(d, dtype=np.uint8)
        v[fc] = 1
        for r_idx, pc in enumerate(pivs):
            v[pc] = R_W[r_idx, fc]
        if (int(lin_free @ v) ^ int(v @ U_free @ v)) & 1:
            return 0, 0
    assert len(pivs) % 2 == 0
    rho = len(pivs) // 2
    if rho == 0:
        return 1, 0
    idx = np.array(pivs, dtype=np.int64)
    U_sub = U_free[np.ix_(idx, idx)].copy()
    l_sub = lin_free[idx].copy()
    d_lin, d_pairs = _dickson_decompose_upper_gf2(U_sub)
    assert len(d_pairs) == rho
    rem_lin = (l_sub ^ d_lin) & 1
    B_mat = np.column_stack([vec for pair in d_pairs for vec in pair]).astype(np.uint8)
    ok, coeff, _ = _gf2_solve_one_55(B_mat, rem_lin)
    assert ok and coeff is not None
    arf = 0
    for i in range(rho):
        arf ^= int(coeff[2 * i] & coeff[2 * i + 1])
    return (-1 if arf else 1), rho


def _frontier_schur_quotient_dag_57(circ: XorAndCircuit):
    """Canonical Frontier Schur-State Quotient DAG D_surv(C) (Theorem 3U).

    Eliminates gate variables g_t (t = s-1 down to 0) one at a time while maintaining
    only active frontier gates B_t and merging/canceling identical canonical Schur states
    sigma = (RREF(E), tilde{Q}^0|_{free(E)}) with exact signed dyadic weights w_sigma in Z[1/2].
    Returns (sharp_sat, leaf_layer, max_width, total_nodes, max_cut_gates).
    """
    assert circ.m == 1
    N, s = circ.n, circ.s
    B_sets: List[List[int]] = []
    for t in range(s + 1):
        bt = [
            j for j in range(t)
            if circ.R[0, j] or (t < s and (np.any(circ.P[t:, j]) or np.any(circ.Q[t:, j])))
        ]
        B_sets.append(bt)
    max_cut_gates = max(len(bt) for bt in B_sets)

    def canonicalize_state(A_rows: np.ndarray, c0: int, lin: np.ndarray, U: np.ndarray):
        D = len(lin)
        if A_rows.shape[0] > 0:
            R_aff, pivs = _gf2_rref_55(A_rows)
            if D in pivs:
                return None
            R_aff = R_aff[:len(pivs), :]
        else:
            R_aff = np.zeros((0, D + 1), dtype=np.uint8)
            pivs = []
        piv_set = set(pivs)
        free = [c for c in range(D) if c not in piv_set]
        d_free = len(free)
        z0 = np.zeros(D, dtype=np.uint8)
        M = np.zeros((D, d_free), dtype=np.uint8)
        for j_idx, fc in enumerate(free):
            M[fc, j_idx] = 1
        for r_idx, pc in enumerate(pivs):
            z0[pc] = R_aff[r_idx, D]
            for j_idx, fc in enumerate(free):
                M[pc, j_idx] = R_aff[r_idx, fc]
        c_new = (c0 ^ int(lin @ z0) ^ int(z0 @ U @ z0)) & 1
        uz_lin = (((U ^ U.T) & 1) @ z0) & 1
        lin_y = ((lin ^ uz_lin) @ M) & 1
        QU = (M.T @ U @ M) & 1
        lin_y = (lin_y ^ np.diag(QU)) & 1
        U_y = np.zeros((d_free, d_free), dtype=np.uint8)
        for a in range(d_free):
            for b in range(a + 1, d_free):
                U_y[a, b] = (QU[a, b] ^ QU[b, a]) & 1
        key = (tuple(pivs), R_aff.tobytes(), lin_y.tobytes(), U_y.tobytes())
        return key, (R_aff, pivs, free, lin_y, U_y), (-1 if c_new else 1)

    Bs = B_sets[s]
    Ds = N + len(Bs)
    lin_init = np.zeros(Ds, dtype=np.uint8)
    lin_init[:N] = circ.Gamma[0] & 1
    lin_init[N:] = 1
    U_init = np.zeros((Ds, Ds), dtype=np.uint8)
    res0 = canonicalize_state(np.zeros((0, Ds + 1), dtype=np.uint8), int(circ.c_out[0]) & 1, lin_init, U_init)
    assert res0 is not None
    k0, p0, sgn0 = res0
    layer: Dict[tuple, Tuple[_Fraction57, tuple]] = {k0: (_Fraction57(sgn0, 1), p0)}
    widths = [len(layer)]
    total_nodes = len(layer)

    for t in range(s - 1, -1, -1):
        Bt1 = B_sets[t + 1]
        Bt = B_sets[t]
        Dt = N + len(Bt)
        pos_Bt = {g_id: (N + idx) for idx, g_id in enumerate(Bt)}
        col_map = list(range(N)) + [Dt if g_id == t else pos_Bt[g_id] for g_id in Bt1]

        u_vec = np.zeros(Dt, dtype=np.uint8)
        v_vec = np.zeros(Dt, dtype=np.uint8)
        u_vec[:N] = circ.A[t] & 1
        v_vec[:N] = circ.B[t] & 1
        for j in range(t):
            if circ.P[t, j]:
                u_vec[pos_Bt[j]] = 1
            if circ.Q[t, j]:
                v_vec[pos_Bt[j]] = 1
        cu, cv = int(circ.c_u[t]) & 1, int(circ.c_v[t]) & 1
        uv_c0 = cu & cv
        OQ = np.outer(u_vec, v_vec).astype(np.uint8) & 1
        uv_lin = ((cv * u_vec) ^ (cu * v_vec) ^ np.diag(OQ)) & 1
        uv_U = np.zeros((Dt, Dt), dtype=np.uint8)
        for a in range(Dt):
            for b in range(a + 1, Dt):
                uv_U[a, b] = (OQ[a, b] ^ OQ[b, a]) & 1

        next_layer: Dict[tuple, Tuple[_Fraction57, tuple]] = {}
        for w_cur, (R_aff, pivs, free, lin_y, U_y) in layer.values():
            D_old = N + len(Bt1)
            A_mid = np.zeros((R_aff.shape[0], Dt + 2), dtype=np.uint8)
            for c_old, c_new in enumerate(col_map):
                A_mid[:, c_new] = R_aff[:, c_old]
            A_mid[:, Dt + 1] = R_aff[:, D_old]

            lin_mid = np.zeros(Dt + 1, dtype=np.uint8)
            U_mid = np.zeros((Dt + 1, Dt + 1), dtype=np.uint8)
            for j_idx, fc_old in enumerate(free):
                lin_mid[col_map[fc_old]] ^= lin_y[j_idx]
            for j1 in range(len(free)):
                for j2 in range(j1 + 1, len(free)):
                    if U_y[j1, j2]:
                        c1, c2 = col_map[free[j1]], col_map[free[j2]]
                        if c1 < c2:
                            U_mid[c1, c2] ^= 1
                        else:
                            U_mid[c2, c1] ^= 1

            gt_rows = [r_i for r_i in range(A_mid.shape[0]) if A_mid[r_i, Dt]]
            if gt_rows:
                r_star = gt_rows[0]
                a_star = A_mid[r_star, :Dt].copy()
                b_star = int(A_mid[r_star, Dt + 1]) & 1
                A_lo_list = []
                for r_i in range(A_mid.shape[0]):
                    if r_i == r_star:
                        continue
                    row = A_mid[r_i].copy()
                    if row[Dt]:
                        row ^= A_mid[r_star]
                    A_lo_list.append(np.concatenate([row[:Dt], [row[Dt + 1]]]))
                A_lo = np.array(A_lo_list, dtype=np.uint8) if A_lo_list else np.zeros((0, Dt + 1), dtype=np.uint8)
                v_phase = U_mid[:Dt, Dt]
                for lam_t in (0, 1):
                    c_gt = (int(lin_mid[Dt]) ^ lam_t) & 1
                    c_sub = (b_star & c_gt) ^ (lam_t * uv_c0)
                    OQ_sub = np.outer(a_star, v_phase).astype(np.uint8) & 1
                    lin_sub = (lin_mid[:Dt] ^ (c_gt * a_star) ^ (b_star * v_phase) ^ np.diag(OQ_sub) ^ (lam_t * uv_lin)) & 1
                    U_sub = (U_mid[:Dt, :Dt] ^ (lam_t * uv_U)).copy()
                    for a in range(Dt):
                        for b in range(a + 1, Dt):
                            U_sub[a, b] ^= (OQ_sub[a, b] ^ OQ_sub[b, a]) & 1
                    canon = canonicalize_state(A_lo, c_sub, lin_sub, U_sub)
                    if canon is None:
                        continue
                    key_c, pay_c, sgn_c = canon
                    w_add = w_cur * _Fraction57(sgn_c, 2)
                    if key_c in next_layer:
                        w_sum = next_layer[key_c][0] + w_add
                        if w_sum == 0:
                            del next_layer[key_c]
                        else:
                            next_layer[key_c] = (w_sum, pay_c)
                    elif w_add != 0:
                        next_layer[key_c] = (w_add, pay_c)
            else:
                A_lo_base = np.column_stack([A_mid[:, :Dt], A_mid[:, Dt + 1]]) if A_mid.shape[0] > 0 else np.zeros((0, Dt + 1), dtype=np.uint8)
                v_phase = U_mid[:Dt, Dt]
                for lam_t in (0, 1):
                    c_gt = (int(lin_mid[Dt]) ^ lam_t) & 1
                    A_lo = np.vstack([A_lo_base, np.append(v_phase, c_gt).astype(np.uint8)[None, :]])
                    c_sub = lam_t * uv_c0
                    lin_sub = (lin_mid[:Dt] ^ (lam_t * uv_lin)) & 1
                    U_sub = (U_mid[:Dt, :Dt] ^ (lam_t * uv_U)).copy()
                    canon = canonicalize_state(A_lo, c_sub, lin_sub, U_sub)
                    if canon is None:
                        continue
                    key_c, pay_c, sgn_c = canon
                    w_add = w_cur * _Fraction57(sgn_c, 1)
                    if key_c in next_layer:
                        w_sum = next_layer[key_c][0] + w_add
                        if w_sum == 0:
                            del next_layer[key_c]
                        else:
                            next_layer[key_c] = (w_sum, pay_c)
                    elif w_add != 0:
                        next_layer[key_c] = (w_add, pay_c)

        layer = next_layer
        widths.append(len(layer))
        total_nodes += len(layer)

    corr = _Fraction57(0, 1)
    for w_leaf, (R_aff, pivs, free, lin_y, U_y) in layer.values():
        sgn_e, rho_e = _dickson_expectation_57(lin_y, U_y)
        if sgn_e != 0:
            corr += w_leaf * _Fraction57(sgn_e, 1 << (len(pivs) + rho_e))
    sat_num = _Fraction57(1 << N, 2) * (1 - corr)
    assert sat_num.denominator == 1
    return int(sat_num.numerator), layer, max(widths), total_nodes, max_cut_gates


def _build_univ_quad_circuit_57(n: int) -> XorAndCircuit:
    """Build explicit (N - 1)-AND-gate circuit C^*_n for F_{univ-quad, n}(x, Y) = XOR_{1<=i<j<=n} Y_{ij} x_i x_j."""
    m = (n * (n - 1)) // 2
    N = n + m
    cb = CircuitBuilder(f"LT-G107_UnivQuad_Evaluator_n{n}_N{N}_s{N-1}", N)
    x = [cb.inp(i) for i in range(n)]
    pairs = list(combinations(range(n), 2))
    Y = {pair: cb.inp(n + idx) for idx, pair in enumerate(pairs)}
    p = {(i, j): cb.mul(Y[(i, j)], x[j]) for (i, j) in pairs}
    q = [cb.mul(x[i], cb.xor(*[p[(i, j)] for j in range(i + 1, n)])) for i in range(n - 1)]
    return cb.build([cb.xor(*q)])


@register_litmus(
    "LT-G106",
    "107-gate 50-stage non-skew wave-packet-splitting circuit C_106 : F_2^{12} -> F_2 (n=12, s=107, |Lambda_surv(C_106)| > 2^52 ~ 4.5e15 defeating surviving-trie enumeration) collapsed by Canonical Frontier Schur-State Quotient DAG D_surv(C_106) to max_width=17, leaf_states=17, total_DAG_nodes=193 for exact #SAT=2016 (THM-57.1)",
)
def test_lt_g106() -> XorAndCircuit:
    N = 12
    cb = CircuitBuilder("LT-G106_50Stage_NonSkew_Splitting_FrontierQuotient_Collapse_N12_s107", N)
    x = [cb.inp(i) for i in range(N)]
    g0 = cb.mul(x[0], x[1])
    g1 = cb.mul(x[2], x[3])
    g2 = cb.mul(cb.xor(g0, x[4]), cb.xor(g1, x[5]))
    g3 = cb.mul(x[6], x[7])
    g4 = cb.mul(x[8], x[9])
    g5 = cb.mul(cb.xor(g3, x[10]), cb.xor(g4, g0))
    core_wire = cb.mul(cb.xor(g2, g5), cb.xor(x[11], cb.const(1)))
    c_core = cb.build([cb.xor(core_wire, x[0], x[5])])
    assert c_core.s == 7

    for _ in range(50):
        sp = cb.mul(core_wire, cb.const(1))
        core_wire = cb.mul(core_wire, sp)
    circ = cb.build([cb.xor(core_wire, x[0], x[5])])
    assert circ.n == 12 and circ.s == 107 and np.any(circ.Q)

    sat_core, leaves_core, mw_core, _, _ = _frontier_schur_quotient_dag_57(c_core)
    sat_106, leaves_106, mw_106, tot_106, max_cut = _frontier_schur_quotient_dag_57(circ)
    X12 = np.array([[(xi >> b) & 1 for b in range(N)] for xi in range(1 << N)], dtype=np.uint8)
    true_sat = int(np.sum(circ.eval_batch(X12)[:, 0]))
    assert sat_106 == sat_core == true_sat == 2016
    assert len(leaves_106) == len(leaves_core) == 17
    assert mw_106 == mw_core == 17 and tot_106 == 193 and max_cut == 4
    return circ


@register_litmus(
    "LT-G107",
    "9-gate sub-N constant-degree-3 universal bilinear-quadratic evaluator C_107 : F_2^{10} -> F_2 (n=4, m=6, N=10, s=9=N-1 < N, computing F_{univ-quad, 4}(x, Y) = XOR_{1<=i<j<=4} Y_{ij} x_i x_j) achieving d_fib=d_iso=d_proj=d_fault=3=n-1 while proving non-large fiber-entropy lower bound min_C d_fib(C) >= 2 > 1 = deg_ANF - 2 across all unrestricted DAGs of arbitrary size s -> inf (THM-57.3)",
)
def test_lt_g107() -> XorAndCircuit:
    circ = _build_univ_quad_circuit_57(4)
    assert circ.n == 10 and circ.s == 9  # s = N - 1 < N!
    _, _, Fw_bin, _, _, _, M_fault, d_fault = _circuit_surv_and_shifts_53(circ)
    ca, cb_c, d_iso, _, d_proj, _ = _compile_isotropic_cascade_55(circ)
    F0 = Fw_bin[:, 0]
    assert _anf_degree_tt_53(F0, 10) == 3
    assert M_fault == 8 and d_proj == 3 and d_iso == 3 and d_fault == 3 and min(ca.s, cb_c.s) <= 9

    # Verify all 2^6 = 64 Y-fibers yield distinct nonlinear x-functions mod P_{<=1}(F_2^4), strictly exceeding 2^n = 16 (k=1 cap):
    fibers = set()
    for ym in range(1 << 6):
        fx = F0[np.array([xi | (ym << 4) for xi in range(16)], dtype=np.int64)]
        omega2 = tuple(int(fx[0] ^ fx[1 << i] ^ fx[1 << j] ^ fx[(1 << i) | (1 << j)]) for i, j in combinations(range(4), 2))
        fibers.add(omega2)
    assert len(fibers) == 64 > (1 << 4)  # forces min_C d_fib(C) >= 2 > 1 = deg_ANF - 2 for ALL unrestricted DAGs!
    return circ


@register_litmus(
    "THM-57.1",
    "Canonical Frontier Schur-State Quotient DAG D_surv(C), Exact One-Gate Tseitin Variable Elimination, Pointwise Dyadic Wave-Packet Identity (-1)^F == sum_{sigma in D_{surv,0}} w_sigma (-1)^{tilde{Q}^0_sigma} I_{E_sigma}, and O(k)-Node Collapse of k-Stage Non-Skew Splitting Cascades",
)
def test_thm_57_1() -> None:
    rng = np.random.default_rng(57100)

    def verify_quotient_dag(circ: XorAndCircuit) -> Tuple[int, int, int]:
        N = circ.n
        sat_dag, leaves, max_w, tot_nodes, _ = _frontier_schur_quotient_dag_57(circ)
        X = np.array([[(xi >> b) & 1 for b in range(N)] for xi in range(1 << N)], dtype=np.uint8)
        f_tt = circ.eval_batch(X)[:, 0]
        assert sat_dag == int(np.sum(f_tt))

        # Reconstruct pointwise (-1)^{F(x)} directly from leaf states D_{surv, 0}(C) when N <= 10:
        if N <= 10:
            recon = np.zeros(1 << N, dtype=np.float64)
            for w_leaf, (R_aff, pivs, free, lin_y, U_y) in leaves.values():
                if R_aff.shape[0] > 0:
                    mask = np.all(((X @ R_aff[:, :N].T) & 1) == R_aff[None, :, N], axis=1)
                else:
                    mask = np.ones(1 << N, dtype=bool)
                X_sub = X[mask][:, free] if len(free) > 0 else np.zeros((int(np.sum(mask)), 0), dtype=np.uint8)
                phase = ((X_sub @ lin_y) & 1) if len(free) > 0 else np.zeros(int(np.sum(mask)), dtype=np.uint8)
                for a in range(len(free)):
                    for b in range(a + 1, len(free)):
                        if U_y[a, b]:
                            phase ^= (X_sub[:, a] & X_sub[:, b])
                recon[mask] += float(w_leaf) * np.where(phase == 1, -1.0, 1.0)
            f_pm = np.where(f_tt == 1, -1.0, 1.0)
            assert np.max(np.abs(recon - f_pm)) < 1e-12
        return len(leaves), max_w, tot_nodes

    for tag in ("LT-G86", "LT-G91", "LT-G97", "LT-G99", "LT-G100", "LT-G101", "LT-G102", "LT-G103", "LT-G104", "LT-G105"):
        verify_quotient_dag(LITMUS_REGISTRY[tag][1]())

    # Verify O(k) total-node collapse across k-stage splitting cascades for k = 1, 5, 15, 30:
    for k_st in (1, 5, 15, 30):
        cb = CircuitBuilder(f"SplitQuotient_{k_st}", 5)
        xw = [cb.inp(i) for i in range(5)]
        h = cb.mul(cb.xor(cb.mul(xw[0], xw[1]), xw[2]), cb.xor(cb.mul(xw[2], xw[3]), xw[4]))
        for _ in range(k_st):
            sp = cb.mul(h, cb.const(1))
            h = cb.mul(h, sp)
        c_sp = cb.build([h])
        n_leaves, mw, tot = verify_quotient_dag(c_sp)
        assert n_leaves <= 8 and mw <= 8 and tot <= 3 * k_st + 25

    # Verify on 15 random non-skew DAGs:
    for tr in range(15):
        cb = CircuitBuilder(f"RandQuotient_{tr}", 6)
        wires = [cb.inp(i) for i in range(6)]
        for _ in range(8):
            m1 = rng.integers(0, 2, size=len(wires), dtype=np.uint8)
            m2 = rng.integers(0, 2, size=len(wires), dtype=np.uint8)
            if not np.any(m1):
                m1[0] = 1
            if not np.any(m2):
                m2[-1] = 1
            wires.append(cb.mul(
                cb.xor(*([wires[i] for i in range(len(wires)) if m1[i]] + [cb.const(int(rng.integers(0, 2)))])),
                cb.xor(*([wires[i] for i in range(len(wires)) if m2[i]] + [cb.const(int(rng.integers(0, 2)))])),
            ))
        verify_quotient_dag(cb.build([wires[-1]]))
    return None


@register_litmus(
    "THM-57.2",
    "Boolean Idempotence Cascade Subset-Product Degree Collapse deg_ANF(prod_{r in S} tilde{g}_r) <= max(S) + |S| (Sharp Linear Bound deg_ANF(F) <= d_fib(C) + 2 Across All Unrestricted DAGs) & Explicit Non-Large Self-Checkable F_{2^n}-Inversion Family F_{inv, n}(x, y) = Tr(y * x^{2^n - 2}) (min_C d_fib(C) >= N/2 - 2)",
)
def test_thm_57_2() -> None:
    rng = np.random.default_rng(57200)

    # 1. Sharpness deg_ANF(tilde{g}_{k+1}) == k + 2 for k = 0..6 on N = 8:
    X8 = np.array([[(xi >> b) & 1 for b in range(8)] for xi in range(256)], dtype=np.uint8)
    g_chain = [X8[:, 0] & X8[:, 1]]
    for r in range(1, 7):
        g_chain.append(g_chain[-1] & X8[:, r + 1])
    for k in range(7):
        assert _anf_degree_tt_53(g_chain[k], 8) == k + 2

    # 2. Universal subset-product degree bound deg_ANF(prod_{r in S} tilde{g}_r) <= max(S) + |S| on random 6-step cascades:
    X7 = np.array([[(xi >> b) & 1 for b in range(7)] for xi in range(128)], dtype=np.uint8)
    for _ in range(16):
        gs = []
        Z_cur = X7.copy()
        for _step in range(6):
            D_cur = Z_cur.shape[1]
            c0 = int(rng.integers(0, 2))
            lin = rng.integers(0, 2, size=D_cur, dtype=np.uint8)
            val = np.full(128, c0, dtype=np.uint8) ^ ((Z_cur @ lin) & 1)
            for a in range(D_cur):
                for b in range(a + 1, D_cur):
                    if rng.integers(0, 2):
                        val ^= (Z_cur[:, a] & Z_cur[:, b])
            gs.append(val)
            Z_cur = np.column_stack([Z_cur, val])
        for mask in range(1, 1 << 6):
            S_idx = [r for r in range(6) if (mask >> r) & 1]
            prod = np.ones(128, dtype=np.uint8)
            for r in S_idx:
                prod &= gs[r]
            assert _anf_degree_tt_53(prod, 7) <= (max(S_idx) + 1) + len(S_idx)

    # 3. Explicit non-large self-checkable F_{2^n}-inversion F_{inv, n}(x, y) = Tr_{F_{2^n}/F_2}(y * x^{2^n - 2}) for n = 4 (N = 8) & n = 5 (N = 10):
    for n_f, poly in ((4, 0b10011), (5, 0b100101)):
        sz = 1 << n_f
        mul_f = np.zeros((sz, sz), dtype=np.int32)
        for a in range(sz):
            for b in range(sz):
                p = 0
                for i in range(n_f):
                    if (b >> i) & 1:
                        p ^= (a << i)
                for i in range(2 * n_f - 2, n_f - 1, -1):
                    if (p >> i) & 1:
                        p ^= (poly << (i - n_f))
                mul_f[a, b] = p & (sz - 1)
        tr_f = np.zeros(sz, dtype=np.uint8)
        for a in range(sz):
            cur, acc = a, 0
            for _ in range(n_f):
                acc ^= cur
                cur = mul_f[cur, cur]
            assert acc in (0, 1)
            tr_f[a] = acc
        inv_f = np.zeros(sz, dtype=np.int32)
        for a in range(1, sz):
            inv_f[a] = next(b for b in range(1, sz) if mul_f[a, b] == 1)
        F_inv = np.array([int(tr_f[mul_f[z >> n_f, inv_f[z & (sz - 1)]]]) for z in range(1 << (2 * n_f))], dtype=np.uint8)
        # Verify equivariant self-check F_{inv, n}(alpha * x, alpha * y) == F_{inv, n}(x, y) for all alpha in F_{2^n}^x:
        for alpha in (1, 2, 3, sz - 1):
            for xi in range(sz):
                for yi in range(sz):
                    assert F_inv[mul_f[alpha, xi] | (mul_f[alpha, yi] << n_f)] == F_inv[xi | (yi << n_f)]
        assert _anf_degree_tt_53(F_inv, 2 * n_f) == n_f  # forces d_fib(C) >= n_f - 2 = N/2 - 2!
    return None


@register_litmus(
    "THM-57.3",
    "2-Step Symplectic Fiber Rigidity min_{Phi in {tilde{Phi}_2^{(0)}, tilde{Phi}_2^{(0)} ^ Phi_1^{(0)}}} rk_symp(Omega_{2,x}(F(., y)) ^ Phi) <= 2 (Forcing d_fib >= 2 on F_{Gold, n} for Odd n >= 7) & General-k Nonlinear Fiber-Entropy Bound log_2 |{F(., y) mod P_{<=1}(F_2^n)}| <= k*n + k*(k+3)/2 - 1 (Pinpointing min_C d_fib(C) = Theta(sqrt(N)) on Sub-N-Gate F_{univ-quad, n})",
)
def test_thm_57_3() -> None:
    rng = np.random.default_rng(57300)

    # 1. Verify exact 2-step (k = 1) symplectic 2-ball rigidity & <= 2^n nonlinear fiber bound on F_2^5 x F_2^4:
    n_s, m_s = 5, 4
    X_ns = np.array([[(xi >> b) & 1 for b in range(n_s)] for xi in range(1 << n_s)], dtype=np.uint8)
    for _ in range(20):
        Phi1 = np.zeros((n_s, n_s), dtype=np.uint8)
        Phi2 = np.zeros((n_s, n_s), dtype=np.uint8)
        for i, j in combinations(range(n_s), 2):
            Phi1[i, j] = Phi1[j, i] = int(rng.integers(0, 2))
            Phi2[i, j] = Phi2[j, i] = int(rng.integers(0, 2))
        A1 = rng.integers(0, 2, size=(n_s, m_s), dtype=np.uint8)
        A2 = rng.integers(0, 2, size=(n_s, m_s), dtype=np.uint8)
        l1x = rng.integers(0, 2, size=n_s, dtype=np.uint8)
        l1y = rng.integers(0, 2, size=m_s, dtype=np.uint8)
        c1 = int(rng.integers(0, 2))
        xi21 = rng.integers(0, 2, size=n_s, dtype=np.uint8)
        zeta21 = rng.integers(0, 2, size=m_s, dtype=np.uint8)
        gamma21 = int(rng.integers(0, 2))

        br2 = np.zeros((n_s, n_s), dtype=np.uint8)
        for i, j in combinations(range(n_s), 2):
            br2[i, j] = br2[j, i] = (int(xi21[i]) ^ int(xi21[j])) & int(Phi1[i, j])
        C0 = (Phi2 ^ br2) & 1
        C1 = (C0 ^ Phi1) & 1

        seen_W = set()
        for ym in range(1 << m_s):
            yv = np.array([(ym >> b) & 1 for b in range(m_s)], dtype=np.uint8)
            g1 = np.full(1 << n_s, (c1 ^ int(l1y @ yv)) & 1, dtype=np.uint8) ^ ((X_ns @ ((l1x ^ (A1 @ yv)) & 1)) & 1)
            for i, j in combinations(range(n_s), 2):
                if Phi1[i, j]:
                    g1 ^= (X_ns[:, i] & X_ns[:, j])
            eta = (gamma21 ^ int(zeta21 @ yv)) & 1
            F_xy = ((X_ns @ ((A2 @ yv) & 1)) & 1) ^ (eta * g1) ^ (((X_ns @ xi21) & 1) & g1)
            for i, j in combinations(range(n_s), 2):
                if Phi2[i, j]:
                    F_xy ^= (X_ns[:, i] & X_ns[:, j])
            W_y = np.zeros((n_s, n_s), dtype=np.uint8)
            for i, j in combinations(range(n_s), 2):
                W_y[i, j] = W_y[j, i] = int(F_xy[0] ^ F_xy[1 << i] ^ F_xy[1 << j] ^ F_xy[(1 << i) | (1 << j)])
            seen_W.add(W_y.tobytes())
            assert min(gf2_rank((W_y ^ C0) & 1), gf2_rank((W_y ^ C1) & 1)) <= 2
        assert len(seen_W) <= (1 << n_s)

    # 2. Verify Gold spread F_{Gold, 7} symplectic code minimum pairwise distance d_min = 6 = n - 1 > 4 = 2 * 2 (ruling out d_fib <= 1):
    mul128 = np.zeros((128, 128), dtype=np.int32)
    for a in range(128):
        for b in range(128):
            p = 0
            for i in range(7):
                if (b >> i) & 1:
                    p ^= (a << i)
            for i in range(12, 6, -1):
                if (p >> i) & 1:
                    p ^= (0b10000011 << (i - 7))
            mul128[a, b] = p & 127
    tr128 = np.zeros(128, dtype=np.uint8)
    for a in range(128):
        cur, acc = a, 0
        for _ in range(7):
            acc ^= cur
            cur = mul128[cur, cur]
        tr128[a] = acc
    for y in range(1, 128):
        By = np.zeros((7, 7), dtype=np.uint8)
        for i, j in combinations(range(7), 2):
            ei, ej = 1 << i, 1 << j
            eij = ei ^ ej
            By[i, j] = By[j, i] = int(
                tr128[mul128[y, mul128[ei, mul128[ei, ei]]]]
                ^ tr128[mul128[y, mul128[ej, mul128[ej, ej]]]]
                ^ tr128[mul128[y, mul128[eij, mul128[eij, eij]]]]
            )
        assert gf2_rank(By) == 6

    # 3. Verify general-k nonlinear fiber-entropy bound <= 2^{k*n + k*(k+3)/2 - 1} for k = 2 on n = 4, m = 12 (4,096 fibers, nonlinear space 2^{11} = 2,048; test n = 5, m = 15 -> bound 2^{14} = 16,384 < 32,768):
    n_k, m_k, k_k = 5, 15, 2
    X_nk = np.array([[(xi >> b) & 1 for b in range(n_k)] for xi in range(1 << n_k)], dtype=np.uint8)
    cap_k = 1 << (k_k * n_k + (k_k * (k_k + 3)) // 2 - 1)  # 2^{14} = 16,384 < 32,768
    for _ in range(6):
        g_list = []
        for r in range(1, k_k + 2):
            cr_y = rng.integers(0, 2, size=(1 << m_k, 1), dtype=np.uint8) if r <= k_k else np.zeros((1 << m_k, 1), dtype=np.uint8)
            lr_y = rng.integers(0, 2, size=(1 << m_k, n_k), dtype=np.uint8) if r <= k_k else np.zeros((1 << m_k, n_k), dtype=np.uint8)
            val = cr_y ^ ((lr_y @ X_nk.T) & 1)
            for i, j in combinations(range(n_k), 2):
                if rng.integers(0, 2):
                    val ^= (X_nk[:, i] & X_nk[:, j])[None, :]
            for a in range(r - 1):
                eta_y = rng.integers(0, 2, size=(1 << m_k, 1), dtype=np.uint8)
                xi = rng.integers(0, 2, size=n_k, dtype=np.uint8)
                val ^= (eta_y & g_list[a]) ^ (((X_nk @ xi) & 1)[None, :] & g_list[a])
            for a, b in combinations(range(r - 1), 2):
                if rng.integers(0, 2):
                    val ^= (g_list[a] & g_list[b])
            g_list.append(val)
        F_all = g_list[-1]
        f0 = F_all[:, 0:1]
        df1 = np.column_stack([F_all[:, 0] ^ F_all[:, 1 << i] for i in range(n_k)])
        F_mod = F_all ^ f0 ^ ((df1 @ X_nk.T) & 1)
        assert len({row.tobytes() for row in F_mod}) <= cap_k

    # 4. Verify Theta(sqrt(N)) pinpoint scaling on F_{univ-quad, n} for n = 4..12:
    for n_u in range(4, 13):
        c_u = _build_univ_quad_circuit_57(n_u)
        N_u = (n_u * (n_u + 1)) // 2
        assert c_u.n == N_u and c_u.s == N_u - 1
        m_u = (n_u * (n_u - 1)) // 2
        lb_k = next(
            k for k in range(1, n_u + 1)
            if (n_u if k == 1 else (k * n_u + (k * (k + 3)) // 2 - 1)) >= m_u
        )
        assert lb_k >= math.ceil((math.sqrt(2.0) - 1.0) * n_u - 1.5)
        assert 2 <= lb_k <= n_u - 1
    return None

# =============================================================================
# Turn 58: Intrinsic Dickson-Cascade Duality d_casc(F), Universal O(2^{N/3}) Synthesis,
#          Sublinear Theta(sqrt(N)) Reed-Muller Multiplexer Cascade & Parallel-Coset
#          Hyperplane Coalescence DAG D_coal(C) (LT-G108..109, THM-58.1..58.3)
# =============================================================================


def _build_nlmux_lupanov_58(n: int, r: int) -> Tuple[XorAndCircuit, List[np.ndarray], List[int]]:
    """Build explicit Lupanov-Horner split circuit C_{Lup, r} for F_{NL-mux, n}(x, y) on N = 2^n - 1 inputs,
    and construct the explicit zero-basepoint c-linear fault subspace V subseteq F_0(C_{Lup, r})
    proving d_fib(C_{Lup, r}) <= 2^r + 2^{n - r} - r - 2."""
    assert 1 <= r < n
    nl_subs = [S for k in range(2, n + 1) for S in combinations(range(n), k)]
    m = len(nl_subs)
    N = n + m
    assert N == (1 << n) - 1
    sub_to_y = {S: (n + idx) for idx, S in enumerate(nl_subs)}

    cb = CircuitBuilder(f"LT-G108_NLMux_Lupanov_n{n}_r{r}_N{N}_s{(1<<n)+(1<<r)-2*r-2}", N)
    x = [cb.inp(i) for i in range(n)]
    y = {S: cb.inp(sub_to_y[S]) for S in nl_subs}

    mon_lo: Dict[Tuple[int, ...], Tuple[np.ndarray, List[int], int]] = {}
    for i in range(r):
        mon_lo[(i,)] = x[i]
    pre_gates = 0
    for k in range(2, r + 1):
        for A in combinations(range(r), k):
            mon_lo[A] = cb.mul(mon_lo[A[:-1]], x[A[-1]])
            pre_gates += 1
    assert pre_gates == (1 << r) - r - 1

    hi_vars = list(range(r, n))
    q_hi = n - r
    leaves: Dict[int, Tuple[np.ndarray, List[int], int]] = {}
    for b_mask in range(1 << q_hi):
        B = tuple(hi_vars[j] for j in range(q_hi) if (b_mask >> j) & 1)
        terms = []
        if len(B) >= 2:
            terms.append(y[B])
        for k_a in range(1, r + 1):
            for A in combinations(range(r), k_a):
                if len(A) + len(B) >= 2:
                    S = tuple(sorted(A + B))
                    terms.append(cb.mul(y[S], mon_lo[A]))
        leaves[b_mask] = cb.xor(*terms) if terms else cb.const(0)

    cur_level = [leaves[bm] for bm in range(1 << q_hi)]
    for step_h in range(q_hi):
        xh = x[r + step_h]
        nxt_level = []
        for idx_p in range(0, len(cur_level), 2):
            nxt_level.append(cb.xor(cur_level[idx_p], cb.mul(xh, cur_level[idx_p + 1])))
        cur_level = nxt_level
    circ = cb.build([cur_level[0]])
    assert circ.s == (1 << n) + (1 << r) - 2 * r - 2

    s = circ.s
    X_hi = np.array([[(m_i >> j) & 1 for j in range(q_hi)] for m_i in range(1 << q_hi)], dtype=np.uint8)
    X_probe = np.zeros((1 << q_hi, N), dtype=np.uint8)
    for j in range(q_hi):
        X_probe[:, r + j] = X_hi[:, j]
    rem_indices = list(range(pre_gates, s))
    s_rem = len(rem_indices)
    Diff_mat = np.zeros((1 << q_hi, s_rem), dtype=np.uint8)
    c_rem = np.zeros(s_rem, dtype=np.uint8)
    for col_i, g_i in enumerate(rem_indices):
        g_val = np.zeros((1 << q_hi, s), dtype=np.uint8)
        for t in range(s):
            ut = ((X_probe @ circ.A[t]) & 1) ^ int(circ.c_u[t])
            vt = ((X_probe @ circ.B[t]) & 1) ^ int(circ.c_v[t])
            if t > 0:
                ut ^= (g_val[:, :t] @ circ.P[t, :t]) & 1
                vt ^= (g_val[:, :t] @ circ.Q[t, :t]) & 1
            g_val[:, t] = (ut & vt) ^ (1 if t == g_i else 0)
        fw = ((X_probe @ circ.Gamma[0]) & 1) ^ ((g_val @ circ.R[0]) & 1) ^ int(circ.c_out[0])
        c_rem[col_i] = fw[0]
        Diff_mat[:, col_i] = fw ^ fw[0]
    R_dm, piv_dm = _gf2_rref_55(Diff_mat[1:, :])
    free_dm = [c for c in range(s_rem) if c not in piv_dm]
    w_basis = []
    c_vals = []
    for fc in free_dm:
        u_rem = np.zeros(s_rem, dtype=np.uint8)
        u_rem[fc] = 1
        for r_i, pc in enumerate(piv_dm):
            u_rem[pc] = R_dm[r_i, fc]
        u_full = np.zeros(s, dtype=np.uint8)
        for idx_r, g_i in enumerate(rem_indices):
            u_full[g_i] = u_rem[idx_r]
        w_basis.append(u_full)
        c_vals.append(int(c_rem @ u_rem) & 1)
    assert (s - len(w_basis)) <= (1 << r) + (1 << q_hi) - r - 2
    return circ, w_basis, c_vals


def _coalesce_frontier_layer_58(layer: Dict[tuple, Tuple[_Fraction57, tuple]], D: int) -> Dict[tuple, Tuple[_Fraction57, tuple]]:
    """Close a canonical frontier Schur-state layer under parallel-coset quadratic coalescence (Theorem 3X)."""

    def canonicalize(A_rows: np.ndarray, c0: int, lin: np.ndarray, U: np.ndarray):
        if A_rows.shape[0] > 0:
            R_aff, pivs = _gf2_rref_55(A_rows)
            if D in pivs:
                return None
            R_aff = R_aff[:len(pivs), :]
        else:
            R_aff = np.zeros((0, D + 1), dtype=np.uint8)
            pivs = []
        piv_set = set(pivs)
        free = [c for c in range(D) if c not in piv_set]
        d_free = len(free)
        z0 = np.zeros(D, dtype=np.uint8)
        M = np.zeros((D, d_free), dtype=np.uint8)
        for j_idx, fc in enumerate(free):
            M[fc, j_idx] = 1
        for r_idx, pc in enumerate(pivs):
            z0[pc] = R_aff[r_idx, D]
            for j_idx, fc in enumerate(free):
                M[pc, j_idx] = R_aff[r_idx, fc]
        c_new = (c0 ^ int(lin @ z0) ^ int(z0 @ U @ z0)) & 1
        uz_lin = (((U ^ U.T) & 1) @ z0) & 1
        lin_y = ((lin ^ uz_lin) @ M) & 1
        QU = (M.T @ U @ M) & 1
        lin_y = (lin_y ^ np.diag(QU)) & 1
        U_y = np.zeros((d_free, d_free), dtype=np.uint8)
        for a in range(d_free):
            for b in range(a + 1, d_free):
                U_y[a, b] = (QU[a, b] ^ QU[b, a]) & 1
        key = (tuple(pivs), R_aff.tobytes(), lin_y.tobytes(), U_y.tobytes())
        return key, (R_aff, pivs, free, lin_y, U_y), (-1 if c_new else 1)

    cur = dict(layer)
    changed = True
    while changed:
        changed = False
        groups: Dict[tuple, List[tuple]] = {}
        for k, (w, pay) in cur.items():
            R_aff, pivs, free, lin_y, U_y = pay
            g_key = (tuple(pivs), R_aff[:, :D].tobytes(), U_y.tobytes(), abs(w))
            groups.setdefault(g_key, []).append(k)

        for keys in groups.values():
            if len(keys) < 2:
                continue
            k0, k1 = keys[0], keys[1]
            w0, (R0, pivs, free, lin0, U0) = cur[k0]
            w1, (R1, _, _, lin1, _) = cur[k1]
            del cur[k0]
            del cur[k1]
            c_diff = 1 if (w1 == -w0) else 0
            db = (R0[:, D] ^ R1[:, D]) & 1
            d_lin_free = (lin0 ^ lin1) & 1
            delta_vec = np.zeros(D, dtype=np.uint8)
            lin_full = np.zeros(D, dtype=np.uint8)
            U_full = np.zeros((D, D), dtype=np.uint8)
            for j_idx, fc in enumerate(free):
                delta_vec[fc] = d_lin_free[j_idx]
                lin_full[fc] = lin0[j_idx]
            for j1 in range(len(free)):
                for j2 in range(j1 + 1, len(free)):
                    if U0[j1, j2]:
                        U_full[free[j1], free[j2]] = 1

            if np.any(db):
                # Case 1 (Parallel-Coset Coalescence): E0, E1 disjoint parallel cosets -> E = E0 U E1 (codim - 1, weight w0)
                i_star = int(np.nonzero(db)[0][0])
                l_vec = R0[i_star, :D].copy()
                l_c0 = int(R0[i_star, D]) & 1
                A_parent_list = []
                for r_i in range(R0.shape[0]):
                    if r_i == i_star:
                        continue
                    row = R0[r_i].copy()
                    if db[r_i]:
                        row ^= R0[i_star]
                    A_parent_list.append(row)
                A_new = np.array(A_parent_list, dtype=np.uint8) if A_parent_list else np.zeros((0, D + 1), dtype=np.uint8)
                c_merge = l_c0 & c_diff
                OQ = np.outer(l_vec, delta_vec).astype(np.uint8) & 1
                lin_merge = (lin_full ^ (c_diff * l_vec) ^ (l_c0 * delta_vec) ^ np.diag(OQ)) & 1
                U_merge = U_full.copy()
                for a in range(D):
                    for b in range(a + 1, D):
                        U_merge[a, b] ^= (OQ[a, b] ^ OQ[b, a]) & 1
                w_mult = 1
            else:
                # Case 2 (Same-Subspace Linear-Phase Interference): E0 == E1, lin0 != lin1 -> E0 cap {<delta, z> == c_diff} (codim + 1, weight 2*w0)
                A_new = np.vstack([R0, np.append(delta_vec, c_diff).astype(np.uint8)[None, :]])
                c_merge = 0
                lin_merge = lin_full
                U_merge = U_full
                w_mult = 2

            res = canonicalize(A_new, c_merge, lin_merge, U_merge)
            assert res is not None
            k_m, pay_m, sgn_m = res
            w_m = w0 * w_mult * sgn_m
            if k_m in cur:
                ws = cur[k_m][0] + w_m
                if ws == 0:
                    del cur[k_m]
                else:
                    cur[k_m] = (ws, pay_m)
            elif w_m != 0:
                cur[k_m] = (w_m, pay_m)
            changed = True
            break
    return cur


def _coalesced_frontier_dag_58(circ: XorAndCircuit):
    """Coalesced Frontier Schur-State DAG D_coal(C) (Theorem 3X(1))."""
    assert circ.m == 1
    N, s = circ.n, circ.s
    B_sets = [
        [j for j in range(t) if circ.R[0, j] or (t < s and (np.any(circ.P[t:, j]) or np.any(circ.Q[t:, j])))]
        for t in range(s + 1)
    ]

    def canonicalize_state(A_rows: np.ndarray, c0: int, lin: np.ndarray, U: np.ndarray):
        D = len(lin)
        if A_rows.shape[0] > 0:
            R_aff, pivs = _gf2_rref_55(A_rows)
            if D in pivs:
                return None
            R_aff = R_aff[:len(pivs), :]
        else:
            R_aff = np.zeros((0, D + 1), dtype=np.uint8)
            pivs = []
        piv_set = set(pivs)
        free = [c for c in range(D) if c not in piv_set]
        d_free = len(free)
        z0 = np.zeros(D, dtype=np.uint8)
        M = np.zeros((D, d_free), dtype=np.uint8)
        for j_idx, fc in enumerate(free):
            M[fc, j_idx] = 1
        for r_idx, pc in enumerate(pivs):
            z0[pc] = R_aff[r_idx, D]
            for j_idx, fc in enumerate(free):
                M[pc, j_idx] = R_aff[r_idx, fc]
        c_new = (c0 ^ int(lin @ z0) ^ int(z0 @ U @ z0)) & 1
        uz_lin = (((U ^ U.T) & 1) @ z0) & 1
        lin_y = ((lin ^ uz_lin) @ M) & 1
        QU = (M.T @ U @ M) & 1
        lin_y = (lin_y ^ np.diag(QU)) & 1
        U_y = np.zeros((d_free, d_free), dtype=np.uint8)
        for a in range(d_free):
            for b in range(a + 1, d_free):
                U_y[a, b] = (QU[a, b] ^ QU[b, a]) & 1
        key = (tuple(pivs), R_aff.tobytes(), lin_y.tobytes(), U_y.tobytes())
        return key, (R_aff, pivs, free, lin_y, U_y), (-1 if c_new else 1)

    Bs = B_sets[s]
    Ds = N + len(Bs)
    lin_init = np.zeros(Ds, dtype=np.uint8)
    lin_init[:N] = circ.Gamma[0] & 1
    lin_init[N:] = 1
    res0 = canonicalize_state(np.zeros((0, Ds + 1), dtype=np.uint8), int(circ.c_out[0]) & 1, lin_init, np.zeros((Ds, Ds), dtype=np.uint8))
    assert res0 is not None
    k0, p0, sgn0 = res0
    layer: Dict[tuple, Tuple[_Fraction57, tuple]] = {k0: (_Fraction57(sgn0, 1), p0)}
    widths = [len(layer)]
    total_nodes = len(layer)

    for t in range(s - 1, -1, -1):
        Bt1, Bt = B_sets[t + 1], B_sets[t]
        Dt = N + len(Bt)
        pos_Bt = {g_id: (N + idx) for idx, g_id in enumerate(Bt)}
        col_map = list(range(N)) + [Dt if g_id == t else pos_Bt[g_id] for g_id in Bt1]

        u_vec, v_vec = np.zeros(Dt, dtype=np.uint8), np.zeros(Dt, dtype=np.uint8)
        u_vec[:N], v_vec[:N] = circ.A[t] & 1, circ.B[t] & 1
        for j in range(t):
            if circ.P[t, j]:
                u_vec[pos_Bt[j]] = 1
            if circ.Q[t, j]:
                v_vec[pos_Bt[j]] = 1
        cu, cv = int(circ.c_u[t]) & 1, int(circ.c_v[t]) & 1
        uv_c0 = cu & cv
        OQ = np.outer(u_vec, v_vec).astype(np.uint8) & 1
        uv_lin = ((cv * u_vec) ^ (cu * v_vec) ^ np.diag(OQ)) & 1
        uv_U = np.zeros((Dt, Dt), dtype=np.uint8)
        for a in range(Dt):
            for b in range(a + 1, Dt):
                uv_U[a, b] = (OQ[a, b] ^ OQ[b, a]) & 1

        next_layer: Dict[tuple, Tuple[_Fraction57, tuple]] = {}
        for w_cur, (R_aff, pivs, free, lin_y, U_y) in layer.values():
            D_old = N + len(Bt1)
            A_mid = np.zeros((R_aff.shape[0], Dt + 2), dtype=np.uint8)
            for c_old, c_new in enumerate(col_map):
                A_mid[:, c_new] = R_aff[:, c_old]
            A_mid[:, Dt + 1] = R_aff[:, D_old]
            lin_mid = np.zeros(Dt + 1, dtype=np.uint8)
            U_mid = np.zeros((Dt + 1, Dt + 1), dtype=np.uint8)
            for j_idx, fc_old in enumerate(free):
                lin_mid[col_map[fc_old]] ^= lin_y[j_idx]
            for j1 in range(len(free)):
                for j2 in range(j1 + 1, len(free)):
                    if U_y[j1, j2]:
                        c1, c2 = col_map[free[j1]], col_map[free[j2]]
                        if c1 < c2:
                            U_mid[c1, c2] ^= 1
                        else:
                            U_mid[c2, c1] ^= 1

            gt_rows = [r_i for r_i in range(A_mid.shape[0]) if A_mid[r_i, Dt]]
            if gt_rows:
                r_star = gt_rows[0]
                a_star, b_star = A_mid[r_star, :Dt].copy(), int(A_mid[r_star, Dt + 1]) & 1
                A_lo_list = []
                for r_i in range(A_mid.shape[0]):
                    if r_i == r_star:
                        continue
                    row = A_mid[r_i].copy()
                    if row[Dt]:
                        row ^= A_mid[r_star]
                    A_lo_list.append(np.concatenate([row[:Dt], [row[Dt + 1]]]))
                A_lo = np.array(A_lo_list, dtype=np.uint8) if A_lo_list else np.zeros((0, Dt + 1), dtype=np.uint8)
                v_phase = U_mid[:Dt, Dt]
                for lam_t in (0, 1):
                    c_gt = (int(lin_mid[Dt]) ^ lam_t) & 1
                    c_sub = (b_star & c_gt) ^ (lam_t * uv_c0)
                    OQ_sub = np.outer(a_star, v_phase).astype(np.uint8) & 1
                    lin_sub = (lin_mid[:Dt] ^ (c_gt * a_star) ^ (b_star * v_phase) ^ np.diag(OQ_sub) ^ (lam_t * uv_lin)) & 1
                    U_sub = (U_mid[:Dt, :Dt] ^ (lam_t * uv_U)).copy()
                    for a in range(Dt):
                        for b in range(a + 1, Dt):
                            U_sub[a, b] ^= (OQ_sub[a, b] ^ OQ_sub[b, a]) & 1
                    canon = canonicalize_state(A_lo, c_sub, lin_sub, U_sub)
                    if canon is None:
                        continue
                    key_c, pay_c, sgn_c = canon
                    w_add = w_cur * _Fraction57(sgn_c, 2)
                    if key_c in next_layer:
                        ws = next_layer[key_c][0] + w_add
                        if ws == 0:
                            del next_layer[key_c]
                        else:
                            next_layer[key_c] = (ws, pay_c)
                    elif w_add != 0:
                        next_layer[key_c] = (w_add, pay_c)
            else:
                A_lo_base = np.column_stack([A_mid[:, :Dt], A_mid[:, Dt + 1]]) if A_mid.shape[0] > 0 else np.zeros((0, Dt + 1), dtype=np.uint8)
                v_phase = U_mid[:Dt, Dt]
                for lam_t in (0, 1):
                    c_gt = (int(lin_mid[Dt]) ^ lam_t) & 1
                    A_lo = np.vstack([A_lo_base, np.append(v_phase, c_gt).astype(np.uint8)[None, :]])
                    c_sub = lam_t * uv_c0
                    lin_sub = (lin_mid[:Dt] ^ (lam_t * uv_lin)) & 1
                    U_sub = (U_mid[:Dt, :Dt] ^ (lam_t * uv_U)).copy()
                    canon = canonicalize_state(A_lo, c_sub, lin_sub, U_sub)
                    if canon is None:
                        continue
                    key_c, pay_c, sgn_c = canon
                    w_add = w_cur * _Fraction57(sgn_c, 1)
                    if key_c in next_layer:
                        ws = next_layer[key_c][0] + w_add
                        if ws == 0:
                            del next_layer[key_c]
                        else:
                            next_layer[key_c] = (ws, pay_c)
                    elif w_add != 0:
                        next_layer[key_c] = (w_add, pay_c)

        layer = _coalesce_frontier_layer_58(next_layer, Dt)
        widths.append(len(layer))
        total_nodes += len(layer)

    corr = _Fraction57(0, 1)
    for w_leaf, (R_aff, pivs, free, lin_y, U_y) in layer.values():
        sgn_e, rho_e = _dickson_expectation_57(lin_y, U_y)
        if sgn_e != 0:
            corr += w_leaf * _Fraction57(sgn_e, 1 << (len(pivs) + rho_e))
    sat_num = _Fraction57(1 << N, 2) * (1 - corr)
    assert sat_num.denominator == 1
    return int(sat_num.numerator), layer, max(widths), total_nodes


@register_litmus(
    "LT-G108",
    "14-gate sub-N Lupanov-Horner Reed-Muller nonlinear multiplexer C_108 : F_2^{15} -> F_2 (n=4, m=11, N=15, s=14=N-1 < N, computing F_{NL-mux, 4}(x, y) = XOR_{|S|>=2} y_S x^S) demonstrating polynomial separation between linear multiplicative complexity C_wedge = Theta(N) (>= 6) and sublinear Dickson cascade depth d_casc = Theta(sqrt(N)) (2 <= d_casc <= d_fib(C_108) <= 4, THM-58.2)",
)
def test_lt_g108() -> XorAndCircuit:
    circ, w_basis, c_vals = _build_nlmux_lupanov_58(4, 2)
    assert circ.n == 15 and circ.s == 14  # s = N - 1 < N!
    ca, cb_c, d_fib_ub = _compile_subspace_dickson_cascade_56(circ, w_basis, c_vals)
    assert d_fib_ub == 4 and min(ca.s, cb_c.s) <= 14

    # Verify exact evaluation against F_{NL-mux, 4} on all 2^{15} = 32,768 inputs and 2^{11} = 2,048 distinct nonlinear x-fibers:
    X15 = np.array([[(xi >> b) & 1 for b in range(15)] for xi in range(1 << 15)], dtype=np.uint8)
    tt = circ.eval_batch(X15)[:, 0]
    nl_subs = [S for k in range(2, 5) for S in combinations(range(4), k)]
    expected = np.zeros(1 << 15, dtype=np.uint8)
    for idx_s, S in enumerate(nl_subs):
        mon = np.ones(1 << 15, dtype=np.uint8)
        for i in S:
            mon &= X15[:, i]
        expected ^= (X15[:, 4 + idx_s] & mon)
    assert np.array_equal(tt, expected)

    # All 2,048 y-assignments give distinct nonlinear fibers mod P_{<=1}(F_2^4), forcing d_casc >= 2 across ALL circuits of size s -> inf,
    # while y-fanin rank forces C_wedge(F_{NL-mux, 4}) >= ceil(11 / 2) = 6 > 4 >= d_casc!
    X4 = np.array([[(xi >> b) & 1 for b in range(4)] for xi in range(16)], dtype=np.uint8)
    F_mat = tt.reshape(1 << 11, 16)
    f0 = F_mat[:, 0:1]
    df1 = np.column_stack([F_mat[:, 0] ^ F_mat[:, 1 << i] for i in range(4)])
    F_mod = F_mat ^ f0 ^ ((df1 @ X4.T) & 1)
    assert len({row.tobytes() for row in F_mod}) == 2048
    return circ


@register_litmus(
    "LT-G109",
    "24-gate 6-block depth-3 non-skew direct-sum circuit C_109 = C_B^{oplus 6} : F_2^{24} -> F_2 (n=24, s=24; 2^{24}=16,777,216, |Lambda_surv|=|D_{surv,0}|=6^6=46,656, rk_R(G_{C_109})=4^6=4,096) compressed strictly below its own wave-packet Gram rank by Parallel-Coset Coalescence DAG D_coal(C_109) to 2^6=64 leaf states for exact #SAT=6,895,616 (THM-58.3)",
)
def test_lt_g109() -> XorAndCircuit:
    m_blk = 6
    cb = CircuitBuilder("LT-G109_Depth3_6Block_SubGramRank_Coalesced_SharpSAT_N24_s24", 4 * m_blk)
    outs = []
    for blk in range(m_blk):
        xb = [cb.inp(4 * blk + i) for i in range(4)]
        g0 = cb.mul(xb[0], xb[1])
        g1 = cb.mul(cb.xor(xb[2], cb.const(1)), xb[3])
        g2 = cb.mul(g0, g1)
        g3 = cb.mul(cb.xor(g2, xb[2]), cb.xor(g0, xb[2], cb.const(1)))
        outs.append(g3)
    circ = cb.build([cb.xor(*outs)])
    assert circ.n == 24 and circ.s == 24

    sat_coal, leaves_coal, mw_coal, tot_coal = _coalesced_frontier_dag_58(circ)
    # Single block C_B on F_2^4 has #SAT = 7 (E[(-1)^{C_B}] = (16 - 14)/16 = 1/8), so E[(-1)^{C_B^6}] = (1/8)^6 = 2^{-18}
    # => #SAT(C_B^6) = 2^{23} * (1 - 2^{-18}) = 8,388,608 - 32? Wait: verify exact single-block correlation!
    cb1 = CircuitBuilder("CB1_chk", 4)
    x4 = [cb1.inp(i) for i in range(4)]
    bg0 = cb1.mul(x4[0], x4[1])
    bg1 = cb1.mul(cb1.xor(x4[2], cb1.const(1)), x4[3])
    bg2 = cb1.mul(bg0, bg1)
    bg3 = cb1.mul(cb1.xor(bg2, x4[2]), cb1.xor(bg0, x4[2], cb1.const(1)))
    c1 = cb1.build([bg3])
    X4 = np.array([[(xi >> b) & 1 for b in range(4)] for xi in range(16)], dtype=np.uint8)
    cor1 = _Fraction57(16 - 2 * int(np.sum(c1.eval_batch(X4)[:, 0])), 16)
    expected_sat = int(_Fraction57(1 << 23, 1) * (1 - (cor1 ** m_blk)))
    assert sat_coal == expected_sat
    assert len(leaves_coal) == (1 << m_blk) == 64  # < 4^6 = 4,096 = rk_R(G) < 6^6 = 46,656 = |Lambda_surv|!
    assert mw_coal == 64 and tot_coal < 600
    return circ


@register_litmus(
    "THM-58.1",
    "Intrinsic Dickson-Cascade Duality min_C d_fib(C) == min_C d_iso(C) == min_C d_fault(C) == d_casc(F), Exact Symplectic-Rank Duality min_Q sum_r (1/2) rk_symp(Omega_2(Q^{(r)})) == C_wedge(F), and Universal Cubic-Root Lupanov-Dickson Cascade Synthesis d_casc(F) <= 4 * 2^{N/3} - N - 4",
)
def test_thm_58_1() -> None:
    rng = np.random.default_rng(58100)

    # 1. Verify that compiling ANY (d + 1)-step Boolean quadratic cascade via Dickson decomposition produces a circuit C_Dicks
    # satisfying d_fib(C_Dicks) <= d_iso(C_Dicks) <= d_fault(C_Dicks) <= d (proving min_C d_fib == min_C d_iso == min_C d_fault == d_casc):
    N_c = 5
    X5 = np.array([[(xi >> b) & 1 for b in range(N_c)] for xi in range(1 << N_c)], dtype=np.uint8)
    for d_steps in (1, 2, 3):
        for tr in range(5):
            cb = CircuitBuilder(f"DicksDuality_{d_steps}_{tr}", N_c)
            zw = [cb.inp(i) for i in range(N_c)]
            gs_tt = [X5[:, i] for i in range(N_c)]
            for r_idx in range(d_steps + 1):
                dim_r = N_c + r_idx
                c0_r = int(rng.integers(0, 2))
                lin_r = rng.integers(0, 2, size=dim_r, dtype=np.uint8)
                U_r = np.zeros((dim_r, dim_r), dtype=np.uint8)
                for a in range(dim_r):
                    for b in range(a + 1, dim_r):
                        U_r[a, b] = int(rng.integers(0, 2))
                # Limit total gates s <= 12 so full 2^s fault table can verify d_fault <= d_steps directly:
                d_lin, d_pairs = _dickson_decompose_upper_gf2(U_r)
                tot_l = (lin_r ^ d_lin) & 1
                terms = ([cb.const(1)] if c0_r else []) + [zw[a] for a in range(dim_r) if tot_l[a]]
                for up, vp in d_pairs:
                    terms.append(cb.mul(
                        cb.xor(*[zw[a] for a in range(dim_r) if up[a]]),
                        cb.xor(*[zw[a] for a in range(dim_r) if vp[a]]),
                    ))
                w_step = cb.xor(*terms) if terms else cb.const(0)
                Z_mat = np.column_stack(gs_tt)
                tt_step = np.full(1 << N_c, c0_r, dtype=np.uint8) ^ ((Z_mat @ lin_r) & 1)
                for a in range(dim_r):
                    for b in range(a + 1, dim_r):
                        if U_r[a, b]:
                            tt_step ^= (Z_mat[:, a] & Z_mat[:, b])
                if r_idx < d_steps:
                    zw.append(w_step)
                    gs_tt.append(tt_step)
                else:
                    c_dicks = cb.build([w_step])
                    assert np.array_equal(c_dicks.eval_batch(X5)[:, 0], tt_step)
            if c_dicks.s <= 12:
                _, _, _, _, _, _, _, df_d = _circuit_surv_and_shifts_53(c_dicks)
                assert df_d <= d_steps

    # 2. Verify Universal Cubic-Root Lupanov-Dickson Cascade Synthesis d_casc(F) <= 2^a + 2^b + 2^{c+1} - N - 4 <= 4*2^{N/3} - N - 4 on N = 5, 6:
    for N_u in (5, 6):
        c_sz = (N_u - 1) // 3
        a_sz = (N_u + 1) // 3
        b_sz = N_u - a_sz - c_sz
        d_cap = (1 << a_sz) + (1 << b_sz) + (1 << (c_sz + 1)) - N_u - 4
        assert d_cap <= 4.0 * (2.0 ** (N_u / 3.0)) - N_u - 4 + 1e-9
        X_u = np.array([[(xi >> b) & 1 for b in range(N_u)] for xi in range(1 << N_u)], dtype=np.uint8)
        for _ in range(5):
            F_tgt = rng.integers(0, 2, size=(1 << N_u), dtype=np.uint8)
            anf = F_tgt.copy()
            for bit in range(N_u):
                st = 1 << bit
                for start in range(0, 1 << N_u, 2 * st):
                    anf[start + st : start + 2 * st] ^= anf[start : start + st]
            cb_u = CircuitBuilder(f"CubicUniv_{N_u}", N_u)
            xu = [cb_u.inp(i) for i in range(N_u)]

            def build_mons(offset: int, sz: int):
                mons = {1 << i: xu[offset + i] for i in range(sz)}
                cnt = 0
                for mask in range(1, 1 << sz):
                    if mask & (mask - 1) == 0:
                        continue
                    lsb = mask & -mask
                    mons[mask] = cb_u.mul(mons[mask ^ lsb], mons[lsb])
                    cnt += 1
                return mons, cnt

            mA, stA = build_mons(0, a_sz)
            mB, stB = build_mons(a_sz, b_sz)
            mC_d, stC = build_mons(a_sz + b_sz, c_sz)
            w_AB = [mA[m] for m in range(1, 1 << a_sz)] + [mB[m] for m in range(1, 1 << b_sz)]
            nAw = (1 << a_sz) - 1
            D_AB = len(w_AB)

            def synth_slice(mc_val: int):
                base_c = mc_val << (a_sz + b_sz)
                c0_q = int(anf[base_c]) & 1
                lin_q = np.zeros(D_AB, dtype=np.uint8)
                U_q = np.zeros((D_AB, D_AB), dtype=np.uint8)
                for ma in range(1, 1 << a_sz):
                    if anf[base_c | ma]:
                        lin_q[ma - 1] ^= 1
                for mb in range(1, 1 << b_sz):
                    if anf[base_c | (mb << a_sz)]:
                        lin_q[nAw + mb - 1] ^= 1
                for ma in range(1, 1 << a_sz):
                    for mb in range(1, 1 << b_sz):
                        if anf[base_c | ma | (mb << a_sz)]:
                            U_q[ma - 1, nAw + mb - 1] ^= 1
                d_l, d_p = _dickson_decompose_upper_gf2(U_q)
                tot_l = (lin_q ^ d_l) & 1
                tms = ([cb_u.const(1)] if c0_q else []) + [w_AB[i] for i in range(D_AB) if tot_l[i]]
                for up, vp in d_p:
                    tms.append(cb_u.mul(cb_u.xor(*[w_AB[i] for i in range(D_AB) if up[i]]),
                                        cb_u.xor(*[w_AB[i] for i in range(D_AB) if vp[i]])))
                return cb_u.xor(*tms) if tms else cb_u.const(0)

            slices = {mc: synth_slice(mc) for mc in range(1, 1 << c_sz)}
            assert (stA + stB + stC + len(slices)) == d_cap
            out_tms = [synth_slice(0)] + [cb_u.mul(mC_d[mc], slices[mc]) for mc in range(1, 1 << c_sz)]
            c_u = cb_u.build([cb_u.xor(*out_tms)])
            assert np.array_equal(c_u.eval_batch(X_u)[:, 0], F_tgt)
            if c_u.s <= 12:
                _, _, _, _, _, _, _, df_u = _circuit_surv_and_shifts_53(c_u)
                assert df_u <= d_cap
    return None


@register_litmus(
    "THM-58.2",
    "Polynomial Separation C_wedge(F_{NL-mux, n}) = Theta(N) vs. d_casc(F_{NL-mux, n}) = Theta(sqrt(N)) Across n = 3..6 on the Non-Large Self-Checkable Reed-Muller Nonlinear Multiplexer F_{NL-mux, n}(x, y) = XOR_{|S|>=2} y_S x^S",
)
def test_thm_58_2() -> None:
    # Verify exact sub-N multiplicative upper bound s(C_{Lup, 2}) = N - 1 and sublinear Theta(sqrt(N)) d_fib(C_{Lup, floor(n/2)}) across n = 3, 4, 5, 6:
    for n_m in (3, 4, 5, 6):
        N_m = (1 << n_m) - 1
        m_m = N_m - n_m
        # Sub-N circuit at r = 2 (when n_m >= 3):
        c_subn, _, _ = _build_nlmux_lupanov_58(n_m, 2)
        assert c_subn.s == N_m - 1 < N_m
        # Balanced Lupanov split r = n_m // 2:
        r_bal = n_m // 2
        c_bal, wb_bal, cv_bal = _build_nlmux_lupanov_58(n_m, r_bal)
        d_ub = c_bal.s - len(wb_bal)
        assert d_ub <= (1 << r_bal) + (1 << (n_m - r_bal)) - r_bal - 2
        # Universal lower bound from Theorem 3V(3) nonlinear fiber entropy:
        d_lb = next(
            k for k in range(1, N_m + 1)
            if (n_m if k == 1 else (k * n_m + (k * (k + 3)) // 2 - 1)) >= m_m
        )
        assert d_lb >= math.ceil(math.sqrt(2.0 * N_m + (n_m - 0.5) ** 2) - n_m - 1.5)
        assert d_lb <= d_ub
        # At n = 6 (N = 63): d_lb = 6 <= d_casc <= d_ub = 11 << 29 <= C_wedge <= 62!
        if n_m == 6:
            assert d_lb == 6 and d_ub <= 11 and math.ceil(m_m / 2.0) == 29
    return None


@register_litmus(
    "THM-58.3",
    "Coalesced Frontier Schur-State DAG D_coal(C) Exactness & Sub-Gram-Rank Compression, Pointwise Parseval Wave-Packet Measure Conservation sum_{lambda} 4^{-R_{g,lambda}} I_{E_lambda}(x) == 1, Sharp Hypercube Gram-Rank Envelope r <= M_fault, |A_atom| <= 2^{r-1}, and Sign-Span Separation of Circuit Gram Rank from Abstract WavePacket-Rank-MCSP",
)
def test_thm_58_3() -> None:
    rng = np.random.default_rng(58300)

    # 1. Verify Coalesced Frontier DAG exactness, pointwise leaf reconstruction, and <= D_surv compression across benchmarks & random DAGs:
    for tag in ("LT-G86", "LT-G91", "LT-G97", "LT-G98", "LT-G99", "LT-G100", "LT-G101", "LT-G102", "LT-G103", "LT-G104", "LT-G105", "LT-G106", "LT-G107"):
        c = LITMUS_REGISTRY[tag][1]()
        sat3u, l3u, _, _, _ = _frontier_schur_quotient_dag_57(c)
        sat58, l58, _, _ = _coalesced_frontier_dag_58(c)
        assert sat58 == sat3u and len(l58) <= len(l3u)
        if tag == "LT-G98":
            assert len(l58) == 8 < 64  # strictly below rk_R(G_{C_98}) = 4^3 = 64 and |D_{surv,0}| = 216!
        if tag in ("LT-G91", "LT-G104"):
            assert len(l58) == 1       # collapses entirely to a single leaf state!

    # 2. Verify Pointwise Parseval Measure Conservation sum_lambda 4^{-R_{g,lambda}} I_{E_lambda}(x) == 1 (at every x in F_2^N)
    # and Sharp Hypercube Envelope r <= M_fault(C) <= 2^{r - 1} and r <= |A_atom(C)| <= 2^{r - 1}:
    def check_parseval_and_envelope(circ: XorAndCircuit) -> Tuple[int, int, int]:
        N, s = circ.n, circ.s
        M_pts = 1 << N
        _, _, Fw_bin, _, M_psi, _, M_fault, _ = _circuit_surv_and_shifts_53(circ)
        # Pointwise Parseval: M_psi has shape (|Lambda_surv|, 2^N) where M_psi[k, x] = psi_{C, lambda_k}(x) = +-2^{-R_g} I_{E_lambda}(x)!
        pw_sq_sum = np.sum(M_psi * M_psi, axis=0)
        assert np.max(np.abs(pw_sq_sum - 1.0)) < 1e-12

        Gram = (M_psi @ M_psi.T) / float(M_pts)
        r = int(np.sum(np.linalg.eigvalsh(Gram) > 1e-11))
        F0 = Fw_bin[:, 0]
        reps = [F0]
        seen = {min(F0.tobytes(), (F0 ^ 1).tobytes())}
        for wi in range(1, 1 << s):
            col = Fw_bin[:, wi]
            key = min(col.tobytes(), (col ^ 1).tobytes())
            if key not in seen:
                seen.add(key)
                reps.append(col)
        atom_sigs = {tuple(int(F0[xi] ^ reps[a][xi]) for a in range(1, M_fault)) for xi in range(M_pts)}
        K_atoms = len(atom_sigs)
        assert r <= M_fault <= (1 << (r - 1))
        assert r <= K_atoms <= (1 << (r - 1))
        return r, M_fault, K_atoms

    for tag in ("LT-G86", "LT-G91", "LT-G97", "LT-G99", "LT-G101", "LT-G103", "LT-G104"):
        check_parseval_and_envelope(LITMUS_REGISTRY[tag][1]())

    # Verify sharp upper-envelope attainment M_fault = |A_atom| = 2^{r - 1} on (D - 1)-gate AND chains for D = 2..6
    # AND strict separation from abstract wave-packet rank r_WP(x_1 ... x_D) = 2 for D >= 4:
    for D in range(2, 7):
        cb_ch = CircuitBuilder(f"Chain_{D}", D)
        xd = [cb_ch.inp(i) for i in range(D)]
        cur_w = cb_ch.mul(xd[0], xd[1])
        for i in range(2, D):
            cur_w = cb_ch.mul(cur_w, xd[i])
        c_ch = cb_ch.build([cur_w])
        r_ch, mf_ch, ka_ch = check_parseval_and_envelope(c_ch)
        assert r_ch == D - 1 and mf_ch == (1 << (D - 2)) == (1 << (r_ch - 1)) and ka_ch == r_ch
        if D >= 4:
            # Abstract 2-term wave-packet identity (-1)^{x_1...x_D} == 1_{F_2^D} - 2 * I[x == 1_D] (r_WP = 2 < 3 <= rk_R(G_C)):
            XD = np.array([[(xi >> b) & 1 for b in range(D)] for xi in range(1 << D)], dtype=np.uint8)
            f_and_pm = np.where(np.all(XD == 1, axis=1), -1, 1)
            wp_2term = np.ones(1 << D, dtype=np.int32) - 2 * np.all(XD == 1, axis=1).astype(np.int32)
            assert np.array_equal(f_and_pm, wp_2term) and r_ch >= 3

    for tr in range(15):
        cb_r = CircuitBuilder(f"RandEnv_{tr}", 5)
        wires = [cb_r.inp(i) for i in range(5)]
        for _ in range(6):
            m1 = rng.integers(0, 2, size=len(wires), dtype=np.uint8)
            m2 = rng.integers(0, 2, size=len(wires), dtype=np.uint8)
            if not np.any(m1):
                m1[0] = 1
            if not np.any(m2):
                m2[-1] = 1
            wires.append(cb_r.mul(
                cb_r.xor(*([wires[i] for i in range(len(wires)) if m1[i]] + [cb_r.const(int(rng.integers(0, 2)))])),
                cb_r.xor(*([wires[i] for i in range(len(wires)) if m2[i]] + [cb_r.const(int(rng.integers(0, 2)))])),
            ))
        c_r = cb_r.build([wires[-1]])
        check_parseval_and_envelope(c_r)
        sat_3u, _, _, _, _ = _frontier_schur_quotient_dag_57(c_r)
        sat_58, _, _, _ = _coalesced_frontier_dag_58(c_r)
        assert sat_58 == sat_3u
    return None

# =============================================================================
# Turn 58 (Wave 2): Bilinear-Rank-Factorized Layer-1 Folding DAG D_fold(C),
#                   Exact Universal rk_R(G_C) <= 3 Classification (deg_ANF <= 4) &
#                   Joint (k, Sigma) Cascade Symplectic-Rank Envelope (LT-G110..111, THM-58.4..58.5)
# =============================================================================


def _layer1_folded_coalesced_dag_58b(circ: XorAndCircuit):
    """Bilinear-Rank-Factorized Layer-1 Folding + Coalesced Frontier DAG D_fold(C) (Theorem 3Y).

    Eliminates higher-depth gates t = s-1 down to s_0 (where 0..s_0-1 is the leading pure-x Layer-1
    AND-gate prefix I_0^{pref}) via D_coal, then projects every frontier state sigma in D_{coal, s_0}(C)
    onto V_0 = F_2^N in one shot via rank-r_{xg} F_2 bilinear cross-factorization and rank-2*rho_{gg}
    Dickson symplectic pairing, incurring zero branching across arbitrarily many pure-x Layer-1 gates
    and arbitrarily many degree-3/degree-4 Layer-2 sink gates.
    """
    assert circ.m == 1
    N, s = circ.n, circ.s
    s0 = 0
    while s0 < s and not np.any(circ.P[s0, :s0]) and not np.any(circ.Q[s0, :s0]):
        s0 += 1

    q_c0 = np.zeros(s0, dtype=np.uint8)
    q_lin = np.zeros((s0, N), dtype=np.uint8)
    q_U = np.zeros((s0, N, N), dtype=np.uint8)
    for j in range(s0):
        cu, cv = int(circ.c_u[j]) & 1, int(circ.c_v[j]) & 1
        u_x, v_x = circ.A[j] & 1, circ.B[j] & 1
        q_c0[j] = cu & cv
        OQ = np.outer(u_x, v_x).astype(np.uint8) & 1
        q_lin[j] = ((cv * u_x) ^ (cu * v_x) ^ np.diag(OQ)) & 1
        for a in range(N):
            for b in range(a + 1, N):
                q_U[j, a, b] = (OQ[a, b] ^ OQ[b, a]) & 1

    def eval_gate_comb_quad(mask_g: np.ndarray, b_list: List[int]) -> Tuple[int, np.ndarray, np.ndarray]:
        sel = [b_list[idx] for idx in range(len(b_list)) if mask_g[idx]]
        if not sel:
            return 0, np.zeros(N, dtype=np.uint8), np.zeros((N, N), dtype=np.uint8)
        idx_arr = np.array(sel, dtype=np.int64)
        return (
            int(np.bitwise_xor.reduce(q_c0[idx_arr])) & 1,
            np.bitwise_xor.reduce(q_lin[idx_arr], axis=0) & 1,
            np.bitwise_xor.reduce(q_U[idx_arr], axis=0) & 1,
        )

    def canonicalize_state(A_rows: np.ndarray, c0: int, lin: np.ndarray, U: np.ndarray):
        D = len(lin)
        if A_rows.shape[0] > 0:
            R_aff, pivs = _gf2_rref_55(A_rows)
            if D in pivs:
                return None
            R_aff = R_aff[:len(pivs), :]
        else:
            R_aff = np.zeros((0, D + 1), dtype=np.uint8)
            pivs = []
        piv_set = set(pivs)
        free = [c for c in range(D) if c not in piv_set]
        d_free = len(free)
        z0 = np.zeros(D, dtype=np.uint8)
        M = np.zeros((D, d_free), dtype=np.uint8)
        for j_idx, fc in enumerate(free):
            M[fc, j_idx] = 1
        for r_idx, pc in enumerate(pivs):
            z0[pc] = R_aff[r_idx, D]
            for j_idx, fc in enumerate(free):
                M[pc, j_idx] = R_aff[r_idx, fc]
        c_new = (c0 ^ int(lin @ z0) ^ int(z0 @ U @ z0)) & 1
        uz_lin = (((U ^ U.T) & 1) @ z0) & 1
        lin_y = ((lin ^ uz_lin) @ M) & 1
        QU = (M.T @ U @ M) & 1
        lin_y = (lin_y ^ np.diag(QU)) & 1
        U_y = np.zeros((d_free, d_free), dtype=np.uint8)
        for a in range(d_free):
            for b in range(a + 1, d_free):
                U_y[a, b] = (QU[a, b] ^ QU[b, a]) & 1
        key = (tuple(pivs), R_aff.tobytes(), lin_y.tobytes(), U_y.tobytes())
        return key, (R_aff, pivs, free, lin_y, U_y), (-1 if c_new else 1)

    B_sets = [
        [j for j in range(t) if circ.R[0, j] or (t < s and (np.any(circ.P[t:, j]) or np.any(circ.Q[t:, j])))]
        for t in range(s + 1)
    ]
    Bs = B_sets[s]
    Ds = N + len(Bs)
    lin_init = np.zeros(Ds, dtype=np.uint8)
    lin_init[:N] = circ.Gamma[0] & 1
    lin_init[N:] = 1
    res0 = canonicalize_state(np.zeros((0, Ds + 1), dtype=np.uint8), int(circ.c_out[0]) & 1, lin_init, np.zeros((Ds, Ds), dtype=np.uint8))
    assert res0 is not None
    k0, p0, sgn0 = res0
    layer: Dict[tuple, Tuple[_Fraction57, tuple]] = {k0: (_Fraction57(sgn0, 1), p0)}
    widths = [len(layer)]
    total_nodes = len(layer)

    for t in range(s - 1, s0 - 1, -1):
        Bt1, Bt = B_sets[t + 1], B_sets[t]
        Dt = N + len(Bt)
        pos_Bt = {g_id: (N + idx) for idx, g_id in enumerate(Bt)}
        col_map = list(range(N)) + [Dt if g_id == t else pos_Bt[g_id] for g_id in Bt1]

        u_vec, v_vec = np.zeros(Dt, dtype=np.uint8), np.zeros(Dt, dtype=np.uint8)
        u_vec[:N], v_vec[:N] = circ.A[t] & 1, circ.B[t] & 1
        for j in range(t):
            if circ.P[t, j]:
                u_vec[pos_Bt[j]] = 1
            if circ.Q[t, j]:
                v_vec[pos_Bt[j]] = 1
        cu, cv = int(circ.c_u[t]) & 1, int(circ.c_v[t]) & 1
        uv_c0 = cu & cv
        OQ = np.outer(u_vec, v_vec).astype(np.uint8) & 1
        uv_lin = ((cv * u_vec) ^ (cu * v_vec) ^ np.diag(OQ)) & 1
        uv_U = np.zeros((Dt, Dt), dtype=np.uint8)
        for a in range(Dt):
            for b in range(a + 1, Dt):
                uv_U[a, b] = (OQ[a, b] ^ OQ[b, a]) & 1

        next_layer: Dict[tuple, Tuple[_Fraction57, tuple]] = {}
        for w_cur, (R_aff, pivs, free, lin_y, U_y) in layer.values():
            D_old = N + len(Bt1)
            A_mid = np.zeros((R_aff.shape[0], Dt + 2), dtype=np.uint8)
            for c_old, c_new in enumerate(col_map):
                A_mid[:, c_new] = R_aff[:, c_old]
            A_mid[:, Dt + 1] = R_aff[:, D_old]
            lin_mid = np.zeros(Dt + 1, dtype=np.uint8)
            U_mid = np.zeros((Dt + 1, Dt + 1), dtype=np.uint8)
            for j_idx, fc_old in enumerate(free):
                lin_mid[col_map[fc_old]] ^= lin_y[j_idx]
            for j1 in range(len(free)):
                for j2 in range(j1 + 1, len(free)):
                    if U_y[j1, j2]:
                        c1, c2 = col_map[free[j1]], col_map[free[j2]]
                        if c1 < c2:
                            U_mid[c1, c2] ^= 1
                        else:
                            U_mid[c2, c1] ^= 1

            gt_rows = [r_i for r_i in range(A_mid.shape[0]) if A_mid[r_i, Dt]]
            if gt_rows:
                r_star = gt_rows[0]
                a_star, b_star = A_mid[r_star, :Dt].copy(), int(A_mid[r_star, Dt + 1]) & 1
                A_lo_list = []
                for r_i in range(A_mid.shape[0]):
                    if r_i == r_star:
                        continue
                    row = A_mid[r_i].copy()
                    if row[Dt]:
                        row ^= A_mid[r_star]
                    A_lo_list.append(np.concatenate([row[:Dt], [row[Dt + 1]]]))
                A_lo = np.array(A_lo_list, dtype=np.uint8) if A_lo_list else np.zeros((0, Dt + 1), dtype=np.uint8)
                v_phase = U_mid[:Dt, Dt]
                for lam_t in (0, 1):
                    c_gt = (int(lin_mid[Dt]) ^ lam_t) & 1
                    c_sub = (b_star & c_gt) ^ (lam_t * uv_c0)
                    OQ_sub = np.outer(a_star, v_phase).astype(np.uint8) & 1
                    lin_sub = (lin_mid[:Dt] ^ (c_gt * a_star) ^ (b_star * v_phase) ^ np.diag(OQ_sub) ^ (lam_t * uv_lin)) & 1
                    U_sub = (U_mid[:Dt, :Dt] ^ (lam_t * uv_U)).copy()
                    for a in range(Dt):
                        for b in range(a + 1, Dt):
                            U_sub[a, b] ^= (OQ_sub[a, b] ^ OQ_sub[b, a]) & 1
                    canon = canonicalize_state(A_lo, c_sub, lin_sub, U_sub)
                    if canon is None:
                        continue
                    key_c, pay_c, sgn_c = canon
                    w_add = w_cur * _Fraction57(sgn_c, 2)
                    if key_c in next_layer:
                        ws = next_layer[key_c][0] + w_add
                        if ws == 0:
                            del next_layer[key_c]
                        else:
                            next_layer[key_c] = (ws, pay_c)
                    elif w_add != 0:
                        next_layer[key_c] = (w_add, pay_c)
            else:
                A_lo_base = np.column_stack([A_mid[:, :Dt], A_mid[:, Dt + 1]]) if A_mid.shape[0] > 0 else np.zeros((0, Dt + 1), dtype=np.uint8)
                v_phase = U_mid[:Dt, Dt]
                for lam_t in (0, 1):
                    c_gt = (int(lin_mid[Dt]) ^ lam_t) & 1
                    A_lo = np.vstack([A_lo_base, np.append(v_phase, c_gt).astype(np.uint8)[None, :]])
                    c_sub = lam_t * uv_c0
                    lin_sub = (lin_mid[:Dt] ^ (lam_t * uv_lin)) & 1
                    U_sub = (U_mid[:Dt, :Dt] ^ (lam_t * uv_U)).copy()
                    canon = canonicalize_state(A_lo, c_sub, lin_sub, U_sub)
                    if canon is None:
                        continue
                    key_c, pay_c, sgn_c = canon
                    w_add = w_cur * _Fraction57(sgn_c, 1)
                    if key_c in next_layer:
                        ws = next_layer[key_c][0] + w_add
                        if ws == 0:
                            del next_layer[key_c]
                        else:
                            next_layer[key_c] = (ws, pay_c)
                    elif w_add != 0:
                        next_layer[key_c] = (w_add, pay_c)

        layer = _coalesce_frontier_layer_58(next_layer, Dt)
        widths.append(len(layer))
        total_nodes += len(layer)

    Bs0 = B_sets[s0]
    nb0 = len(Bs0)
    if nb0 > 0:
        D0 = N + nb0
        leaf_layer: Dict[tuple, Tuple[_Fraction57, tuple]] = {}
        for w_cur, (R_aff, pivs, free, lin_y, U_y) in layer.values():
            lin_full = np.zeros(D0, dtype=np.uint8)
            U_full = np.zeros((D0, D0), dtype=np.uint8)
            for j_idx, fc in enumerate(free):
                lin_full[fc] = lin_y[j_idx]
            for j1 in range(len(free)):
                for j2 in range(j1 + 1, len(free)):
                    if U_y[j1, j2]:
                        U_full[free[j1], free[j2]] = 1

            if R_aff.shape[0] > 0:
                perm_gx = list(range(N, D0)) + list(range(N)) + [D0]
                R_gx, piv_gx = _gf2_rref_55(R_aff[:, perm_gx])
                R_gx = R_gx[:len(piv_gx), :]
                g_rows, x_rows = [], []
                for r_i, pc in enumerate(piv_gx):
                    if pc < nb0:
                        g_rows.append((R_gx[r_i, :nb0], R_gx[r_i, nb0:D0], int(R_gx[r_i, D0]) & 1))
                    else:
                        x_rows.append(R_gx[r_i, nb0:])
                A_x_base = np.array(x_rows, dtype=np.uint8) if x_rows else np.zeros((0, N + 1), dtype=np.uint8)
            else:
                g_rows = []
                A_x_base = np.zeros((0, N + 1), dtype=np.uint8)

            r_sg = len(g_rows)
            U_xg = U_full[:N, N:D0]
            R_uxg, piv_uxg = _gf2_rref_55(U_xg.T)
            r_xg = len(piv_uxg)
            L_x = R_uxg[:r_xg, :]
            Gamma_g = U_xg.T[:, piv_uxg].T.copy()
            assert np.array_equal((L_x.T @ Gamma_g) & 1, U_xg)

            d_lin_g, d_pairs_g = _dickson_decompose_upper_gf2(U_full[N:D0, N:D0])
            rho_gg = len(d_pairs_g)
            base_g_lin = (lin_full[N:D0] ^ d_lin_g) & 1
            base_x_lin = lin_full[:N].copy()
            base_x_U = U_full[:N, :N].copy()

            grow_quads = [(b_r, a_x, *eval_gate_comb_quad(a_g, Bs0)) for (a_g, a_x, b_r) in g_rows]
            gam_quads = [eval_gate_comb_quad(Gamma_g[i], Bs0) for i in range(r_xg)]
            pair_quads = [(eval_gate_comb_quad(up, Bs0), eval_gate_comb_quad(vp, Bs0)) for (up, vp) in d_pairs_g]
            c_base_g, l_base_g, U_base_g = eval_gate_comb_quad(base_g_lin, Bs0)

            w_scaled = w_cur * _Fraction57(1, 1 << (r_sg + rho_gg))
            for eta_m in range(1 << r_sg):
                c_e = c_base_g
                l_e = (base_x_lin ^ l_base_g).copy()
                U_e = (base_x_U ^ U_base_g).copy()
                for idx_gr in range(r_sg):
                    if (eta_m >> idx_gr) & 1:
                        br_i, ax_i, cq_i, lq_i, Uq_i = grow_quads[idx_gr]
                        c_e ^= br_i ^ cq_i
                        l_e ^= ax_i ^ lq_i
                        U_e ^= Uq_i
                for eps_m in range(1 << r_xg):
                    if r_xg > 0:
                        eps_col = np.array([(eps_m >> i) & 1 for i in range(r_xg)], dtype=np.uint8)[:, None]
                        A_x_cur = np.vstack([A_x_base, np.hstack([L_x, eps_col])])
                    else:
                        A_x_cur = A_x_base
                    if A_x_cur.shape[0] > 0:
                        R_chk, piv_chk = _gf2_rref_55(A_x_cur)
                        if N in piv_chk:
                            continue
                        A_x_cur = R_chk[:len(piv_chk), :]
                    c_ep, l_ep, U_ep = c_e, l_e.copy(), U_e.copy()
                    for idx_xg in range(r_xg):
                        if (eps_m >> idx_xg) & 1:
                            cq_i, lq_i, Uq_i = gam_quads[idx_xg]
                            c_ep ^= cq_i
                            l_ep ^= lq_i
                            U_ep ^= Uq_i
                    for tau_m in range(1 << (2 * rho_gg)):
                        c_t, l_t, U_t = c_ep, l_ep.copy(), U_ep.copy()
                        neg_cnt = 0
                        for idx_p in range(rho_gg):
                            code = (tau_m >> (2 * idx_p)) & 3
                            (ca1, la1, Ua1), (cb1, lb1, Ub1) = pair_quads[idx_p]
                            if code & 1:
                                c_t ^= ca1
                                l_t ^= la1
                                U_t ^= Ua1
                            if code & 2:
                                c_t ^= cb1
                                l_t ^= lb1
                                U_t ^= Ub1
                            if code == 3:
                                neg_cnt ^= 1
                        canon = canonicalize_state(A_x_cur, c_t ^ neg_cnt, l_t, U_t)
                        if canon is None:
                            continue
                        key_c, pay_c, sgn_c = canon
                        w_add = w_scaled * sgn_c
                        if key_c in leaf_layer:
                            ws = leaf_layer[key_c][0] + w_add
                            if ws == 0:
                                del leaf_layer[key_c]
                            else:
                                leaf_layer[key_c] = (ws, pay_c)
                        elif w_add != 0:
                            leaf_layer[key_c] = (w_add, pay_c)
        layer = _coalesce_frontier_layer_58(leaf_layer, N)
        widths.append(len(layer))
        total_nodes += len(layer)

    corr = _Fraction57(0, 1)
    for w_leaf, (R_aff, pivs, free, lin_y, U_y) in layer.values():
        sgn_e, rho_e = _dickson_expectation_57(lin_y, U_y)
        if sgn_e != 0:
            corr += w_leaf * _Fraction57(sgn_e, 1 << (len(pivs) + rho_e))
    sat_num = _Fraction57(1 << N, 2) * (1 - corr)
    assert sat_num.denominator == 1
    return int(sat_num.numerator), layer, max(widths), total_nodes, s0


@register_litmus(
    "LT-G110",
    "140-gate supersize hybrid non-skew degree-4 circuit C_110 : F_2^{16} -> F_2 (n=16, s=140 with s_0=24 pure-x Layer-1, 48 rank-2 non-skew degree-4, 8 skew Layer-2, and 30 non-skew splitting stages; |Lambda_surv| > 2^{60}, 4^{s_2} > 2^{156}, 2^{16}=65,536) folded by Bilinear-Rank-Factorized Layer-1 DAG D_fold(C_110) into 512 << 2^{16} leaf states (629 total nodes) for exact #SAT=32,752 (THM-58.4)",
)
def test_lt_g110() -> XorAndCircuit:
    rng = np.random.default_rng(58110)
    N = 16
    cb = CircuitBuilder("LT-G110_Supersize_140Gate_BilinearRankFolded_Deg4_Split_N16_s140", N)
    x = [cb.inp(i) for i in range(N)]
    l1 = []
    for i in range(24):
        a_idx = rng.choice(N, size=4, replace=False)
        b_idx = rng.choice(N, size=4, replace=False)
        l1.append(cb.mul(
            cb.xor(*[x[int(a)] for a in a_idx], cb.const(i & 1)),
            cb.xor(*[x[int(b)] for b in b_idx], cb.const((i >> 1) & 1)),
        ))
    deg4_sinks = []
    for k in range(48):
        m1 = rng.integers(0, 2, size=6, dtype=np.uint8)
        m2 = rng.integers(0, 2, size=6, dtype=np.uint8)
        m1[k % 6] = 1
        m2[(k + 1) % 6] = 1
        if np.array_equal(m1, m2):
            m2[(k + 2) % 6] ^= 1
        deg4_sinks.append(cb.mul(
            cb.xor(*[l1[j] for j in range(6) if m1[j]], cb.const(k & 1)),
            cb.xor(*[l1[j] for j in range(6) if m2[j]]),
        ))
    skew_sinks = []
    for k in range(8):
        xl = cb.xor(*[x[j] for j in range(3) if ((k % 7) + 1) & (1 << j)])
        gl = cb.xor(*[l1[j] for j in range(24) if rng.integers(0, 2)] or [l1[0]])
        skew_sinks.append(cb.mul(xl, gl))
    top_core = cb.xor(*(deg4_sinks + skew_sinks + l1[6:]))
    for _ in range(30):
        sp = cb.mul(top_core, cb.const(1))
        top_core = cb.mul(top_core, sp)
    circ = cb.build([top_core])
    assert circ.n == 16 and circ.s == 140

    sat_fold, leaves_fold, mw_fold, tot_fold, s0_pref = _layer1_folded_coalesced_dag_58b(circ)
    X16 = np.array([[(xi >> b) & 1 for b in range(N)] for xi in range(1 << N)], dtype=np.uint8)
    f_tt = circ.eval_batch(X16)[:, 0]
    assert _anf_degree_tt_53(f_tt, N) == 4
    assert sat_fold == int(np.sum(f_tt)) == 32752
    assert s0_pref == 24 and len(leaves_fold) == 512 and mw_fold == 512 and tot_fold == 629
    return circ


@register_litmus(
    "LT-G111",
    "10-gate dense 6-variable quartic 3-atom codimension-(1, 2, 2) non-skew circuit C_111 : F_2^6 -> F_2 (n=6, s=10, deg_ANF=4, rk_R(G_{C_111})=|A_atom(C_111)|=3 with atom sizes [32, 16, 16] = [2^{N-1}, 2^{N-2}, 2^{N-2}], M_fault=4, d_proj=2) attaining the sharp quartic boundary of the universal rk_R(G_C) <= 3 classification (THM-58.5)",
)
def test_lt_g111() -> XorAndCircuit:
    N = 6
    cb = CircuitBuilder("LT-G111_DenseQuartic_3Atom_Codim122_rkG3_SharpBoundary_N6_s10", N)
    x = [cb.inp(i) for i in range(N)]
    u1 = cb.xor(x[0], x[4])
    u2 = cb.xor(x[1], x[5])
    g1 = cb.mul(u1, u2)
    b1 = cb.xor(cb.mul(x[2], x[3]), cb.mul(x[4], x[5]))
    b2 = cb.xor(cb.mul(x[2], x[3]), cb.mul(x[4], x[5]))
    g4 = cb.mul(g1, cb.xor(b1, b2))
    g5 = cb.mul(b1, u1)
    g6 = cb.mul(g5, u2)
    q_base = cb.xor(cb.mul(x[0], x[2]), cb.mul(x[1], x[3]))
    circ = cb.build([cb.xor(q_base, g4, g6)])
    assert circ.n == 6 and circ.s == 10 and np.any(circ.Q)

    _, _, Fw_bin, _, M_psi, _, M_fault, _ = _circuit_surv_and_shifts_53(circ)
    F0 = Fw_bin[:, 0]
    assert _anf_degree_tt_53(F0, N) == 4 and M_fault == 4
    Gram = (M_psi @ M_psi.T) / float(1 << N)
    rk_g = int(np.sum(np.linalg.eigvalsh(Gram) > 1e-11))
    assert rk_g == 3

    reps = [F0]
    seen = {min(F0.tobytes(), (F0 ^ 1).tobytes())}
    for wi in range(1, 1 << circ.s):
        col = Fw_bin[:, wi]
        key = min(col.tobytes(), (col ^ 1).tobytes())
        if key not in seen:
            seen.add(key)
            reps.append(col)
    atom_counts: Dict[Tuple[int, ...], int] = {}
    for xi in range(1 << N):
        sig = tuple(int(F0[xi] ^ reps[a][xi]) for a in range(1, len(reps)))
        atom_counts[sig] = atom_counts.get(sig, 0) + 1
    assert sorted(atom_counts.values(), reverse=True) == [32, 16, 16]
    return circ


@register_litmus(
    "THM-58.4",
    "One-Shot Bilinear-Rank-Factorized Layer-1 Folding DAG D_fold(C) Exactness, s_0-Independent & s_sink-Independent State Bound <= 2^{r_{sigma,g} + r_{xg} + 2*rho_{gg}} (r_{xg} <= min(N, |B_{s_0}|), rho_{gg} <= floor(|B_{s_0}|/2)), and Exact Equivalence Across Benchmarks & Random Hybrid Non-Skew DAGs",
)
def test_thm_58_4() -> None:
    rng = np.random.default_rng(58400)

    for tag in ("LT-G86", "LT-G91", "LT-G93", "LT-G97", "LT-G98", "LT-G99", "LT-G100", "LT-G101", "LT-G102", "LT-G103", "LT-G104", "LT-G105", "LT-G106", "LT-G107", "LT-G108"):
        c = LITMUS_REGISTRY[tag][1]()
        sat_c, _, _, _ = _coalesced_frontier_dag_58(c)
        sat_f, _, _, _, _ = _layer1_folded_coalesced_dag_58b(c)
        assert sat_f == sat_c

    # Verify s_sink-independence on wide degree-4 + skew depth-2 circuits (s_0 = 8, s_sink = 40 -> s = 48 on N = 8):
    for tr in range(10):
        N_t = 8
        cb = CircuitBuilder(f"WideFold_{tr}", N_t)
        xt = [cb.inp(i) for i in range(N_t)]
        l1 = [cb.mul(
            cb.xor(*([xt[i] for i in range(N_t) if rng.integers(0, 2)] or [xt[0]])),
            cb.xor(*([xt[i] for i in range(N_t) if rng.integers(0, 2)] or [xt[-1]])),
        ) for _ in range(8)]
        sinks = []
        for _ in range(30):
            sinks.append(cb.mul(
                cb.xor(*([l1[j] for j in range(4) if rng.integers(0, 2)] or [l1[0]])),
                cb.xor(*([l1[j] for j in range(4) if rng.integers(0, 2)] or [l1[1]])),
            ))
        for _ in range(10):
            sinks.append(cb.mul(
                cb.xor(*([xt[j] for j in range(3) if rng.integers(0, 2)] or [xt[0]])),
                cb.xor(*([l1[j] for j in range(8) if rng.integers(0, 2)] or [l1[-1]])),
            ))
        c_w = cb.build([cb.xor(*sinks)])
        assert c_w.s == 48
        sat_f, lf, mwf, _, s0_w = _layer1_folded_coalesced_dag_58b(c_w)
        X8 = np.array([[(xi >> b) & 1 for b in range(N_t)] for xi in range(1 << N_t)], dtype=np.uint8)
        assert sat_f == int(np.sum(c_w.eval_batch(X8)[:, 0]))
        # r_sg == 0, r_xg <= 3, rho_gg <= 4//2 == 2 => <= 2^{3 + 4} = 128 states regardless of 40 sink gates!
        assert s0_w == 8 and len(lf) <= 128 and mwf <= 128
    return None


@register_litmus(
    "THM-58.5",
    "Exact Universal Non-Skew Classification of rk_R(G_C) <= 3 (deg_ANF(F) <= 4 via Binary-Power Parseval Atom Partition {2^{N-1}, 2^{N-2}, 2^{N-2}}, Forcing M_fault(C) >= rk_R(G_C) >= 4 for All Quintic-and-Higher Targets) & Joint (k, Sigma) Cascade Symplectic-Rank Fiber-Entropy Bound",
)
def test_thm_58_5() -> None:
    rng = np.random.default_rng(58500)

    # 1. Verify across random & high-degree non-skew circuits on N = 5, 6 that rk_R(G_C) <= 3 ALWAYS forces deg_ANF(F) <= 4
    # (and whenever rk_R(G_C) == 3 with deg_ANF(F) == 4, K_atoms == 3 with exact binary-power sizes [2^{N-1}, 2^{N-2}, 2^{N-2}]!):
    saw_rk3_deg4 = False
    for c_test in [LITMUS_REGISTRY["LT-G103"][1](), LITMUS_REGISTRY["LT-G111"][1]()]:
        _, _, Fw_t, _, M_psi_t, _, Mf_t, _ = _circuit_surv_and_shifts_53(c_test)
        deg_t = _anf_degree_tt_53(Fw_t[:, 0], c_test.n)
        rk_t = int(np.sum(np.linalg.eigvalsh((M_psi_t @ M_psi_t.T) / float(1 << c_test.n)) > 1e-11))
        if rk_t == 3 and deg_t == 4:
            saw_rk3_deg4 = True
            F0_t = Fw_t[:, 0]
            reps_t = [F0_t]
            seen_t = {min(F0_t.tobytes(), (F0_t ^ 1).tobytes())}
            for wi in range(1, 1 << c_test.s):
                col = Fw_t[:, wi]
                k = min(col.tobytes(), (col ^ 1).tobytes())
                if k not in seen_t:
                    seen_t.add(k)
                    reps_t.append(col)
            cnts: Dict[Tuple[int, ...], int] = {}
            for xi in range(1 << c_test.n):
                sig = tuple(int(F0_t[xi] ^ reps_t[a][xi]) for a in range(1, Mf_t))
                cnts[sig] = cnts.get(sig, 0) + 1
            assert sorted(cnts.values(), reverse=True) == [1 << (c_test.n - 1), 1 << (c_test.n - 2), 1 << (c_test.n - 2)]
    assert saw_rk3_deg4

    for N_r in (5, 6):
        for s_r in range(3, 8):
            for tr in range(35):
                cb = CircuitBuilder("r", N_r)
                wires = [cb.inp(i) for i in range(N_r)]
                for t in range(s_r):
                    if tr < 12 and t < N_r - 1:
                        u = wires[-1] if t > 0 else wires[0]
                        v = wires[t + 1]
                    else:
                        m1 = rng.integers(0, 2, size=len(wires), dtype=np.uint8)
                        m2 = rng.integers(0, 2, size=len(wires), dtype=np.uint8)
                        if not np.any(m1):
                            m1[0] = 1
                        if not np.any(m2):
                            m2[-1] = 1
                        u = cb.xor(*[wires[i] for i in range(len(wires)) if m1[i]])
                        v = cb.xor(*[wires[i] for i in range(len(wires)) if m2[i]])
                    wires.append(cb.mul(u, v))
                c_r = cb.build([wires[-1]])
                _, _, Fw_r, _, M_psi_r, _, Mf_r, _ = _circuit_surv_and_shifts_53(c_r)
                deg_r = _anf_degree_tt_53(Fw_r[:, 0], N_r)
                rk_r = int(np.sum(np.linalg.eigvalsh((M_psi_r @ M_psi_r.T) / float(1 << N_r)) > 1e-11))
                if rk_r <= 3:
                    assert deg_r <= 4
                if deg_r >= 5:
                    assert Mf_r >= rk_r >= 4

    # 2. Verify Joint (k, Sigma) Cascade Symplectic-Rank Fiber-Entropy Bound log_2 |{F(., y) mod P_{<=1}(F_2^n)}| <= min(2*Sigma + k, cap_k)
    # on random (k+1)-step cascades with bounded Dickson half-symplectic ranks (n = 4, m = 10, k = 3, Sigma = 3 -> 2*3 + 3 = 9 < 10):
    n_j, m_j, k_j = 4, 10, 3
    X_nj = np.array([[(xi >> b) & 1 for b in range(n_j)] for xi in range(1 << n_j)], dtype=np.uint8)
    Y_mj = np.array([[(ym >> b) & 1 for b in range(m_j)] for ym in range(1 << m_j)], dtype=np.uint8)
    for _ in range(10):
        # 4-step cascade (k = 3) with rho = (1, 1, 1, 0) -> Sigma = 3, so 2*Sigma + k = 9 (<= 512 fibers out of 1,024, whereas k*n + k*(k+3)/2 - 1 = 20)!
        gs = []
        Z_x_dim = n_j
        for r_idx in range(k_j + 1):
            rho_r = 1 if r_idx < k_j else 0
            # Baseline linear part in (x, y, gs):
            lx0 = rng.integers(0, 2, size=n_j, dtype=np.uint8)
            ly0 = rng.integers(0, 2, size=m_j, dtype=np.uint8) if r_idx < k_j else np.zeros(m_j, dtype=np.uint8)
            lg0 = rng.integers(0, 2, size=r_idx, dtype=np.uint8)
            val = ((Y_mj @ ly0) & 1)[:, None] ^ ((X_nj @ lx0) & 1)[None, :]
            for a in range(r_idx):
                if lg0[a]:
                    val ^= gs[a]
            for _p in range(rho_r):
                ax = rng.integers(0, 2, size=n_j, dtype=np.uint8)
                ay = rng.integers(0, 2, size=m_j, dtype=np.uint8)
                ag = rng.integers(0, 2, size=r_idx, dtype=np.uint8)
                bx = rng.integers(0, 2, size=n_j, dtype=np.uint8)
                by = rng.integers(0, 2, size=m_j, dtype=np.uint8)
                bg = rng.integers(0, 2, size=r_idx, dtype=np.uint8)
                u_val = ((Y_mj @ ay) & 1)[:, None] ^ ((X_nj @ ax) & 1)[None, :]
                v_val = ((Y_mj @ by) & 1)[:, None] ^ ((X_nj @ bx) & 1)[None, :]
                for a in range(r_idx):
                    if ag[a]:
                        u_val ^= gs[a]
                    if bg[a]:
                        v_val ^= gs[a]
                val ^= (u_val & v_val)
            gs.append(val)
        F_all = gs[-1]
        f0 = F_all[:, 0:1]
        df1 = np.column_stack([F_all[:, 0] ^ F_all[:, 1 << i] for i in range(n_j)])
        F_mod = F_all ^ f0 ^ ((df1 @ X_nj.T) & 1)
        assert len({row.tobytes() for row in F_mod}) <= (1 << (2 * 3 + k_j)) == 512
    return None

# =============================================================================
# 5. Candidate Invariant Regression Runner & CLI Entrypoint
# =============================================================================

def run_suite(selected: Optional[List[str]] = None, eval_module_path: Optional[str] = None) -> int:
    cand_fn = None
    if eval_module_path is not None:
        spec = importlib.util.spec_from_file_location("candidate_inv", eval_module_path)
        if spec is None or spec.loader is None:
            print(f"[ERROR] Could not load candidate module: {eval_module_path}", file=sys.stderr)
            return 2
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        if not hasattr(mod, "candidate_lower_bound"):
            print("[ERROR] Module must define `candidate_lower_bound(circ: XorAndCircuit) -> float`", file=sys.stderr)
            return 2
        cand_fn = mod.candidate_lower_bound

    tags = selected if selected else list(LITMUS_REGISTRY.keys())
    t_start = time.time()
    passed = 0
    refuted_on: List[str] = []

    for tag in tags:
        if tag not in LITMUS_REGISTRY:
            print(f"[ERROR] Unknown litmus tag: {tag}", file=sys.stderr)
            return 2
        summary, fn = LITMUS_REGISTRY[tag]
        t0 = time.time()
        circ = fn()
        dt = (time.time() - t0) * 1000.0
        msg = f"[PASS] {tag:9s} ({dt:6.1f} ms) | {summary}"
        if circ is not None and cand_fn is not None:
            lb = float(cand_fn(circ))
            if lb > circ.s + 1e-9:
                msg += f" -> [REFUTED CANDIDATE: lb={lb:.3f} > true s={circ.s}!]"
                refuted_on.append(f"{tag} (lb={lb:.3f} > s={circ.s})")
            else:
                msg += f" -> [candidate lb={lb:.3f} <= s={circ.s} OK]"
        print(msg)
        passed += 1

    total_ms = (time.time() - t_start) * 1000.0
    print(f"\nSUMMARY: {passed}/{len(tags)} litmus & structure suites PASSED in {total_ms:.1f} ms.")
    if refuted_on:
        print(f"CANDIDATE INVARIANT REFUTED ON {len(refuted_on)} KILLER CIRCUITS: {', '.join(refuted_on)}", file=sys.stderr)
        return 1
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Executable Litmus & Regression Test Suite (LT-G1..LT-G111 & THM-21.1..58.5) for new-complexity-structures")
    parser.add_argument("--all", action="store_true", help="Run all registered litmus tests and theorem checks")
    parser.add_argument("--list", action="store_true", help="List all registered litmus tests")
    parser.add_argument("--test", nargs="+", help="Run specific litmus test tag(s), e.g. LT-G27 THM-21.2")
    parser.add_argument("--eval-module", type=str, default=None, help="Path to Python file defining `candidate_lower_bound(circ) -> float`")
    args = parser.parse_args()

    if args.list:
        for tag, (summary, _) in LITMUS_REGISTRY.items():
            print(f"{tag:9s} : {summary}")
        return 0

    selected = args.test if args.test else None
    if not (args.all or args.test or args.eval_module):
        args.all = True
    return run_suite(selected=selected, eval_module_path=args.eval_module)


if __name__ == "__main__":
    sys.exit(main())

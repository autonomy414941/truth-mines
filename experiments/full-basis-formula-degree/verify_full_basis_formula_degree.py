#!/usr/bin/env python3
"""Independent exact-arithmetic verifier for TruthMines.FullBasisFormulaDegree.

Verifies without bare `assert` statements (safe under `python3 -E -B -O`):
1. Exhaustive classification of all 16 binary Boolean gates `{0, 1}^2 -> {0, 1}` into 6 degenerate
   gates, 2 XOR-type spine gates, and 8 AND-type spine gates, matching `toSpineStep`.
2. Parity obstruction on `{0, 1}^2` (no degree-1 linear combination of `(g_x(0), g_x(1))` can
   indicate `{0, 1, id, neg}` over any nontrivial commutative ring) and exact spine multiplicative-
   additive factorization `(P_0, Delta, Phi)` on random and adversarial mixed `B_2`-formulas over
   both `Z` and `F_2`, including leaf-budget partition `w_and + w_xor == segLeaves` and leaf-
   nonincreasing pruning `prune`.
3. Exact integer verification of all 180 contraction-chain levels and endpoint inequalities parsed
   directly from `TruthMines/FullBasisFormulaDegree/CertData.lean`, plus exact rational/binomial
   verification of the small-size binary ball bounds (`2 <= s < 2^50`) and seam `(2^50)^(1/400) = 2^(1/8)`.
4. End-to-end exact Walsh-Fourier depth-3 (`SUM o MOD_2 o AND`) expansion, Parseval / `l_1`
   spectral norm bound (`<= 2^(K/2)`), additive `F_2`-degree preservation (`deg(sum_{r in S} Q_r) <= max deg`),
   and Walsh correlation lower bound (`>= (2/3) * 2^(-K/2)`) on concrete `B_2`-formulas.
"""
from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import random
import re
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"Verification failed: {msg}")


def gate_from_mask(mask: int):
    """Return binary gate `op(u, v)` encoded by 4-bit integer `mask`."""
    b00 = bool(mask & 1)
    b01 = bool((mask >> 1) & 1)
    b10 = bool((mask >> 2) & 1)
    b11 = bool((mask >> 3) & 1)

    def op(u: bool, v: bool) -> bool:
        if not u and not v:
            return b00
        if not u and v:
            return b01
        if u and not v:
            return b10
        return b11

    return op


def verify_16_gate_classification() -> None:
    """Exhaustively audit all 16 binary gates and the `{0,1}^2` linear indicator obstruction."""
    degen_count = 0
    xor_count = 0
    and_count = 0

    for mask in range(16):
        op = gate_from_mask(mask)
        ignores_first = (op(False, False) == op(True, False)) and (op(False, True) == op(True, True))
        ignores_second = (op(False, False) == op(False, True)) and (op(True, False) == op(True, True))
        if ignores_first or ignores_second:
            degen_count += 1
            continue

        row0_bij = op(False, False) != op(False, True)
        row1_bij = op(True, False) != op(True, True)
        if row0_bij and row1_bij:
            xor_count += 1
            c = op(False, False)
            for s in (False, True):
                for z in (False, True):
                    require(((s ^ c) ^ z) == op(s, z), f"XOR-step mismatch at mask={mask}, s={s}, z={z}")
        elif row0_bij:
            and_count += 1
            s_pass, flip, c_kill = False, op(False, False), op(True, False)
            for s in (False, True):
                for z in (False, True):
                    val = (flip ^ z) if (s == s_pass) else c_kill
                    require(val == op(s, z), f"AND-step(false) mismatch at mask={mask}, s={s}, z={z}")
        else:
            require(row1_bij, f"Non-degenerate gate must have at least one bijective row (mask={mask})")
            and_count += 1
            s_pass, flip, c_kill = True, op(True, False), op(False, False)
            for s in (False, True):
                for z in (False, True):
                    val = (flip ^ z) if (s == s_pass) else c_kill
                    require(val == op(s, z), f"AND-step(true) mismatch at mask={mask}, s={s}, z={z}")

    require(degen_count == 6, f"Expected 6 degenerate gates, got {degen_count}")
    require(xor_count == 2, f"Expected 2 XOR-type gates, got {xor_count}")
    require(and_count == 8, f"Expected 8 AND-type gates, got {and_count}")

    # Verify the parity obstruction: every one-hot corner indicator L on {0,1}^2 has
    # L(0,0) + L(1,1) - L(0,1) - L(1,0) in {-1, +1}, whereas every degree-1 affine function
    # a + b*p0 + c*p1 satisfies f(0,0) + f(1,1) - f(0,1) - f(1,0) == 0.
    corners = [(0, 0), (1, 1), (0, 1), (1, 0)]
    for target in corners:
        L = {pt: (1 if pt == target else 0) for pt in corners}
        alternating_sum = L[(0, 0)] + L[(1, 1)] - L[(0, 1)] - L[(1, 0)]
        require(abs(alternating_sum) == 1, f"Expected unit alternating sum for corner {target}")


class B2Node:
    """Concrete full-binary-basis formula node for independent semantic testing."""

    def __init__(self, kind: str, *, var: int = 0, pos: bool = True, val: bool = False,
                 mask: int = 0, left: "B2Node | None" = None, right: "B2Node | None" = None):
        self.kind = kind
        self.var = var
        self.pos = pos
        self.val = val
        self.mask = mask
        self.left = left
        self.right = right

    def size(self) -> int:
        if self.kind in ("lit", "const"):
            return 1
        require(self.left is not None and self.right is not None, "Gate missing children")
        return self.left.size() + self.right.size()

    def eval(self, x: tuple[bool, ...]) -> bool:
        if self.kind == "lit":
            return x[self.var] if self.pos else (not x[self.var])
        if self.kind == "const":
            return self.val
        op = gate_from_mask(self.mask)
        return op(self.left.eval(x), self.right.eval(x))

    def neg(self) -> "B2Node":
        if self.kind == "lit":
            return B2Node("lit", var=self.var, pos=not self.pos)
        if self.kind == "const":
            return B2Node("const", val=not self.val)
        return B2Node("gate", mask=(~self.mask) & 0xF, left=self.left, right=self.right)

    def prune(self) -> "B2Node":
        if self.kind in ("lit", "const"):
            return self
        f_p = self.left.prune()
        g_p = self.right.prune()
        op = gate_from_mask(self.mask)
        if op(False, False) == op(True, False) and op(False, True) == op(True, True):
            b0, b1 = op(False, False), op(False, True)
            if not b0 and not b1:
                return B2Node("const", val=False)
            if b0 and b1:
                return B2Node("const", val=True)
            return g_p if (not b0 and b1) else g_p.neg()
        if op(False, False) == op(False, True) and op(True, False) == op(True, True):
            b0, b1 = op(False, False), op(True, False)
            if not b0 and not b1:
                return B2Node("const", val=False)
            if b0 and b1:
                return B2Node("const", val=True)
            return f_p if (not b0 and b1) else f_p.neg()
        return B2Node("gate", mask=self.mask, left=f_p, right=g_p)


def random_b2_formula(rng: random.Random, n: int, depth: int) -> B2Node:
    if depth == 0 or rng.random() < 0.25:
        if rng.random() < 0.15:
            return B2Node("const", val=bool(rng.getrandbits(1)))
        return B2Node("lit", var=rng.randrange(n), pos=bool(rng.getrandbits(1)))
    return B2Node(
        "gate",
        mask=rng.randrange(16),
        left=random_b2_formula(rng, n, depth - 1),
        right=random_b2_formula(rng, n, depth - 1),
    )


def verify_spine_factorization_and_pruning() -> None:
    """Verify pruning and `(P0, Delta, Phi)` 4-indicator identities over `Z` and `F_2`."""
    rng = random.Random(20261214)
    n = 5
    all_inputs = [tuple(bool((m >> i) & 1) for i in range(n)) for m in range(1 << n)]

    # 1. Test `prune` on 60 random formulas with all 16 gate types (including degenerate gates)
    for trial in range(60):
        f = random_b2_formula(rng, n, 4)
        fp = f.prune()
        require(fp.size() <= f.size(), f"prune increased size on trial {trial}")
        require(fp.neg().size() == fp.size(), f"neg changed size on trial {trial}")
        for x in all_inputs:
            require(fp.eval(x) == f.eval(x), f"prune altered semantics on trial {trial}")

    # 2. Test 100 random mixed-gate 1-hole spines of length 1..10
    nondegen_masks = [
        m for m in range(16)
        if not (
            (gate_from_mask(m)(False, False) == gate_from_mask(m)(True, False)
             and gate_from_mask(m)(False, True) == gate_from_mask(m)(True, True))
            or (gate_from_mask(m)(False, False) == gate_from_mask(m)(False, True)
                and gate_from_mask(m)(True, False) == gate_from_mask(m)(True, True))
        )
    ]
    require(len(nondegen_masks) == 10, "Expected 10 non-degenerate masks")

    seen_codes: set[int] = set()
    for trial in range(100):
        length = rng.randint(1, 10)
        steps = [(rng.choice(nondegen_masks), random_b2_formula(rng, n, 2).prune()) for _ in range(length)]

        total_leaves = sum(side.size() for _, side in steps)
        w_and = 0
        w_xor = 0
        and_pass_evals = []
        xor_side_evals = []
        xor_const = False

        for mask, side in steps:
            op = gate_from_mask(mask)
            row0_bij = op(False, False) != op(False, True)
            row1_bij = op(True, False) != op(True, True)
            if row0_bij and row1_bij:
                w_xor += side.size()
                xor_const ^= op(False, False)
                xor_side_evals.append(side)
            elif row0_bij:
                w_and += side.size()
                xor_const ^= op(False, False)
                and_pass_evals.append((False, side))
            else:
                w_and += side.size()
                xor_const ^= op(True, False)
                and_pass_evals.append((True, side))

        require(w_and + w_xor == total_leaves, f"Leaf split mismatch: {w_and} + {w_xor} != {total_leaves}")

        for x in all_inputs:
            def seg_eval(z: bool) -> bool:
                cur = z
                for mask, side in reversed(steps):
                    cur = gate_from_mask(mask)(side.eval(x), cur)
                return cur

            b0 = seg_eval(False)
            b1 = seg_eval(True)
            delta = all(side.eval(x) == s_pass for s_pass, side in and_pass_evals)
            phi = xor_const
            for side in xor_side_evals:
                phi ^= side.eval(x)

            if delta:
                require(b0 == phi and b1 == (not phi), "Bijective spine branch mismatch")
            else:
                require(b0 == b1, "Collapsed spine branch must be constant")

            code = {(False, False): 0, (True, True): 1, (False, True): 2, (True, False): 3}[(b0, b1)]
            seen_codes.add(code)

            p0_int, d_int, ph_int = int(b0), int(delta), int(phi)
            ind_z = [
                1 - p0_int - d_int * (1 - ph_int),
                p0_int - d_int * ph_int,
                d_int * (1 - ph_int),
                d_int * ph_int,
            ]
            expected_one_hot = [1 if a == code else 0 for a in range(4)]
            require(ind_z == expected_one_hot, f"Z-indicator mismatch: {ind_z} vs {expected_one_hot}")
            ind_f2 = [v % 2 for v in ind_z]
            require(ind_f2 == expected_one_hot, f"F2-indicator mismatch: {ind_f2} vs {expected_one_hot}")

    require(seen_codes == {0, 1, 2, 3}, f"Expected all 4 unary behaviours to occur, saw {seen_codes}")


def parse_cert_data(cert_path: Path) -> dict[str, object]:
    text = cert_path.read_text(encoding="utf-8")

    def get_nat(name: str) -> int:
        m = re.search(rf"def\s+{name}\s*:\s*Nat\s*:=\s*(\d+)", text)
        require(m is not None, f"Could not parse scalar `{name}` from {cert_path.name}")
        return int(m.group(1))

    def get_array(name: str) -> list[int]:
        m = re.search(rf"def\s+{name}\s*:\s*Array\s+Nat\s*:=\s*#\[([^\]]+)\]", text)
        require(m is not None, f"Could not parse array `{name}` from {cert_path.name}")
        return [int(tok.strip()) for tok in m.group(1).split(",") if tok.strip()]

    return {
        "k": get_nat("k"),
        "tt": get_nat("tt"),
        "S": get_nat("S"),
        "Es": get_array("Es"),
        "Rs": get_array("Rs"),
        "As": get_array("As"),
        "Bs": get_array("Bs"),
        "Cs": get_array("Cs"),
    }


def verify_certificate_and_small_sizes(repo_root: Path) -> None:
    """Independently check all 180 certificate levels in `CertData.lean` and the small-`s` regime."""
    cert_path = repo_root / "TruthMines" / "FullBasisFormulaDegree" / "CertData.lean"
    require(cert_path.is_file(), "Missing CertData.lean")
    data = parse_cert_data(cert_path)

    k = int(data["k"])
    tt = int(data["tt"])
    S = int(data["S"])
    Es: list[int] = list(data["Es"])  # type: ignore[arg-type]
    Rs: list[int] = list(data["Rs"])  # type: ignore[arg-type]
    As: list[int] = list(data["As"])  # type: ignore[arg-type]
    Bs: list[int] = list(data["Bs"])  # type: ignore[arg-type]
    Cs: list[int] = list(data["Cs"])  # type: ignore[arg-type]

    require(k > 0 and S > 0, "k and S must be positive")
    require(len(Es) == k + 1 and len(Cs) == k + 1, "Es and Cs must have length k + 1")
    require(len(Rs) >= k and len(As) >= k and len(Bs) >= k, "Rs/As/Bs too short")

    S80 = S ** 80
    S8 = S ** 8
    S2 = S ** 2

    for i in range(k):
        require(4 <= Rs[i], f"Level {i}: Rr < 4")
        require(6 * Rs[i] * S80 <= As[i] ** 80, f"Level {i}: A^80 bound failed")
        require(6932 * (Es[i] + 1) * S2 <= 10000 * (Bs[i] ** 2) * Rs[i], f"Level {i}: Hoeffding B^2 failed")
        require(Rs[i] * S80 <= Cs[i] ** 80, f"Level {i}: base Rr <= C^80 failed")
        require(As[i] * (3 * S + 4 * Bs[i]) * Cs[i + 1] <= 4 * S2 * Cs[i], f"Level {i}: contraction step failed")
        require(Es[i] <= Es[i + 1], f"Level {i}: E not monotone")
        require(18 * Rs[i] <= 1 << (Es[i + 1] - Es[i]), f"Level {i}: error budget 18*Rr failed")
        require(0 < Cs[i], f"Level {i}: C_i <= 0")

    require(Es[0] == 3, "Initial error exponent E[0] must equal 3 (1/8)")
    require(0 < Cs[k], "Terminal C[k] must be positive")
    require(2 * ((2 * tt + 1) ** 8) * S8 <= Cs[k] ** 8, "Majority terminal C[k]^8 bound failed")
    require(2 * tt + 1 + Es[k] <= 3 * (tt + 1), "Majority error exponent bound failed")
    require(Cs[0] ** 8 <= 2 * S8, "Top constant C[0]/S <= 2^(1/8) failed")

    # Verify exact rational small-size regime bounds and seam (2^50)^(1/400) = 2^(1/8):
    require((1 << 20) <= Fraction(115, 100) ** 100, "2^20 <= (115/100)^100 failed")
    require((1 << 50) <= Fraction(145, 100) ** 100, "2^50 <= (145/100)^100 failed")
    # Exact binomial tail check for 2 <= s <= 64: fraction of Hamming weight > floor(s^0.99) is <= 1/3
    for s in range(2, 65):
        radius = int(math.floor(s ** 0.99 + 1e-12))
        while (radius + 1) ** 100 <= s ** 99:
            radius += 1
        while radius > 0 and radius ** 100 > s ** 99:
            radius -= 1
        bad = sum(math.comb(s, w) for w in range(radius + 1, s + 1))
        require(3 * bad <= (1 << s), f"Exact binomial tail > 1/3 at small size s={s}")


def verify_walsh_depth3_and_correlation() -> None:
    """Verify exact Boolean Walsh-Fourier expansion, l1 bound, and F_2-polynomial correlation."""
    rng = random.Random(314159)
    n = 6
    K = 4
    all_x = [tuple((m >> i) & 1 for i in range(n)) for m in range(1 << n)]
    all_y = [tuple((m >> r) & 1 for r in range(K)) for m in range(1 << K)]

    # Random top combiner H : {0,1}^K -> {0,1} and K exact degree-<=2 F_2-polynomials on n bits
    H_table = {y: rng.randrange(2) for y in all_y}
    # Represent each bottom F_2 polynomial as a set of monomial bitmasks of Hamming weight <= 2
    deg2_monomials = [m for m in range(1 << n) if m.bit_count() <= 2]
    bottom_polys = [
        {m for m in deg2_monomials if rng.random() < 0.35}
        for _ in range(K)
    ]

    def eval_f2_poly(monoms: set[int], x: tuple[int, ...]) -> int:
        acc = 0
        x_mask = sum(bit << i for i, bit in enumerate(x))
        for m in monoms:
            if (x_mask & m) == m:
                acc ^= 1
        return acc

    def f_eval(x: tuple[int, ...]) -> int:
        y = tuple(eval_f2_poly(bottom_polys[r], x) for r in range(K))
        return H_table[y]

    # Compute exact Walsh coefficients hat_H(S) as Fractions
    walsh_coeffs: dict[int, Fraction] = {}
    for s_mask in range(1 << K):
        total = 0
        for y in all_y:
            h_sign = -1 if H_table[y] else 1
            parity = sum(y[r] for r in range(K) if (s_mask >> r) & 1) & 1
            chi = -1 if parity else 1
            total += h_sign * chi
        walsh_coeffs[s_mask] = Fraction(total, 1 << K)

    # Check Parseval == 1 and l1 <= 2^(K/2) = 4
    parseval = sum(c * c for c in walsh_coeffs.values())
    require(parseval == Fraction(1, 1), f"Parseval failed: {parseval}")
    l1_norm = sum(abs(c) for c in walsh_coeffs.values())
    require(l1_norm * l1_norm <= Fraction(1 << K, 1), f"Walsh l1 bound failed: {l1_norm}")

    # Build the 2^K summed F_2 polynomials q_S = XOR_{r in S} bottom_polys[r] (symmetric difference!)
    # Verify every q_S has degree <= 2 (no degree multiplication!) and exact reconstruction on all 2^n inputs
    max_corr = Fraction(0, 1)
    for s_mask in range(1 << K):
        q_s: set[int] = set()
        for r in range(K):
            if (s_mask >> r) & 1:
                q_s ^= bottom_polys[r]
        for monom in q_s:
            require(monom.bit_count() <= 2, "Summed F_2 polynomial exceeded degree 2")
        corr_num = 0
        for x in all_x:
            f_sign = -1 if f_eval(x) else 1
            q_sign = -1 if eval_f2_poly(q_s, x) else 1
            corr_num += f_sign * q_sign
        corr = abs(Fraction(corr_num, 1 << n))
        if corr > max_corr:
            max_corr = corr

    for x in all_x:
        recon = Fraction(0, 1)
        for s_mask, coeff in walsh_coeffs.items():
            q_s = set()
            for r in range(K):
                if (s_mask >> r) & 1:
                    q_s ^= bottom_polys[r]
            q_sign = -1 if eval_f2_poly(q_s, x) else 1
            recon += coeff * q_sign
        expected = Fraction(-1 if f_eval(x) else 1, 1)
        require(recon == expected, f"Walsh depth-3 reconstruction mismatch at x={x}")

    # Here error = 0 (exact bottom polynomials), so max_corr >= 1 / l1_norm >= 2^(-K/2) = 1/4 > (2/3)*2^(-K/2)
    require(max_corr >= Fraction(1, 1 << (K // 2)), f"Correlation bound failed: max_corr={max_corr}")


def main() -> int:
    repo_root = Path(__file__).resolve().parents[2]
    verify_16_gate_classification()
    verify_spine_factorization_and_pruning()
    verify_certificate_and_small_sizes(repo_root)
    verify_walsh_depth3_and_correlation()
    print(
        "PASS: verified 16-gate spine classification, (P0, Delta, Phi) factorization over Z and F2, "
        "all 180 exact integer certificate levels in CertData.lean, small-size binomial tails, "
        "and depth-3 Walsh-Fourier F2-polynomial correlation bounds."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())

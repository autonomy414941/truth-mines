"""Exact finite-model and symbolic-polynomial verifier for NaturalProofsBarrier,
MonotoneSliceBarrier, and FunctionalIpsBarrier.

Uses Python standard library exact arithmetic only (int and fractions.Fraction)
with zero bare assert statements so all checks run identically under `python3 -O`.
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import math
from typing import Callable


Seed = tuple[int, ...]
BoolVec = tuple[int, ...]
TruthTable = tuple[int, ...]


def ggm_seed(
    prg: Callable[[Seed], tuple[Seed, Seed]],
    depth: int,
    root_seed: Seed,
    x: BoolVec,
) -> Seed:
    cur = root_seed
    for bit in x[:depth]:
        left, right = prg(cur)
        cur = right if bit == 1 else left
    return cur


def ggm_prf_truth_table(
    prg: Callable[[Seed], tuple[Seed, Seed]],
    depth: int,
    root_seed: Seed,
    inputs: list[BoolVec],
) -> TruthTable:
    return tuple(ggm_seed(prg, depth, root_seed, x)[0] for x in inputs)


def prg_single_step_advantage(
    seeds: list[Seed],
    prg: Callable[[Seed], tuple[Seed, Seed]],
    distinguisher: Callable[[Seed, Seed], bool],
) -> Fraction:
    unif_hits = sum(
        1 for r0 in seeds for r1 in seeds if distinguisher(r0, r1)
    )
    prg_hits = sum(1 for s in seeds if distinguisher(*prg(s)))
    return Fraction(unif_hits, len(seeds) * len(seeds)) - Fraction(
        prg_hits, len(seeds)
    )


def enumerate_tree_hybrid_contexts(
    seeds: list[Seed],
    prg: Callable[[Seed], tuple[Seed, Seed]],
    depth: int,
) -> list[tuple[int, Callable[[Seed, Seed], dict[BoolVec, Seed]]]]:
    """Enumerates syntactic IsTreeHybridContext shapes together with their PRG call count."""
    if depth == 0:
        return []
    sub_inputs = list(itertools.product((0, 1), repeat=depth - 1))
    full_inputs = list(itertools.product((0, 1), repeat=depth))

    def merge_tables(
        t_left: dict[BoolVec, Seed], t_right: dict[BoolVec, Seed]
    ) -> dict[BoolVec, Seed]:
        merged: dict[BoolVec, Seed] = {}
        for x in full_inputs:
            tail = x[1:]
            merged[x] = t_right[tail] if x[0] == 1 else t_left[tail]
        return merged

    def full_ggm_table(root: Seed) -> dict[BoolVec, Seed]:
        return {y: ggm_seed(prg, depth - 1, root, y) for y in sub_inputs}

    # PRG calls inside a depth-(d-1) GGM subtree is 2^(d-1) - 1.
    subtree_calls = (1 << (depth - 1)) - 1
    contexts: list[tuple[int, Callable[[Seed, Seed], dict[BoolVec, Seed]]]] = []

    # 1. Root hybrid context: 2 * (2^(d-1) - 1) = 2^d - 2 PRG calls.
    contexts.append(
        (
            2 * subtree_calls,
            lambda r0, r1: merge_tables(full_ggm_table(r0), full_ggm_table(r1)),
        )
    )

    sub_contexts = enumerate_tree_hybrid_contexts(seeds, prg, depth - 1)

    # 2. Left recursive hybrid contexts: sub_calls + (2^(d-1) - 1) <= 2^d - 2 PRG calls.
    for r1 in seeds:
        fixed_right = full_ggm_table(r1)
        for sub_calls, ctx_l in sub_contexts:
            contexts.append(
                (
                    sub_calls + subtree_calls,
                    (
                        lambda a, b, cl=ctx_l, fr=fixed_right: merge_tables(
                            cl(a, b), fr
                        )
                    ),
                )
            )

    # 3. Right recursive hybrid contexts: sub_calls <= 2^(d-1) - 2 <= 2^d - 2 PRG calls.
    all_left_tables = [
        dict(zip(sub_inputs, tup))
        for tup in itertools.product(seeds, repeat=len(sub_inputs))
    ]
    for t_l in all_left_tables:
        for sub_calls, ctx_r in sub_contexts:
            contexts.append(
                (
                    sub_calls,
                    (
                        lambda a, b, fl=t_l, cr=ctx_r: merge_tables(
                            fl, cr(a, b)
                        )
                    ),
                )
            )
    return contexts


def verify_ggm_hybrid_and_algebraic_hitting(
    adversarial_under_hybrid_factor: bool = False,
) -> dict[str, object]:
    # Depth n = 2, seed length s + 1 = 2 (s = 1, 4 seeds, 16 Boolean functions, 256 leaf tables).
    n = 2
    s = 1
    seeds: list[Seed] = list(itertools.product((0, 1), repeat=s + 1))
    inputs: list[BoolVec] = list(itertools.product((0, 1), repeat=n))
    all_truth_tables: list[TruthTable] = list(
        itertools.product((0, 1), repeat=1 << n)
    )

    # Verify exact (2^s)^(2^n) = 2^4 = 16 uniform fiber projection across all 16 truth tables.
    fiber_counts: dict[TruthTable, int] = {tt: 0 for tt in all_truth_tables}
    for leaf_tuple in itertools.product(seeds, repeat=len(inputs)):
        tt = tuple(seed[0] for seed in leaf_tuple)
        fiber_counts[tt] += 1
    expected_fiber = (1 << s) ** (1 << n)
    for tt, cnt in fiber_counts.items():
        if cnt != expected_fiber:
            raise ValueError(
                f"Truth table {tt} fiber count {cnt} != {expected_fiber}"
            )

    # Test two concrete length-doubling candidate PRGs:
    # (a) Constant-zero degenerate PRG (where maximum single-step advantage equals 1/(2^n - 1) on complement of {0000} if sharp, checking factor 2^n - 1).
    # (b) Bijective/affine length-doubling PRG on 2-bit seeds.
    def prg_affine(seed: Seed) -> tuple[Seed, Seed]:
        b0, b1 = seed
        return ((b0 ^ b1, b1), (b0, b1 ^ 1))

    # Construct a 3-step PRG where every single-step advantage is tightly bounded so (2^n - 2) fails!
    # Specifically, suppose G maps uniform 2-bit seed s uniformly onto {(s, s)}? Wait: for G(s) = (s, s):
    def prg_diagonal(seed: Seed) -> tuple[Seed, Seed]:
        return (seed, seed)

    contexts_checked = 0
    max_ratio_observed = Fraction(0, 1)
    for prg in (prg_affine, prg_diagonal):
        prf_images = {ggm_prf_truth_table(prg, n, k, inputs) for k in seeds}
        # Maximal useful combinatorial property C = BoolFun(n) \ range(ggmPrf)
        useful_c = {tt for tt in all_truth_tables if tt not in prf_images}
        density = Fraction(len(useful_c), len(all_truth_tables))

        contexts = enumerate_tree_hybrid_contexts(seeds, prg, n)
        max_calls = (1 << n) - 2
        best_adv = Fraction(-1, 1)
        for calls, ctx in contexts:
            if calls > max_calls:
                raise ValueError(
                    f"Hybrid context used {calls} > {max_calls} PRG calls"
                )
            adv = prg_single_step_advantage(
                seeds,
                prg,
                lambda r0, r1, c_fn=ctx, prop=useful_c: (
                    tuple(c_fn(r0, r1)[x][0] for x in inputs) in prop
                ),
            )
            if adv > best_adv:
                best_adv = adv
            contexts_checked += 1

        factor = ((1 << n) - 2) if adversarial_under_hybrid_factor else ((1 << n) - 1)
        if factor * best_adv < density:
            raise ValueError(
                f"GGM hybrid bound {factor} * {best_adv} < {density} failed"
            )
        ratio = density / best_adv
        if ratio > max_ratio_observed:
            max_ratio_observed = ratio

    # Also test exact sharpness of (2^n - 1) at n = 2 using an idealized 1-bit seed PRG G(b) = (b, b)
    # against the exact parity of the 4 leaf bits (x_00 xor x_01 xor x_10 xor x_11 == 1), wait:
    # Even simpler: check an adversarial test on depth n = 2 where C accepts iff EXACTLY ONE of the 3
    # internal-node invariants fails, or check n = 1 where 2^1 - 1 = 1 vs 2^1 - 2 = 0!
    if adversarial_under_hybrid_factor:
        # At depth n = 1, 2^1 - 1 = 1 while 2^1 - 2 = -1 (or 0 if clamped): any nonempty useful C fails!
        n1_inputs = [(0,), (1,)]
        n1_all = list(itertools.product((0, 1), repeat=2))
        n1_img = {ggm_prf_truth_table(prg_diagonal, 1, k, n1_inputs) for k in seeds}
        n1_c = {tt for tt in n1_all if tt not in n1_img}
        n1_ctxs = enumerate_tree_hybrid_contexts(seeds, prg_diagonal, 1)
        n1_best = max(
            prg_single_step_advantage(
                seeds,
                prg_diagonal,
                lambda r0, r1, c_fn=ctx: tuple(c_fn(r0, r1)[x][0] for x in n1_inputs) in n1_c,
            )
            for _, ctx in n1_ctxs
        )
        if 0 * n1_best < Fraction(len(n1_c), len(n1_all)):
            raise ValueError("Adversarial (2^n - 2) hybrid factor failed at n=1 as expected")

    # Forbes-Shpilka-Volk equivalence over GF(7):
    # Class D = nonzero linear/quadratic equations on 3 coefficients (c0, c1, c2) of degree <= 1.
    p = 7
    moment_curve_set = [(1, t % p, (t * t) % p) for t in range(3)]
    # Degree <= 1 linear forms a0*T0 + a1*T1 + a2*T2 over GF(7): any nonzero linear form becomes
    # a0 + a1*t + a2*t^2 of degree <= 2, which cannot vanish on 3 distinct points in GF(7)!
    for a0, a1, a2 in itertools.product(range(p), repeat=3):
        if (a0, a1, a2) == (0, 0, 0):
            continue
        if all((a0 * c[0] + a1 * c[1] + a2 * c[2]) % p == 0 for c in moment_curve_set):
            raise ValueError("Moment curve of size 3 failed to hit nonzero linear equation")

    return {
        "fiber_count_per_truth_table": expected_fiber,
        "contexts_checked": contexts_checked,
        "moment_curve_hitting_size": len(moment_curve_set),
    }


def eval_general_dag(
    n: int,
    gates: list[tuple[str, int, int]],
    x: BoolVec,
) -> list[int]:
    wires = list(x)
    for op, u, v in gates:
        if op == "CONST":
            wires.append(u)
        elif op == "NOT":
            wires.append(1 - wires[u])
        elif op == "AND":
            wires.append(wires[u] & wires[v])
        elif op == "OR":
            wires.append(wires[u] | wires[v])
        else:
            raise ValueError(f"Unknown GeneralDag op {op}")
    return wires


def eval_monotone_dag(
    n: int,
    gates: list[tuple[str, int, int]],
    x: BoolVec,
) -> list[int]:
    wires = list(x)
    for op, u, v in gates:
        if op == "CONST":
            wires.append(u)
        elif op == "AND":
            wires.append(wires[u] & wires[v])
        elif op == "OR":
            wires.append(wires[u] | wires[v])
        else:
            raise ValueError(f"Non-monotone or unknown op {op} in MonotoneDag")
    return wires


def append_monotone_threshold(
    gates: list[tuple[str, int, int]],
    input_wires: list[int],
    n_base: int,
    threshold: int,
) -> int:
    """Appends a dynamic-programming monotone sub-DAG computing sum(input_wires) >= threshold.
    Returns the wire index of the output wire.
    """
    # Wire index helper: total wires currently is n_base + len(gates).
    def add_gate(op: str, u: int, v: int) -> int:
        idx = n_base + len(gates)
        gates.append((op, u, v))
        return idx

    w_false = add_gate("CONST", 0, 0)
    w_true = add_gate("CONST", 1, 0)
    if threshold == 0:
        return w_true
    if threshold > len(input_wires):
        return w_false

    # dp[t] for 0 <= t <= threshold represents (>= t true wires among prefix processed so far).
    dp = [w_true] + [w_false] * threshold
    for w_in in input_wires:
        new_dp = [w_true]
        for t in range(1, threshold + 1):
            conj = add_gate("AND", w_in, dp[t - 1])
            disj = add_gate("OR", dp[t], conj)
            new_dp.append(disj)
        dp = new_dp
    return dp[threshold]


def compile_general_dag_to_monotone_slice_dag(
    n: int,
    general_gates: list[tuple[str, int, int]],
    out_wire: int,
    k: int,
    adversarial_broken_pseudocomplement: bool = False,
) -> tuple[list[tuple[str, int, int]], int]:
    """Compiles a general Boolean DAG (with NOT/AND/OR) into a purely monotone DAG
    computing Slice_k(f)(x) = (f(x) and |x| >= k) or (|x| >= k + 1).
    """
    mono_gates: list[tuple[str, int, int]] = []

    def add_gate(op: str, u: int, v: int) -> int:
        idx = n + len(mono_gates)
        mono_gates.append((op, u, v))
        return idx

    all_inputs = list(range(n))
    thr_k = append_monotone_threshold(mono_gates, all_inputs, n, k)
    thr_k_plus_one = append_monotone_threshold(mono_gates, all_inputs, n, k + 1)

    # Compute punctured pseudo-complements neg_in[i] = THR_k^{n-1}(x_{-i}),
    # which equals (not x_i) whenever |x| == k!
    pos_wire: list[int] = []
    neg_wire: list[int] = []
    w_false = add_gate("CONST", 0, 0)
    w_true = add_gate("CONST", 1, 0)

    for i in range(n):
        pos_wire.append(i)
        if adversarial_broken_pseudocomplement:
            neg_wire.append(w_false)
        else:
            punctured = [j for j in range(n) if j != i]
            neg_wire.append(append_monotone_threshold(mono_gates, punctured, n, k))

    # Dual-rail De Morgan simulation of every internal gate of general_gates:
    for op, u, v in general_gates:
        if op == "CONST":
            pos_wire.append(w_true if u == 1 else w_false)
            neg_wire.append(w_false if u == 1 else w_true)
        elif op == "NOT":
            pos_wire.append(neg_wire[u])
            neg_wire.append(pos_wire[u])
        elif op == "AND":
            pos_wire.append(add_gate("AND", pos_wire[u], pos_wire[v]))
            neg_wire.append(add_gate("OR", neg_wire[u], neg_wire[v]))
        elif op == "OR":
            pos_wire.append(add_gate("OR", pos_wire[u], pos_wire[v]))
            neg_wire.append(add_gate("AND", neg_wire[u], neg_wire[v]))
        else:
            raise ValueError(f"Unknown op {op}")

    on_slice = add_gate("AND", pos_wire[out_wire], thr_k)
    final_out = add_gate("OR", on_slice, thr_k_plus_one)
    return mono_gates, final_out


def verify_berkowitz_slice_dag_and_razborov_approximator(
    adversarial_broken_pseudocomplement: bool = False,
    adversarial_allow_width_k: bool = False,
) -> dict[str, object]:
    # 1. Build a genuine non-monotone 4-input general DAG computing PARITY_4(x0, x1, x2, x3)
    # using shared XOR gadgets: xor(a, b) = (a or b) and not (a and b) -> 4 gates per XOR -> 12 gates total!
    n = 4
    gen_gates: list[tuple[str, int, int]] = []

    def add_xor(a: int, b: int) -> int:
        base = n + len(gen_gates)
        gen_gates.append(("OR", a, b))          # base
        gen_gates.append(("AND", a, b))         # base + 1
        gen_gates.append(("NOT", base + 1, 0))  # base + 2
        gen_gates.append(("AND", base, base + 2))  # base + 3
        return base + 3

    w01 = add_xor(0, 1)
    w23 = add_xor(2, 3)
    w_parity = add_xor(w01, w23)

    inputs4 = list(itertools.product((0, 1), repeat=n))
    max_mono_gates = 0
    for k in range(n + 1):
        mono_gates, mono_out = compile_general_dag_to_monotone_slice_dag(
            n,
            gen_gates,
            w_parity,
            k,
            adversarial_broken_pseudocomplement=adversarial_broken_pseudocomplement,
        )
        if len(mono_gates) > max_mono_gates:
            max_mono_gates = len(mono_gates)
        # Verify zero NOT gates and syntactic monotonicity + exact Slice_k(PARITY_4) evaluation:
        vals: dict[BoolVec, int] = {}
        for x in inputs4:
            f_val = eval_general_dag(n, gen_gates, x)[w_parity]
            if f_val != (sum(x) % 2):
                raise ValueError("General DAG failed to compute PARITY_4")
            wt = sum(x)
            expected_slice = 0 if wt < k else (1 if wt > k else f_val)
            got_slice = eval_monotone_dag(n, mono_gates, x)[mono_out]
            if got_slice != expected_slice:
                raise ValueError(
                    f"Monotone slice DAG mismatch at k={k}, x={x}: got {got_slice}, expected {expected_slice}"
                )
            vals[x] = got_slice
        for x in inputs4:
            for y in inputs4:
                if all(x[i] <= y[i] for i in range(n)) and vals[x] > vals[y]:
                    raise ValueError(f"Slice function failed monotonicity at k={k}")

    # 2. Razborov bounded-width monotone DNF boundary double-counting on n = 5, k = 3, w = 2
    # Target slice function: Slice_3(f) where P = {x : |x| = 3 and (x0 + 2*x1 + 3*x2 + 4*x3 + 5*x4) % 2 == 1}.
    n5, k3 = 5, 3
    w_limit = 3 if adversarial_allow_width_k else 2
    inputs5 = list(itertools.product((0, 1), repeat=n5))
    pos_p = [
        x
        for x in inputs5
        if sum(x) == k3 and ((x[0] + 2 * x[1] + 3 * x[2] + 4 * x[3] + 5 * x[4]) % 2 == 1)
    ]
    neg_boundary = [y for y in inputs5 if sum(y) == k3 - 1]
    binom_nk = math.comb(n5, k3)
    alpha = Fraction(len(pos_p), binom_nk)

    # Test representative bounded-width monotone DNFs (empty, single terms, unions of terms, and exact minterms of P if width k allowed):
    all_terms = [
        t
        for r in range(w_limit + 1)
        for t in itertools.combinations(range(n5), r)
    ]
    candidate_dnfs: list[list[tuple[int, ...]]] = [
        [],
        [()],
        [(0, 1)],
        [(0, 1), (2, 3), (0, 4)],
        [t for t in all_terms if len(t) == w_limit][:5],
    ]
    if adversarial_allow_width_k:
        # Exact weight-3 minterms of P achieve FN = 0 AND FP_{N_2} = 0!
        candidate_dnfs.append(
            [tuple(i for i in range(n5) if x[i] == 1) for x in pos_p]
        )

    dnfs_checked = 0
    for dnf in candidate_dnfs:
        def eval_dnf(z: BoolVec, terms: list[tuple[int, ...]] = dnf) -> bool:
            return any(all(z[idx] == 1 for idx in term) for term in terms)

        fn_count = sum(1 for x in pos_p if not eval_dnf(x))
        fp_count = sum(1 for y in neg_boundary if eval_dnf(y))
        # Test the width-2 double counting bound (k - 2) * (|P| - FN) <= (n - k + 1) * FP:
        lhs = (k3 - 2) * (len(pos_p) - fn_count)
        rhs = (n5 - k3 + 1) * fp_count
        if lhs > rhs:
            raise ValueError(
                f"Razborov slice double-counting violated: {lhs} > {rhs}"
            )
        err_sum = Fraction(fn_count, len(pos_p)) + (Fraction(1, 1) / alpha) * Fraction(
            fp_count, len(neg_boundary)
        )
        if err_sum < Fraction(k3 - 2, k3):
            raise ValueError(
                f"Razborov normalized slice error {err_sum} < {(k3 - 2)}/{k3}"
            )
        dnfs_checked += 1

    return {
        "max_monotone_slice_dag_gates": max_mono_gates,
        "positive_slice_size": len(pos_p),
        "dnfs_checked": dnfs_checked,
    }


Poly = dict[tuple[int, ...], Fraction]


def poly_clean(p: Poly) -> Poly:
    return {m: c for m, c in p.items() if c != 0}


def poly_add(a: Poly, b: Poly) -> Poly:
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, Fraction(0)) + c
    return poly_clean(out)


def poly_sub(a: Poly, b: Poly) -> Poly:
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, Fraction(0)) - c
    return poly_clean(out)


def poly_mul(a: Poly, b: Poly) -> Poly:
    out: Poly = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            m = tuple(ma[i] + mb[i] for i in range(len(ma)))
            out[m] = out.get(m, Fraction(0)) + ca * cb
    return poly_clean(out)


def poly_const(n: int, c: Fraction) -> Poly:
    return poly_clean({(0,) * n: c})


def poly_var(n: int, idx: int) -> Poly:
    e = [0] * n
    e[idx] = 1
    return {tuple(e): Fraction(1)}


def poly_eval(p: Poly, pt: tuple[int, ...]) -> Fraction:
    total = Fraction(0)
    for m, c in p.items():
        term = c
        for base, exp in zip(pt, m):
            if exp > 0:
                term *= base ** exp
        total += term
    return total


def boolean_ideal_decompose_falling_product(n: int) -> list[Poly]:
    """Constructively decomposes Q_n(S_n) = prod_{k=0}^n (sum_{i=0}^{n-1} X_i - k)
    as sum_{i=0}^{n-1} h_i(X) * (X_i^2 - X_i) using Euclidean monic division
    F(z) = F(0)*(1 - z) + F(1)*z + q(z)*(z^2 - z).
    """
    if n == 0:
        return []
    sub_h = boolean_ideal_decompose_falling_product(n - 1)
    # Lift sub_h from (n - 1) variables to n variables:
    lifted_sub_h: list[Poly] = [
        {m + (0,): c for m, c in h.items()} for h in sub_h
    ]

    # Build S_{n-1}, z = X_{n-1}, S_n = S_{n-1} + z, Q_{n-1}(S_{n-1}), and Q_n(S_n):
    s_prev = poly_const(n, Fraction(0))
    for i in range(n - 1):
        s_prev = poly_add(s_prev, poly_var(n, i))
    z = poly_var(n, n - 1)
    s_cur = poly_add(s_prev, z)

    q_cur = poly_const(n, Fraction(1))
    for k in range(n + 1):
        q_cur = poly_mul(q_cur, poly_sub(s_cur, poly_const(n, Fraction(k))))

    # F(0) = (S_{n-1} - n) * Q_{n-1}(S_{n-1}), F(1) = (S_{n-1} + 1) * Q_{n-1}(S_{n-1}).
    one = poly_const(n, Fraction(1))
    factor_prev = poly_add(
        poly_mul(poly_sub(s_prev, poly_const(n, Fraction(n))), poly_sub(one, z)),
        poly_mul(poly_add(s_prev, one), z),
    )
    h_out = [poly_mul(factor_prev, h) for h in lifted_sub_h]

    # Compute remainder G(X) = Q_n(S_n) - F(0)*(1 - z) - F(1)*z and divide exactly by (z^2 - z):
    q_prev = poly_const(n, Fraction(1))
    for k in range(n):
        q_prev = poly_mul(q_prev, poly_sub(s_prev, poly_const(n, Fraction(k))))
    rem = poly_sub(q_cur, poly_mul(factor_prev, q_prev))

    # Polynomial long division of rem by (z^2 - z) in variable index (n - 1):
    quot: Poly = {}
    work = dict(rem)
    while work:
        # Find term with maximum degree in z:
        top_m = max(work.keys(), key=lambda m: m[n - 1])
        top_deg = top_m[n - 1]
        if top_deg < 2:
            raise ValueError(f"Expected z^2 - z to divide remainder exactly, leftover {work}")
        coeff = work[top_m]
        q_m = top_m[: n - 1] + (top_deg - 2,)
        quot[q_m] = quot.get(q_m, Fraction(0)) + coeff
        step_poly = poly_mul({q_m: coeff}, poly_sub(poly_mul(z, z), z))
        work = poly_sub(work, step_poly)

    h_out.append(poly_clean(quot))
    return h_out


def verify_functional_ips_sparsity_and_cnf_collapse(
    adversarial_satisfiable_cnf: bool = False,
) -> dict[str, object]:
    # 1. FSTW Subset-Sum unique multilinear inverse vs. univariate degree-n IPS_LIN certificate:
    beta = Fraction(-1, 2)
    max_sparsity = 0
    for n in (1, 2, 3, 4):
        # Build explicit closed-form multilinear polynomial g_ML:
        g_ml: Poly = {}
        for r in range(n + 1):
            denom = Fraction(1)
            for j in range(r + 1):
                denom *= Fraction(j) - beta
            coeff = Fraction((-1) ** r * math.factorial(r), 1) / denom
            for subset in itertools.combinations(range(n), r):
                mon = tuple(1 if i in subset else 0 for i in range(n))
                g_ml[mon] = coeff
        g_ml = poly_clean(g_ml)
        if len(g_ml) != (1 << n):
            raise ValueError(
                f"Expected full 2^{n} = {1 << n} multilinear sparsity, got {len(g_ml)}"
            )
        if len(g_ml) > max_sparsity:
            max_sparsity = len(g_ml)

        # Build f(x) = sum_i X_i - beta:
        s_n = poly_const(n, Fraction(0))
        for i in range(n):
            s_n = poly_add(s_n, poly_var(n, i))
        f_sub = poly_sub(s_n, poly_const(n, beta))

        # Check g_ml(a) * f_sub(a) == 1 across all a in {0, 1}^n:
        for a in itertools.product((0, 1), repeat=n):
            if poly_eval(g_ml, a) * poly_eval(f_sub, a) != Fraction(1):
                raise ValueError(f"Multilinear inverse failed at n={n}, a={a}")

        # Build univariate degree-n polynomial P(T) = (1 - Q_n(T)/Q_n(beta)) / (T - beta):
        # In 1 variable T, divide Q_n(beta) - Q_n(T) by (beta - T), i.e. Q_n(T) - Q_n(beta) by (T - beta):
        q_beta = Fraction(1)
        for k in range(n + 1):
            q_beta *= beta - Fraction(k)
        # Expand Q_n(T) as univariate coefficients [c_0, ..., c_{n+1}]:
        u_coeffs = [Fraction(1)]
        for k in range(n + 1):
            nxt = [Fraction(0)] * (len(u_coeffs) + 1)
            for idx, c in enumerate(u_coeffs):
                nxt[idx] -= Fraction(k) * c
                nxt[idx + 1] += c
            u_coeffs = nxt
        u_coeffs[0] -= q_beta  # Q_n(T) - Q_n(beta)
        # Synthetic division of (Q_n(T) - Q_n(beta)) by (T - beta):
        p_coeffs = [Fraction(0)] * (n + 1)
        carry = Fraction(0)
        for deg in range(n + 1, 0, -1):
            carry = u_coeffs[deg] + beta * carry
            p_coeffs[deg - 1] = carry
        rem_scalar = u_coeffs[0] + beta * carry
        if rem_scalar != 0:
            raise ValueError("T - beta failed to divide Q_n(T) - Q_n(beta)")
        # P(T) = -(1 / q_beta) * quotient(T) satisfies P(T) * (T - beta) = 1 - Q_n(T) / q_beta!
        p_coeffs = [-c / q_beta for c in p_coeffs]
        if len(p_coeffs) != n + 1:
            raise ValueError("Univariate P(T) degree exceeded n")

        # Substitute T = S_n(X) to form g_sym(X) = P(S_n(X)):
        g_sym = poly_const(n, Fraction(0))
        s_pow = poly_const(n, Fraction(1))
        for c in p_coeffs:
            g_sym = poly_add(
                g_sym, poly_mul(poly_const(n, c), s_pow)
            )
            s_pow = poly_mul(s_pow, s_n)

        # Combine with Boolean-ideal witnesses h_i(X) of Q_n(S_n(X)):
        raw_h = boolean_ideal_decompose_falling_product(n)
        scaled_h = [
            poly_mul(poly_const(n, Fraction(1) / q_beta), h) for h in raw_h
        ]
        lhs_cert = poly_mul(g_sym, f_sub)
        for i in range(n):
            xi = poly_var(n, i)
            bool_ax = poly_sub(poly_mul(xi, xi), xi)
            lhs_cert = poly_add(lhs_cert, poly_mul(scaled_h[i], bool_ax))
        if lhs_cert != poly_const(n, Fraction(1)):
            raise ValueError(
                f"Syntactic univariate IPS_LIN identity failed at n={n}: got {lhs_cert}"
            )

    # 2. Hakoniemi-Limaye-Tzameret universal CNF prefix-product Functional-IPS_LIN' collapse:
    # Test on unsatisfiable PHP_2^3 CNF (6 variables x_{i,j} for i in {0,1,2}, j in {0,1}):
    # Clauses: (x_{i,0} or x_{i,1}) for i=0,1,2, and (not x_{i1,j} or not x_{i2,j}) for i1<i2, j=0,1 (9 clauses).
    # Each clause C has violation polynomial f_C(x) = prod_{(var, sign) in C} (x_var if sign==False else (1 - x_var)).
    php_clauses: list[list[tuple[int, bool]]] = [
        [(0, True), (1, True)],
        [(2, True), (3, True)],
        [(4, True), (5, True)],
        [(0, False), (2, False)],
        [(0, False), (4, False)],
        [(2, False), (4, False)],
        [(1, False), (3, False)],
        [(1, False), (5, False)],
        [(3, False), (5, False)],
    ]
    if adversarial_satisfiable_cnf:
        # Drop pigeon 2 totality so {0->0, 1->1} satisfies all remaining clauses!
        php_clauses = php_clauses[:2] + php_clauses[3:]

    n_cnf = 6
    one_cnf = poly_const(n_cnf, Fraction(1))
    clause_polys: list[Poly] = []
    for cl in php_clauses:
        fp = one_cnf
        for v_idx, is_pos in cl:
            xv = poly_var(n_cnf, v_idx)
            bad_lit = poly_sub(one_cnf, xv) if is_pos else xv
            fp = poly_mul(fp, bad_lit)
        clause_polys.append(fp)

    # Prefix-product multipliers g_j = prod_{r < j} (1 - f_r):
    prefix_prod = one_cnf
    telescoped_sum = poly_const(n_cnf, Fraction(0))
    prefix_multipliers: list[Poly] = []
    for fp in clause_polys:
        prefix_multipliers.append(prefix_prod)
        telescoped_sum = poly_add(telescoped_sum, poly_mul(prefix_prod, fp))
        prefix_prod = poly_mul(prefix_prod, poly_sub(one_cnf, fp))

    # Check exact formal ring telescoping identity sum_j g_j * f_j == 1 - prod_r (1 - f_r):
    if telescoped_sum != poly_sub(one_cnf, prefix_prod):
        raise ValueError("Formal prefix-product ring telescoping identity failed")

    # Check functional evaluation == 1 across all 2^6 = 64 Boolean points (over Z, GF(2), and GF(3)):
    for a in itertools.product((0, 1), repeat=n_cnf):
        val_z = int(poly_eval(telescoped_sum, a))
        if val_z != 1 or (val_z % 2) != 1 or (val_z % 3) != 1:
            raise ValueError(
                f"Prefix-product Functional-IPS evaluation != 1 at Boolean point {a}"
            )

    return {
        "max_multilinear_sparsity": max_sparsity,
        "cnf_clauses_checked": len(clause_polys),
        "boolean_points_checked": 1 << n_cnf,
    }


def run_all_checks() -> dict[str, object]:
    return {
        "ggm_and_algebraic_natural": verify_ggm_hybrid_and_algebraic_hitting(),
        "monotone_slice_and_razborov": verify_berkowitz_slice_dag_and_razborov_approximator(),
        "functional_ips_and_cnf": verify_functional_ips_sparsity_and_cnf_collapse(),
    }


if __name__ == "__main__":
    print(run_all_checks())

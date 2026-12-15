#!/usr/bin/env python3
"""Independent pure-Python exact-integer verifier for 3-Agent Additive Goods MMS certificates.

Independently reconstructs the 116-row linear inequality system of IsSymHardTensor27Goods(p / q)
over Q, parses the TM3MMS01 binary proof tree (raw or .xz), and verifies every internal branching
step (Paired Cut-and-Choose dichotomy and 3-partition cover of Atom27) and every leaf Motzkin
transposition certificate using Python's arbitrary-precision integers (safe under `python3 -E -B -O`,
zero `assert` statements), matching `TruthMines.ThreeAgentMMS.Main.checkRootProof`.
"""
from __future__ import annotations

import argparse
import lzma
import struct
import sys
from pathlib import Path


def die(msg: str) -> None:
    sys.stderr.write(f"INDEPENDENT VERIFY FAIL: {msg}\n")
    raise SystemExit(1)


def atom_coord(idx: int, agent: int) -> int:
    if agent == 0:
        return idx // 9
    if agent == 1:
        return (idx // 3) % 3
    return idx % 3


def slice_mask(agent: int, s: int) -> int:
    m = 0
    for a in range(27):
        if atom_coord(a, agent) == s:
            m |= 1 << a
    return m


SLICE_MASKS: tuple[tuple[int, ...], ...] = tuple(
    tuple(slice_mask(i, s) for s in range(3)) for i in range(3)
)
ALL27: int = (1 << 27) - 1


def mask_to_vars(agent: int, mask: int, sign: int) -> tuple[tuple[int, int], ...]:
    base = 27 * agent
    out = []
    m = mask
    while m:
        lsb = m & -m
        a = lsb.bit_length() - 1
        out.append((base + a, sign))
        m ^= lsb
    return tuple(out)


def build_root_rows(num: int, den: int) -> list[tuple[tuple[tuple[int, int], ...], int, bool]]:
    """Build canonical 116 base inequalities sum_k A_{r,k} w_k (< or <=) rhs_num / den on w >= 0."""
    rows: list[tuple[tuple[tuple[int, int], ...], int, bool]] = []
    # 0..80: Singletons w_{i,a} < num/den
    for k in range(81):
        rows.append((((k, 1),), num, True))
    # 81..98: Unit-slice equalities sum_{coord(a,i)=s} w_{i,a} == 1
    for i in range(3):
        for s in range(3):
            sm = SLICE_MASKS[i][s]
            rows.append((mask_to_vars(i, sm, 1), den, False))
            rows.append((mask_to_vars(i, sm, -1), -den, False))
    # 99..110: Ordered-slice bounds for d in 0..2, j != d, s in (1, 2)
    for d in range(3):
        for j in range(3):
            if d == j:
                continue
            for s in (1, 2):
                sm = SLICE_MASKS[d][s]
                rows.append((mask_to_vars(j, sm, 1), num, True))
    # 111..115: 48-fold commuting symmetry breaking
    rows.append((((27, 1), (0, -1)), 0, False))
    rows.append((((54, 1), (27, -1)), 0, False))
    for d, j in ((0, 1), (1, 2), (2, 0)):
        nz = []
        for a in range(27):
            c = atom_coord(a, d)
            if c == 2:
                nz.append((27 * j + a, 1))
            elif c == 1:
                nz.append((27 * j + a, -1))
        rows.append((tuple(nz), 0, False))
    if len(rows) != 116:
        die(f"internal error: expected 116 root rows, built {len(rows)}")
    return rows


def verify_stream(raw: bytes, expect_num: int | None, expect_den: int | None) -> None:
    if len(raw) < 16 or raw[:8] != b"TM3MMS01":
        die("bad magic header (expected TM3MMS01)")
    num, den = struct.unpack_from("<II", raw, 8)
    if num <= 0 or den <= 0 or num > den:
        die(f"invalid rational {num}/{den} in header")
    if expect_num is not None and (num != expect_num or den != expect_den):
        die(f"header rational {num}/{den} != expected {expect_num}/{expect_den}")

    hi_num = 3 * den - 2 * num
    rows = build_root_rows(num, den)
    n = len(raw)
    pos = 16

    leaves = 0
    cnc_splits = 0
    part_splits = 0
    total_terms = 0
    max_mult = 0

    # Iterative explicit stack to avoid Python recursion limit and maximize speed:
    # Stack items are either:
    #   0: parse next node from stream
    #   (1, target_len): pop rows back to target_len
    #   (2, j1, j2, mask, base_len): push Child H rows for SplitCnC and parse Child H
    #   (3, agent_idx, q_mask, base_len): push Child `agent_idx` row for SplitPart and parse child
    stack: list[object] = [0]

    while stack:
        task = stack.pop()
        if task != 0:
            t_: tuple = task  # type: ignore[assignment]
            kind = t_[0]
            if kind == 1:
                del rows[t_[1]:]
            elif kind == 2:
                _, j1, j2, mask, base_len = t_
                del rows[base_len:]
                rows.append((mask_to_vars(j1, mask, -1), -hi_num, True))
                rows.append((mask_to_vars(j2, mask, -1), -hi_num, True))
                stack.append((1, base_len))
                stack.append(0)
            elif kind == 3:
                _, ag, qm, base_len = t_
                del rows[base_len:]
                rows.append((mask_to_vars(ag, qm, 1), num, True))
                stack.append((1, base_len))
                stack.append(0)
            continue

        if pos >= n:
            die("unexpected EOF reading node tag")
        tag = raw[pos]
        pos += 1

        if tag == 0:
            # Read uvarint count
            count = 0
            shift = 0
            while True:
                if pos >= n or shift >= 64:
                    die("unexpected EOF in leaf count")
                b = raw[pos]
                pos += 1
                count |= (b & 0x7F) << shift
                if not (b & 0x80):
                    break
                shift += 7
            rlen = len(rows)
            if count <= 0 or count > rlen:
                die(f"invalid leaf term count {count} (active rows={rlen})")

            col_sum = [0] * 81
            rhs_sum = 0
            has_strict = False
            prev_idx = -1

            for _ in range(count):
                r_idx = 0
                shift = 0
                while True:
                    if pos >= n or shift >= 64:
                        die("unexpected EOF in r_idx")
                    b = raw[pos]
                    pos += 1
                    r_idx |= (b & 0x7F) << shift
                    if not (b & 0x80):
                        break
                    shift += 7

                mult = 0
                shift = 0
                while True:
                    if pos >= n or shift >= 64:
                        die("unexpected EOF in mult")
                    b = raw[pos]
                    pos += 1
                    mult |= (b & 0x7F) << shift
                    if not (b & 0x80):
                        break
                    shift += 7

                if r_idx >= rlen or r_idx <= prev_idx:
                    die(f"out-of-range or unsorted row_idx {r_idx} (prev={prev_idx}, len={rlen})")
                if mult <= 0:
                    die("non-positive multiplier in leaf")
                prev_idx = r_idx
                if mult > max_mult:
                    max_mult = mult

                nz, r_rhs, is_st = rows[r_idx]
                if is_st:
                    has_strict = True
                rhs_sum += mult * r_rhs
                for vk, coeff in nz:
                    col_sum[vk] += mult * coeff

            if not has_strict:
                die("leaf certificate lacks any strict (<) inequality")
            if rhs_sum > 0:
                die(f"leaf certificate scaled RHS sum {rhs_sum} > 0")
            for vk in range(81):
                if col_sum[vk] < 0:
                    die(f"leaf certificate dual sum {col_sum[vk]} < 0 at var {vk}")

            leaves += 1
            total_terms += count

        elif tag == 1:
            if pos + 6 > n:
                die("unexpected EOF in SplitCnC")
            i1 = raw[pos]
            sk = raw[pos + 1]
            mask = struct.unpack_from("<I", raw, pos + 2)[0]
            pos += 6
            if i1 >= 3 or sk >= 3:
                die(f"invalid cutter/slice ({i1}, {sk}) in SplitCnC")
            sm = SLICE_MASKS[i1][sk]
            if mask == 0 or (mask & ~sm) != 0:
                die("SplitCnC mask empty or outside cutter slice")
            j1 = 1 if i1 == 0 else 0
            j2 = 3 - i1 - j1
            base_len = len(rows)
            # Schedule Child H after Child L, and parse Child L now:
            rows.append((mask_to_vars(j1, mask, 1), num, True))
            rows.append((mask_to_vars(j2, mask, 1), num, True))
            stack.append((2, j1, j2, mask, base_len))
            stack.append(0)
            cnc_splits += 1

        elif tag == 2:
            if pos + 12 > n:
                die("unexpected EOF in SplitPart")
            q0, q1, q2 = struct.unpack_from("<III", raw, pos)
            pos += 12
            if (q0 & q1) or (q0 & q2) or (q1 & q2) or ((q0 | q1 | q2) != ALL27):
                die("SplitPart masks do not form a disjoint 3-partition of Atom27")
            base_len = len(rows)
            rows.append((mask_to_vars(0, q0, 1), num, True))
            stack.append((3, 2, q2, base_len))
            stack.append((3, 1, q1, base_len))
            stack.append(0)
            part_splits += 1

        else:
            die(f"unknown node tag {tag}")

    if pos != n:
        die(f"trailing {n - pos} unparsed bytes at end of certificate")
    if leaves != 1 + cnc_splits + 2 * part_splits:
        die("tree Euler leaf count mismatch")

    print(
        f"INDEPENDENT PYTHON CERTIFIED: ThreeAgentAdditiveGoodsMMS >= {num}/{den} | "
        f"leaves={leaves} cnc_splits={cnc_splits} part_splits={part_splits} "
        f"terms={total_terms} max_mult={max_mult}"
    )


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("certificate", type=Path)
    ap.add_argument("--expect-num", type=int, default=None)
    ap.add_argument("--expect-den", type=int, default=None)
    args = ap.parse_args(argv)

    p: Path = args.certificate
    if not p.is_file():
        die(f"file not found: {p}")
    raw = lzma.open(p, "rb").read() if p.suffix == ".xz" else p.read_bytes()
    verify_stream(raw, args.expect_num, args.expect_den)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

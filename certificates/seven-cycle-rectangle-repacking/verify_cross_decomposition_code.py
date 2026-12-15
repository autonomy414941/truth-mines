#!/usr/bin/env python3
"""Independently verify the cross-decomposition 700-coordinate seven-cycle code.

Replays physical-grammar.json.gz, terminal-grammar.json.gz, and
cross-decomposition-grammar.json.gz from the 7-letter alphabet using only the
Python standard library (safe under python3 -E -B -O, zero assert statements),
verifies the 20 associative cross-decomposition separations on block widths 55
and 80, checks the compressed rectangle and shattered atomic 12-tuple counts,
and certifies the strict 30-decimal-place Shannon capacity lower bound
Theta(C_7) > 3.258840783182449645800016987965.
"""

import argparse
import gzip
import hashlib
import json
from pathlib import Path

import verify_rectangle_code as base


HERE = Path(__file__).resolve().parent

AHMED_FLOOR = 3258840749111019675776102925275
RECTANGLE_FLOOR = 3258840763059353409471577589461
CROSS_DECOMP_FLOOR = 3258840783182449645800016987965

CROSS_DECOMP_SIZE = int(
    "139379818538240381535002424963242983350576303384884272971372349870934618864508630414151293"
    "637345798599539497235102840149391287930566265575798313190365638092494542125593624567803890"
    "684074764933533302315082620223324001765115242754969561764346098898725765744187184726237629"
    "593253720350014723693565848371215527409431619231151118898765460495191670242062470811606081"
)

EXPECTED_PHYSICAL_SHA256 = "e90e7e3640c53567f1750b5e9e5a5f87df614c417751d5775358fbaccae32b7c"
EXPECTED_TERMINAL_SHA256 = "3153a67f22a9565253bcda39ae1b6f3d2251e0c91a0ff6c911bf43d470d171b4"
EXPECTED_CROSS_SHA256 = "21d7ab8fa40d8bcf5667ae13ac00f30be09cd781669b818d7d6a0b5bb61f4db4"


def sha256_file(path):
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        while True:
            chunk = handle.read(65536)
            if not chunk:
                break
            digest.update(chunk)
    return digest.hexdigest()


def count_dag_tuples(cross_data, start_index):
    """Count both merged block-side rectangles and atomic 12-tuples in the 12-block suffix DAG."""
    shapes = cross_data["shapes"]
    # Shapes 8, 9, 10 (global 45, 46, 47) are the mixed block alphabets of widths 40, 80, 55;
    # shape 11 (global 48) is the level-11 mixed 55-block; shapes 12..22 (global 49..59)
    # prepend the remaining 11 blocks in widths (80, 40, 55, 80, 40, 55, 80, 40, 55, 80, 40).
    side_shapes = shapes[8:11]
    base.require([s["dim"] for s in side_shapes] == [40, 80, 55], "unexpected block alphabet dims")
    base.require(all(s["kind"] == "mixed" for s in side_shapes), "expected mixed block alphabets")

    rect_weights = {}
    atom_weights = {}
    for offset, shape in enumerate(side_shapes):
        gid = start_index + 8 + offset
        rect_weights[gid] = [1 for _ in shape["rows"]]
        atom_weights[gid] = [len(row) for row in shape["rows"]]

    for offset in range(11, len(shapes)):
        gid = start_index + offset
        shape = shapes[offset]
        if shape["kind"] == "mixed":
            rect_weights[gid] = [sum(rect_weights[g][s] for g, s in row) for row in shape["rows"]]
            atom_weights[gid] = [sum(atom_weights[g][s] for g, s in row) for row in shape["rows"]]
        else:
            left, right = shape["children"]
            rect_weights[gid] = [
                sum(rect_weights[left][a] * rect_weights[right][b] for a, b in row)
                for row in shape["rows"]
            ]
            atom_weights[gid] = [
                sum(atom_weights[left][a] * atom_weights[right][b] for a, b in row)
                for row in shape["rows"]
            ]

    root_group, root_state = cross_data["root"]
    return rect_weights[root_group][root_state], atom_weights[root_group][root_state]


U80_PRUNED_TO_FULL = [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]

OCTOGESIMAL_MIXED_LEAN_ROWS = [
    [(1, 0)], [(1, 1)], [(1, 2)], [(1, 3)], [(1, 4)], [(1, 5)], [(1, 6)], [(1, 7)],
    [(1, 8)], [(1, 9)], [(1, 4), (1, 9)], [(1, 8), (1, 9)], [(1, 10)],
    [(0, 0)], [(0, 1)], [(0, 0), (0, 1)],
    [(1, 11)], [(1, 12)], [(1, 13)], [(1, 14)], [(1, 15)], [(1, 16)], [(1, 17)], [(1, 18)],
    [(1, 15), (1, 18)], [(1, 16), (1, 18)], [(1, 19)], [(1, 20)],
]


def expand_to_leaf_signature(shapes, gid, leaf_sig):
    """Expand every state of `gid` into its disjoint set of packed base-2^16 leaf-factor tuples."""
    for lg in leaf_sig:
        base.require(len(shapes[lg]["rows"]) < 65536, "leaf alphabet exceeds 16-bit packing")
    memo = {}

    def go(g, offset, span_dim):
        key = (g, offset, span_dim)
        if key in memo:
            return memo[key]
        cur = 0
        matched_leaf = False
        for lg in leaf_sig:
            ldim = shapes[lg]["dim"]
            if cur == offset and ldim == span_dim and lg == g:
                matched_leaf = True
                break
            cur += ldim
        if matched_leaf:
            res = (1, [{s} for s in range(len(shapes[g]["rows"]))])
            memo[key] = res
            return res
        sh = shapes[g]
        base.require(sh["kind"] == "product", "expected product node during factor expansion")
        lg, rg = sh["children"]
        ldim = shapes[lg]["dim"]
        rdim = shapes[rg]["dim"]
        base.require(ldim + rdim == span_dim, "product child dims do not sum to span")
        l_leaves, l_sets = go(lg, offset, ldim)
        r_leaves, r_sets = go(rg, offset + ldim, rdim)
        shift = 16 * r_leaves
        res_sets = []
        for row in sh["rows"]:
            acc = set()
            expected_len = 0
            for a, b in row:
                la = l_sets[a]
                rb = r_sets[b]
                expected_len += len(la) * len(rb)
                for lt in la:
                    lt_shifted = lt << shift
                    for rt in rb:
                        acc.add(lt_shifted | rt)
            base.require(len(acc) == expected_len, "non-disjoint union in factor expansion")
            res_sets.append(acc)
        res = (l_leaves + r_leaves, res_sets)
        memo[key] = res
        return res

    n_leaves, sets = go(gid, 0, shapes[gid]["dim"])
    base.require(n_leaves == len(leaf_sig), "leaf count mismatch in factor expansion")
    return sets


def check_unification_shapes(physical_shapes, cross_shapes, physical_history, full_history, start_index):
    """Verify common-factor tuple-set equality, 4 + 16 cross separations, and 23 -> 21 U80 pruning."""
    all_shapes = physical_shapes + cross_shapes

    # U55 is at local index 2 (global start_index + 2): 12 states from P[17][1..12] + 8 from P[22][1..8]
    # Common 4-factor leaf signature of widths (35, 5, 5, 10): (P[10], P[4], P[4], P[5])
    u55_gid = start_index + 2
    fam_u55 = full_history[u55_gid]
    base.require(fam_u55.width == 55 and len(fam_u55.sizes) == 20, "unexpected U55 shape layout")
    sig55 = [10, 4, 4, 5]
    p17_sets = expand_to_leaf_signature(all_shapes, 17, sig55)
    p22_sets = expand_to_leaf_signature(all_shapes, 22, sig55)
    u55_sets = expand_to_leaf_signature(all_shapes, u55_gid, sig55)
    for s in range(1, 13):
        base.require(fam_u55.sizes[s - 1] == physical_history[17].sizes[s], "U55 P[17] size mismatch")
        base.require(u55_sets[s - 1] == p17_sets[s], "U55 P[17] factor tuple-set mismatch")
    for s in range(1, 9):
        base.require(fam_u55.sizes[12 + s - 1] == physical_history[22].sizes[s], "U55 P[22] size mismatch")
        base.require(u55_sets[12 + s - 1] == p22_sets[s], "U55 P[22] factor tuple-set mismatch")
    sep55 = sum(
        1 for i in range(12) for j in range(12, 20)
        if not ((fam_u55.collisions[i] >> j) & 1)
    )
    base.require(sep55 == 4, "expected 4 certified cross-source separations on width 55")

    # U80 is at local index 7 (global start_index + 7): 13 states from P[15][1..13] + 10 from P[25][1..10]
    # Common 6-factor leaf signature of widths (10, 5, 5, 10, 15, 35): (P[5], P[4], P[4], P[5], P[6], P[10])
    u80_gid = start_index + 7
    fam_u80 = full_history[u80_gid]
    base.require(fam_u80.width == 80 and len(fam_u80.sizes) == 23, "unexpected U80 shape layout")
    sig80 = [5, 4, 4, 5, 6, 10]
    p15_sets = expand_to_leaf_signature(all_shapes, 15, sig80)
    p25_sets = expand_to_leaf_signature(all_shapes, 25, sig80)
    u80_sets = expand_to_leaf_signature(all_shapes, u80_gid, sig80)
    for s in range(1, 14):
        base.require(fam_u80.sizes[s - 1] == physical_history[15].sizes[s], "U80 P[15] size mismatch")
        base.require(u80_sets[s - 1] == p15_sets[s], "U80 P[15] factor tuple-set mismatch")
    for s in range(1, 11):
        base.require(fam_u80.sizes[13 + s - 1] == physical_history[25].sizes[s], "U80 P[25] size mismatch")
        base.require(u80_sets[13 + s - 1] == p25_sets[s], "U80 P[25] factor tuple-set mismatch")
    sep80 = sum(
        1 for i in range(13) for j in range(13, 23)
        if not ((fam_u80.collisions[i] >> j) & 1)
    )
    base.require(sep80 == 16, "expected 16 certified cross-source separations on width 80")

    # Demand-pruned 23 -> 21 state projection of U80 in Lean (`OctogesimalCross` / `OctogesimalMixed`):
    # Pruned states 0..5 -> U80[0..5] (P[15][1..6]), 6..10 -> U80[8..12] (P[15][9..13]),
    # and 11..20 -> U80[13..22] (P[25][1..10]), omitting unreferenced U80 states 6 and 7.
    referenced_u80 = sorted({
        st
        for sh in cross_shapes[8:]
        if sh["kind"] == "mixed"
        for row in sh["rows"]
        for src, st in row
        if src == u80_gid
    })
    base.require(
        referenced_u80 == U80_PRUNED_TO_FULL,
        "unexpected reachable U80 state projection (expected 21 states omitting 6 and 7)",
    )
    full_to_pruned = {full_st: idx for idx, full_st in enumerate(U80_PRUNED_TO_FULL)}
    octo_mixed_rows = cross_shapes[9]["rows"]
    projected_lean_rows = [
        [(0, st - 1) if src == 20 else (1, full_to_pruned[st]) for src, st in row]
        for row in octo_mixed_rows
    ]
    base.require(
        all(src in (20, u80_gid) for row in octo_mixed_rows for src, _ in row),
        "unexpected OctogesimalMixed source shape ID",
    )
    base.require(
        projected_lean_rows == OCTOGESIMAL_MIXED_LEAN_ROWS,
        "OctogesimalMixed 21-state re-indexing disagrees with Lean certificate",
    )


def extra_controls():
    base.controls()
    base.rejection(
        lambda: base.check_floor(CROSS_DECOMP_SIZE, CROSS_DECOMP_FLOOR + 1),
        "incorrect strict 30-place root enclosure",
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--physical", type=Path, default=None)
    parser.add_argument("--terminal", type=Path, default=None)
    parser.add_argument("--cross", type=Path, default=None)
    args = parser.parse_args()

    extra_controls()
    physical_path = args.physical or (HERE / "physical-grammar.json.gz")
    terminal_path = args.terminal or (HERE / "terminal-grammar.json.gz")
    cross_path = args.cross or (HERE / "cross-decomposition-grammar.json.gz")

    if args.physical is None:
        base.require(
            sha256_file(physical_path) == EXPECTED_PHYSICAL_SHA256,
            "unexpected physical-grammar.json.gz SHA-256",
        )
    if args.terminal is None:
        base.require(
            sha256_file(terminal_path) == EXPECTED_TERMINAL_SHA256,
            "unexpected terminal-grammar.json.gz SHA-256",
        )
    if args.cross is None:
        base.require(
            sha256_file(cross_path) == EXPECTED_CROSS_SHA256,
            "unexpected cross-decomposition-grammar.json.gz SHA-256",
        )

    physical_history = []
    physical_data, ahmed_size = base.load_grammar(physical_path, physical_history)
    start_index = len(physical_history)

    rect_history = list(physical_history)
    _, rect_size = base.load_grammar(terminal_path, rect_history)

    cross_history = list(physical_history)
    cross_data, cross_size = base.load_grammar(cross_path, cross_history)

    check_unification_shapes(
        physical_data["shapes"], cross_data["shapes"], physical_history, cross_history, start_index
    )
    merged_rects, atomic_tuples = count_dag_tuples(cross_data, start_index)
    base.require(merged_rects == 101326, "unexpected merged suffix-DAG rectangle count")
    base.require(atomic_tuples == 177370, "unexpected shattered atomic 12-tuple count")
    base.require(
        cross_size == CROSS_DECOMP_SIZE and cross_size > rect_size > ahmed_size,
        "unexpected code cardinality ordering",
    )

    base.check_floor(ahmed_size, AHMED_FLOOR)
    base.check_floor(rect_size, RECTANGLE_FLOOR)
    base.check_floor(cross_size, CROSS_DECOMP_FLOOR)

    print(f"Merged suffix-DAG rectangles = {merged_rects}; atomic 12-block tuples = {atomic_tuples}")
    print(f"Ahmed size (Dec 4)      = {ahmed_size}")
    print(f"Repacking size (Dec 7)  = {rect_size}")
    print(f"Cross-decomp size       = {cross_size}")
    print(f"Previous lower endpoint = {base.decimal_bound(RECTANGLE_FLOOR)}")
    print(f"Theta(C7) > {base.decimal_bound(CROSS_DECOMP_FLOOR)}")
    print("PASS: cross-decomposition unification, sizes, strict 30-place endpoints, and controls")


if __name__ == "__main__":
    main()

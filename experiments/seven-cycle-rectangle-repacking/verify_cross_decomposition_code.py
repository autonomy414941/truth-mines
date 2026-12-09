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


def check_unification_shapes(physical_history, full_history, start_index):
    """Verify exact state-size preservation and the 4 + 16 unlocked cross-source separations."""
    # U55 is at local index 2 (global start_index + 2): 12 states from P[17][1..12] + 8 from P[22][1..8]
    fam_u55 = full_history[start_index + 2]
    base.require(fam_u55.width == 55 and len(fam_u55.sizes) == 20, "unexpected U55 shape layout")
    for s in range(1, 13):
        base.require(fam_u55.sizes[s - 1] == physical_history[17].sizes[s], "U55 P[17] size mismatch")
    for s in range(1, 9):
        base.require(fam_u55.sizes[12 + s - 1] == physical_history[22].sizes[s], "U55 P[22] size mismatch")
    sep55 = sum(
        1 for i in range(12) for j in range(12, 20)
        if not ((fam_u55.collisions[i] >> j) & 1)
    )
    base.require(sep55 == 4, "expected 4 certified cross-source separations on width 55")

    # U80 is at local index 7 (global start_index + 7): 13 states from P[15][1..13] + 10 from P[25][1..10]
    fam_u80 = full_history[start_index + 7]
    base.require(fam_u80.width == 80 and len(fam_u80.sizes) == 23, "unexpected U80 shape layout")
    for s in range(1, 14):
        base.require(fam_u80.sizes[s - 1] == physical_history[15].sizes[s], "U80 P[15] size mismatch")
    for s in range(1, 11):
        base.require(fam_u80.sizes[13 + s - 1] == physical_history[25].sizes[s], "U80 P[25] size mismatch")
    sep80 = sum(
        1 for i in range(13) for j in range(13, 23)
        if not ((fam_u80.collisions[i] >> j) & 1)
    )
    base.require(sep80 == 16, "expected 16 certified cross-source separations on width 80")


def extra_controls():
    base.controls()
    base.rejection(
        lambda: base.check_floor(CROSS_DECOMP_SIZE, CROSS_DECOMP_FLOOR + 1),
        "incorrect strict 30-place root enclosure",
    )


def main():
    extra_controls()
    base.require(
        sha256_file(HERE / "physical-grammar.json.gz") == EXPECTED_PHYSICAL_SHA256,
        "unexpected physical-grammar.json.gz SHA-256",
    )
    base.require(
        sha256_file(HERE / "terminal-grammar.json.gz") == EXPECTED_TERMINAL_SHA256,
        "unexpected terminal-grammar.json.gz SHA-256",
    )
    base.require(
        sha256_file(HERE / "cross-decomposition-grammar.json.gz") == EXPECTED_CROSS_SHA256,
        "unexpected cross-decomposition-grammar.json.gz SHA-256",
    )

    physical_history = []
    _, ahmed_size = base.load_grammar("physical-grammar.json.gz", physical_history)
    start_index = len(physical_history)

    rect_history = list(physical_history)
    _, rect_size = base.load_grammar("terminal-grammar.json.gz", rect_history)

    cross_history = list(physical_history)
    cross_data, cross_size = base.load_grammar("cross-decomposition-grammar.json.gz", cross_history)

    check_unification_shapes(physical_history, cross_history, start_index)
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

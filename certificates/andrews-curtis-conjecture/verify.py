#!/usr/bin/env python3
"""Standalone verifier for the Andrews-Curtis 26-class collapse and length-14 Aut(F_2) certificates.

Replays every atomic Andrews-Curtis move (AC1 inversion, AC2 right multiplication, single-generator
AC3 conjugation) from scratch in `FreeGroup (Fin 2)` using only the Python standard library, and
audits the transcribed 550-entry unsolved Miller-Schupp Table-2 / 261-class Table-3 partition of
Fagan, Tarquini, Shehper et al. (ICML 2026, PMLR v306, fagan26a / arXiv:2606.21611; building on the
1,190-presentation dataset of Shehper et al., NeurIPS 2025, arXiv:2408.15332) to verify:
  1. 26 independent Table-2 `MS(n, w)` cross-class collapses reducing 261 -> 235 classes;
  2. 26 independent direct Table-3 minimal-representative `(r1, r2)` collapses reducing 261 -> 235
     transcribed classes without relying on unpublished Table-2-to-Table-3 reductions;
  3. Hardcoded `{autTransvectionX, autSwap}` `Aut(F_2)` generator ledgers on open length-14 classes
     `14_1`, `14_2`, and `X1` (6 ledgers, enforcing single-relator and total-length caps); and
  4. Direct atomic `AC1`/`AC2`/`AC3` replay of all 5 length-14 census-block representative merges
     (`X1_block2 -> X1`, `X1_block3 -> X1`, `X1_block4 -> X1`, `X3_block2 -> 14_1`,
     `X4_block2 -> 14_2`), collapsing the 9 undecided length-14 block representatives of Gaur
     (`10.5281/zenodo.24035724`) into at most 4 literal `ACEquiv` classes.

Safe under `python3 -E -B -O` (no `assert` statements).
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

VALID_LETTERS = frozenset({"x", "X", "y", "Y"})
DEC_AC3_SLOT0 = {"x": "x", "X": "X", "y": "y", "Y": "Y"}
DEC_AC3_SLOT1 = {"a": "x", "A": "X", "b": "y", "B": "Y"}

EXPECTED_L14_PRESENTATIONS: dict[str, tuple[str, str]] = {
    "14_1": ("XyyxYYY", "XXXYxxY"),
    "14_2": ("XyyxYYY", "YxxyXXX"),
    "X1": ("xxxxyyy", "xyxyyxY"),
}
EXPECTED_AUT_GENERATORS: dict[str, tuple[str, str]] = {
    "autTransvectionX": ("xy", "y"),
    "autSwap": ("y", "x"),
}
EXPECTED_L14_CENSUS_COLLAPSES: dict[str, tuple[str, tuple[str, str], tuple[str, str]]] = {
    "X1_block2": ("X1", ("xxyxYXY", "xyXyxYY"), ("xxxxyyy", "xyxyyxY")),
    "X1_block3": ("X1", ("xxyXYXy", "xyXyxYY"), ("xxxxyyy", "xyxyyxY")),
    "X1_block4": ("X1", ("xxyXy", "xyyyyyxYY"), ("xxxxyyy", "xyxyyxY")),
    "X3_block2": ("14_1", ("xxyyXXY", "xyxyXYY"), ("XyyxYYY", "XXXYxxY")),
    "X4_block2": ("14_2", ("xxyxxYY", "xyyxYXY"), ("XyyxYYY", "YxxyXXX")),
}
EXPECTED_L14_AUT_CAPS: dict[tuple[str, str], tuple[int, int]] = {
    ("14_2", "autTransvectionX"): (17, 24),
    ("14_2", "autSwap"): (14, 21),
    ("14_1", "autTransvectionX"): (16, 23),
    ("14_1", "autSwap"): (21, 33),
    ("X1", "autTransvectionX"): (24, 35),
    ("X1", "autSwap"): (17, 25),
}
EXPECTED_L14_CENSUS_CAPS: dict[str, tuple[int, int]] = {
    "X1_block2": (17, 25),
    "X1_block3": (17, 25),
    "X1_block4": (19, 28),
    "X3_block2": (562, 899),
    "X4_block2": (30, 45),
}


def fail(msg: str) -> None:
    sys.stderr.write(f"VERIFICATION FAILED: {msg}\n")
    raise SystemExit(1)


INV_MAP = {"x": "X", "X": "x", "y": "Y", "Y": "y"}
INV_TRANS = str.maketrans("xXyY", "XxYy")


def inv_c(ch: str) -> str:
    return INV_MAP[ch]


def free_red(word: str) -> str:
    st: list[str] = []
    for ch in word:
        if ch not in VALID_LETTERS:
            fail(f"invalid generator symbol `{ch}` in word `{word}`")
        if st and st[-1] == inv_c(ch):
            st.pop()
        else:
            st.append(ch)
    return "".join(st)


def inv_w(word: str) -> str:
    return word[::-1].translate(INV_TRANS)


def mul_reduced(u: str, v: str) -> str:
    lu = len(u)
    lv = len(v)
    lim = lu if lu < lv else lv
    k = 0
    while k < lim and u[lu - 1 - k] == INV_MAP[v[k]]:
        k += 1
    if k == 0:
        return u + v
    return u[: lu - k] + v[k:]


def conj_gen_reduced(u: str, g: str) -> str:
    if not u:
        return ""
    ig = INV_MAP[g]
    start = 1 if u[0] == ig else 0
    end = len(u)
    if end > start and u[end - 1] == g:
        end -= 1
        out = u[start:end]
        return out if start == 1 else (g + out)
    out = u[start:end]
    return (out + ig) if start == 1 else (g + out + ig)


def cyc_red(word: str) -> str:
    r = free_red(word)
    i = 0
    j = len(r)
    while j - i >= 2 and r[i] == inv_c(r[j - 1]):
        i += 1
        j -= 1
    return r[i:j]


def gpow(ch: str, k: int) -> str:
    if k >= 0:
        return ch * k
    return inv_c(ch) * (-k)


def bs_relator(n: int) -> str:
    return free_red("X" + gpow("y", n) + "x" + gpow("y", -(n + 1)))


def ms_presentation(n: int, w: str) -> tuple[str, str]:
    return (bs_relator(n), free_red("X" + w))


def apply_aut_word(word: str, img_x: str, img_y: str) -> str:
    mp = {"x": img_x, "X": inv_w(img_x), "y": img_y, "Y": inv_w(img_y)}
    out: list[str] = []
    for ch in word:
        if ch not in mp:
            fail(f"invalid letter `{ch}`")
        out.append(mp[ch])
    return free_red("".join(out))


def replay_opcodes(
    start: tuple[str, str],
    opcodes: str,
    context: str,
    max_rel_cap: int | None = None,
    max_tot_cap: int | None = None,
) -> tuple[str, str]:
    u = free_red(start[0])
    v = free_red(start[1])
    if max_rel_cap is not None and (len(u) > max_rel_cap or len(v) > max_rel_cap):
        fail(f"{context}: initial relator length exceeds cap {max_rel_cap}")
    if max_tot_cap is not None and (len(u) + len(v) > max_tot_cap):
        fail(f"{context}: initial total length exceeds cap {max_tot_cap}")
    for idx, op in enumerate(opcodes):
        if op == "I":
            u = inv_w(u)
        elif op == "i":
            v = inv_w(v)
        elif op == "M":
            u = mul_reduced(u, v)
        elif op == "m":
            v = mul_reduced(v, u)
        elif op in DEC_AC3_SLOT0:
            u = conj_gen_reduced(u, DEC_AC3_SLOT0[op])
        elif op in DEC_AC3_SLOT1:
            v = conj_gen_reduced(v, DEC_AC3_SLOT1[op])
        else:
            fail(f"{context}: unknown primitive AC opcode `{op}` at index {idx}")
        if max_rel_cap is not None and (len(u) > max_rel_cap or len(v) > max_rel_cap):
            fail(
                f"{context}: single-relator cap {max_rel_cap} exceeded at step {idx + 1} "
                f"({len(u)}, {len(v)})"
            )
        if max_tot_cap is not None and (len(u) + len(v) > max_tot_cap):
            fail(
                f"{context}: total-length cap {max_tot_cap} exceeded at step {idx + 1} "
                f"({len(u) + len(v)})"
            )
    return (u, v)


def check_item_caps(item: dict, expected_caps: tuple[int, int], ctx: str) -> tuple[int, int]:
    got_caps = (
        int(item.get("max_single_relator_length", -1)),
        int(item.get("max_total_length", -1)),
    )
    if got_caps != expected_caps:
        fail(f"{ctx}: peak caps {got_caps} != expected {expected_caps}")
    return got_caps


def apply_tamper(data: dict, mode: str) -> None:
    if mode == "move":
        entry = data["collapses_26"][0]
        ops = entry["primitive_opcodes"]
        flipped = ops[:-1] + ("I" if ops[-1] != "I" else "i")
        entry["primitive_opcodes"] = flipped
    elif mode == "endpoint":
        entry = data["length14_aut_f2_generators"][3]
        ops = entry["primitive_opcodes"]
        entry["primitive_opcodes"] = ops[:-1] + ("I" if ops[-1] != "I" else "i")
    elif mode == "l14-aut-peak":
        entry = data["length14_aut_f2_generators"][3]
        detour = "MMMiMMMi"
        ops = detour + entry["primitive_opcodes"]
        entry["primitive_opcodes"] = ops
        entry["primitive_move_count"] = len(ops)
    elif mode == "duplicate-merge":
        dup = dict(data["collapses_26"][0])
        data["collapses_26"][-1] = dup
    elif mode == "identity-aut":
        entry = data["length14_aut_f2_generators"][0]
        entry["img_x"] = "x"
        entry["img_y"] = "y"
        entry["primitive_opcodes"] = ""
        entry["primitive_move_count"] = 0
    elif mode == "duplicate-table3":
        dup = dict(data["table3_collapses_26"][0])
        data["table3_collapses_26"][-1] = dup
    elif mode == "census-collapse":
        entry = data["length14_census_collapses_5"][0]
        ops = entry["primitive_opcodes"]
        entry["primitive_opcodes"] = ops[:-1] + ("I" if ops[-1] != "I" else "i")
    else:
        fail(f"unknown tamper mode `{mode}`")


def class_sort_key(cid: str) -> tuple[int, int]:
    l_str, k_str = cid.split("_")
    return (int(l_str), int(k_str))


def verify_bundle(data: dict) -> None:
    unsolved = data.get("benchmark_unsolved_550")
    t3 = data.get("table3_classes_261")
    c26 = data.get("collapses_26")
    t3_c26 = data.get("table3_collapses_26")
    l14 = data.get("length14_aut_f2_generators")
    census5 = data.get("length14_census_collapses_5")

    if not isinstance(unsolved, list) or len(unsolved) != 550:
        fail("expected exactly 550 unsolved Table-2 benchmark entries")
    if not isinstance(t3, list) or len(t3) != 261:
        fail("expected exactly 261 Table-3 minimal-representative classes")
    if not isinstance(c26, list) or len(c26) != 26:
        fail("expected exactly 26 Table-2 cross-class collapse certificates")
    if not isinstance(t3_c26, list) or len(t3_c26) != 26:
        fail("expected exactly 26 direct Table-3 minimal-representative collapse certificates")
    if not isinstance(l14, list) or len(l14) != 6:
        fail("expected 6 length-14 Aut(F_2) generator certificates (14_1, 14_2, X1)")
    if not isinstance(census5, list) or len(census5) != 5:
        fail("expected 5 length-14 census-block collapse certificates")

    # 1. Audit Table 3 minimal representatives and Table 2 occurrence counts
    t3_map: dict[str, tuple[str, str, int]] = {}
    for row in t3:
        cid = row["class_id"]
        if cid in t3_map:
            fail(f"duplicate Table-3 class_id `{cid}`")
        r1 = row["r1"]
        r2 = row["r2"]
        occ = int(row["occurrences"])
        if free_red(r1) != r1 or cyc_red(r1) != r1 or not r1:
            fail(f"Table-3 `{cid}` relator r1 `{r1}` is not cyclically reduced")
        if free_red(r2) != r2 or cyc_red(r2) != r2 or not r2:
            fail(f"Table-3 `{cid}` relator r2 `{r2}` is not cyclically reduced")
        expected_len = int(cid.split("_")[0])
        if len(r1) + len(r2) != expected_len:
            fail(f"Table-3 `{cid}` total length {len(r1) + len(r2)} != {expected_len}")
        t3_map[cid] = (r1, r2, occ)

    cell_to_class: dict[tuple[int, str], str] = {}
    occ_counter: dict[str, int] = {cid: 0 for cid in t3_map}
    for row in unsolved:
        n = int(row["n"])
        w = row["w"]
        cid = row["class_id"]
        if not (1 <= n <= 7):
            fail(f"Table-2 n={n} out of benchmark range 1..7")
        if free_red(w) != w or not (1 <= len(w) <= 7):
            fail(f"Table-2 word `{w}` invalid or outside length 1..7")
        exp_x = w.count("x") - w.count("X")
        if exp_x != 0:
            fail(f"Table-2 word `{w}` has nonzero x-exponent sum {exp_x}")
        if (n, w) in cell_to_class:
            fail(f"duplicate Table-2 cell (n={n}, w={w})")
        if cid not in occ_counter:
            fail(f"Table-2 cell (n={n}, w={w}) references unknown class `{cid}`")
        cell_to_class[(n, w)] = cid
        occ_counter[cid] += 1

    for cid, (_, _, expected_occ) in t3_map.items():
        if occ_counter[cid] != expected_occ:
            fail(f"class `{cid}` occurrence count {occ_counter[cid]} != Table-3 {expected_occ}")

    # 2. Replay all 26 Table-2 cross-class collapses and compute union-find reduction
    parent_t2 = {cid: cid for cid in t3_map}

    def find_t2(x: str) -> str:
        while parent_t2[x] != x:
            parent_t2[x] = parent_t2[parent_t2[x]]
            x = parent_t2[x]
        return x

    merges_t2 = 0
    total_prim_t2 = 0
    for idx, item in enumerate(c26):
        ctx = f"collapses_26[{idx}] ({item.get('lean_theorem', '?')})"
        n = int(item["n"])
        w_src = item["w_src"]
        w_dst = item["w_dst"]
        c_src = item["class_src"]
        c_dst = item["class_dst"]
        ops = item["primitive_opcodes"]
        cnt = int(item["primitive_move_count"])
        if len(ops) != cnt:
            fail(f"{ctx}: primitive_move_count {cnt} != len(opcodes) {len(ops)}")
        if cell_to_class.get((n, w_src)) != c_src:
            fail(f"{ctx}: source cell (n={n}, w={w_src}) does not match Table-2 class `{c_src}`")
        if cell_to_class.get((n, w_dst)) != c_dst:
            fail(f"{ctx}: target cell (n={n}, w={w_dst}) does not match Table-2 class `{c_dst}`")

        p_src = ms_presentation(n, w_src)
        p_dst = ms_presentation(n, w_dst)
        got = replay_opcodes(p_src, ops, ctx)
        if got != p_dst:
            fail(f"{ctx}: replay reached {got}, expected {p_dst}")
        total_prim_t2 += cnt

        ra = find_t2(c_src)
        rb = find_t2(c_dst)
        if ra == rb:
            fail(f"{ctx}: redundant merge between already-connected classes `{c_src}` and `{c_dst}`")
        if class_sort_key(rb) < class_sort_key(ra):
            ra, rb = rb, ra
        parent_t2[rb] = ra
        merges_t2 += 1

    remaining_t2 = sum(1 for cid in t3_map if find_t2(cid) == cid)
    if merges_t2 != 26 or remaining_t2 != 235:
        fail(
            f"expected 26 independent Table-2 merges leaving 235 classes, "
            f"got merges={merges_t2}, remaining={remaining_t2}"
        )

    # 3. Independently replay all 26 direct Table-3 minimal-representative collapses (261 -> 235)
    parent_t3 = {cid: cid for cid in t3_map}

    def find_t3(x: str) -> str:
        while parent_t3[x] != x:
            parent_t3[x] = parent_t3[parent_t3[x]]
            x = parent_t3[x]
        return x

    merges_t3 = 0
    total_prim_t3 = 0
    for idx, item in enumerate(t3_c26):
        ctx = f"table3_collapses_26[{idx}] ({item.get('lean_theorem', '?')})"
        c_src = item["class_src"]
        c_dst = item["class_dst"]
        if c_src not in t3_map or c_dst not in t3_map:
            fail(f"{ctx}: unknown Table-3 class id `{c_src}` or `{c_dst}`")
        r1_s, r2_s, _ = t3_map[c_src]
        r1_d, r2_d, _ = t3_map[c_dst]
        if (item["r1_src"], item["r2_src"]) != (r1_s, r2_s):
            fail(f"{ctx}: source pair does not match Table-3 minimal rep for `{c_src}`")
        if (item["r1_dst"], item["r2_dst"]) != (r1_d, r2_d):
            fail(f"{ctx}: target pair does not match Table-3 minimal rep for `{c_dst}`")
        ops = item["primitive_opcodes"]
        cnt = int(item["primitive_move_count"])
        if len(ops) != cnt:
            fail(f"{ctx}: move count mismatch")
        got = replay_opcodes((r1_s, r2_s), ops, ctx)
        if got != (r1_d, r2_d):
            fail(f"{ctx}: replay reached {got}, expected {(r1_d, r2_d)}")
        total_prim_t3 += cnt

        ra = find_t3(c_src)
        rb = find_t3(c_dst)
        if ra == rb:
            fail(f"{ctx}: redundant Table-3 merge between already-connected classes `{c_src}` and `{c_dst}`")
        if class_sort_key(rb) < class_sort_key(ra):
            ra, rb = rb, ra
        parent_t3[rb] = ra
        merges_t3 += 1

    remaining_t3 = sum(1 for cid in t3_map if find_t3(cid) == cid)
    if merges_t3 != 26 or remaining_t3 != 235:
        fail(
            f"expected 26 independent direct Table-3 merges leaving 235 classes, "
            f"got merges={merges_t3}, remaining={remaining_t3}"
        )

    for cid in t3_map:
        if find_t2(cid) != find_t3(cid):
            fail(f"Table-2 vs Table-3 partition mismatch on `{cid}`: {find_t2(cid)} != {find_t3(cid)}")

    # 4. Replay hardcoded {autTransvectionX, autSwap} Aut(F_2) generators on 14_1, 14_2, X1
    seen_l14: set[tuple[str, str]] = set()
    for idx, item in enumerate(l14):
        ctx = f"length14_aut_f2_generators[{idx}]"
        cid = item["class_id"]
        aut_name = item["automorphism"]
        if cid not in EXPECTED_L14_PRESENTATIONS:
            fail(f"{ctx}: unknown length-14 class_id `{cid}`")
        if aut_name not in EXPECTED_AUT_GENERATORS:
            fail(f"{ctx}: unknown Aut(F_2) generator `{aut_name}`")
        r1 = free_red(item["r1"])
        r2 = free_red(item["r2"])
        if (r1, r2) != EXPECTED_L14_PRESENTATIONS[cid]:
            fail(
                f"{ctx}: presentation {(r1, r2)} does not match hardcoded canonical `{cid}` "
                f"pair {EXPECTED_L14_PRESENTATIONS[cid]}"
            )
        img_x = free_red(item["img_x"])
        img_y = free_red(item["img_y"])
        if (img_x, img_y) != EXPECTED_AUT_GENERATORS[aut_name]:
            fail(
                f"{ctx}: unexpected generator images {(img_x, img_y)} for `{aut_name}`, "
                f"expected {EXPECTED_AUT_GENERATORS[aut_name]}"
            )
        mr, mt = check_item_caps(item, EXPECTED_L14_AUT_CAPS[(cid, aut_name)], ctx)
        ops = item["primitive_opcodes"]
        if len(ops) != int(item["primitive_move_count"]):
            fail(f"{ctx}: move count mismatch")
        expected = (apply_aut_word(r1, img_x, img_y), apply_aut_word(r2, img_x, img_y))
        got = replay_opcodes((r1, r2), ops, ctx, max_rel_cap=mr, max_tot_cap=mt)
        if got != expected:
            fail(f"{ctx}: replay reached {got}, expected {expected}")
        seen_l14.add((cid, aut_name))

    required_l14 = {
        ("14_1", "autTransvectionX"),
        ("14_1", "autSwap"),
        ("14_2", "autTransvectionX"),
        ("14_2", "autSwap"),
        ("X1", "autTransvectionX"),
        ("X1", "autSwap"),
    }
    if seen_l14 != required_l14:
        fail(f"missing required length-14 Aut(F_2) generator ledgers: got {sorted(seen_l14)}")

    # 5. Replay all 5 direct atomic length-14 census-block collapses (9 blocks -> <= 4 classes)
    seen_census: set[str] = set()
    total_census_moves = 0
    for idx, item in enumerate(census5):
        ctx = f"length14_census_collapses_5[{idx}]"
        bsrc = item["block_src"]
        if bsrc not in EXPECTED_L14_CENSUS_COLLAPSES or bsrc in seen_census:
            fail(f"{ctx}: unexpected or duplicate census block `{bsrc}`")
        exp_dst, exp_src_pair, exp_dst_pair = EXPECTED_L14_CENSUS_COLLAPSES[bsrc]
        if item.get("class_dst") != exp_dst:
            fail(f"{ctx}: expected class_dst `{exp_dst}`, got `{item.get('class_dst')}`")
        src_pair = (free_red(item["r1_src"]), free_red(item["r2_src"]))
        dst_pair = (free_red(item["r1_dst"]), free_red(item["r2_dst"]))
        if src_pair != exp_src_pair or dst_pair != exp_dst_pair:
            fail(f"{ctx}: endpoints {src_pair} -> {dst_pair} != hardcoded {exp_src_pair} -> {exp_dst_pair}")
        mr, mt = check_item_caps(item, EXPECTED_L14_CENSUS_CAPS[bsrc], ctx)
        ops = item["primitive_opcodes"]
        cnt = int(item["primitive_move_count"])
        if len(ops) != cnt:
            fail(f"{ctx}: move count mismatch")
        got = replay_opcodes(src_pair, ops, ctx, max_rel_cap=mr, max_tot_cap=mt)
        if got != dst_pair:
            fail(f"{ctx}: replay reached {got}, expected {dst_pair}")
        seen_census.add(bsrc)
        total_census_moves += cnt

    if seen_census != set(EXPECTED_L14_CENSUS_COLLAPSES):
        fail(f"missing required length-14 census block collapses: got {sorted(seen_census)}")

    print(
        f"Verified 550 unsolved benchmark presentations across 261 Table-3 classes, "
        f"26 independent Table-2 cross-class AC collapses ({total_prim_t2} atomic AC1/AC2/AC3 moves) "
        f"and 26 independent direct Table-3 minimal-representative collapses ({total_prim_t3} atomic moves) "
        f"reducing 261 -> 235 open classes, "
        f"6 length-checked Aut(F_2) generator ledgers on 14_1/14_2/X1, "
        f"and 5 length-checked direct length-14 census-block collapses ({total_census_moves} atomic moves)."
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--bundle",
        default="collapses.json",
        help="Path to the certificate JSON bundle (default: collapses.json).",
    )
    parser.add_argument(
        "--tamper",
        choices=(
            "move",
            "endpoint",
            "l14-aut-peak",
            "duplicate-merge",
            "identity-aut",
            "duplicate-table3",
            "census-collapse",
        ),
        default=None,
        help="Inject a negative-control fault before running verification.",
    )
    args = parser.parse_args()

    bundle_path = Path(args.bundle)
    if not bundle_path.is_file():
        fail(f"certificate bundle not found: {bundle_path}")

    data = json.loads(bundle_path.read_text(encoding="utf-8"))
    if args.tamper is not None:
        apply_tamper(data, args.tamper)
    verify_bundle(data)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

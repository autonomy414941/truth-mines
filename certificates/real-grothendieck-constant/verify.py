#!/usr/bin/env python3
"""End-to-end verifier for `certificates/real-grothendieck-constant`.

Discharges the closed finite integer premise `HeadContractionSurplusCertified` in
`TruthMines.RealGrothendieckConstant.HeadContractionSoundness`:

    certifiedHeadRawSurplusFloor108 <=
      miniBandIntSeq 0 633 0 - sum_{j = 0}^{1470} |miniBandIntSeq 0 633 (j + 1)|

where `certifiedHeadRawSurplusFloor108 = 182347218012278997599555888637495`.
Safe under `python3 -E -B -O` (no `assert` statements are used for verification).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import struct
import subprocess
import sys
from pathlib import Path

MAGIC_HEADER = 0x5247435F48433132
N_INNER = 633
N_DEG = 1472
N_RANK = 104
N_PENG = 41
SCALE_BITS = 108
EXPECTED_FLOOR_108 = 182347218012278997599555888637495
OUTER_CAP_L1 = 180
OUTER_CAP_L2 = 30
OUTER_CAP_WEIGHTED = 14000

INNER_EV_FILES = [
    "TruthMines/RealGrothendieckConstant/InnerEvenFundamentalHermiteTable.lean",
    "TruthMines/RealGrothendieckConstant/InnerEvenLowerCarrierHermiteTable.lean",
    "TruthMines/RealGrothendieckConstant/InnerEvenCentralCarrierHermiteTable.lean",
    "TruthMines/RealGrothendieckConstant/InnerEvenUpperCarrierHermiteTable.lean",
    "TruthMines/RealGrothendieckConstant/InnerEvenEvanescentHermiteTable.lean",
]

INNER_OD_FILES = [
    "TruthMines/RealGrothendieckConstant/InnerOddFundamentalHermiteTable.lean",
    "TruthMines/RealGrothendieckConstant/InnerOddLowerCarrierHermiteTable.lean",
    "TruthMines/RealGrothendieckConstant/InnerOddCentralCarrierHermiteTable.lean",
    "TruthMines/RealGrothendieckConstant/InnerOddUpperCarrierHermiteTable.lean",
    "TruthMines/RealGrothendieckConstant/InnerOddEvanescentHermiteTable.lean",
]

HEX_OR_DEC_RE = re.compile(r"0x[0-9a-fA-F]+|\d+")


def fail(msg: str) -> None:
    sys.stderr.write(f"FAIL: {msg}\n")
    raise SystemExit(1)


def require(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def extract_def_list_nat(path: Path, def_name: str) -> list[int]:
    txt = path.read_text(encoding="utf-8")
    m = re.search(rf"def\s+{re.escape(def_name)}\s*:\s*List\s+Nat\s*:=\s*\[(.*?)\]", txt, re.S)
    if m is None:
        fail(f"missing definition `{def_name}` in {path}")
    return [int(x, 0) for x in HEX_OR_DEC_RE.findall(m.group(1))]


def extract_first_list_nat(path: Path) -> list[int]:
    txt = path.read_text(encoding="utf-8")
    m = re.search(r"def\s+\w+\s*:\s*List\s+Nat\s*:=\s*\[(.*?)\]", txt, re.S)
    if m is None:
        fail(f"missing `List Nat` table in {path}")
    return [int(x, 0) for x in HEX_OR_DEC_RE.findall(m.group(1))]


def unpack_row36_signed(packed: int, count: int) -> list[int]:
    mask = (1 << 36) - 1
    bias = 1 << 35
    out = [0] * count
    u = packed
    for i in range(count):
        out[i] = (u & mask) - bias
        u >>= 36
    require(u == 0, f"non-zero high bits above {count} * 36 bits in packed row")
    return out


def verify_outer_row_norm_sums(
    repo_root: Path,
    ue: list[list[int]],
    uo: list[list[int]],
    cap_l1: int,
    cap_l2: int,
    cap_weighted: int,
    lock_lean: bool,
) -> tuple[int, int, int, int, int, int]:
    if lock_lean:
        err_path = repo_root / "TruthMines/RealGrothendieckConstant/HeadContractionErrorSoundness.lean"
        require(err_path.is_file(), f"missing Lean file {err_path}")
        etxt = err_path.read_text(encoding="utf-8")
        require("def OuterRowNormSumsCertified : Prop :=" in etxt, "missing OuterRowNormSumsCertified in Lean")
        for expected_tok in (f"{cap_l1} * ((2 ^ 32", f"{cap_l2} * ((2 ^ 64", f"{cap_weighted} * ((2 ^ 64"):
            require(expected_tok in etxt, f"missing outer row norm cap `{expected_tok}` in Lean source")
    require(len(ue) == N_DEG and len(uo) == N_DEG, "unexpected outer factor row count")
    e_abs = [sum(abs(x) for x in ue[a]) for a in range(N_DEG)]
    o_abs = [sum(abs(x) for x in uo[a]) for a in range(N_DEG)]
    sum_e_l1 = sum(e_abs)
    sum_e_l2 = sum(v * v for v in e_abs)
    sum_e_w = sum((2 * a) * (e_abs[a] * e_abs[a]) for a in range(N_DEG))
    sum_o_l1 = sum(o_abs)
    sum_o_l2 = sum(v * v for v in o_abs)
    sum_o_w = sum((2 * a + 1) * (o_abs[a] * o_abs[a]) for a in range(N_DEG))
    lim_l1 = cap_l1 * (1 << 32)
    lim_l2 = cap_l2 * (1 << 64)
    lim_w = cap_weighted * (1 << 64)
    require(sum_e_l1 <= lim_l1, f"sum_e_l1={sum_e_l1} exceeds outer row norm cap {lim_l1}")
    require(sum_e_l2 <= lim_l2, f"sum_e_l2={sum_e_l2} exceeds outer row norm cap {lim_l2}")
    require(sum_e_w <= lim_w, f"sum_e_w={sum_e_w} exceeds outer row norm cap {lim_w}")
    require(sum_o_l1 <= lim_l1, f"sum_o_l1={sum_o_l1} exceeds outer row norm cap {lim_l1}")
    require(sum_o_l2 <= lim_l2, f"sum_o_l2={sum_o_l2} exceeds outer row norm cap {lim_l2}")
    require(sum_o_w <= lim_w, f"sum_o_w={sum_o_w} exceeds outer row norm cap {lim_w}")
    return sum_e_l1, sum_e_l2, sum_e_w, sum_o_l1, sum_o_l2, sum_o_w

def verify_lean_floor_lock(repo_root: Path, floor_108: int) -> None:
    soundness_path = repo_root / "TruthMines/RealGrothendieckConstant/HeadContractionSoundness.lean"
    err_path = repo_root / "TruthMines/RealGrothendieckConstant/HeadContractionErrorSoundness.lean"
    found = False
    for p in (soundness_path, err_path):
        if not p.is_file():
            continue
        txt = p.read_text(encoding="utf-8")
        m = re.search(r"def\s+certifiedHeadRawSurplusFloor108\s*:\s*(?:ℤ|Int)\s*:=\s*(\d+)", txt)
        if m is not None:
            lean_val = int(m.group(1))
            require(
                lean_val == floor_108,
                f"Lean certifiedHeadRawSurplusFloor108={lean_val} != witness floor {floor_108}",
            )
            found = True
    require(found, "could not locate `def certifiedHeadRawSurplusFloor108` in Lean source")


def decode_and_pack_tables(
    repo_root: Path, witness: dict, out_bin: Path
) -> tuple[
    list[list[int]],
    list[list[int]],
    list[list[int]],
    list[list[int]],
    list[list[int]],
    list[list[int]],
    list[int],
]:
    sha_map = witness.get("lean_source_sha256")
    require(isinstance(sha_map, dict) and len(sha_map) == 14, "invalid `lean_source_sha256` map")
    for rel, expected_sha in sorted(sha_map.items()):
        p = repo_root / rel
        require(p.is_file(), f"missing Lean table source {p}")
        actual_sha = hashlib.sha256(p.read_bytes()).hexdigest()
        require(
            actual_sha == expected_sha,
            f"SHA-256 mismatch on {rel}: expected {expected_sha}, got {actual_sha}",
        )

    he_packed: list[int] = []
    for rel in INNER_EV_FILES:
        he_packed.extend(extract_first_list_nat(repo_root / rel))
    ho_packed: list[int] = []
    for rel in INNER_OD_FILES:
        ho_packed.extend(extract_first_list_nat(repo_root / rel))
    ve_packed = extract_def_list_nat(
        repo_root / "TruthMines/RealGrothendieckConstant/OuterRightFactorTable.lean",
        "vePackedCols36",
    )
    vo_packed = extract_def_list_nat(
        repo_root / "TruthMines/RealGrothendieckConstant/OuterRightFactorTable.lean",
        "voPackedCols36",
    )
    ue_packed = extract_def_list_nat(
        repo_root / "TruthMines/RealGrothendieckConstant/OuterEvenLeftFactorTable.lean",
        "uePackedRows36",
    )
    uo_packed = extract_def_list_nat(
        repo_root / "TruthMines/RealGrothendieckConstant/OuterOddLeftFactorTable.lean",
        "uoPackedRows36",
    )

    require(len(he_packed) == N_INNER, f"expected {N_INNER} he rows, got {len(he_packed)}")
    require(len(ho_packed) == N_INNER, f"expected {N_INNER} ho rows, got {len(ho_packed)}")
    require(len(ve_packed) == N_INNER, f"expected {N_INNER} ve cols, got {len(ve_packed)}")
    require(len(vo_packed) == N_INNER, f"expected {N_INNER} vo cols, got {len(vo_packed)}")
    require(len(ue_packed) == N_DEG, f"expected {N_DEG} ue rows, got {len(ue_packed)}")
    require(len(uo_packed) == N_DEG, f"expected {N_DEG} uo rows, got {len(uo_packed)}")

    hc_txt = (repo_root / "TruthMines/RealGrothendieckConstant/HeadContractionEngine.lean").read_text(
        encoding="utf-8"
    )
    m_den = re.search(r"def\s+pengOddDenom\s*:\s*Nat\s*:=\s*(\d+)", hc_txt)
    m_num = re.search(r"def\s+pengOddNumer41\s*:\s*List\s+Int\s*:=\s*\[(.*?)\]", hc_txt, re.S)
    require(m_den is not None and m_num is not None, "missing Peng rational constants in HeadContractionEngine.lean")
    denom = int(m_den.group(1))
    nums = [int(x) for x in re.findall(r"-?\d+", m_num.group(1))]
    require(len(nums) == N_PENG, f"expected {N_PENG} Peng numerators, got {len(nums)}")

    sf54 = 1 << 54
    half = denom // 2
    peng_q1 = [
        (num * sf54 + half) // denom if num >= 0 else -(((-num) * sf54 + half) // denom)
        for num in nums
    ]

    he = [unpack_row36_signed(r, N_DEG) for r in he_packed]
    ho = [unpack_row36_signed(r, N_DEG) for r in ho_packed]
    ve = [unpack_row36_signed(r, N_RANK) for r in ve_packed]
    vo = [unpack_row36_signed(r, N_RANK) for r in vo_packed]
    ue = [unpack_row36_signed(r, N_RANK) for r in ue_packed]
    uo = [unpack_row36_signed(r, N_RANK) for r in uo_packed]

    with out_bin.open("wb") as f:
        f.write(struct.pack("<5Q", MAGIC_HEADER, N_INNER, N_DEG, N_RANK, N_PENG))
        for row in he:
            f.write(struct.pack(f"<{N_DEG}q", *row))
        for row in ho:
            f.write(struct.pack(f"<{N_DEG}q", *row))
        for row in ve:
            f.write(struct.pack(f"<{N_RANK}q", *row))
        for row in vo:
            f.write(struct.pack(f"<{N_RANK}q", *row))
        for row in ue:
            f.write(struct.pack(f"<{N_RANK}q", *row))
        for row in uo:
            f.write(struct.pack(f"<{N_RANK}q", *row))
        f.write(struct.pack(f"<{N_PENG}q", *peng_q1))

    bin_sha = hashlib.sha256(out_bin.read_bytes()).hexdigest()
    require(
        bin_sha == witness.get("tables_bin_sha256"),
        f"tables.bin SHA-256 mismatch: expected {witness.get('tables_bin_sha256')}, got {bin_sha}",
    )
    return he, ho, ve, vo, ue, uo, peng_q1


def pure_python_prefix_row0(
    he: list[list[int]],
    ho: list[list[int]],
    ve: list[list[int]],
    vo: list[list[int]],
    ue: list[list[int]],
    uo: list[list[int]],
    peng_q1: list[int],
    k_trunc: int = 8,
) -> list[int]:
    acc_e = [[0] * k_trunc for _ in range(N_RANK)]
    acc_o = [[0] * k_trunc for _ in range(N_RANK)]
    he0 = he[0][:k_trunc]
    ho0 = ho[0][:k_trunc]

    for nb in range(N_INNER):
        heb = he[nb][:k_trunc]
        hob = ho[nb][:k_trunc]
        a_s = [(he0[k] * heb[k]) >> 10 for k in range(k_trunc)]
        d_s = [(ho0[k] * hob[k]) >> 10 for k in range(k_trunc)]
        a_sq = [sum(a_s[d] * a_s[k - d] for d in range(k + 1)) >> 54 for k in range(k_trunc)]
        d_sq = [sum(d_s[d] * d_s[k - d] for d in range(k + 1)) >> 54 for k in range(k_trunc)]
        ad_pr = [sum(a_s[d] * d_s[k - d] for d in range(k + 1)) >> 54 for k in range(k_trunc)]
        u_d2 = [0] + d_sq[: k_trunc - 1]
        sum_ad = [a_sq[k] + u_d2[k] for k in range(k_trunc)]
        wt_ev = 4 if nb == 0 else 8
        wt_od = 1 if nb == 0 else 2
        m_ev = [
            (sum(ad_pr[d] * sum_ad[k - d] for d in range(k + 1)) * wt_ev) >> 54
            for k in range(k_trunc)
        ]
        m_od = [
            (
                (
                    sum(sum_ad[d] * sum_ad[k - d] for d in range(k + 1))
                    + 4 * sum(a_sq[d] * u_d2[k - d] for d in range(k + 1))
                )
                * wt_od
            )
            >> 54
            for k in range(k_trunc)
        ]
        ve_b = ve[nb]
        vo_b = vo[nb]
        for q in range(N_RANK):
            vqe = ve_b[q]
            if vqe:
                row_e = acc_e[q]
                for k in range(k_trunc):
                    row_e[k] += vqe * m_ev[k]
            vqo = vo_b[q]
            if vqo:
                row_o = acc_o[q]
                for k in range(k_trunc):
                    row_o[k] += vqo * m_od[k]

    te54 = [[acc_e[q][k] >> 32 for k in range(k_trunc)] for q in range(N_RANK)]
    to54 = [[acc_o[q][k] >> 32 for k in range(k_trunc)] for q in range(N_RANK)]

    q_pow = [[0] * k_trunc for _ in range(2 * k_trunc)]
    q_pow[0][0] = 1 << 54
    half54 = 1 << 53
    for j in range(2 * k_trunc - 1):
        prev = q_pow[j]
        nxt = q_pow[j + 1]
        for k in range(k_trunc):
            lim = min(N_PENG - 1, k)
            s = half54 + sum(prev[k - m] * peng_q1[m] for m in range(lim + 1))
            nxt[k] = s >> 54

    total = [0] * k_trunc
    ve0 = ve[0]
    vo0 = vo[0]
    for a in range(k_trunc):
        keep = k_trunc - a
        ue_a = ue[a]
        uo_a = uo[a]
        ge = sum(ue_a[q] * ve0[q] for q in range(N_RANK)) >> 10
        go = sum(uo_a[q] * vo0[q] for q in range(N_RANK)) >> 10
        b_ev54 = [0] * keep
        b_od54 = [0] * keep
        if ge != 0:
            for k in range(keep):
                p_ev = sum(ue_a[q] * te54[q][k] for q in range(N_RANK)) >> 32
                b_ev54[k] = (ge * p_ev) >> 54
        if go != 0:
            for k in range(keep):
                p_od = sum(uo_a[q] * to54[q][k] for q in range(N_RANK)) >> 32
                b_od54[k] = (go * p_od) >> 54
        q_ev = q_pow[2 * a]
        q_od = q_pow[2 * a + 1]
        for m in range(keep):
            s_od = sum(b_od54[d] * q_od[m - d] for d in range(m + 1))
            s_ev = sum(b_ev54[d] * q_ev[m - d] for d in range(m + 1))
            total[a + m] += s_od - s_ev
    return total


def run_cpp_verifier(bin_exe: Path, tables_bin: Path, n_lo: int, count: int, out_txt: Path) -> list[int]:
    cmd = [str(bin_exe), str(tables_bin), str(n_lo), str(count), str(out_txt), "--naive-spot-check"]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        fail(f"C++ verifier failed on ({n_lo}, {count}) rc={res.returncode}: {res.stderr.strip()}")
    require(
        "spot_check_pairs=4 status=exact_match" in res.stdout,
        f"missing naive spot-check confirmation in C++ verifier stdout: {res.stdout.strip()}",
    )
    lines = [ln.strip() for ln in out_txt.read_text(encoding="utf-8").splitlines() if ln.strip()]
    require(len(lines) == N_DEG, f"expected {N_DEG} output lines from C++ verifier, got {len(lines)}")
    return [int(x) for x in lines]


def verify_surplus(coeffs: list[int], witness: dict, floor_108: int) -> tuple[int, int, int]:
    require(len(coeffs) == N_DEG, f"expected {N_DEG} coefficients, got {len(coeffs)}")
    c0 = coeffs[0]
    tail_abs = sum(abs(x) for x in coeffs[1:])
    surplus = c0 - tail_abs
    require(c0 == int(witness["c0_exact_108"]), f"c0 mismatch: {c0} != {witness['c0_exact_108']}")
    require(
        tail_abs == int(witness["tail_l1_exact_108"]),
        f"tail_l1 mismatch: {tail_abs} != {witness['tail_l1_exact_108']}",
    )
    require(
        surplus == int(witness["surplus_exact_108"]),
        f"surplus mismatch: {surplus} != {witness['surplus_exact_108']}",
    )
    require(
        surplus >= floor_108,
        f"head contraction surplus {surplus} is below required floor {floor_108}",
    )
    return c0, tail_abs, surplus


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify real-grothendieck-constant head contraction certificate.")
    parser.add_argument("--witness", default="head_contraction_witness.json", help="Path to witness JSON")
    parser.add_argument("--verifier-bin", required=True, help="Compiled C++ verifier executable")
    parser.add_argument("--tmp-dir", default=os.environ.get("TRUTH_MINES_TMP_DIR", "/tmp"), help="Scratch directory")
    parser.add_argument(
        "--repo-root",
        default=os.environ.get("TRUTH_MINES_REPO_ROOT", "../.."),
        help="Repository root directory",
    )
    parser.add_argument(
        "--max-band",
        type=int,
        choices=(1, N_INNER),
        default=N_INNER,
        help="Run C++ verifier up to (0, 1) (fast negative-control mode) or full (0, 633)",
    )
    parser.add_argument(
        "--skip-lean-floor-lock",
        action="store_true",
        help="Skip cross-checking witness floor/caps against Lean source constants (used only for negative tamper tests)",
    )
    parser.add_argument(
        "--outer-cap-weighted",
        type=int,
        default=OUTER_CAP_WEIGHTED,
        help="Override degree-weighted outer row norm cap (default 14000; used for negative control)",
    )
    args = parser.parse_args(argv)

    witness_path = Path(args.witness)
    verifier_bin = Path(args.verifier_bin)
    tmp_dir = Path(args.tmp_dir)
    repo_root = Path(args.repo_root)

    require(witness_path.is_file(), f"missing witness JSON {witness_path}")
    require(verifier_bin.is_file(), f"missing compiled verifier binary {verifier_bin}")
    tmp_dir.mkdir(parents=True, exist_ok=True)

    witness = json.loads(witness_path.read_text(encoding="utf-8"))
    require(witness.get("schema_version") == 1, "unsupported witness schema_version")
    require(witness.get("family") == "real-grothendieck-constant", "unexpected witness family")
    require(witness.get("scale_bits") == SCALE_BITS, "unexpected scale_bits")
    require(
        (witness.get("n_lo"), witness.get("count"), witness.get("n_deg"), witness.get("n_rank"), witness.get("n_peng"))
        == (0, N_INNER, N_DEG, N_RANK, N_PENG),
        "unexpected dimensions in witness JSON",
    )

    floor_108 = int(witness["certified_surplus_floor_108"])
    if not args.skip_lean_floor_lock:
        require(
            floor_108 == EXPECTED_FLOOR_108,
            f"unexpected certified_surplus_floor_108={floor_108} (expected {EXPECTED_FLOOR_108})",
        )
        verify_lean_floor_lock(repo_root, floor_108)

    tables_bin = tmp_dir / "tables.bin"
    he, ho, ve, vo, ue, uo, peng_q1 = decode_and_pack_tables(repo_root, witness, tables_bin)
    verify_outer_row_norm_sums(
        repo_root,
        ue,
        uo,
        OUTER_CAP_L1,
        OUTER_CAP_L2,
        args.outer_cap_weighted,
        lock_lean=not args.skip_lean_floor_lock,
    )

    expected_0_1 = [int(x) for x in witness["row_0_1_coeffs_108"]]
    require(len(expected_0_1) == N_DEG, "invalid row_0_1_coeffs_108 length")

    py_prefix = pure_python_prefix_row0(he, ho, ve, vo, ue, uo, peng_q1, k_trunc=8)
    for k, val in enumerate(py_prefix):
        require(
            val == expected_0_1[k],
            f"pure-Python (0, 1) degree {k} mismatch: computed {val} != witness {expected_0_1[k]}",
        )

    cpp_0_1 = run_cpp_verifier(verifier_bin, tables_bin, 0, 1, tmp_dir / "out_0_1.txt")
    for k in range(N_DEG):
        require(
            cpp_0_1[k] == expected_0_1[k],
            f"C++ (0, 1) degree {k} mismatch: computed {cpp_0_1[k]} != witness {expected_0_1[k]}",
        )

    expected_0_633 = [int(x) for x in witness["band_0_633_coeffs_108"]]
    require(len(expected_0_633) == N_DEG, "invalid band_0_633_coeffs_108 length")

    if args.max_band == N_INNER:
        cpp_0_633 = run_cpp_verifier(verifier_bin, tables_bin, 0, N_INNER, tmp_dir / "out_0_633.txt")
        for k in range(N_DEG):
            require(
                cpp_0_633[k] == expected_0_633[k],
                f"C++ (0, 633) degree {k} mismatch: computed {cpp_0_633[k]} != witness {expected_0_633[k]}",
            )
        active_coeffs = cpp_0_633
    else:
        active_coeffs = expected_0_633

    c0, tail_abs, surplus = verify_surplus(active_coeffs, witness, floor_108)
    margin = surplus - floor_108
    print(
        f"PASS: HeadContractionSurplusCertified verified (max_band={args.max_band}, "
        f"c0={c0}, tail_l1={tail_abs}, surplus={surplus}, floor={floor_108}, margin=+{margin})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

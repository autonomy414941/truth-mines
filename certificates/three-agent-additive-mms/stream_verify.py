#!/usr/bin/env python3
"""Streaming `.xz`/`.bin` driver and negative-control generator for C++ `verify`.

Safe under `python3 -E -B -O` (uses zero `assert` statements and only the Python stdlib).

Subcommands:
  pipe <verify_bin> <cert_path> [expect_num expect_den]
      Decompresses `<cert_path>` if `.xz` (or reads raw bytes) and pipes the binary stream
      into `<verify_bin> - [expect_num expect_den]`, forwarding stdout/stderr and exiting
      with `<verify_bin>`'s exact return code.

  make-tampered <src_cert> <out_dir>
      Reads a valid TM3MMS01 certificate (`proof_5_6.bin`) and writes four genuinely
      corrupted certificates into `<out_dir>` to exercise every soundness check in both
      verifiers (`verify.cpp` and `independent_verify.py`):
        1. `tampered_overclaim_49_50.bin`: header rational replaced by `49/50`, violating
           leaf Motzkin RHS nonpositivity (`rhs_sum <= 0`).
        2. `tampered_bad_cnc_mask.bin`: root `SplitCnC` mask given an atom bit outside the
           cutter's slice, violating `mask <= slice_mask(i1, sk)`.
        3. `tampered_bad_dual.bin`: first leaf's negative-coefficient row multiplier boosted
           while preserving sorted valid indices, `has_strict`, and `rhs_sum <= 0`, violating
           dual column nonnegativity (`col_sum[k] >= 0`).
        4. `tampered_truncated_branch.bin`: truncated stream missing the final branch leaf.
"""
from __future__ import annotations

import lzma
import struct
import subprocess
import sys
from pathlib import Path


def die(msg: str) -> None:
    sys.stderr.write(f"STREAM_VERIFY ERROR: {msg}\n")
    raise SystemExit(2)


def load_raw(path: Path) -> bytes:
    if not path.is_file():
        die(f"missing certificate file: {path}")
    return lzma.open(path, "rb").read() if path.suffix == ".xz" else path.read_bytes()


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


def read_uvarint(buf: bytes, pos: int) -> tuple[int, int]:
    val = 0
    shift = 0
    while True:
        if pos >= len(buf) or shift >= 64:
            die("unexpected EOF in uvarint")
        b = buf[pos]
        pos += 1
        val |= (b & 0x7F) << shift
        if not (b & 0x80):
            return val, pos
        shift += 7


def encode_uvarint(val: int) -> bytes:
    out = bytearray()
    while True:
        b = val & 0x7F
        val >>= 7
        if val:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


def make_bad_dual(raw: bytes) -> bytes:
    """Walk down the leftmost spine to the first leaf and boost a negative-row multiplier."""
    pos = 16
    while pos < len(raw):
        tag = raw[pos]
        if tag == 1:
            pos += 7
        elif tag == 2:
            pos += 13
        elif tag == 0:
            leaf_start = pos
            pos += 1
            count, pos = read_uvarint(raw, pos)
            terms: list[tuple[int, int]] = []
            for _ in range(count):
                r_idx, pos = read_uvarint(raw, pos)
                mult, pos = read_uvarint(raw, pos)
                terms.append((r_idx, mult))
            leaf_end = pos
            # Boost any negative-coefficient row (odd unit-slice row in 82..98, or Child H row >= 116),
            # or else append row 82 (`-w_0(slice 0) <= -1`, negative coefficients and negative RHS)
            # if not already present, keeping strictly increasing row indices and rhs_sum <= 0!
            boosted = False
            new_terms: list[tuple[int, int]] = []
            for r_idx, mult in terms:
                if not boosted and (81 <= r_idx <= 98 and r_idx % 2 == 0):
                    new_terms.append((r_idx, mult + 50))
                    boosted = True
                else:
                    new_terms.append((r_idx, mult))
            if not boosted:
                # Insert row 82 (negative unit-slice row `-sum_{a in slice(0,0)} w_{0,a} <= -den`)
                # with multiplier 50 in sorted order (or boost if present).
                inserted = False
                tmp: list[tuple[int, int]] = []
                for r_idx, mult in terms:
                    if not inserted and r_idx > 82:
                        tmp.append((82, 50))
                        inserted = True
                    tmp.append((r_idx, mult))
                if not inserted:
                    tmp.append((82, 50))
                new_terms = tmp

            rebuilt = bytearray([0])
            rebuilt.extend(encode_uvarint(len(new_terms)))
            for r_idx, mult in new_terms:
                rebuilt.extend(encode_uvarint(r_idx))
                rebuilt.extend(encode_uvarint(mult))
            return raw[:leaf_start] + bytes(rebuilt) + raw[leaf_end:]
        else:
            die(f"unexpected tag {tag}")
    die("no leaf found in source certificate")
    return b""


def cmd_pipe(args: list[str]) -> int:
    if len(args) not in (2, 4):
        die("usage: stream_verify.py pipe <verify_bin> <cert_path> [expect_num expect_den]")
    verify_bin = args[0]
    cert_path = Path(args[1])
    raw = load_raw(cert_path)
    cmd = [verify_bin, "-"] + args[2:]
    proc = subprocess.run(cmd, input=raw, check=False)
    return proc.returncode


def cmd_make_tampered(args: list[str]) -> int:
    if len(args) != 2:
        die("usage: stream_verify.py make-tampered <src_cert> <out_dir>")
    raw = load_raw(Path(args[0]))
    out_dir = Path(args[1])
    out_dir.mkdir(parents=True, exist_ok=True)
    if len(raw) < 24 or raw[:8] != b"TM3MMS01":
        die("invalid TM3MMS01 source certificate")

    # 1. Overclaim 49/50 in header while keeping 5/6 proof tree
    over = bytearray(raw)
    struct.pack_into("<II", over, 8, 49, 50)
    (out_dir / "tampered_overclaim_49_50.bin").write_bytes(bytes(over))

    # 2. Corrupt root SplitCnC mask with an atom bit outside cutter slice
    if raw[16] != 1:
        die("expected root node of source certificate to be SplitCnC (tag 1)")
    i1 = raw[17]
    sk = raw[18]
    orig_mask = struct.unpack_from("<I", raw, 19)[0]
    sm = slice_mask(i1, sk)
    outside_bit = (~sm) & ((1 << 27) - 1)
    lsb_out = outside_bit & -outside_bit
    bad_mask_buf = bytearray(raw)
    struct.pack_into("<I", bad_mask_buf, 19, orig_mask | lsb_out)
    (out_dir / "tampered_bad_cnc_mask.bin").write_bytes(bytes(bad_mask_buf))

    # 3. Corrupt dual column nonnegativity while preserving rhs_sum <= 0 and has_strict
    (out_dir / "tampered_bad_dual.bin").write_bytes(make_bad_dual(raw))

    # 4. Truncate trailing bytes so final subtree hits unexpected EOF
    (out_dir / "tampered_truncated_branch.bin").write_bytes(raw[:-8])
    return 0


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if not args:
        die("expected subcommand `pipe` or `make-tampered`")
    if args[0] == "pipe":
        return cmd_pipe(args[1:])
    if args[0] == "make-tampered":
        return cmd_make_tampered(args[1:])
    die(f"unknown subcommand `{args[0]}`")
    return 2


if __name__ == "__main__":
    raise SystemExit(main())

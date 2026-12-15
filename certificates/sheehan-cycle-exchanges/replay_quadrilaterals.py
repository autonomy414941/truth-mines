"""Verify and replay checked order-22 cases whose required quadrilateral has four chords."""

import argparse
import csv
import hashlib
import json
import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from tempfile import TemporaryDirectory

from anchor_cases import anchor_cases
from verify_exchanges import FixedCycle, verify, witness_clauses


@dataclass(frozen=True)
class Certificate:
    chords: tuple[int, ...]
    preload: int
    clauses: int
    witnesses: tuple[tuple[int, ...], ...]
    cnf_sha256: str


def read_witnesses_jsonl(path):
    witness_map = {}
    with path.open(encoding="utf-8") as stream:
        for lineno, raw in enumerate(stream, 1):
            raw = raw.strip()
            if not raw:
                continue
            entry = json.loads(raw)
            chords = tuple(entry["required_chord_ids"])
            if len(chords) != 4 or any(type(x) is not int for x in chords) or tuple(sorted(chords)) != chords:
                raise ValueError(f"invalid required_chord_ids on line {lineno}")
            if chords in witness_map:
                raise ValueError(f"duplicate witness entry for {chords}")
            raw_walks = entry["witnesses"]
            if not isinstance(raw_walks, list):
                raise ValueError(f"invalid witness list for {chords}")
            walks = tuple(tuple(walk) for walk in raw_walks)
            if any(any(type(v) is not int for v in walk) for walk in walks):
                raise ValueError(f"non-integer vertex in witness walk for {chords}")
            witness_map[chords] = walks
    return witness_map


def read_certificates(table_path, witnesses_path):
    allowed = {chords for length, chords in anchor_cases(22) if length == 4 and len(chords) == 4}
    witness_map = read_witnesses_jsonl(witnesses_path)
    certificates = {}
    with table_path.open(encoding="utf-8") as table:
        for row in csv.DictReader(table):
            chords = tuple(map(int, row["required_chord_ids"].split()))
            if chords not in allowed or chords in certificates:
                raise ValueError(f"unknown or duplicate case {chords}")
            if chords not in witness_map:
                raise ValueError(f"missing witness entry for {chords}")
            walks = witness_map[chords]
            if len(walks) != int(row["witnesses"]):
                raise ValueError(f"wrong witness count for {chords}")
            for field in ("cnf_sha256", "checked_drat_sha256"):
                if not re.fullmatch(r"[0-9a-f]{64}", row[field]):
                    raise ValueError(f"invalid {field} for {chords}")
            preload = int(row["preload"])
            if preload not in (5, 6):
                raise ValueError(f"invalid preload bound for {chords}")
            certificates[chords] = Certificate(
                chords, preload, int(row["clauses"]), walks, row["cnf_sha256"]
            )
    if set(witness_map.keys()) != set(certificates.keys()):
        raise ValueError("witness file and certificate table differ")
    return certificates, allowed - certificates.keys()


def verify_witness_sets(certificates):
    fixed = FixedCycle(22)
    total_walks = 0
    for certificate in certificates:
        for walk in certificate.witnesses:
            images = witness_clauses(fixed, walk, "orbit")
            sample = next(iter(images))
            if len(sample) <= certificate.preload:
                raise ValueError(f"unexpected witness support for {walk} in {certificate.chords}")
            if not fixed.is_exchange(sample):
                raise ValueError(f"witness walk is not an exchange: {walk}")
            total_walks += 1
    return total_walks


def replay(certificate, search, cadical, drat_trim):
    with TemporaryDirectory(prefix="sheehan-quadrilateral-") as directory:
        base = Path(directory) / "preload"
        run = Path(directory) / "case"
        cnf = run.with_suffix(".cnf")
        proof = run.with_suffix(".drat")
        compatible = ["--compatible-six"] if certificate.preload == 6 else []
        subprocess.run(
            [search, "22", str(certificate.preload), "0", "1", "0", "orbit", base,
             *compatible, *map(str, certificate.chords)],
            check=True, stdout=subprocess.DEVNULL,
        )
        witnesses = run.with_suffix(".witnesses")
        with witnesses.open("w", encoding="utf-8", newline="\n") as out:
            for walk in certificate.witnesses:
                out.write(" ".join(map(str, walk)) + "\n")
        with cnf.open("wb") as out:
            subprocess.run(
                [sys.executable, "-E", "-B", "-O", Path(__file__).with_name("append_witnesses.py"),
                 base.with_suffix(".cnf"), witnesses, "22", "orbit"],
                check=True, stdout=out,
            )
        with cnf.open("rb") as formula:
            if formula.readline().split() != [b"p", b"cnf", b"209", str(certificate.clauses).encode()]:
                raise ValueError(f"clause count differs for {certificate.chords}")
            formula.seek(0)
            # The certificate hash identifies the exact DIMACS, including the required units.
            digest = hashlib.sha256()
            for block in iter(lambda: formula.read(1024 * 1024), b""):
                digest.update(block)
            if digest.hexdigest() != certificate.cnf_sha256:
                raise ValueError(f"DIMACS hash differs for {certificate.chords}")
        verify(run, 22, certificate.preload, "orbit", False, certificate.chords)
        solved = subprocess.run([cadical, "--quiet", "--no-binary", cnf, proof], stdout=subprocess.DEVNULL)
        if solved.returncode != 20:
            raise ValueError(f"CaDiCaL returned {solved.returncode} for {certificate.chords}")
        checked = subprocess.run([drat_trim, cnf, proof], check=True, capture_output=True, text=True)
        if "s VERIFIED" not in checked.stdout.splitlines():
            raise ValueError(f"DRAT verification failed for {certificate.chords}")
        print(f"Certified {' '.join(map(str, certificate.chords))}", flush=True)


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exchange_search", type=Path, nargs="?", help="compiled exchange search binary")
    parser.add_argument("--table", type=Path, default=here / "quadrilaterals.csv", help="certificate CSV table")
    parser.add_argument(
        "--witnesses",
        type=Path,
        default=here / "quadrilaterals-witnesses.jsonl",
        help="packed JSONL file of cycle witnesses",
    )
    parser.add_argument(
        "--check-witnesses-only",
        action="store_true",
        help="verify anchor coverage, metadata hashes, and all cycle witnesses without running SAT/DRAT replay",
    )
    parser.add_argument("--cadical", default="cadical", help="CaDiCaL executable")
    parser.add_argument("--drat-trim", default="drat-trim", help="DRAT checker executable")
    parser.add_argument("--require", type=int, nargs=4, metavar="CHORD", help="replay just this case")
    args = parser.parse_args()
    if not args.check_witnesses_only and args.exchange_search is None:
        parser.error("exchange_search is required unless --check-witnesses-only is set")
    try:
        certificates, missing = read_certificates(args.table, args.witnesses)
        total_cases = len(certificates) + len(missing)
        print(f"Certificate table covers {len(certificates)}/{total_cases} cases", flush=True)
        if args.require:
            case = tuple(sorted(args.require))
            if case not in certificates:
                parser.error(f"no recorded certificate for {case}")
            selected = [certificates[case]]
        else:
            if missing:
                raise ValueError(f"missing certificates for {len(missing)} four-chord cases")
            selected = list(certificates.values())
        if args.check_witnesses_only:
            total_walks = verify_witness_sets(selected)
            print(f"Verified {len(selected)}/{total_cases} four-chord quadrilateral witness sets ({total_walks} walks)")
            return
        for certificate in selected:
            replay(certificate, args.exchange_search.resolve(), args.cadical, args.drat_trim)
    except (OSError, ValueError, KeyError, json.JSONDecodeError, subprocess.CalledProcessError) as error:
        parser.exit(2, f"{error}\n")


if __name__ == "__main__":
    main()

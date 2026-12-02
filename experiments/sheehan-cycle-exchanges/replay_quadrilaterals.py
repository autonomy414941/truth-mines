"""Replay checked order-22 cases whose required quadrilateral has four chords."""

import argparse
import csv
import hashlib
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from tempfile import TemporaryDirectory

from anchor_cases import anchor_cases
from verify_exchanges import verify


@dataclass(frozen=True)
class Certificate:
    chords: tuple[int, ...]
    preload: int
    clauses: int
    witnesses: Path
    cnf_sha256: str


def read_certificates(directory):
    allowed = {chords for length, chords in anchor_cases(22) if length == 4 and len(chords) == 4}
    certificates = {}
    with (directory / "quadrilaterals.csv").open() as table:
        for row in csv.DictReader(table):
            chords = tuple(map(int, row["required_chord_ids"].split()))
            if chords not in allowed or chords in certificates:
                raise ValueError(f"unknown or duplicate case {chords}")
            name = "quadrilateral-" + "-".join(map(str, chords))
            witnesses = directory / f"{name}.witnesses"
            if len(witnesses.read_text().splitlines()) != int(row["witnesses"]):
                raise ValueError(f"wrong witness count for {chords}")
            for field in ("cnf_sha256", "checked_drat_sha256"):
                if not re.fullmatch(r"[0-9a-f]{64}", row[field]):
                    raise ValueError(f"invalid {field} for {chords}")
            preload = int(row["preload"])
            if preload not in (5, 6):
                raise ValueError(f"invalid preload bound for {chords}")
            certificates[chords] = Certificate(
                chords, preload, int(row["clauses"]), witnesses, row["cnf_sha256"]
            )
    if set(directory.glob("quadrilateral-*.witnesses")) != {c.witnesses for c in certificates.values()}:
        raise ValueError("witness files and certificate table differ")
    return certificates, allowed - certificates.keys()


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
        shutil.copyfile(certificate.witnesses, witnesses)
        with cnf.open("wb") as out:
            subprocess.run(
                [sys.executable, "-B", Path(__file__).with_name("append_witnesses.py"),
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
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exchange_search", type=Path, help="compiled exchange search binary")
    parser.add_argument("--cadical", default="cadical", help="CaDiCaL executable")
    parser.add_argument("--drat-trim", default="drat-trim", help="DRAT checker executable")
    parser.add_argument("--require", type=int, nargs=4, metavar="CHORD", help="replay just this case")
    args = parser.parse_args()
    try:
        certificates, missing = read_certificates(Path(__file__).with_name("certificates"))
        print(f"Certificate table covers {len(certificates)}/{len(certificates) + len(missing)} cases", flush=True)
        if args.require:
            case = tuple(sorted(args.require))
            if case not in certificates:
                parser.error(f"no recorded certificate for {case}")
            selected = [certificates[case]]
        else:
            if missing:
                raise ValueError(f"missing certificates for {len(missing)} four-chord cases")
            selected = certificates.values()
        for certificate in selected:
            replay(certificate, args.exchange_search.resolve(), args.cadical, args.drat_trim)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(2, f"{error}\n")


if __name__ == "__main__":
    main()

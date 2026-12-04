#!/usr/bin/env python3
"""Compare the summary lines of several checker outputs.

Each argument is an output file of check_atom_theorem, verify_atom_theorem.py or
independent_check.py. The summary line is the line that starts with "graphs=". The counts
that every given file reports under the same name must agree, and each file must report
failures=0. Exits with status 1 otherwise.
"""

from __future__ import annotations

import sys

COMPARED = ("checked", "without_small_set", "atoms", "atom_edges_covered", "critical_edges",
            "critical_edges_inside_atoms", "atoms_with_atom_complement")


def summary_of(path: str) -> dict[str, str]:
    with open(path, encoding="ascii") as handle:
        lines = [line for line in handle if line.startswith("graphs=")]
    if len(lines) != 1:
        raise ValueError(f"{path}: expected one summary line, found {len(lines)}")
    return dict(item.split("=", 1) for item in lines[0].split())


def main(paths: list[str]) -> int:
    if len(paths) < 2:
        print("usage: compare_summaries.py OUTPUT OUTPUT [OUTPUT ...]", file=sys.stderr)
        return 2
    summaries = [summary_of(path) for path in paths]
    status = 0
    for path, summary in zip(paths, summaries):
        if summary.get("failures") != "0":
            print(f"DIFFERENT {path} reports failures={summary.get('failures')}")
            status = 1
    for key in COMPARED:
        values = [summary[key] for summary in summaries if key in summary]
        if len(set(values)) > 1:
            print(f"DIFFERENT {key}: {' '.join(values)}")
            status = 1
        elif values:
            print(f"same {key}={values[0]} in {len(values)} outputs")
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

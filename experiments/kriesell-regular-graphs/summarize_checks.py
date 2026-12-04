#!/usr/bin/env python3
"""Print the tables of README.md from an output directory of run_checks.sh or run_side_checks.sh.

Usage: summarize_checks.py OUTDIR

Reads OUTDIR/status.txt and the outputs it names. For the stages of check_atom_theorem it
prints one table row per stage and the totals. For the cross stages it prints the counts on
which the three implementations agree. For the stages of run_side_checks.sh it prints one
table row per stage of the side test and the summary lines of the other stages. Exits with
status 1 if a stage has a nonzero status, an output reports a failure, or a comparison
differs.
"""

from __future__ import annotations

import pathlib
import re
import sys

SIDE_CROSS = re.compile(r"cross-r\d+-k\d+-a\d+")


def summary_of(path: pathlib.Path, first_key: str = "graphs") -> dict[str, int]:
    for line in path.read_text(encoding="ascii").splitlines():
        if line.startswith(first_key + "="):
            return {key: int(value) for key, value in (item.split("=", 1) for item in line.split())}
    raise ValueError(f"{path}: no summary line")


def atoms_by_boundary(path: pathlib.Path) -> dict[int, tuple[int, int]]:
    """Boundary size -> (atoms, atoms all of whose inside edges are critical)."""
    result = {}
    for line in path.read_text(encoding="ascii").splitlines():
        if line.startswith("atoms boundary_edges="):
            fields = dict(item.split("=", 1) for item in line.split()[1:])
            result[int(fields["boundary_edges"])] = (int(fields["count"]),
                                                     int(fields["all_internal_edges_critical"]))
    return result


def main(outdir: pathlib.Path) -> int:
    status = 0
    stages = []
    for line in (outdir / "status.txt").read_text(encoding="ascii").splitlines():
        name, *fields = line.split()
        codes = dict(field.split("=", 1) for field in fields)
        if any(code != "0" for code in codes.values()):
            print(f"NONZERO STATUS {line}")
            status = 1
        stages.append(name)

    checker = [name for name in stages if name.startswith(("regular-", "planted-"))]
    if checker:
        print("| stage | graphs | checked | atoms | disc. | covered | covered disc. | critical | inside "
              "| max | all critical | step triples |")
        print("| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
        totals: dict[str, int] = {}
        by_degree: dict[int, dict[int, tuple[int, int]]] = {}
        for name in checker:
            path = outdir / f"{name}.out"
            row = summary_of(path)
            if row["failures"]:
                print(f"FAILURES {name}")
                status = 1
            degree = int(name.split("-d")[1].split("-")[0])
            for size, (count, all_critical) in atoms_by_boundary(path).items():
                old = by_degree.setdefault(degree, {}).get(size, (0, 0))
                by_degree[degree][size] = (old[0] + count, old[1] + all_critical)
            disconnected = row["atoms"] - row["atoms_connected_complement"]
            cells = [row["graphs"], row["checked"], row["atoms"], disconnected, row["atom_edges_covered"],
                     row["atom_edges_covered_disconnected_complement"], row["critical_edges"],
                     row["critical_edges_inside_atoms"], max(row["max_critical_edges"], 0),
                     row["graphs_with_all_edges_critical"], row["step_triples"]]
            print(f"| `{name}` | " + " | ".join(str(cell) for cell in cells) + " |")
            for key in ("graphs", "checked", "atoms", "atom_edges_covered",
                        "atom_edges_covered_disconnected_complement", "critical_edges",
                        "critical_edges_inside_atoms", "bridges_with_two_attachment_vertices_in_S",
                        "bridges_with_S_inside_atom", "local_tests", "atoms_with_atom_complement",
                        "graphs_with_all_edges_critical", "step_triples", "failures"):
                totals[key] = totals.get(key, 0) + row[key]
        print()
        print("totals: " + " ".join(f"{key}={value}" for key, value in totals.items()))
        for degree in sorted(by_degree):
            parts = [f"{size} boundary edges: {count} atoms, {all_critical} with all inside edges critical"
                     for size, (count, all_critical) in sorted(by_degree[degree].items())]
            print(f"degree {degree}: " + "; ".join(parts))

    side_stages = [name for name in stages if name.startswith("sides-") or SIDE_CROSS.fullmatch(name)]
    if side_stages:
        print("| stage | candidates | atom sides | edges | passing edges | sides with all edges passing |")
        print("| :--- | ---: | ---: | ---: | ---: | ---: |")
        for name in side_stages:
            suffix = ".cpp.out" if SIDE_CROSS.fullmatch(name) else ".out"
            row = summary_of(outdir / f"{name}{suffix}", "sides")
            if row["all_edges_pass"]:
                print(f"ALL EDGES PASS {name}")
                status = 1
            cells = [row["sides"], row["atoms"], row.get("edges", "not counted"),
                     row.get("edges_passing", "not counted"), row["all_edges_pass"]]
            print(f"| `{name}` | " + " | ".join(str(cell) for cell in cells) + " |")
    for name in stages:
        if name.startswith(("graphs-", "cuts-")):
            path = outdir / f"{name}.out"
            row = summary_of(path)
            if row["failures"]:
                print(f"FAILURES {name}")
                status = 1
            print(f"{name}: " + " ".join(f"{key}={value}" for key, value in row.items()))

    cross = [name for name in stages if name.startswith("cross-") and not SIDE_CROSS.fullmatch(name)]
    if cross:
        print("| stage | checked | atoms | covered | critical | inside | complement is an atom |")
        print("| :--- | ---: | ---: | ---: | ---: | ---: | ---: |")
        for name in cross:
            compare = (outdir / f"{name}.compare.out").read_text(encoding="ascii")
            if "DIFFERENT" in compare:
                print(f"DIFFERENT {name}")
                status = 1
            row = summary_of(outdir / f"{name}.independent.out")
            cells = [row["checked"], row["atoms"], row["atom_edges_covered"], row["critical_edges"],
                     row["critical_edges_inside_atoms"], row["atoms_with_atom_complement"]]
            print(f"| `{name}` | " + " | ".join(str(cell) for cell in cells) + " |")
    return status


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print("usage: summarize_checks.py OUTDIR", file=sys.stderr)
        sys.exit(2)
    sys.exit(main(pathlib.Path(sys.argv[1])))

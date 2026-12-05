"""Run the two checkers on changed copies of the certificates (standard library only).

Every change below makes one file wrong or makes it claim something else. A checker must
accept the unchanged files and reject every changed copy that it is listed for, and its last
line of output must name the expected reason. Some changes are listed only for
verify_ten_vertices.py: independent_check.py does not test those numbers. The run takes a
few minutes, because every checker runs once per change.

Usage: mutated_certificates.py
"""
import copy
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
FIRST, SECOND = "verify_ten_vertices.py", "independent_check.py"


def drop_equations(c):
    del c["equations"][::2]


def break_cover(c):
    p = c["covers"][0][2]
    c["covers"][0][2] = p[1] + p[0] + p[2:]


def other_class(c):
    term = c["equations"][0]["terms"][5]
    term[0] = (term[0] + 1) % len(c["classes"])


def drop_homology(c):
    del c["homology"][0]


def other_element(c):
    c["groups"][0]["rules"][0]["element"] = "0123456789"


def no_outside(c):
    c["homology"][0]["outside"] = []


def other_value(c):
    c["assume"][0][1] = 1 - c["assume"][0][1]


def other_forced(c):
    c["forced"][0][1] = 1 - c["forced"][0][1]


def repeat_equation(c):
    c["equations"][3] = copy.deepcopy(c["equations"][2])


def assume_the_conclusion(c):
    c["assume"] = copy.deepcopy(c["forced"])


def assume_a_known_value(c):
    c["assume"] = [[c["classes"].index(""), 1]]


def repeat_class(c):
    c["classes"].append(c["classes"][5])


def repeat_cover(c):
    c["covers"][0] = copy.deepcopy(c["covers"][310])


def repeat_group(c):
    c["groups"].append(copy.deepcopy(c["groups"][0]))


def unknown_label(c):
    c["patterns"]["2"].append(99)


def repeat_pattern_class(c):
    c["classes"].append(c["classes"][0])


def negative_group_index(c):
    c["homology"][0]["group"] -= len(c["groups"])


# (file, change, for every checker that must reject it a part of its last line of output)
CHANGES = [
    ("level-one-ten.json", drop_equations,
     {FIRST: "level-one system: equations", SECOND: "expected 650 solutions"}),
    ("level-one-ten.json", assume_a_known_value,
     {FIRST: "assumed values, homology entries", SECOND: "must have no assumed values"}),
    ("level-one-ten.json", repeat_class, {FIRST: "two listed representatives are isomorphic"}),
    ("level-one-ten.json", repeat_cover, {FIRST: "inclusions, different inclusions"}),
    ("level-one-ten.json", repeat_group, {FIRST: "level-one system: groups"}),
    ("karp10-partial-patterns.json", unknown_label, {FIRST: "labels of the classes"}),
    ("karp10-partial-patterns.json", repeat_pattern_class,
     {FIRST: "karp10-partial: class records"}),
    ("refutation-column-c.json", negative_group_index,
     {FIRST: "an entry names no listed group"}),
    ("two-k5-core.json", break_cover,
     {FIRST: "a cover is no inclusion", SECOND: "is not a subgraph witness"}),
    ("two-k5-core.json", other_forced,
     {FIRST: "the forced values are", SECOND: "forced claims must be"}),
    ("two-k5-core.json", repeat_equation,
     {FIRST: "orders of the groups", SECOND: "expected equations of groups of order"}),
    ("two-k5-core.json", assume_the_conclusion,
     {FIRST: "assumed values, homology entries", SECOND: "must have no assumed values"}),
    ("refutation-g13-face.json", other_class,
     {FIRST: "a graph is not in the class", SECOND: "has an incorrect image"}),
    ("refutation-g13-face.json", other_value,
     {FIRST: "the assumed values are", SECOND: "unexpected assumed classes or values"}),
    ("refutation-column-c.json", drop_homology,
     {FIRST: "equations, homology entries, classes, covers",
      SECOND: "expected no solutions, found a solution"}),
    ("refutation-column-c.json", no_outside,
     {FIRST: "a homology entry has no cycle", SECOND: "has no claimed witness"}),
    ("refutation-column-c-star.json", other_element,
     {FIRST: "the group is not N<g>", SECOND: "does not lie in the extension"}),
    ("refutation-column-c-star.json", drop_homology,
     {FIRST: "equations, homology entries, classes, covers",
      SECOND: "expected no solutions, found a solution"}),
]


def run(checker, name, change):
    """(accepted, last line of output) of a checker on a copy of the folder with one change."""
    with tempfile.TemporaryDirectory() as work:
        for entry in os.listdir(HERE):
            if entry.endswith((".json", ".py", ".tsv")):
                shutil.copy(os.path.join(HERE, entry), work)
        if name:
            path = os.path.join(work, name)
            content = json.load(open(path))
            change(content)
            json.dump(content, open(path, "w"))
        result = subprocess.run([sys.executable, "-E", "-B", "-O", os.path.join(work, checker)],
                                capture_output=True, text=True, cwd=work)
    lines = (result.stdout + result.stderr).strip().splitlines()
    return result.returncode == 0, lines[-1] if lines else ""


def main():
    unexpected = runs = 0
    for checker in (FIRST, SECOND):
        accepted, last = run(checker, None, None)
        runs += 1
        unexpected += not accepted
        print(f"{'ok ' if accepted else 'BAD'} {checker}: unchanged files: "
              f"{'accepted' if accepted else 'rejected'}: {last[:100]}", flush=True)
        for name, change, reasons in CHANGES:
            if checker not in reasons:
                continue
            accepted, last = run(checker, name, change)
            runs += 1
            as_wanted = not accepted and reasons[checker] in last
            unexpected += not as_wanted
            print(f"{'ok ' if as_wanted else 'BAD'} {checker}: {name}, {change.__name__}: "
                  f"{'accepted' if accepted else 'rejected'}: {last[:100]}", flush=True)
    print(f"runs: {runs}, unexpected outcomes: {unexpected}")
    return 1 if unexpected else 0


if __name__ == "__main__":
    raise SystemExit(main())

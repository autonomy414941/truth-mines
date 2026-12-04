"""Collect the classification runs into the files of results/.

RUN_DIR holds the outputs of the runs (see README.md, Reproduce): small.jsonl, nonrealizable.jsonl and
cores11.jsonl (3-lines cores), ext.jsonl (cores with added points), two.jsonl (two-parameter classes), cert12.jsonl
(the certified 12-point classes) and classes.log (counts of enumerate_classes.py).  OUT_DIR receives low-dimension-records.tsv.gz,
two-parameter-records.tsv.gz, twelve-point-control.tsv.gz and summary.json.
Usage: summarize_results.py RUN_DIR OUT_DIR
"""
import collections
import gzip
import json
import os
import sys


def elements(row):
    return next(n for n in range(4, 30) if len(row) == n + n * (n - 1) * (n - 2) // 6)


def verdict(r):
    """The outcome of one matroid for Theorem A."""
    st = r["status"]
    if st == "decided":
        if r["components"] == 0:
            return "no real realization"
        if r["disconnected_chirotopes"]:
            return "two components share a chirotope"
        return "connected, systems of dimension at most %d" % r["dimension"]
    if st.startswith("empty") or st in ("a basis bracket vanishes identically", "zero vector"):
        return "no complex realization"
    if st.startswith("outside"):
        return "dimension at least 2"
    return "undecided: " + st


def low_dimension(run, out):
    groups = [("3-lines core", "small.jsonl"), ("3-lines core", "nonrealizable.jsonl"), ("3-lines core", "cores11.jsonl"),
              ("core with added points", "ext.jsonl")]
    counts = collections.OrderedDict()
    chirotopes = collections.Counter()
    with gzip.open(os.path.join(out, "low-dimension-records.tsv.gz"), "wt") as f:
        f.write("kind\telements\toutcome\tcomponents\tchirotopes\tframe\trow\n")
        for kind, name in groups:
            for line in open(os.path.join(run, name)):
                r = json.loads(line)
                n, v = elements(r["row"]), verdict(r)
                key = "%s, %d elements" % (kind, n)
                counts.setdefault(key, collections.Counter())[v] += 1
                if v.startswith("connected"):
                    chirotopes[key] += r["chirotopes"]
                f.write("\t".join([kind, str(n), v, str(r.get("components", "")), str(r.get("chirotopes", "")),
                                   "".join(map(str, r.get("frame", []))), r["row"]]) + "\n")
    return {k: dict(sorted(c.items())) for k, c in counts.items()}, dict(chirotopes)


def two_parameters(run, out, name, records):
    counts = collections.defaultdict(collections.Counter)
    chirotopes = collections.Counter()
    most = {"sectors": 0, "factors": 0}
    with gzip.open(os.path.join(out, records), "wt") as f:
        f.write("points\tstatus\tfactors\tsectors\tchirotopes\tsteps\n")
        for line in open(os.path.join(run, name)):
            r = json.loads(line)
            n = r.get("points", 4 + len(r["steps"]))
            counts[n][r["status"]] += 1
            if r["status"] == "connected":
                chirotopes[n] += r["chirotopes"]
            for k in most:
                most[k] = max(most[k], r.get(k, 0))
            f.write("\t".join([str(n), r["status"], str(r.get("factors", "")), str(r.get("sectors", "")),
                               str(r.get("chirotopes", "")), json.dumps(r["steps"], separators=(",", ":"))]) + "\n")
    return ({"%d points" % n: dict(sorted(c.items())) for n, c in sorted(counts.items())},
            {"%d points" % n: c for n, c in sorted(chirotopes.items())}, most)


def main():
    run, out = sys.argv[1], sys.argv[2]
    os.makedirs(out, exist_ok=True)
    low, low_chi = low_dimension(run, out)
    two, two_chi, most = two_parameters(run, out, "two.jsonl", "two-parameter-records.tsv.gz")
    control, _, _ = two_parameters(run, out, "cert12.jsonl", "twelve-point-control.tsv.gz")
    classes = [json.loads(l) for l in open(os.path.join(run, "classes.log")) if l.startswith("{")]
    summary = {
        "Theorem A: matroids with a nonempty 3-lines core": low,
        "Theorem A: chirotopes of connected matroids": low_chi,
        "Theorem B: two-parameter classes": two,
        "Theorem B: chirotopes of connected classes": two_chi,
        "Theorem B: largest number of sectors and of factors in one class": most,
        "Control: certified disconnected 12-point classes with two parameters": control,
        "Classes of constructions with at most two parameters (hash-free enumeration)": classes,
    }
    with open(os.path.join(out, "summary.json"), "w") as f:
        json.dump(summary, f, indent=1)
        f.write("\n")
    print(json.dumps(summary, indent=1))


if __name__ == "__main__":
    main()

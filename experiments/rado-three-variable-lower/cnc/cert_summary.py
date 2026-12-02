"""cert_summary.py LEAVES CERT.jsonl [CERT.jsonl ...] [--write OUT.jsonl]
Checks that every cube of LEAVES has a record with "verified": true in one of the files written by certify.py.
Prints the counts and exits with status 1 when a leaf has no verified record. With --write, the verified
records of the leaves are written to OUT.jsonl in the order of LEAVES, one per leaf."""
import sys, json
args = sys.argv[1:]; out = None
if "--write" in args: i = args.index("--write"); out = args[i + 1]; del args[i:i + 2]
leaves = [tuple(int(t) for t in l.split()[:-1]) for l in open(args[0]) if l.strip()]
assert len(set(leaves)) == len(leaves), "a cube is listed twice"
want = set(leaves); ok = {}; failed = set(); foreign = 0
for f in args[1:]:
    for l in open(f):
        e = json.loads(l); c = tuple(e["cube"])
        if c not in want: foreign += 1; continue
        if e["verified"] is True: ok.setdefault(c, e)
        else: failed.add(c)
missing = [c for c in leaves if c not in ok]
print("leaves", len(leaves), "verified", len(ok), "missing", len(missing),
      "of them with a failed record", sum(c in failed for c in missing), "records for other cubes", foreign)
if ok: print("checker seconds: total %.0f h, largest %.0f s" % (sum(e["sec"] for e in ok.values()) / 3600, max(e["sec"] for e in ok.values())))
if out:
    with open(out, "w") as h:
        for c in leaves:
            if c in ok: h.write(json.dumps(ok[c]) + "\n")
sys.exit(1 if missing else 0)

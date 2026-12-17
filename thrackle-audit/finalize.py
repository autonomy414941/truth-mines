"""Generate per-cube result lines for card/log from v3 logs + artifact rehash.
Usage: python3 finalize.py [--verify]  ( --verify reruns drat-trim per finished cube )
Prints markdown table rows + status summary. Read-only except drat-trim runs.
"""
import glob, hashlib, json, os, re, subprocess, sys

def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for c in iter(lambda: f.read(1 << 20), b""):
            h.update(c)
    return h.hexdigest()

def main():
    verify = "--verify" in sys.argv
    rows = []
    for log in sorted(glob.glob("v3_*.log")):
        tag = os.path.basename(log)[3:-4]
        txt = open(log).read()
        outdir = f"v3out_{tag}"
        res = re.search(r"RESULT: (.+)", txt)
        iters = re.findall(r"iter (\d+): SAT in ([0-9.]+)s, \+(\d+) clauses \(learned=(\d+)", txt)
        last_learned = iters[-1][3] if iters else "?"
        last_iter = iters[-1][0] if iters else "?"
        if res and "UNSAT" in res.group(1):
            m = re.search(r"cnf_sha256=([0-9a-f]{64}) cnf_bytes=(\d+) drat_bytes=(\d+) learned=(\d+) iters=(\d+) wall=([0-9.]+)", txt)
            cnfs = glob.glob(outdir + "/*.cnf"); drats = glob.glob(outdir + "/*.drat")
            rehash = sha(cnfs[0])[:16] if cnfs else "MISSING"
            vok = "driver-verified"
            if verify and cnfs and drats:
                p = subprocess.run(["drat-trim", cnfs[0], drats[0]], capture_output=True, text=True)
                vok = "RE-VERIFIED" if "s VERIFIED" in p.stdout else "RE-VERIFY FAILED"
            if m:
                rows.append(f"{tag}: UNSAT learned={m.group(4)} iters={m.group(5)} wall={m.group(6)}s "
                            f"cnf_sha={m.group(1)[:16]}..(rehash {rehash}..) cnfMB={int(m.group(2))/1e6:.1f} "
                            f"dratMB={int(m.group(3))/1e6:.1f} {vok}")
            else:
                rows.append(f"{tag}: {res.group(1)} (details unparsed) rehash={rehash} {vok}")
        elif res:
            rows.append(f"{tag}: {res.group(1)} learned={last_learned} iters={last_iter}")
        else:
            ls = glob.glob(outdir + "/*.learned_sofar.json")
            extra = ""
            if ls:
                d = json.load(open(ls[0]))
                extra = f" pairs_dumped={len(d['pairs'])} learned_total={d['learned_total']}"
            rows.append(f"{tag}: RUNNING/UNFINISHED iters={last_iter} learned={last_learned}{extra}")
    for r in rows:
        print(r)

if __name__ == "__main__":
    main()

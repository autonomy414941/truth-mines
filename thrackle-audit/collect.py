"""Collect v2 CEGAR job results: parse logs, verify artifacts, print summary.
Re-runs drat-trim on each finished job's CNF/DRAT as an independent re-check.
Usage: python3 collect.py [--verify]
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
    for log in sorted(glob.glob("v3_*.log")):
        tag = os.path.basename(log)[3:-4]
        txt = open(log).read()
        last = txt.strip().splitlines()[-1] if txt.strip() else ""
        res = re.search(r"RESULT: (.+)", txt)
        outdir = f"v3out_{tag}"
        cnfs = glob.glob(outdir + "/*.cnf")
        drats = glob.glob(outdir + "/*.drat")
        info = ""
        if res:
            info = res.group(1)
            m = re.search(r"cnf_sha256=([0-9a-f]{64}) cnf_bytes=(\d+) drat_bytes=(\d+) learned=(\d+) iters=(\d+) wall=([0-9.]+)", txt)
            if m:
                info += f" cnf_sha={m.group(1)[:16]}.. cnfMB={int(m.group(2))/1e6:.1f} dratMB={int(m.group(3))/1e6:.1f} learned={m.group(4)} iters={m.group(5)} wall={m.group(6)}s"
            if verify and cnfs and drats and "UNSAT" in info:
                p = subprocess.run(["drat-trim", cnfs[0], drats[0]], capture_output=True, text=True)
                ok = "s VERIFIED" in p.stdout
                h = sha(cnfs[0])[:16]
                info += f" | re-verify={'VERIFIED' if ok else 'FAILED'} cnf_rehash={h}.."
        else:
            m = re.findall(r"iter (\d+): .*learned=(\d+)", txt)
            info = f"RUNNING last=({last}) iters_sofar={m[-1] if m else '?'}"
        print(f"{tag}: {info}", flush=True)

if __name__ == "__main__":
    main()

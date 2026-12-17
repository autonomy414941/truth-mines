"""CEGAR v2: multi-clause-per-instance + optional seed clauses + per-iter dump.
Usage: python3 cegar2.py DB,6,14,0 split4 0,0,0 outdir [seedfile|-] [K]
"""
import hashlib, json, os, subprocess, sys, time
import os as _os; _here=_os.path.dirname(_os.path.abspath(__file__)); sys.path.insert(0,_here); sys.path.insert(0,_os.path.join(_here,"upstream"))
import thrackle_encoder as te

def sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

def build_lut_and_cb(clauses_sorted, k):
    lut = [-1] * (1 << k)
    cb = []
    for ci, cl in enumerate(clauses_sorted):
        bits = 0; req = 0
        for lit in cl:
            bits |= 1 << (abs(lit) - 1)
            if lit < 0:
                req |= 1 << (abs(lit) - 1)
        cb.append((bits, req))
        free = [b for b in range(k) if not (bits >> b) & 1]
        for combo in range(1 << len(free)):
            mask = req
            for t, b in enumerate(free):
                if (combo >> t) & 1:
                    mask |= 1 << b
            if lut[mask] == -1:
                lut[mask] = ci
    return lut, cb

def run_cadical(cnf_path, proof_path=None, timeout=7200):
    cmd = ["cadical", cnf_path] + ([proof_path] if proof_path else [])
    t0 = time.time()
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    dt = time.time() - t0
    out = p.stdout
    if "s SATISFIABLE" in out:
        vals = {}
        for line in out.splitlines():
            if line.startswith("v "):
                for tok in line[2:].split():
                    v = int(tok)
                    if v != 0:
                        vals[abs(v)] = v > 0
        return "SAT", vals, dt
    if "s UNSATISFIABLE" in out:
        return "UNSAT", None, dt
    raise RuntimeError(f"cadical unexpected rc={p.returncode}: {out[-1500:]} {p.stderr[-500:]}")

def main():
    spec = tuple([sys.argv[1].split(",")[0]] + [int(x) for x in sys.argv[1].split(",")[1:]])
    mode, cube_arg, outdir = sys.argv[2], sys.argv[3], sys.argv[4]
    seedfile = sys.argv[5] if len(sys.argv) > 5 else "-"
    K = int(sys.argv[6]) if len(sys.argv) > 6 else 24
    os.makedirs(outdir, exist_ok=True)
    cube_info = None
    if cube_arg != "-":
        parts = [int(x) for x in cube_arg.split(",")]
        cube_info = [parts[0], parts[1:]]
    laws = json.load(open(_os.path.join(_here,"upstream","laws_4edge.json")))
    ts, tag = te.build_cube_model(spec, mode, cube_info, laws)
    name = te.format_graph_name(spec) + f"[{tag}]"
    learned = []
    learned_set = set()
    seeded = 0
    if seedfile != "-" and os.path.exists(seedfile):
        for line in open(seedfile):
            toks = line.split()
            if not toks:
                continue
            cl = tuple(int(x) for x in toks if x != "0")
            if cl and cl not in learned_set:
                learned_set.add(cl)
                learned.append(list(cl))
                seeded += 1
    print(f"[{time.strftime('%H:%M:%S')}] {name}: n={ts.n} m={ts.m} nvars={ts.nvars} "
          f"base={len(ts.clauses)} n_4k2={ts.n_4k2} seeded={seeded} K={K}", flush=True)
    lut, cb = build_lut_and_cb(ts.clauses_4k2_sorted, ts.k_4k2)
    stem = name.replace("(", "_").replace(")", "").replace(",", "_").replace("[", "_").replace("]", "")
    cnf_path = os.path.join(outdir, stem + ".cnf")
    pairs_seen = set()
    t_all = time.time()
    it = 0
    while True:
        it += 1
        te.write_dimacs_cnf(cnf_path, ts.nvars, ts.clauses + learned)
        status, vals, dt = run_cadical(cnf_path)
        if status == "UNSAT":
            print(f"[{time.strftime('%H:%M:%S')}] iter {it}: UNSAT after {dt:.1f}s "
                  f"(learned={len(learned)} incl seeded={seeded}, wall={time.time()-t_all:.1f}s)", flush=True)
            break
        new_pairs = []
        flat = ts.inst_4k2_flat
        k = ts.k_4k2
        for inst in range(ts.n_4k2):
            base = inst * k
            mask = 0
            for t in range(k):
                if vals.get(flat[base + t], False):
                    mask |= 1 << t
            if lut[mask] < 0:
                continue
            got = 0
            for ci, (bits, req) in enumerate(cb):
                if (mask & bits) == req and (inst, ci) not in pairs_seen:
                    gcl = tuple(ts.instantiate_4k2_clause(inst, ci))
                    if gcl not in learned_set:
                        pairs_seen.add((inst, ci))
                        learned_set.add(gcl)
                        learned.append(list(gcl))
                        new_pairs.append((inst, ci))
                    got += 1
                    if got >= K:
                        break
        with open(os.path.join(outdir, stem + ".learned_sofar.json"), "w") as f:
            json.dump({"pairs": sorted([list(x) for x in pairs_seen]),
                       "seeded_clauses": seeded, "learned_total": len(learned)}, f,
                      separators=(",", ":"))
        if not new_pairs:
            with open(os.path.join(outdir, stem + ".model.json"), "w") as f:
                json.dump({str(i): bool(vals.get(i, False)) for i in range(1, ts.nvars + 1)}, f)
            print(f"[{time.strftime('%H:%M:%S')}] iter {it}: SAT, no violated 4K2 instance; model saved", flush=True)
            print("RESULT: SAT-NO-4K2-VIOLATION", flush=True)
            return
        print(f"[{time.strftime('%H:%M:%S')}] iter {it}: SAT in {dt:.1f}s, +{len(new_pairs)} clauses "
              f"(learned={len(learned)})", flush=True)
        if it > 500:
            print("RESULT: ITERATION LIMIT", flush=True)
            return
    drat_path = os.path.join(outdir, stem + ".drat")
    status, _, dt = run_cadical(cnf_path, proof_path=drat_path)
    print(f"[{time.strftime('%H:%M:%S')}] final solve with proof: {status} in {dt:.1f}s", flush=True)
    p = subprocess.run(["drat-trim", cnf_path, drat_path], capture_output=True, text=True)
    verified = "s VERIFIED" in p.stdout
    print(f"drat-trim: {'VERIFIED' if verified else 'FAILED'} rc={p.returncode}", flush=True)
    if not verified:
        print(p.stdout[-1000:], p.stderr[-1000:], flush=True)
    with open(os.path.join(outdir, stem + ".learned.json"), "w") as f:
        json.dump({"pairs": sorted([list(x) for x in pairs_seen]),
                   "seeded_clauses": seeded, "learned_total": len(learned)}, f,
                  separators=(",", ":"))
    print(f"cnf_sha256={sha256_file(cnf_path)} cnf_bytes={os.path.getsize(cnf_path)} "
          f"drat_bytes={os.path.getsize(drat_path)} learned={len(learned)} iters={it} "
          f"wall={time.time()-t_all:.1f}s", flush=True)
    print("RESULT: UNSAT-VERIFIED" if verified else "RESULT: UNSAT-UNVERIFIED", flush=True)

if __name__ == "__main__":
    main()

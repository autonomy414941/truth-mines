"""Incremental CEGAR (PySAT cadical195) single-mode, seeded. Final static
CNF is re-solved with the cadical binary + drat-trim (same as cegar2).
Usage: venv/bin/python cegar_inc.py DB,6,14,0 seedfile outdir
Note: seed clauses must be raw DIMACS lines over single-mode var numbering:
split4 cube seeds share base var numbering (cubes only append units), so
seed2 pools built from split4 jobs are valid here WITHOUT cube units.
"""
import hashlib, json, os, subprocess, sys, time
import os as _os; _here=_os.path.dirname(_os.path.abspath(__file__)); sys.path.insert(0,_here); sys.path.insert(0,_os.path.join(_here,"upstream"))
import thrackle_encoder as te
from pysat.solvers import Solver

def sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for c in iter(lambda: f.read(1 << 20), b""):
            h.update(c)
    return h.hexdigest()

def build_lut(clauses_sorted, k):
    lut = [-1] * (1 << k)
    for ci, cl in enumerate(clauses_sorted):
        bits = 0; req = 0
        for lit in cl:
            bits |= 1 << (abs(lit) - 1)
            if lit < 0:
                req |= 1 << (abs(lit) - 1)
        free = [b for b in range(k) if not (bits >> b) & 1]
        for combo in range(1 << len(free)):
            mask = req
            for t, b in enumerate(free):
                if (combo >> t) & 1:
                    mask |= 1 << b
            if lut[mask] == -1:
                lut[mask] = ci
    return lut

def main():
    spec = tuple([sys.argv[1].split(",")[0]] + [int(x) for x in sys.argv[1].split(",")[1:]])
    seedfile, outdir = sys.argv[2], sys.argv[3]
    os.makedirs(outdir, exist_ok=True)
    laws = json.load(open(_os.path.join(_here,"upstream","laws_4edge.json")))
    ts, tag = te.build_cube_model(spec, "single", None, laws)
    name = te.format_graph_name(spec) + "[inc-single]"
    seeds = []
    seen_cl = set()
    if seedfile != "-" and os.path.exists(seedfile):
        for line in open(seedfile):
            toks = line.split()
            if not toks:
                continue
            cl = tuple(int(x) for x in toks if x != "0")
            if cl and cl not in seen_cl:
                seen_cl.add(cl); seeds.append(list(cl))
    print(f"[{time.strftime('%H:%M:%S')}] {name}: nvars={ts.nvars} base={len(ts.clauses)} "
          f"n_4k2={ts.n_4k2} seeded={len(seeds)}", flush=True)
    maxspan = int(os.environ.get("MAXSPAN", "0"))
    twospan = int(os.environ.get("TWOSPAN", "0"))
    kclust = int(os.environ.get("KCLUST", "2"))
    if os.environ.get("KWIDTH"):
        twospan = int(os.environ["KWIDTH"]); maxspan = -1
    if twospan > 0 and maxspan == 0:
        maxspan = -1  # sentinel: use k-cluster rule below
    allowed_inst = None
    if maxspan != 0 and spec[0] == "DB":
        import itertools as _it
        _n, _edges = te.build_graph_from_spec(spec)
        _big = max(spec[1], spec[2])
        allowed_inst = set()
        _idx = 0
        for _quad in _it.combinations(range(len(_edges)), 4):
            _vs = set()
            for _e in _quad:
                _vs.add(_edges[_e][0]); _vs.add(_edges[_e][1])
            if len(_vs) != 8:
                continue
            _L = sorted(e for e in _quad if e < _big)
            if len(_L) >= 2:
                _gaps = [_L[j+1]-_L[j] for j in range(len(_L)-1)] + [_big - _L[-1] + _L[0]]
                _span = _big - max(_gaps)
            else:
                _gaps = []
                _span = 0
            if maxspan > 0:
                _ok = _span <= maxspan
            else:
                # k-cluster width: min over choices of k separator gaps of max cluster span
                if len(_L) <= kclust:
                    _w2 = 0
                else:
                    _w2 = _big
                    for _seps in _it.combinations(range(len(_gaps)), kclust):
                        _seps = sorted(_seps); _spans = []
                        for _t in range(len(_seps)):
                            _a = _seps[_t]; _b = _seps[(_t+1) % len(_seps)]
                            _s = 0; _j = (_a+1) % len(_gaps)
                            while _j != _b:
                                _s += _gaps[_j]; _j = (_j+1) % len(_gaps)
                            _spans.append(_s)
                        _w2 = min(_w2, max(_spans))
                _ok = _w2 <= twospan
            if _ok:
                allowed_inst.add(_idx)
            _idx += 1
        print(f"MAXSPAN={maxspan} TWOSPAN={twospan} KCLUST={kclust}: allowed 4K2 instances {len(allowed_inst)}/{_idx}", flush=True)
    lut = build_lut(ts.clauses_4k2_sorted, ts.k_4k2)
    cl_bits = []
    for cl in ts.clauses_4k2_sorted:
        bits = 0; req = 0
        for lit in cl:
            bits |= 1 << (abs(lit) - 1)
            if lit < 0:
                req |= 1 << (abs(lit) - 1)
        cl_bits.append((bits, req))
    stem = te.format_graph_name(spec).replace("(", "_").replace(")", "").replace(",", "_") + "_inc"
    pairs = set()
    learned = []
    t_all = time.time()
    it = 0
    with Solver(name="cadical195", bootstrap_with=ts.clauses + seeds) as solver:
        while True:
            it += 1
            t0 = time.time()
            sat = solver.solve()
            dt = time.time() - t0
            if not sat:
                print(f"[{time.strftime('%H:%M:%S')}] iter {it}: UNSAT after {dt:.1f}s "
                      f"(new_pairs={len(pairs)}, wall={time.time()-t_all:.1f}s)", flush=True)
                break
            model = solver.get_model()
            vals = {}
            for lit in model:
                vals[abs(lit)] = lit > 0
            newp = []
            flat = ts.inst_4k2_flat; k = ts.k_4k2
            KMAX = 16
            for inst in range(ts.n_4k2):
                if allowed_inst is not None and inst not in allowed_inst:
                    continue
                base = inst * k; mask = 0
                for t in range(k):
                    if vals.get(flat[base + t], False):
                        mask |= 1 << t
                if lut[mask] < 0:
                    continue
                added = 0
                for ci, (cbits, creq) in enumerate(cl_bits):
                    if added >= KMAX:
                        break
                    if (mask & cbits) != creq or (inst, ci) in pairs:
                        continue
                    gcl = tuple(ts.instantiate_4k2_clause(inst, ci))
                    if gcl not in seen_cl:
                        pairs.add((inst, ci)); seen_cl.add(gcl)
                        learned.append(list(gcl)); newp.append((inst, ci))
                        solver.add_clause(list(gcl)); added += 1
            with open(os.path.join(outdir, stem + ".learned_sofar.json"), "w") as f:
                json.dump({"pairs": sorted([list(x) for x in pairs]),
                           "seeded_clauses": len(seeds),
                           "learned_total": len(seeds) + len(learned)}, f,
                          separators=(",", ":"))
            if not newp:
                with open(os.path.join(outdir, stem + ".model.json"), "w") as f:
                    json.dump({str(i): bool(vals.get(i, False)) for i in range(1, ts.nvars + 1)}, f)
                print(f"[{time.strftime('%H:%M:%S')}] iter {it}: SAT no violated 4K2; model saved", flush=True)
                print("RESULT: SAT-NO-4K2-VIOLATION", flush=True)
                return
            print(f"[{time.strftime('%H:%M:%S')}] iter {it}: SAT in {dt:.1f}s, +{len(newp)} "
                  f"(pairs={len(pairs)})", flush=True)
            if it > 5000:
                print("RESULT: ITERATION LIMIT", flush=True)
                return
    cnf_path = os.path.join(outdir, stem + ".cnf")
    te.write_dimacs_cnf(cnf_path, ts.nvars, ts.clauses + seeds + learned)
    drat_path = os.path.join(outdir, stem + ".drat")
    t0 = time.time()
    p = subprocess.run(["cadical", cnf_path, drat_path], capture_output=True, text=True)
    unsat = "s UNSATISFIABLE" in p.stdout
    print(f"[{time.strftime('%H:%M:%S')}] static cadical: {'UNSAT' if unsat else '??'} in {time.time()-t0:.1f}s", flush=True)
    q = subprocess.run(["drat-trim", cnf_path, drat_path], capture_output=True, text=True)
    verified = "s VERIFIED" in q.stdout
    print(f"drat-trim: {'VERIFIED' if verified else 'FAILED'}", flush=True)
    with open(os.path.join(outdir, stem + ".learned.json"), "w") as f:
        json.dump({"pairs": sorted([list(x) for x in pairs]),
                   "seeded_clauses": len(seeds),
                   "learned_total": len(seeds) + len(learned)}, f, separators=(",", ":"))
    print(f"cnf_sha256={sha256_file(cnf_path)} cnf_bytes={os.path.getsize(cnf_path)} "
          f"drat_bytes={os.path.getsize(drat_path)} learned={len(seeds)+len(learned)} iters={it} "
          f"wall={time.time()-t_all:.1f}s", flush=True)
    print("RESULT: UNSAT-VERIFIED" if (unsat and verified) else "RESULT: UNSAT-UNVERIFIED", flush=True)

if __name__ == "__main__":
    main()

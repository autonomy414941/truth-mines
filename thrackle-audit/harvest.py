import glob, os, re
for log in sorted(glob.glob("/tmp/thr/run/*.log")) + sorted(glob.glob("/tmp/thr/run/wedges/*.log")):
    txt = open(log, errors="ignore").read()
    name = os.path.basename(log)
    res = re.findall(r"RESULT: (.+)", txt)
    sat = "s SATISFIABLE" in txt; unsat = "s UNSATISFIABLE" in txt
    iters = re.findall(r"iter (\d+):", txt)
    sha = re.findall(r"cnf_sha256=([0-9a-f]{16})", txt)
    last = txt.strip().splitlines()[-1][:110] if txt.strip() else ""
    print(f"{name}: result={res or ('UNSAT' if unsat else 'SAT' if sat else '-')} iters={iters[-1] if iters else '-'} sha={sha or '-'} last={last}")

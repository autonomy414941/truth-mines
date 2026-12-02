"""settled_cases.py [CADICAL]

Runs om_cnf.py and the solver on the cases whose answer is known, and prints one line each:
elements, rank, options, answer, seconds. For a satisfiable formula it also turns the model into
a chirotope and has om_cells.py confirm that it has no complete cell.
The formula for 13 elements of rank 6 has 17 million clauses; the run needs about 10 GB of memory.
"""
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).parent
CASES = [(3, 5, False), (4, 7, False), (5, 9, False), (6, 11, False), (3, 6, True), (4, 8, True), (5, 10, True), (6, 13, True)]


def main():
    cadical = sys.argv[1] if len(sys.argv) > 1 else "cadical"
    ok = True
    with tempfile.TemporaryDirectory() as tmp:
        for r, n, satisfiable in CASES:
            for flags in (["--old-symmetry"], ["--simplex", "--order"]):
                if n == 13 and flags == ["--old-symmetry"]:
                    continue
                cnf = Path(tmp) / "f.cnf"
                subprocess.run([sys.executable, "-B", HERE / "om_cnf.py", str(r), str(n), cnf] + flags, check=True, stdout=subprocess.DEVNULL)
                t0 = time.time()
                out = subprocess.run([cadical, "-q", cnf], capture_output=True, text=True).stdout
                seconds = time.time() - t0
                answer = "satisfiable" if "s SATISFIABLE" in out else "unsatisfiable" if "s UNSATISFIABLE" in out else "no answer"
                note = ""
                if answer == "satisfiable":
                    log = Path(tmp) / "model.log"
                    log.write_text(out)
                    chirotope = Path(tmp) / "model.chirotope"
                    chirotope.write_text(subprocess.run([sys.executable, "-B", HERE / "model_chirotope.py", str(n), str(r), log], capture_output=True, text=True).stdout)
                    check = subprocess.run([sys.executable, "-B", HERE / "om_cells.py", str(n), str(r), chirotope], capture_output=True, text=True)
                    confirmed = check.returncode == 0 and "complete cells: 0\n" in check.stdout
                    note = "; model confirmed by om_cells.py" if confirmed else "; MODEL NOT CONFIRMED"
                    ok = ok and confirmed
                ok = ok and answer == ("satisfiable" if satisfiable else "unsatisfiable")
                print("%d elements, rank %d, %s: %s in %.1f s%s" % (n, r, " ".join(flags), answer, seconds, note), flush=True)
    return 0 if ok else 1


sys.exit(main())

import sys, io, contextlib
from or_canon import run
d, D = int(sys.argv[1]), int(sys.argv[2])
with contextlib.redirect_stdout(io.StringIO()):
    reps = run(d, D, 5, 5)
open(sys.argv[3], 'w').write("\n".join(str(t) for t in reps) + "\n")
print("classes on 5 variables for", (d, D), ":", len(reps))

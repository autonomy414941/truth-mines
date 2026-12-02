"""model_chirotope.py N R LOG: prints the chirotope in a CaDiCaL model of an om_cnf.py formula
(one sign for each R-subset, subsets in increasing order of their bit masks)."""
import itertools
import sys

n, r, path = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
value = {}
for line in open(path):
    if line.startswith("v "):
        for w in line.split()[1:]:
            value[abs(int(w))] = int(w) > 0
bases = list(itertools.combinations(range(n), r))
sign = {sum(1 << e for e in b): "+" if value[i + 1] else "-" for i, b in enumerate(bases)}
print("".join(sign[m] for m in sorted(sign)))

import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from surfparse import parse_lex, parse_types
from cand_peripheral import candidates
from cx import relabel
from collections import Counter
L = parse_lex(sys.argv[1]); T = parse_types(sys.argv[2])
c = Counter(); e = Counter()
for name, F in L:
    if '_n10_' in name: continue
    Fr, n = relabel(F)
    ex = candidates(Fr, maxextra=5)
    c[T[name]] += 1
    if ex: e[T[name]] += 1
for t in c: print(t, c[t], 'with extra peripheral', e[t])

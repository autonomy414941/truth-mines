import os
import sys, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sat_escalate import escalate
import importlib.util
spec=importlib.util.spec_from_file_location('graceful',os.path.join(os.path.dirname(os.path.abspath(__file__)),'graceful.py')); G=importlib.util.module_from_spec(spec); spec.loader.exec_module(G)
def brute(n,edges):
    m=len(edges)
    for f in itertools.permutations(range(m+1),n):
        if G.check_labeling(n,edges,list(f)): return True
    return False
print("cycles: Rosa says graceful iff n%4 in {0,3}")
for n in range(3,13):
    edges=[(i,(i+1)%n) for i in range(n)]
    verdict,f,_,_=escalate(n,edges,os.path.join(os.path.dirname(os.path.abspath(__file__)),f'results/enc_test_C{n}'),120)
    rosa = n%4 in (0,3)
    sat = verdict=='SAT'
    extra=''
    if n<=8:
        b=brute(n,edges); extra=f'brute={b}'
        assert b==sat, (n,b,sat)
    print(f"C{n}: encoder={verdict} rosa_graceful={rosa} {extra} {'OK' if sat==rosa else 'MISMATCH'}")
    assert sat==rosa
print("encoder validated on C3..C12 vs Rosa + brute force (n<=8)")

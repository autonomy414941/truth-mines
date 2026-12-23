"""refine_homotopy.py IN.txt OUT.txt FREE STEPS...: carries a profile to finer steps by homotopy when Newton's method alone fails"""
from homotopy import *
s, z, _ = load(sys.argv[1])
for ns in map(int, sys.argv[4:]):
    s.ns = ns
    zn = run(s, z, 200, sys.argv[2], sys.argv[3], verbose=False)
    if zn is None:
        print("steps %d: not reached" % ns)
        break
    print("steps %4d: q=%.7f w=%.7f moved by %.1e, jumps on a grid twice as fine %.1e" % (ns, zn[-2], zn[-1], np.sqrt(np.dot((zn - z)**2, s.weights(z))), np.abs(s.res(zn, 2)).max()), flush=True)
    z = zn

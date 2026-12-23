"""refine_steps.py IN.txt OUT.txt STEPS...: re-solves the same profile (w fixed) with more and more steps per segment"""
from exact_profiles import *
s, z, t = load(sys.argv[1])
for ns in map(int, sys.argv[3:]):
    s.ns = ns
    t0 = time.time()
    for fixed in (-1, -2):  # w fixed, else q fixed
        row = np.zeros(s.n)
        row[fixed] = 1
        zn = s.newton(z, row, z[fixed], it=15, cap=.05)
        if zn is not None:
            break
    if zn is None:
        print("steps %d: no convergence" % ns)
        break
    print("steps %4d: q=%.9f w=%.8f, moved by %.1e, jumps on a grid twice as fine %.1e (%.1fs)" % (ns, zn[-2], zn[-1], np.sqrt(np.dot((zn - z)**2, s.weights(z))), np.abs(s.res(zn, 2)).max(), time.time() - t0), flush=True)
    z = zn
    save(sys.argv[2], s, z, s.unit_tangent(z))

import sys, time
from shift_or import extend_shift, cyclic_ok
def kappa_shift(d, D, cap_nodes, tmax):
    sols = [0]; last = 0; t0 = time.time(); info = []
    k = 0
    while True:
        k += 1
        sols, nodes = extend_shift(sols, k, d, D, cap_nodes)
        if sols is None: return last, False, info
        if not sols: return last, True, info
        last = k
        if k >= d + D - 1:
            cyc = sum(1 for s in sols if cyclic_ok(s, k))
            info.append((k, len(sols), cyc))
        if time.time() - t0 > tmax: return last, False, info
if __name__ == '__main__':
    pairs = [tuple(map(int, a.split(','))) for a in sys.argv[3:]]
    cap = int(sys.argv[1]); tmax = float(sys.argv[2])
    for d, D in pairs:
        t = time.time()
        kap, done, info = kappa_shift(d, D, cap, tmax)
        print(f"(d,D)=({d},{D}): kappa_shift {'=' if done else '>='} {kap}  (d+D = {d+D})  tail [(k, #shift-inv, #cyclic)]: {info}  {time.time()-t:.0f}s", flush=True)

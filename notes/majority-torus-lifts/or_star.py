import sys, time
from eps_star import solve
def OR(x): return 1 if any(x) else 0
u=int(sys.argv[1]); d=int(sys.argv[2]); Y=int(sys.argv[3]); tl=float(sys.argv[4])
t0=time.time()
res, pts, monos, free_pts, K, M = solve(u,d,OR,Y,tl)
t = res.x[-1] if res.x is not None else None
ys = res.x[K:K+M] if res.x is not None else []
print(f"OR u={u} d={d} Y={Y}: status={res.status} torus_eps={None if t is None else t/2} trivial={2.0**-(d+2)} "
      f"ratio={None if t is None else (t/2)/2.0**-(d+2):.4f} gap={getattr(res,'mip_gap',None)} "
      f"maxabs_y={max(abs(v) for v in ys) if len(ys) else 0:.0f} time={time.time()-t0:.1f}s", flush=True)

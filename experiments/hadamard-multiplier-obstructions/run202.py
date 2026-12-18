import nega2 as g, numpy as np, sys, time
g.setup(202)
def variants(order):
    if order%2: return [(0,1)]
    return [(0,1),(1,1),(0,-1),(1,-1)]
for order in [int(x) for x in sys.argv[1:]]:
    for (ea,ca) in variants(order):
        for (eb,cb) in variants(order):
            Ga=g.twisted(order,ea,ca); Gb=g.twisted(order,eb,cb)
            if g.orbit_vars(Ga,True) is None or g.orbit_vars(Gb,False) is None: continue
            print(f"== order {order} a=({ea},{ca}) b=({eb},{cb})",flush=True)
            s=g.run(Ga,Gb,verbose=True)
            if s:
                for a,b in s[:3]: print("SOL a",''.join('+' if x>0 else '-' for x in a)," b",''.join('+' if x>0 else '-' for x in b),flush=True)

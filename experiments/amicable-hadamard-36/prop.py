import numpy as np
def orbit(s):
    v=len(s); out=set()
    for sg in (1,-1):
        for r in (False,True):
            b=s if not r else np.array([s[(-t)%v] for t in range(v)])
            for sh in range(v): out.add(tuple(sg*np.roll(b,sh)))
    return out
def shiftsym(s):
    v=len(s)
    for sh in range(v):
        b=np.roll(s,sh)
        if all(b[t]==b[(-t)%v] for t in range(v)): return True
    return False
def prop(q):
    a1,a2,a3,a4=q
    for i,(x,y,z) in enumerate([(a2,a3,a4),(a3,a2,a4),(a4,a2,a3)]):
        if shiftsym(x) and tuple(z) in orbit(y): return True
    return False

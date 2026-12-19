# 1D quotient model for v-periodic codes, v=(vx,vy) brick, both odd.
def norm_b(vx,vy):
    p=(vx-vy)//2; q=vy; return p*p+p*q+q*q
def nb(t,h,V):
    return [t, t+h, t-h, t+V if t%2==0 else t-V]
def constraints(h,V):
    # returns, for anchor parity par (parity of position 0), list of constraint offset-sets (relative to position 0 which is a vertex t=0 or 1)
    out={}
    for par in (0,1):
        t=par; cons=[]
        cons.append(frozenset(nb(t,h,V)))
        ball=set([t])
        for u in nb(t,h,V):
            ball.add(u); ball.update(nb(u,h,V))
        Nt=set(nb(t,h,V))
        for u in ball:
            if u==t: continue
            sd=frozenset(set(nb(u,h,V))^Nt)
            cons.append(sd)
        out[par]=cons
    return out
def span(h,V):
    c=constraints(h,V); mx=0
    for par in c:
        for cs in c[par]: mx=max(mx,max(cs)-min(cs))
    return mx
if __name__=='__main__':
    import itertools
    best={}
    for vx in range(-41,42,2):
        for vy in range(-41,42,2):
            n=norm_b(vx,vy)
            if n<=80:
                s=span(vy,vx)
                if n not in best or s<best[n][0]: best[n]=(s,vx,vy)
    for n in sorted(best): print(n,best[n])

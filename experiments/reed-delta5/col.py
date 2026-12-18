import itertools, subprocess, random, sys, os, tempfile
def schrijver(n,k):
    V=[frozenset(S) for S in itertools.combinations(range(n),k) if all(((b-a)%n) not in (1,n-1) for a in S for b in S if a!=b)]
    idx={S:i for i,S in enumerate(V)}
    E=[(i,j) for i in range(len(V)) for j in range(i+1,len(V)) if not (V[i]&V[j])]
    return len(V),E
def colorable(nv,E,q,timeout=600):
    # returns True if q-colorable
    lines=[]
    var=lambda v,c: v*q+c+1
    for v in range(nv): lines.append(' '.join(str(var(v,c)) for c in range(q))+' 0')
    for (a,b) in E:
        for c in range(q): lines.append(f'-{var(a,c)} -{var(b,c)} 0')
    # symmetry: first edge colors 0,1
    if E:
        a,b=E[0]; lines.append(f'{var(a,0)} 0'); lines.append(f'{var(b,1)} 0')
    cnf=f'p cnf {nv*q} {len(lines)}\n'+'\n'.join(lines)+'\n'
    r=subprocess.run(['cadical','-q'],input=cnf,capture_output=True,text=True,timeout=timeout)
    if r.returncode==10: return True
    if r.returncode==20: return False
    raise RuntimeError(r.stdout[-200:])
if __name__=='__main__':
    import time
    for n,k in [(11,4),(13,5)]:
        nv,E=schrijver(n,k); t=time.time()
        print(n,k,nv,len(E),'4col?',colorable(nv,E,4),'5col?',colorable(nv,E,5),time.time()-t,flush=True)
